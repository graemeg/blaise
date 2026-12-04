#!/bin/bash
# windows-vm.sh — run windows-x86_64 binaries from a Mac, in a local
# Windows 11 ARM64 guest under UTM.  Windows on ARM runs x64 executables
# through its built-in emulation, so this is a local run instead of a CI
# round trip.
#
#   scripts/windows-vm.sh start       boot the VM and
#                                     wait until ssh answers
#   scripts/windows-vm.sh stop        shut Windows down, then power off
#   scripts/windows-vm.sh status      is it running, does ssh answer
#   scripts/windows-vm.sh ssh [cmd]   shell (or one cmd.exe command) in the VM
#   scripts/windows-vm.sh run [--with <file>]... <exe> [args]
#                                     copy a local executable in and run it;
#                                     exits with the executable's exit code
#                                     (its low 8 bits; the full code is on
#                                     stderr when it is not 0); each --with
#                                     file (a DLL it imports) is copied
#                                     beside it
#   scripts/windows-vm.sh e2e-run <exe> [args]
#                                     as run, for the e2e harness
#                                     (BLAISE_E2E_RUNNER): LF line ends, no
#                                     exit-code line
#   scripts/windows-vm.sh crosscheck  the windows fixture smoke: link the
#                                     compiler/src/it/windows/ programs (the
#                                     TPeLinkerTests and TWin64FixtureTests
#                                     fixture tests) and check their exit
#                                     codes and output in the VM; with
#                                     mingw-w64 ($MINGW_CC), the Layer 3
#                                     fixture against its C DLL too
#   scripts/windows-vm.sh selfhost    the self-hosting gate: cross-build
#                                     blaise.exe, have it compile a program
#                                     and then itself in the VM, and require
#                                     the result byte-identical to the
#                                     cross-built one
#   scripts/windows-vm.sh stdlib-test [args]
#                                     cross-compile the stdlib TestRunner
#                                     with compiler/target/blaise and run it
#                                     in the VM (TestRunner args, e.g.
#                                     --verbose or --suite TJsonTests); 1200
#                                     seconds unless
#                                     BLAISE_WINDOWS_RUN_TIMEOUT says
#                                     otherwise
#   scripts/windows-vm.sh tls-check   the TLS gate: cross-build the TLS
#                                     loopback programs (raw OpenSSL echo,
#                                     Net.Tls, https with certificate
#                                     verification) and run them in the VM
#                                     against certificates made here with the
#                                     openssl CLI; prints WINDOWS_TLS_OK.  Needs
#                                     OpenSSL 3 for x64 in the guest
#                                     (libssl-3-x64.dll, libcrypto-3-x64.dll
#                                     on the DLL search path)
#
# The guest is installed once by hand (design, "Development-host setup"):
# a UTM VM running Windows 11 ARM64 with the UTM guest tools, the OpenSSH
# server, an inbound TCP 22 firewall rule, the key below in
# C:\ProgramData\ssh\administrators_authorized_keys, the Windows Error
# Reporting dialog disabled, and a Defender exclusion for $GUEST_DIR.  Its
# network is Emulated VLAN with host 127.0.0.1:$PORT forwarded to guest 22.
# The VM may live anywhere, an NFS share included; UTM finds it by name.
#
# Environment: BLAISE_WINDOWS_VM (UTM VM name, default blaise-win11),
#              BLAISE_WINDOWS_SSH_PORT (default 2222),
#              BLAISE_WINDOWS_USER (default blaise),
#              BLAISE_WINDOWS_KEY (default ~/.ssh/blaise_windows),
#              BLAISE_WINDOWS_RUN_TIMEOUT (seconds per run, default 300).
set -euo pipefail

ROOT=$(cd "$(dirname "$0")/.." && pwd)
cd "$ROOT"
VM=${BLAISE_WINDOWS_VM:-blaise-win11}
PORT=${BLAISE_WINDOWS_SSH_PORT:-2222}
GUEST_USER=${BLAISE_WINDOWS_USER:-blaise}
KEY=${BLAISE_WINDOWS_KEY:-$HOME/.ssh/blaise_windows}
UTMCTL=${UTMCTL:-/Applications/UTM.app/Contents/MacOS/utmctl}
# Excluded from Defender real-time scanning; every run gets its own
# subdirectory so concurrent runs of same-named executables cannot collide.
GUEST_DIR='C:\blaise-test'
OUT=compiler/target/it/windows
RUN_TIMEOUT=${BLAISE_WINDOWS_RUN_TIMEOUT:-300}
RUN_QUIET=
# ' 2>&1' for e2e-run: the guest joins the program's standard error to its
# standard output, so the two keep their order, as the harness's one pipe
# does on the host.  Over ssh they are separate streams and arrive apart.
RUN_JOIN=
# Files copied beside the executable before it runs (a DLL it imports).
RUN_WITH=()

die() { echo "$*" >&2; exit 1; }
[ -x "$UTMCTL" ] || die "utmctl not found at $UTMCTL: brew install --cask utm"
[ -f "$KEY" ] || die "no ssh key at $KEY (see the header for the guest setup)"

SSH_OPTS=(-i "$KEY" -o StrictHostKeyChecking=no -o UserKnownHostsFile=/dev/null
          -o LogLevel=ERROR -o ConnectTimeout=10 -o ServerAliveInterval=30
          -o BatchMode=yes)
vm_ssh() { ssh "${SSH_OPTS[@]}" -p "$PORT" "$GUEST_USER@127.0.0.1" "$@"; }
vm_scp() { scp -q "${SSH_OPTS[@]}" -P "$PORT" "$@"; }

vm_status() { "$UTMCTL" status "$VM" 2>/dev/null || echo unknown; }
running() { [ "$(vm_status)" = started ]; }
ssh_up() { vm_ssh -o ConnectTimeout=5 "exit 0" >/dev/null 2>&1; }

# wait_ssh <timeout-seconds>: poll until ssh answers; report the boot time
wait_ssh() {
  local limit=$1 t0=$SECONDS
  echo ">> waiting for ssh on 127.0.0.1:$PORT"
  until ssh_up; do
    running || die "VM $VM stopped during boot (status: $(vm_status))"
    [ $((SECONDS - t0)) -lt "$limit" ] || die "ssh not up after ${limit}s"
    sleep 5
  done
  echo ">> ssh up after $((SECONDS - t0))s"
}

start_vm() {
  if running; then echo "already running"; return; fi
  echo ">> starting $VM"
  "$UTMCTL" start "$VM"
}

stop_vm() {
  running || { echo "not running (status: $(vm_status))"; return; }
  echo ">> shutting Windows down"
  vm_ssh "shutdown /s /t 0" >/dev/null 2>&1 || "$UTMCTL" stop --request "$VM" || true
  for _ in $(seq 1 60); do running || break; sleep 2; done
  if running; then echo ">> still up after 120s, powering off"; "$UTMCTL" stop --force "$VM"; fi
}

# win_quote <arg>: <arg> as one Windows command-line argument.  Within the
# quotes, a run of N backslashes before a quote becomes 2N+1 followed by the
# quote; before the closing quote, 2N; elsewhere backslashes are literal.
win_quote() {
  local s=$1 out='"' n=0 c i
  for ((i = 0; i < ${#s}; i++)); do
    c=${s:i:1}
    if [ "$c" = '\' ]; then
      n=$((n + 1))
    elif [ "$c" = '"' ]; then
      out+=$(printf '%*s' $((2 * n + 1)) '' | tr ' ' '\\')'"'
      n=0
    else
      [ $n -gt 0 ] && out+=$(printf '%*s' "$n" '' | tr ' ' '\\')
      out+=$c
      n=0
    fi
  done
  [ $n -gt 0 ] && out+=$(printf '%*s' $((2 * n)) '' | tr ' ' '\\')
  printf '%s"' "$out"
}

# run_in_vm <local-exe> [args]: copy into a fresh directory under
# $GUEST_DIR, run it there through scripts/windows-run.ps1, remove the
# directory, keep the exit code.  ssh passes on only its low 8 bits; the
# full code of a failing run is on standard error ("windows-vm: exit code
# 0x..."), and a run longer than $RUN_TIMEOUT seconds is killed (exit 124).
run_in_vm() {
  local exe=$1; shift
  [ -f "$exe" ] || die "no such file: $exe"
  ssh_up || die "VM not reachable: scripts/windows-vm.sh start"
  local name; name=$(basename "$exe")
  local dir="$GUEST_DIR\\run-$$-$RANDOM"
  local tmp; tmp=$(mktemp -d)
  # The command line, each argument quoted so CommandLineToArgvW gives it
  # back unchanged.
  local q="" a
  for a in "$@"; do q+="$(win_quote "$a") "; done
  printf '%s' "$q" > "$tmp/args.txt"
  vm_ssh "mkdir $dir" >/dev/null
  vm_scp "$exe" "$tmp/args.txt" scripts/windows-run.ps1 ${RUN_WITH[@]+"${RUN_WITH[@]}"} \
    "$GUEST_USER@127.0.0.1:${dir//\\//}/"
  rm -rf "$tmp"
  local rc=0
  vm_ssh "powershell -NoProfile -ExecutionPolicy Bypass -File $dir\\windows-run.ps1 -Exe $dir\\$name -TimeoutSec $RUN_TIMEOUT $RUN_QUIET$RUN_JOIN" || rc=$?
  vm_ssh "cd /d $GUEST_DIR && rmdir /s /q $dir" >/dev/null 2>&1 || true
  return $rc
}

cmd=${1:-}; shift || true
case "$cmd" in
  start)
    start_vm
    wait_ssh 600
    ;;
  stop)
    stop_vm
    ;;
  status)
    st=$(vm_status)
    if [ "$st" = started ]; then
      echo "running"
      if ssh_up; then vm_ssh "ver"; else echo "ssh not answering (yet) on 127.0.0.1:$PORT"; fi
    else
      echo "not running (status: $st)"; exit 1
    fi
    ;;
  ssh)
    if [ $# -eq 0 ]; then vm_ssh; else vm_ssh "$*"; fi
    ;;
  run)
    while [ "${1:-}" = --with ]; do
      [ $# -ge 2 ] || die "usage: scripts/windows-vm.sh run [--with <file>]... <local-exe> [args]"
      [ -f "$2" ] || die "no such file: $2"
      RUN_WITH+=("$2"); shift 2
    done
    [ $# -ge 1 ] || die "usage: scripts/windows-vm.sh run [--with <file>]... <local-exe> [args]"
    run_in_vm "$@"
    ;;
  e2e-run)
    # The e2e harness's runner (BLAISE_E2E_RUNNER): the program's output
    # with LF line ends and no exit-code line, then its exit code.
    [ $# -ge 1 ] || die "usage: scripts/windows-vm.sh e2e-run <local-exe> [args]"
    RUN_QUIET=-Quiet
    RUN_JOIN=' 2>&1'
    rc=0
    run_in_vm "$@" | tr -d '\r' || rc=$?
    exit $rc
    ;;
  crosscheck)
    [ -x compiler/target/TestRunner ] || die "build the test runner first (scripts/macos-dev.sh test-compile)"
    # link_fixture <exe> <test>: the fixture test writes $OUT/<exe>
    link_fixture() {
      echo ">> linking $OUT/$1 ($2)"
      rm -f "$OUT/$1"
      compiler/target/TestRunner --suite "$2" >/dev/null \
        || die "fixture link test failed: compiler/target/TestRunner --suite $2"
      [ -f "$OUT/$1" ] || die "$2 did not write $OUT/$1"
    }
    link_fixture exit42.exe TPeLinkerTests.TestLink_Exit42Fixture
    # the Blaise programs: <name>:<fixture test>, each checked against
    # compiler/src/it/windows/<name>.expected
    progs="m2calls:TWin64FixtureTests.TestLink_M2Calls m3tls:TWin64FixtureTests.TestLink_M3Tls m3callback:TWin64FixtureTests.TestLink_M3Callback"
    for p in $progs; do link_fixture "${p%%:*}.exe" "${p#*:}"; done
    # the programs built from the command line, with the Windows runtime
    [ -x compiler/target/blaise ] || die "build compiler/target/blaise first"
    xbuild() {
      echo ">> cross-compiling $1 -> $2.exe (windows-x86_64)"
      compiler/target/blaise --source "$1" --target windows-x86_64 \
        --output "$2" --unit-path stdlib/src/main/pascal \
        --rtl-src compiler/src/main/pascal > "$2.log" 2>&1 \
        || { grep -v 'note:' "$2.log" | head -20; die "CROSS BUILD FAILED: $1"; }
    }
    xbuild compiler/src/it/windows/m3rtl.pas "$OUT/m3rtl"
    xbuild compiler/src/it/windows/m3fault.pas "$OUT/m3fault"
    xbuild compiler/src/it/windows/m7unwind.pas "$OUT/m7unwind"
    # Layer 3: a C DLL from an independent compiler, mingw-w64
    MINGW_CC=${MINGW_CC:-x86_64-w64-mingw32-gcc}
    have_mingw=
    if command -v "$MINGW_CC" >/dev/null 2>&1; then
      have_mingw=1
      echo ">> building $OUT/l3ffi.dll ($MINGW_CC)"
      "$MINGW_CC" -O2 -Wall -shared -o "$OUT/l3ffi.dll" \
        compiler/src/it/windows/l3ffi.c || die "l3ffi.dll build failed"
      xbuild compiler/src/it/windows/l3ffi.pas "$OUT/l3ffi"
    fi
    fail=0
    echo "=== exit42 ==="
    rc=0
    run_in_vm "$OUT/exit42.exe" 2>/dev/null || rc=$?
    echo "exit $rc"
    [ $rc -eq 42 ] || { echo "FAIL: exit42.exe exited $rc, want 42"; fail=1; }
    for p in $progs; do
      name=${p%%:*}
      echo "=== $name ==="
      rc=0
      got=$(run_in_vm "$OUT/$name.exe" | tr -d '\r') || rc=$?
      echo "$got"
      if [ $rc -ne 0 ] || [ "$got" != "$(cat "compiler/src/it/windows/$name.expected")" ]; then
        echo "FAIL: $name.exe exit $rc, output differs from $name.expected"; fail=1
      fi
    done
    for name in m3rtl m7unwind; do
      echo "=== $name ==="
      rc=0
      got=$(run_in_vm "$OUT/$name.exe" | tr -d '\r') || rc=$?
      echo "$got"
      if [ $rc -ne 0 ] || [ "$got" != "$(cat "compiler/src/it/windows/$name.expected")" ]; then
        echo "FAIL: $name.exe exit $rc, output differs from $name.expected"; fail=1
      fi
    done
    echo "=== l3ffi ==="
    if [ -n "$have_mingw" ]; then
      rc=0
      RUN_WITH=("$OUT/l3ffi.dll")
      got=$(run_in_vm "$OUT/l3ffi.exe" | tr -d '\r') || rc=$?
      RUN_WITH=()
      echo "$got"
      if [ $rc -ne 0 ] || [ "$got" != "$(cat compiler/src/it/windows/l3ffi.expected)" ]; then
        echo "FAIL: l3ffi.exe exit $rc, output differs from l3ffi.expected"; fail=1
      fi
    else
      echo "SKIPPED: no $MINGW_CC (brew install mingw-w64) -- the Layer 3 fixture did not run"
    fi
    # D7: a fault is reported and its NTSTATUS code is the exit code
    for f in "nil:access violation:0xC0000005" \
             "stack:stack overflow:0xC00000FD"; do
      mode=${f%%:*}; rest=${f#*:}; what=${rest%%:*}; code=${rest#*:}
      echo "=== m3fault $mode ==="
      err=$(run_in_vm "$OUT/m3fault.exe" "$mode" 2>&1 >/dev/null | tr -d '\r') || true
      echo "$err"
      case "$err" in
        *"Runtime error: $what ($code)"*"exit code $code"*) ;;
        *) echo "FAIL: m3fault $mode, want '$what' and exit code $code"; fail=1 ;;
      esac
    done
    # Division by zero never faults: the guard before the divide ends a
    # program without SysUtils with runtime error 200, as everywhere else
    echo "=== m3fault div ==="
    err=$(run_in_vm "$OUT/m3fault.exe" div 2>&1 >/dev/null | tr -d '\r') || true
    echo "$err"
    case "$err" in
      *"Runtime error 200: division by zero"*"exit code 0x000000C8"*) ;;
      *) echo "FAIL: m3fault div, want runtime error 200 and exit code 200"; fail=1 ;;
    esac
    [ $fail -eq 0 ] || exit 1
    echo "WINDOWS_CROSSCHECK_OK"
    ;;
  stdlib-test)
    [ -x compiler/target/blaise ] || die "build compiler/target/blaise first"
    mkdir -p "$OUT"
    echo ">> cross-compiling the stdlib TestRunner (windows-x86_64)"
    # Test dir BEFORE stdlib, as in macos-dev.sh test-compile.
    compiler/target/blaise --source stdlib/src/test/pascal/testrunner.pas \
      --target windows-x86_64 --output "$OUT/stdlib-TestRunner" \
      --unit-path stdlib/src/test/pascal --unit-path stdlib/src/main/pascal \
      --rtl-src compiler/src/main/pascal > "$OUT/stdlib-TestRunner.log" 2>&1 \
      || { grep -v 'note:' "$OUT/stdlib-TestRunner.log" | head -20
           die "CROSS BUILD FAILED: the stdlib TestRunner"; }
    RUN_TIMEOUT=${BLAISE_WINDOWS_RUN_TIMEOUT:-1200}
    t0=$SECONDS
    rc=0
    run_in_vm "$OUT/stdlib-TestRunner.exe" "$@" || rc=$?
    echo ">> stdlib suite exit $rc after $((SECONDS - t0))s"
    exit $rc
    ;;
  selfhost)
    # The design's self-hosting gate: the cross-built blaise.exe rebuilds
    # itself on Windows, byte-identical -- the criterion the release process
    # applies to the Linux binary.  On the way, a native link must refuse an
    # import its DLL does not export (the native-host export check).
    [ -x compiler/target/blaise ] || die "build compiler/target/blaise first"
    ssh_up || die "VM not reachable: scripts/windows-vm.sh start"
    SH=$OUT/selfhost
    rm -rf "$SH"; mkdir -p "$SH"
    echo ">> cross-compiling blaise.exe (windows-x86_64)"
    compiler/target/blaise --source compiler/src/main/pascal/Blaise.pas \
      --target windows-x86_64 --output "$SH/blaise" \
      --unit-path compiler/src/main/pascal --unit-path stdlib/src/main/pascal \
      --rtl-src compiler/src/main/pascal > "$SH/xbuild.log" 2>&1 \
      || { grep -v 'note:' "$SH/xbuild.log" | head -20; die "CROSS BUILD FAILED: blaise.exe"; }
    tar -cf "$SH/src.tar" compiler/src/main/pascal stdlib/src/main/pascal
    printf 'program hello;\nbegin\n  WriteLn(%sHello from blaise.exe%s);\nend.\n' "'" "'" \
      > "$SH/hello.pas"
    # the native-host export check: kernel32 exports no ExitProcesz
    printf 'program badimport;\nprocedure ExitProcesz(C: UInt32); external %skernel32%s name %sExitProcesz%s;\nbegin\n  ExitProcesz(0);\nend.\n' "'" "'" "'" "'" \
      > "$SH/badimport.pas"
    # the guest's steps, as one batch file: no quoting crosses ssh
    printf '%s\r\n' '@echo off' 'cd /d %~dp0' 'tar -xf src.tar || exit /b 2' \
      'blaise.exe --source hello.pas --output hello --rtl-src compiler\src\main\pascal > hello.log 2>&1' \
      'if errorlevel 1 (type hello.log & exit /b 3)' \
      'hello.exe || exit /b 4' \
      'blaise.exe --source badimport.pas --output badimport --rtl-src compiler\src\main\pascal > badimport.log 2>&1' \
      'if not errorlevel 1 exit /b 7' \
      'findstr /c:"not exported" badimport.log > nul || (type badimport.log & exit /b 7)' \
      'mkdir s2' \
      'blaise.exe --source compiler\src\main\pascal\Blaise.pas --unit-path compiler\src\main\pascal --unit-path stdlib\src\main\pascal --rtl-src compiler\src\main\pascal --output s2\blaise > s2\build.log 2>&1' \
      'if errorlevel 1 (type s2\build.log & exit /b 5)' \
      'fc /b blaise.exe s2\blaise.exe > nul || exit /b 6' \
      > "$SH/selfhost.cmd"
    dir="$GUEST_DIR\\selfhost-$$"
    vm_ssh "mkdir $dir" >/dev/null
    vm_scp "$SH/blaise.exe" "$SH/src.tar" "$SH/hello.pas" "$SH/badimport.pas" \
      "$SH/selfhost.cmd" \
      "$GUEST_USER@127.0.0.1:${dir//\\//}/"
    echo ">> in the VM: blaise.exe compiles hello.pas, then itself"
    t0=$SECONDS
    rc=0
    vm_ssh "$dir\\selfhost.cmd" | tr -d '\r' || rc=$?
    vm_ssh "cd /d $GUEST_DIR && rmdir /s /q $dir" >/dev/null 2>&1 || true
    case $rc in
      0) ;;
      3) die "FAIL: blaise.exe could not compile hello.pas" ;;
      4) die "FAIL: hello.exe did not run" ;;
      5) die "FAIL: blaise.exe could not compile itself" ;;
      6) die "FAIL: the self-built blaise.exe differs from the cross-built one" ;;
      7) die "FAIL: blaise.exe linked an import kernel32 does not export" ;;
      *) die "FAIL: selfhost step exited $rc" ;;
    esac
    echo ">> self-built blaise.exe is byte-identical ($((SECONDS - t0))s in the VM)"
    echo "WINDOWS_SELFHOST_OK"
    ;;
  tls-check)
    [ -x compiler/target/blaise ] || die "build compiler/target/blaise first"
    command -v openssl >/dev/null 2>&1 || die "the openssl CLI is needed to make the test certificates"
    mkdir -p "$OUT"
    # localhost for the raw and Net.Tls echoes (verify off); 127.0.0.1 for
    # https, whose client verifies the certificate against the URL's host.
    openssl req -x509 -newkey rsa:2048 -nodes -days 3650 \
      -keyout "$OUT/tls-key.pem" -out "$OUT/tls-cert.pem" -subj /CN=localhost \
      -addext subjectAltName=DNS:localhost,IP:127.0.0.1 >/dev/null 2>&1 \
      || die "openssl could not make the test certificate"
    openssl req -x509 -newkey rsa:2048 -nodes -days 3650 \
      -keyout "$OUT/https-key.pem" -out "$OUT/https-cert.pem" -subj /CN=127.0.0.1 \
      -addext subjectAltName=DNS:localhost,IP:127.0.0.1 >/dev/null 2>&1 \
      || die "openssl could not make the https test certificate"
    fail=0
    # <program>:<cert>:<transcript lines that must all appear>
    for t in "tlsloopback:tls:HS-SERVER-OK HS-CLIENT-OK SERVER-GOT:hello-tls CLIENT-GOT:srv:hello-tls OK" \
             "nettlsloopback:tls:ECHO:echo:hello-net-tls OK" \
             "httpsloopback:https:TRUSTED-STATUS:200 TRUSTED-BODY:hello-https UNTRUSTED:rejected INSECURE-STATUS:200 REUSE-BODY1:hello-https REUSE-BODY2:hello-https REDIRECT-STATUS:200 REDIRECT-BODY:hello-https OK"; do
      name=${t%%:*}; rest=${t#*:}; cert=${rest%%:*}; want=${rest#*:}
      echo ">> cross-compiling $name (windows-x86_64)"
      compiler/target/blaise --source "stdlib/src/test/pascal/$name.pas" \
        --target windows-x86_64 --output "$OUT/$name" \
        --unit-path stdlib/src/main/pascal \
        --rtl-src compiler/src/main/pascal > "$OUT/$name.log" 2>&1 \
        || { grep -v 'note:' "$OUT/$name.log" | head -20; die "CROSS BUILD FAILED: $name"; }
      echo "=== $name ==="
      rc=0
      RUN_WITH=("$OUT/$cert-cert.pem" "$OUT/$cert-key.pem")
      got=$(run_in_vm "$OUT/$name.exe" "$cert-cert.pem" "$cert-key.pem" | tr -d '\r') || rc=$?
      RUN_WITH=()
      echo "$got"
      [ $rc -eq 0 ] || { echo "FAIL: $name.exe exited $rc"; fail=1; }
      for line in $want; do
        printf '%s\n' "$got" | grep -qxF -- "$line" \
          || { echo "FAIL: $name.exe printed no '$line'"; fail=1; }
      done
    done
    [ $fail -eq 0 ] || exit 1
    echo "WINDOWS_TLS_OK"
    ;;
  *)
    sed -n '2,65p' "$0"; exit 1 ;;
esac
