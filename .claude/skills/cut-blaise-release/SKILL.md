---
name: cut-blaise-release
description: |
  Cut a new Blaise compiler release from the macOS arm64 development host.
  Bumps the version in Blaise.pas + project.xml + uCompilerId.pas, builds and
  verifies every self-hosting fixpoint on macOS, runs the full suite on macOS
  and on the Linux x86-64 VM, compares benchmark performance with the
  previous release (stopping on a regression), commits, tags, archives the macOS stage-2 binary
  under releases/vX.Y.Z/ (NOT committed -- releases/ is gitignored), cross-
  compiles the Linux, FreeBSD and Windows x86-64 binaries (the Linux one
  proven byte-identical to its own Linux self-build, the Windows one to its
  self-build in the Windows guest), builds self-contained macOS, Linux and
  FreeBSD release tarballs and a Windows zip (binary + blaise.cfg + RTL +
  stdlib source; every archive also carries the pdr debugger and pdr-dap,
  built and tested on each platform),
  renames + refreshes the -pre bootstrap dir, writes the community post +
  changelog into releases/, then bumps to the next -SNAPSHOT version.  Use
  when asked to "cut a release", "release v0.X.Y", "tag a release", or after
  the user confirms a fixpoint is achieved.
allowed-tools:
  - Bash
  - Read
  - Edit
  - Write
  - AskUserQuestion
---

# Cutting a Blaise release

The primary development host is a **macOS arm64** Mac mini (since v0.15.0).
The release is built and verified there; Linux x86-64 coverage comes from the
OrbStack VM (`scripts/linux-vm.sh`), and FreeBSD from CI.  Run every step in
order.  Stop and surface the failure to the user if any step fails -- never
paper over a missing fixpoint.

## Inputs

The user names the release version (e.g. "0.15.0").  If they didn't, ask via
AskUserQuestion.  The next dev version is the next minor with a `-SNAPSHOT`
suffix (0.15.0 -> 0.16.0-SNAPSHOT).  Confirm with the user if unsure.

## Shipped targets

| Target | How it is built | How it is verified |
|---|---|---|
| `macos-arm64` | native stage-2 from `scripts/macos-dev.sh fixpoint` | all fixpoints + full suite on the Mac |
| `linux-x86_64` | cross-compiled on the Mac | byte-identical to its own Linux self-build (VM) + full suite on the VM |
| `freebsd-x86_64` | cross-compiled on the Mac | ELF shape + version string here; the master CI `freebsd-crosscheck` job runs the self-host fixpoint and the full suite in a FreeBSD VM |
| `windows-x86_64` | cross-compiled on the Mac | `scripts/windows-vm.sh selfhost` (byte-identical self-build in the Windows guest, `WINDOWS_SELFHOST_OK`) + the zip unpacked and used there; the CI `windows-check` job repeats the gate on real x64 hardware |

Every archive also ships the **pdr** debugger and **pdr-dap** (its Debug
Adapter Protocol server, which Hexagram uses), built from the opdebugger
repository (Step 5b): `pdr.exe` and `pdr-dap.exe` in the Windows zip, which
needs opdebugger 471a780 (2026-12-21) or later.

The compiler also accepts `linux-i386` and `linux-arm64`.  They are NOT
release targets: no tarball, unless the user asks for one.

The Windows guest (a UTM VM, `scripts/windows-vm.sh start`) may be stopped.
If the user cannot start it, ship the zip only once the master CI
`windows-check` job is green, and say so in the report.

The Linux tarball name is a **CI contract**: `bootstrap.yml` cold-starts from
`blaise-${STAGE1_TAG}-linux-x86_64.tar.gz` on the GitHub release and takes the
first file named `blaise` inside it.  Never rename that tarball or ship a
non-Linux binary in it.

## Preconditions to check before starting

1. All commands run from the project root, currently **`~/devel/blaise`**.
   Do the release in the main checkout, not a worktree: `releases/` (the
   stage-1 binary and the archive) lives there and is gitignored.
2. `git status` must show no tracked changes.  Untracked working files
   (`BUGS.md`, `*.txt`, draft `.adoc`) are normal and must NOT be swept into
   any commit.  If tracked files are modified, ask the user before going on.
3. The `Version` constant in `compiler/src/main/pascal/Blaise.pas` reads
   `'<X.Y.Z>-SNAPSHOT'`.  If it is already a plain version, ask the user --
   they may have cut this release already.
4. The CI anchor is the previous release: `grep STAGE1_TAG
   .github/workflows/bootstrap.yml`.
5. Resolve the stage-1 binary once:

   ```bash
   cd ~/devel/blaise
   BLAISE_RELEASE="$PWD/$(ls -d releases/v*/ | sort -V | tail -1)blaise"
   "$BLAISE_RELEASE" --help | head -1
   ```

   macOS `sort -V` orders `v0.15.0-pre` BEFORE `v0.15.0`, so once a release
   directory exists the newest name wins correctly.  Before then the newest
   entry is the current `-pre` directory, which is the right stage-1.
6. The Linux VM is up: `orb list` shows `blaise-x86` (or `$BLAISE_VM`) running.

## Step 1 -- bump version to release

* `compiler/src/main/pascal/Blaise.pas`: `Version = '<X.Y.Z>-SNAPSHOT';` ->
  `Version = '<X.Y.Z>';`
* `project.xml` (root): `<version><X.Y.Z>-SNAPSHOT</version>` ->
  `<version><X.Y.Z></version>`
* `compiler/src/main/pascal/uCompilerId.pas`:
  `'blaise-<X.Y.Z>-SNAPSHOT+bif<N>'` -> `'blaise-<X.Y.Z>+bif<N>'` -- drop
  `-SNAPSHOT`, keep the `+bif<N>` suffix unchanged.

The `+bif<N>` suffix is NOT `IFACE_VERSION` (v0.15 cycle: `+bif4` against
`IFACE_VERSION = 26`).  It is bumped by hand for codegen changes the `.bif`
alone does not capture; a release does not bump it.

IMPORTANT (bif-coverage sync): `TestRun_BifCoverage_NoGaps` asserts the
project.xml base version (with `-SNAPSHOT` stripped) is a substring of
`COMPILER_ID`.  Both must carry the same base version at all times -- here,
and again at the dev-cycle bump in Step 8.

## Step 2 -- build the release compiler; verify every fixpoint

On macOS, `scripts/macos-dev.sh` drives the compiler builds (it also installs
`blaise.cfg` beside `compiler/target/blaise`).  PasBuild works on the Mac too,
but the fixpoint and test steps below use `macos-dev.sh`, as the `macos-check`
CI job does.

```bash
# stage-1 -> stage-2 -> stage-3, byte-identical; installs stage-2 as
# compiler/target/blaise.  This stage-2 is the macOS release binary.
scripts/macos-dev.sh fixpoint --compiler "$BLAISE_RELEASE" --install
compiler/target/blaise --help | head -1      # Blaise Compiler v<X.Y.Z>
```

Then the five fixpoint scripts, all of which run on macOS (each uses
`compiler/target/blaise` as stage-0):

```bash
./scripts/fixpoint-native.sh           # NATIVE_FIXPOINT_OK
./scripts/fixpoint-native-internal.sh  # NATIVE_INTERNAL_OK
./scripts/fixpoint-warmcache.sh        # WARMCACHE_FIXPOINT_OK
./scripts/fixpoint-binary.sh           # BINARY_FIXPOINT_OK
./scripts/fixpoint-initorder.sh        # INITORDER_FIXPOINT_OK
```

Note the "stage-2 asm: N lines" figure `fixpoint-native.sh` prints -- it is
the arm64 count, quoted in the commit message and the changelog.
`fixpoint-native.sh` assembles and links with external `cc` (Xcode Command
Line Tools) and leaves a cc-linked stage-2 in `/tmp/fpn_blaise2`.  That is a
cross-check only; the **shipped macOS binary is the internally linked,
signed stage-2** that `macos-dev.sh fixpoint --install` put in
`compiler/target/blaise` -- the byte-reproducible one, built exactly as a
user's compiler links programs.

Run them in the foreground with a generous timeout (600000 ms); the whole
set takes a few minutes on the Mac mini.  If any script does not print its
OK line, **stop** and show the output.  There is no acceptable "almost
fixpoint".

## Step 3 -- run the full suites (macOS, then Linux)

macOS, with the stage-2 compiler from Step 2:

```bash
scripts/macos-dev.sh test-compile
compiler/target/TestRunner             # OK (N tests, M ignored)
scripts/macos-dev.sh stdlib-test       # OK (K tests)
```

Confirm the test count ROSE against the last run you know of: test-compile
can fail quietly and leave a stale runner that still passes (check its exit
code).

Linux x86-64, from a CLEAN detached worktree of the release commit (the VM
syncs committed state only).  Do this after Step 4's commit, so the VM tests
exactly what is tagged:

```bash
git worktree add --detach ../blaise-wt-relvm v<X.Y.Z>
mkdir -p ../blaise-wt-relvm/compiler/target
cp compiler/target/blaise ../blaise-wt-relvm/compiler/target/blaise
( cd ../blaise-wt-relvm && scripts/linux-vm.sh all )
git worktree remove --force ../blaise-wt-relvm
```

Expected: OK on both suites.  (`TLinkerE2ETests.TestRun_SyscallHelloWorld`
failed under Rosetta until static executables stopped emitting an empty
writable segment; it passes since v0.17.0.)  Any failure: stop.  Record N, the macOS total, for the README and the post.

### Step 3b -- build and run every program in the repository (macOS)

The suites only compile what they reference.  Tools, benchmarks and test
programs that nothing references rot quietly: the v0.15 sweep found kanban
without macOS terminal support, bindgen output that would not compile, punit
printing wrong hex, five programs broken by newer language rules, and the
internal linker unable to load any C library beyond libSystem.  So before
tagging, build and RUN everything, with the stage-2 compiler from Step 2.
Work in a scratch directory, never `/tmp` (stale `.o` files there get linked
in), and give each program its own `--unit-cache`.

1. **Every default PasBuild module** (compiler, migration-analyser, kanban,
   bif-coverage, flag-coverage, blaise-guard, bindgen), from the repo root:

   ```bash
   pasbuild test --compiler "$PWD/compiler/target/blaise"   # every module OK
   ```

   Then run each tool for real:

   - `tools/bif-coverage/target/bif-coverage` and
     `tools/flag-coverage/target/flag-coverage` both print OK;
   - `tools/blaise-guard/target/blaise-guard` scans `stdlib/src/main/pascal`
     without crashing;
   - kanban: its CLI commands, plus the full-screen TUI under a pty
     (`script -q /dev/null tools/kanban/target/kanban ...`);
   - bindgen: generate bindings for a real header (zlib), compile a small
     program against them and run it;
   - `tools/migration-analyser/target/blaise-migrate` on a file using a removed
     calling convention (`procedure Foo; register;`) reports MIG-CALLCONV
     and exits 1; on clean code it reports 0 findings and exits 0.

2. **Standalone programs** -- compile and run each:

   - `tests/*.pas` (milestones, `bench_lists`);
   - `tools/performance/bench_*.pas` (or `run-benchmarks.sh`);
   - `runtime/src/test/pascal/*.pas` -- the punit tests must pass; the
     must-fail cases must fail the same way on both ISAs.
     `bench_async_http` is a load benchmark, so request failures under load
     are expected.  On macOS its thread model at K=8000 needs more threads
     than one process may have (`kern.num_taskthreads`, 6144), and the
     benchmark does not check `pthread_create`, so that last row hangs: run
     it under `timeout 300` and accept every level up to K=5000 plus the
     K=8000 fiber row;
   - the three TLS loopback programs (`stdlib/src/test/pascal/*loopback.pas`),
     linked with the default internal linker against Homebrew OpenSSL.  The
     server certificate needs `subjectAltName=DNS:localhost,IP:127.0.0.1`;
   - `bindings/examples/x11_window.pas` only if XQuartz is installed;
     otherwise note it as not run.

Every program must build and behave as its source says.  A failure here is
a release blocker like any suite failure: fix it with a test (unit + e2e),
then re-run Steps 2-3.

### Step 3c -- compare performance with the previous release (macOS)

A release must not make generated code slower without anyone deciding so.
With the stage-2 compiler from Step 2 still in `compiler/target/blaise`, and
before `releases/v<X.Y.Z>/` exists (so the newest archived release is the
previous one):

```bash
tools/performance/compare-releases.sh > releases/benchmarks-v<X.Y.Z>.txt
echo "exit=$?"                   # 0: no regression; 1: regression; 2: error
cat releases/benchmarks-v<X.Y.Z>.txt
tools/performance/run-benchmarks.sh | tee -a releases/benchmarks-v<X.Y.Z>.txt
```

`compare-releases.sh` builds `tools/performance/bench_*.pas` with the
previous release (against the stdlib of its git tag) and with the new
compiler, checks every output, and compares runtime (best of 5), compile
time and binary size.  It takes about 45 seconds.  `run-benchmarks.sh` adds
the reference comparison with FPC and the JVM.  Run nothing else on the Mac
meanwhile: these are wall times.

- **exit 0** -- go on.
- **exit 1** (a `REGRESSION` row) -- run the script once more to rule out
  noise.  If the regression stays, **stop** and show the table to the user,
  then ask via AskUserQuestion whether to investigate before the release, or
  to release anyway (for example, because a correctness fix made the code
  slower).  If they accept it, record their reason in the results-log entry
  and in the changelog.
- **exit 2** -- a build or output error: a release blocker like a suite
  failure.  An old release that cannot build a newer benchmark is not an
  error; that row shows `-`.

Then add a dated entry for the release to `tools/performance/results.txt`
(newest first, in the format of the entries already there): the host, both
tables, and a note on what changed.  It is committed in Step 8, after the
version bump, so it does not disturb Step 4's three-file commit.

## Step 4 -- commit and tag

```bash
git add compiler/src/main/pascal/Blaise.pas compiler/src/main/pascal/uCompilerId.pas project.xml
git diff --cached --stat   # exactly three files, one line each
```

If `project.xml` shows more than one changed line, it carried unrelated edits:
`git restore --staged project.xml`, then `git add -p project.xml` and stage
only the `<version>` hunk.

Commit (HEREDOC):

```
release: v<X.Y.Z>

<one or two sentences: all fixpoints green on macOS arm64 (native on N lines
of stage-2 assembly, internal-asm, warm-cache, binary, init-order), the Linux
x86-64 binary byte-identical to its own Linux self-build, the headline themes
of the cycle, and the test count.>
```

```bash
git tag v<X.Y.Z>
```

**Never reference Claude in the commit message.**  **Do not push** -- the
user decides when; the `ci-verify-then-master` skill does it (a `ci/` branch
first, then master).  The tag is pushed separately (`git push github
v<X.Y.Z>`), and only when the user asks.

Now run the Linux half of Step 3.

## Step 5 -- archive and cross-compile the release binaries

All four binaries are built while the tree is still at `<X.Y.Z>` --
**before** Step 8's dev bump.  A binary built after the bump reports
`<next>-SNAPSHOT`.

```bash
V=<X.Y.Z>
mkdir -p releases/v$V target/rel/linux target/rel/freebsd target/rel/windows
cp compiler/target/blaise releases/v$V/blaise.new && mv releases/v$V/blaise.new releases/v$V/blaise
releases/v$V/blaise --help | head -1         # Blaise Compiler v<X.Y.Z>
codesign -v releases/v$V/blaise && echo signed
```

**Copy-then-rename for every macOS binary you replace.**  The kernel caches a
signed binary's code signature per vnode, so overwriting an existing binary
in place with different bytes gets every later exec SIGKILLed (exit 137).
`cp` to a new name and `mv` it over is a new inode.

Cross-compile the three x86-64 binaries with the macOS release binary, using
the same flags `fixpoint-binary.sh` uses (the output basename must be
`blaise`; the Windows one gets `.exe` appended):

```bash
for T in linux freebsd windows; do
  UC=$(mktemp -d)
  releases/v$V/blaise --source compiler/src/main/pascal/Blaise.pas \
    --unit-path compiler/src/main/pascal --unit-path stdlib/src/main/pascal \
    --target $T-x86_64 --backend native --unit-cache "$UC" \
    --output target/rel/$T/blaise 2>&1 | grep -v 'linker: note: binding'
  rm -rf "$UC"
done
file target/rel/linux/blaise     # ELF 64-bit ... x86-64, version 1 (SYSV), statically linked
file target/rel/freebsd/blaise   # ELF 64-bit ... x86-64, version 1 (FreeBSD), statically linked
file target/rel/windows/blaise.exe   # PE32+ executable (console) x86-64, for MS Windows
for B in linux/blaise freebsd/blaise windows/blaise.exe; do
  strings target/rel/$B | grep -q "blaise-$V+" \
    || { echo "ERROR: $B is not v$V"; exit 1; }
done
```

(`readelf` is not installed on macOS; `file` reports the ELF OS/ABI.)

**Prove the Linux binary is a Linux fixpoint**: on the VM it must rebuild
itself byte-for-byte.  The VM sees `/Users`, so it runs the binary in place
against this checkout:

```bash
orb -m "${BLAISE_VM:-blaise-x86}" bash -c "cd '$PWD' && rm -rf /tmp/relfp && mkdir -p /tmp/relfp/s2 /tmp/relfp/uc \
  && target/rel/linux/blaise --help | head -1 \
  && target/rel/linux/blaise --source compiler/src/main/pascal/Blaise.pas \
       --unit-path compiler/src/main/pascal --unit-path stdlib/src/main/pascal \
       --backend native --unit-cache /tmp/relfp/uc --output /tmp/relfp/s2/blaise >/dev/null 2>&1 \
  && cmp target/rel/linux/blaise /tmp/relfp/s2/blaise && echo LINUX_SELFHOST_IDENTICAL"
```

It must print `LINUX_SELFHOST_IDENTICAL` (held for the v0.15 cycle,
checked 2026-10-23).  The Linux binary is freestanding and static -- no glibc
dependency.  Releases up to v0.14.0 shipped a cc-linked dynamic binary built
on Linux; say so in the changelog.

**Prove the Windows binary is a Windows fixpoint**: `windows-vm.sh selfhost`
cross-builds `blaise.exe` with `compiler/target/blaise` -- still the release
binary at this point -- and has it rebuild itself in the guest:

```bash
scripts/windows-vm.sh start      # if it is not running
scripts/windows-vm.sh selfhost   # must print WINDOWS_SELFHOST_OK
cmp target/rel/windows/blaise.exe compiler/target/it/windows/selfhost/blaise.exe \
  && echo WINDOWS_RELEASE_BINARY_IS_THE_GATED_ONE
```

The `cmp` shows the binary going into the zip is the one the gate passed
(both are built by the same compiler from the same tree, so they must be
byte-identical; a difference means a nondeterminism to report).

The FreeBSD binary cannot run here.  After the release commit reaches
master, the `freebsd-crosscheck` job (master tier) runs the self-host
fixpoint and the full suite in a FreeBSD VM.  Check that run is green before
the user publishes, or have the user try the tarball on a FreeBSD box.

## Step 5b -- build and test pdr for the tarballs

pdr is built with Blaise: `/nas/data/devel/opdebugger`
(`github.com/graemeg/opdebugger`), whose `project.xml` requires Blaise
0.17.0-SNAPSHOT or later.  Build `pdr-cli` (the `pdr` binary) and `pdr-dap`
from an opdebugger **release tag** with **this release's** compiler, and
test them against programs built by that compiler.

**When an opdebugger release already covers this Blaise release, reuse its
binaries instead of rebuilding.**  An opdebugger release (`gh release view
v<pdr-ver> -R graemeg/opdebugger`) publishes `pdr-v<pdr-ver>-<target>.tar.gz`
for macOS, Linux and FreeBSD and `pdr-v<pdr-ver>-windows-x86_64.zip`, built
and tested exactly as below.  It covers this
release when its suites ran against the compiler source being released (the
same master commit, give or take the version bump): copy `pdr` and `pdr-dap`
from each archive into `releases/v$V/pdr/<target>/` and skip to Step 6.
(v0.16.2 shipped pdr v0.5.0 this way; pdr v0.6.0, the first with Windows,
was cut from Blaise master 1861b8d5 for v0.17.0.)  Otherwise build from opdebugger's
newest tag, or cut an opdebugger release first; ask the user which.

Every binary is built **here**: macOS natively with PasBuild, Linux,
FreeBSD and Windows by cross-compiling.  Only the tests run in the VMs.

| Target | Build (here) | Test |
|---|---|---|
| `macos-arm64` | `pasbuild compile -m pdr-cli --compiler releases/v$V/blaise`, then `-m pdr-dap` | `tests/integration-blaise/run_tests.sh`, `tests/dap-integration/run_tests.sh`, `tests/macos-adapter/run_tests.sh` |
| `linux-x86_64` | cross-compile with `--target linux-x86_64` (below) | the two suites in the Debian 12 QEMU VM, `scripts/linux-qemu.sh` in opdebugger: Rosetta does not implement ptrace, so pdr cannot be tested in OrbStack |
| `freebsd-x86_64` | cross-compile with `--target freebsd-x86_64` (below) | the two suites in the FreeBSD VM (`scripts/freebsd-vm.sh`) |
| `windows-x86_64` | cross-compile with `--target windows-x86_64` (below) | the two suites run here, driving pdr in the Windows guest over ssh (below) |

Build macOS first: PasBuild writes `pdr-cli/target/version.inc` and
`build-date.inc`, which `pdr_main.pas` embeds (EMBEDSTR) and the cross
builds reuse.  For each VM target, stage a tree that holds that platform's
Blaise (the release binary Step 5 built, with the compiler, RTL and stdlib
source and a `blaise.cfg` beside it) and the cross-built pdr:

```bash
B=releases/v$V/blaise; OPD=/nas/data/devel/opdebugger; TAG=v<pdr-ver>
for T in linux-x86_64 freebsd-x86_64; do
  ST=/tmp/pdr-stage-$T; rm -rf $ST; UC=$(mktemp -d)
  mkdir -p $ST/blaise/compiler/target $ST/blaise/compiler/src/main $ST/blaise/stdlib/src/main $ST/opdebugger
  cp target/rel/${T%-x86_64}/blaise $ST/blaise/compiler/target/blaise   # from Step 5
  cp -R compiler/src/main/pascal $ST/blaise/compiler/src/main/
  cp -R stdlib/src/main/pascal $ST/blaise/stdlib/src/main/
  printf 'rtl-src=../src/main/pascal\nunit-path=../../stdlib/src/main/pascal\n' \
    > $ST/blaise/compiler/target/blaise.cfg
  (cd $OPD && git archive $TAG) | tar x -C $ST/opdebugger
  O=$ST/opdebugger; mkdir -p $O/pdr-cli/target $O/pdr-dap/target
  cp $OPD/pdr-cli/target/*.inc $O/pdr-cli/target/
  U=(--unit-path $O/opdf-lib/src/main/pascal --unit-path $O/pdr-core/src/main/pascal
     --unit-path $O/pdr-adapters/src/main/pascal)
  # blaise drops .o files in its working directory: run it from a scratch one
  (cd $UC && $B --target $T --source $O/pdr-cli/src/main/pascal/pdr_main.pas \
      --output $O/pdr-cli/target/pdr "${U[@]}" &&
   $B --target $T --source $O/pdr-dap/src/main/pascal/pdr_dap.pas \
      --output $O/pdr-dap/target/pdr-dap "${U[@]}")
  COPYFILE_DISABLE=1 tar czf $ST.tgz --no-xattrs -C $ST .
done
```

Unpack each in its guest from a file, not a pipe (`ssh ... 'mkdir -p
~/work-pdr && tar xzf - -C ~/work-pdr' < /tmp/pdr-stage-$T.tgz`), then run
both suites from `~/work-pdr/opdebugger` with
`BLAISE_ROOT=~/work-pdr/blaise BLAISE=~/work-pdr/blaise/compiler/target/blaise`.
The FreeBSD image has no `bash` or `python3`, which the suites need; root
has no password there:
`su -m root -c "env ASSUME_ALWAYS_YES=yes pkg install -y bash python3" < /dev/null`.
Delete `~/work-pdr` afterwards, and stop a VM you started.

**Windows** needs no staged Blaise: the suites run on the Mac, cross-compile
their programs with `PDR_TARGET`, and copy them with pdr into the guest
(`scripts/windows-pdr-run.sh` and `scripts/windows-pdr-dap.sh` in
opdebugger).  Build from the same opdebugger tree as above, run from the
untarred tag:

```bash
T=windows-x86_64; ST=/tmp/pdr-stage-$T; rm -rf $ST; UC=$(mktemp -d)
mkdir -p $ST/opdebugger; (cd $OPD && git archive $TAG) | tar x -C $ST/opdebugger
O=$ST/opdebugger; mkdir -p $O/pdr-cli/target $O/pdr-dap/target
cp $OPD/pdr-cli/target/*.inc $O/pdr-cli/target/
U=(--unit-path $O/opdf-lib/src/main/pascal --unit-path $O/pdr-core/src/main/pascal
   --unit-path $O/pdr-adapters/src/main/pascal)
(cd $UC && $B --target $T --source $O/pdr-cli/src/main/pascal/pdr_main.pas \
    --output $O/pdr-cli/target/pdr.exe "${U[@]}" &&
 $B --target $T --source $O/pdr-dap/src/main/pascal/pdr_dap.pas \
    --output $O/pdr-dap/target/pdr-dap.exe "${U[@]}")
scripts/windows-vm.sh start      # if it is not running
cd $O
PDR_TARGET=$T PDR_RUNNER=$O/scripts/windows-pdr-run.sh PDR_WIN_PDR=$O/pdr-cli/target/pdr.exe \
  PDR_SKIP_TESTS=test_22_watchpoint BLAISE=$OLDPWD/$B BLAISE_ROOT=$OLDPWD \
  bash tests/integration-blaise/run_tests.sh
PDR_TARGET=$T PDR_DAP=$O/scripts/windows-pdr-dap.sh PDR_STAGE=$O/scripts/windows-pdr-dap.sh \
  PDR_WIN_PDR_DAP=$O/pdr-dap/target/pdr-dap.exe BLAISE=$OLDPWD/$B BLAISE_ROOT=$OLDPWD \
  bash tests/dap-integration/run_tests.sh
cd -
scripts/windows-vm.sh ssh 'cd /d C:\blaise-test && rmdir /s /q pdr-it pdr-dap'
```

The guest is Windows on Arm running the x64 programs under emulation, which
keeps no debug registers: `test_22_watchpoint` is skipped there (pdr reports
that watchpoints are unavailable), so watchpoints on Windows are untested and
the release notes say so.  Everything else must pass.  If the guest cannot be
started, ship the zip without pdr and say so in the report.

Every suite must pass, except a known pdr limitation
the release notes state (see opdebugger's `TODO.txt`; Linux has traced
threads since opdebugger 13c4fd1, 2026-12-04, so `test_41_thread_breakpoint`
must pass on every platform now).  A new failure is a pdr bug: fix it in
opdebugger with its test, commit there, and rebuild every platform from the
same source.

Keep the binaries where Step 6 reads them (`releases/` is gitignored):

```bash
for T in macos-arm64 linux-x86_64 freebsd-x86_64 windows-x86_64; do
  mkdir -p releases/v$V/pdr/$T
done
cp /nas/data/devel/opdebugger/pdr-cli/target/pdr /nas/data/devel/opdebugger/pdr-dap/target/pdr-dap \
  releases/v$V/pdr/macos-arm64/
for T in linux-x86_64 freebsd-x86_64; do
  cp /tmp/pdr-stage-$T/opdebugger/pdr-cli/target/pdr \
     /tmp/pdr-stage-$T/opdebugger/pdr-dap/target/pdr-dap releases/v$V/pdr/$T/
done
cp /tmp/pdr-stage-windows-x86_64/opdebugger/pdr-cli/target/pdr.exe \
   /tmp/pdr-stage-windows-x86_64/opdebugger/pdr-dap/target/pdr-dap.exe \
   releases/v$V/pdr/windows-x86_64/
releases/v$V/pdr/macos-arm64/pdr --version   # PDR (Pascal Debug Reference) <ver>
```

The Linux binaries link glibc dynamically (the compiler is static).  Built
by Blaise since pdr v0.6.0, they import unversioned symbols (NEEDED
libc.so.6 and libpthread.so.0), so there is no GLIBC_x.y floor to report:
the notes say which glibc they were tested on (Debian 12).  Check that this
still holds (`objdump` from the Xcode tools reads ELF):

```bash
objdump -T pdr | grep -o 'GLIBC_[0-9.]*' | sort -uV | tail -1   # nothing since v0.6.0
```

## Step 6 -- release tarballs

**Self-contained, never binary-only.**  The compiler source-builds the RTL on
every link, so a lone binary cannot compile anything (`RTL source directory
not found`).  Each tarball bundles the RTL and stdlib source and a
`blaise.cfg` beside the binary:

```
blaise-v<X.Y.Z>-<os>-<cpu>/
  blaise            the target binary
  blaise.cfg        rtl-src=rtl-src / unit-path=stdlib-src (relative paths
                    resolve against this file's directory)
  rtl-src/          compiler/src/main/pascal/*.pas
  stdlib-src/       stdlib/src/main/pascal/*.pas
  hello.pas         a sample program
  USAGE.txt         quick start
  README.adoc  NOTICE  LICENSE
  pdr  pdr-dap      the debugger and its DAP server (pdr.exe, pdr-dap.exe
                    in the Windows zip)
  LICENSE-pdr       pdr's licence (BSD-3-Clause, opdebugger's LICENSE)
```

`blaise.cfg` recognises `rtl-src=<dir>`, `unit-path=<dir>` and
`rtl-cache=<dir>` (KEY=VALUE, `#` comments); relative values resolve against
the file's directory, `~` expands to `$HOME`.  The compiler reads
`<bindir>/blaise.cfg` first, then `~/.blaise.cfg`.  `<bindir>` is the real
install directory even when `blaise` is started from `$PATH` or through a
symlink.

```bash
# make_tarball <binary-path> <os> <cpu>
make_tarball() {
  BIN="$1"; OS="$2"; CPU="$3"
  STAGING=$(mktemp -d); DIRNAME="blaise-v$V-$OS-$CPU"; D="$STAGING/$DIRNAME"
  mkdir -p "$D/rtl-src" "$D/stdlib-src"
  cp "$BIN" "$D/blaise"; chmod +x "$D/blaise"
  cp compiler/src/main/pascal/*.pas "$D/rtl-src/"
  cp stdlib/src/main/pascal/*.pas   "$D/stdlib-src/"
  cp README.adoc NOTICE LICENSE "$D/"
  cat > "$D/blaise.cfg" <<'CFG'
# Blaise compiler configuration.  Relative paths resolve against this file's
# directory, so the compiler finds its RTL + stdlib source wherever extracted.
rtl-src=rtl-src
unit-path=stdlib-src
CFG
  cat > "$D/hello.pas" <<'PAS'
program Hello;
begin
  WriteLn('Hello from Blaise!');
end.
PAS
  cat > "$D/USAGE.txt" <<'TXT'
Blaise -- self-contained toolchain.  From this directory:
    ./blaise --source hello.pas --output hello && ./hello
The bundled blaise.cfg supplies the RTL + stdlib source locations, so no extra
flags are needed.  The directory can go on $PATH, or `blaise` can be
symlinked into one (e.g. /usr/local/bin).  If you move `blaise` itself, keep
blaise.cfg / rtl-src/ / stdlib-src/ beside it, or pass --rtl-src DIR
--unit-path DIR explicitly.  The compiled RTL is cached in rtl/ here, or in
~/.cache/blaise/rtl when this directory is read-only.  See README.adoc.
TXT
  if [ "$OS" = macos ]; then
    cat >> "$D/USAGE.txt" <<'TXT'

macOS: the binary is ad-hoc signed, not notarised.  If the archive was
downloaded with a browser and macOS refuses to run `blaise`, clear the
quarantine flag once:  xattr -dr com.apple.quarantine .
TXT
  fi
  P="releases/v$V/pdr/$OS-$CPU"
  [ -x "$P/pdr" ] && [ -x "$P/pdr-dap" ] || { echo "missing pdr for $OS-$CPU"; return 1; }
  cp "$P/pdr" "$P/pdr-dap" "$D/"; chmod +x "$D/pdr" "$D/pdr-dap"
  cp /nas/data/devel/opdebugger/LICENSE "$D/LICENSE-pdr"
  cat >> "$D/USAGE.txt" <<'TXT'

Debugger: pdr (Pascal Debug Reference, BSD-3-Clause -- LICENSE-pdr) is
included.  Build with --debug-opdf, then debug the program:
    ./blaise --source hello.pas --output hello --debug-opdf
    ./pdr hello
pdr-dap is the same debugger as a Debug Adapter Protocol server, for IDEs
(Hexagram uses it).
TXT
  if [ "$OS" = linux ]; then
    cat >> "$D/USAGE.txt" <<'TXT'
On Linux, pdr and pdr-dap link glibc dynamically (tested on Debian 12).
TXT
  fi
  COPYFILE_DISABLE=1 tar --no-xattrs --no-mac-metadata \
    -czf "releases/$DIRNAME.tar.gz" -C "$STAGING" "$DIRNAME"
  rm -rf "$STAGING"
  tar -tzf "releases/$DIRNAME.tar.gz" | head -5
}

make_tarball releases/v$V/blaise        macos   arm64
make_tarball target/rel/linux/blaise    linux   x86_64
make_tarball target/rel/freebsd/blaise  freebsd x86_64
```

Windows gets a zip with the same layout, `blaise.exe` in place of `blaise`
and CRLF text files, since that is what Windows users unpack:

```bash
STAGING=$(mktemp -d); DIRNAME="blaise-v$V-windows-x86_64"; D="$STAGING/$DIRNAME"
mkdir -p "$D/rtl-src" "$D/stdlib-src"
cp target/rel/windows/blaise.exe "$D/blaise.exe"
cp compiler/src/main/pascal/*.pas "$D/rtl-src/"
cp stdlib/src/main/pascal/*.pas   "$D/stdlib-src/"
cp README.adoc NOTICE LICENSE "$D/"
P=releases/v$V/pdr/windows-x86_64
[ -f "$P/pdr.exe" ] && [ -f "$P/pdr-dap.exe" ] || { echo "missing pdr for windows-x86_64"; exit 1; }
cp "$P/pdr.exe" "$P/pdr-dap.exe" "$D/"
cp /nas/data/devel/opdebugger/LICENSE "$D/LICENSE-pdr"
printf '%s\r\n' '# Blaise compiler configuration.  Relative paths resolve against this' \
  "# file's directory, so the compiler finds its RTL + stdlib source." \
  'rtl-src=rtl-src' 'unit-path=stdlib-src' > "$D/blaise.cfg"
printf '%s\r\n' 'program Hello;' 'begin' "  WriteLn('Hello from Blaise!');" 'end.' > "$D/hello.pas"
printf '%s\r\n' 'Blaise -- self-contained toolchain.  From this directory:' \
  '    blaise.exe --source hello.pas --output hello && hello.exe' \
  'The bundled blaise.cfg supplies the RTL + stdlib source locations, so no' \
  'extra flags are needed.  The directory can go on PATH.  If you move' \
  'blaise.exe itself, keep blaise.cfg, rtl-src\ and stdlib-src\ beside it, or' \
  'pass --rtl-src DIR --unit-path DIR explicitly.  A program that uses' \
  'Net.Tls needs OpenSSL 3 (libssl-3-x64.dll, libcrypto-3-x64.dll) on the' \
  'DLL search path.  See README.adoc.' '' \
  'Debugger: pdr (Pascal Debug Reference, BSD-3-Clause -- LICENSE-pdr) is' \
  'included.  Build with --debug-opdf, then debug:' \
  '    blaise.exe --source hello.pas --output hello --debug-opdf' \
  '    pdr.exe hello.exe' \
  'pdr-dap.exe is the same debugger as a Debug Adapter Protocol server, for' \
  'IDEs.  Hardware watchpoints need the x64 debug registers, which Windows' \
  'on Arm does not emulate.' > "$D/USAGE.txt"
( cd "$STAGING" && rm -f "$OLDPWD/releases/$DIRNAME.zip" && zip -qr -X "$OLDPWD/releases/$DIRNAME.zip" "$DIRNAME" )
rm -rf "$STAGING"
unzip -l releases/$DIRNAME.zip | head -6
```

`COPYFILE_DISABLE=1` keeps macOS `tar` from adding `._*` AppleDouble files,
which would otherwise appear in every tarball.  `--no-xattrs
--no-mac-metadata` keeps it from storing extended attributes (such as
`com.apple.provenance`) as pax headers: without them, GNU tar on Linux
prints a warning per file as it unpacks.  Keep the USAGE.txt glibc and
thread notes in step with what Step 5b found.

Validate the layout by extracting and compiling `hello.pas` -- natively for
macOS, on the VM for Linux:

```bash
X=$(mktemp -d); tar -xzf releases/blaise-v$V-macos-arm64.tar.gz -C "$X"
( cd "$X/blaise-v$V-macos-arm64" && ./blaise --source hello.pas --output "$X/h" && "$X/h" )
X=$(mktemp -d); tar -xzf releases/blaise-v$V-linux-x86_64.tar.gz -C "$X"
orb -m "${BLAISE_VM:-blaise-x86}" bash -c "cd '$X/blaise-v$V-linux-x86_64' && ./blaise --source hello.pas --output /tmp/relh && /tmp/relh"
# each must print: Hello from Blaise!
```

Then debug a small program with each tarball's own `pdr`: on macOS here, on
Linux in the Debian QEMU VM (`linux-qemu.sh ssh`; OrbStack has no ptrace),
and on FreeBSD in its VM.  OrbStack sees `/Users` and `/private/tmp` but not
macOS's `/var/folders` temporaries, so unpack for it somewhere it can see.

```bash
printf 'program Dbg;\nvar\n  Total, I: Int;\nbegin\n  Total := 0;\n  for I := 1 to 5 do\n    Total := Total + I;\n  WriteLn(%sTotal = %s, Total);\nend.\n' "'" "'" > dbg.pas
./blaise --source dbg.pas --output dbg --debug-opdf
printf 'run\nbreak dbg.pas:8\ncontinue\nprint Total\ncontinue\nquit\n' > cmds
./pdr --source cmds dbg 2>/dev/null      # Total = 15, exit 0
printf 'Content-Length: 2\r\n\r\n{}' | timeout 10 ./pdr-dap >/dev/null 2>&1; echo $?   # 0
```

`pdr-dap` is a DAP server reading stdin: it has no `--help`, and run bare it
waits for input.

And the Windows zip, unpacked and used in the guest (`tar` there reads zip):

```bash
KEY=${BLAISE_WINDOWS_KEY:-$HOME/.ssh/blaise_windows}
scp -q -i "$KEY" -P 2222 releases/blaise-v$V-windows-x86_64.zip blaise@127.0.0.1:C:/blaise-test/rel.zip
scripts/windows-vm.sh ssh "cd /d C:\blaise-test && rmdir /s /q relzip 2>nul & mkdir relzip && tar -xf rel.zip -C relzip && cd relzip\blaise-v$V-windows-x86_64 && blaise.exe --source hello.pas --output hello && hello.exe"
scripts/windows-vm.sh ssh "cd /d C:\blaise-test\relzip\blaise-v$V-windows-x86_64 && blaise.exe --source hello.pas --output dbg --debug-opdf && (echo run& echo break hello.pas:3& echo continue& echo callstack& echo continue& echo quit) > cmds && pdr.exe --source cmds dbg.exe"
scripts/windows-vm.sh ssh "cd /d C:\blaise-test && rmdir /s /q relzip & del rel.zip"
# must print: Hello from Blaise!  The pdr session shows a frame in
# hello.pas and exits 0.
```

**Never `git add` binaries or tarballs.**  `releases/` and `target/` are
gitignored; the user keeps binaries local and uploads the tarballs to the
GitHub release themselves.

## Step 6b -- build the books (HTML, PDF, EPUB)

Every release carries the books in `docs/manual/` (see its `README.adoc`)
as HTML, PDF and EPUB: today _The Blaise Language Guide_
(`language-guide`), _Coming to Blaise from Delphi and Free Pascal_
(`porting-guide`) and _Blaise Language Design Rationale_ (`rationale`).
`pasbuild docs` builds every book, so a new book is picked up without
changing this step.

Build them from a clean worktree of the tag: the plugin takes the version
from `project.xml`, so a build from master after Step 8 names and stamps
the books `<next>-SNAPSHOT`.  It needs asciidoctor, asciidoctor-pdf and
asciidoctor-epub3 (`gem list | grep epub3`; install notes in
`docs/manual/README.adoc`).

```bash
git worktree add -q --detach .claude/worktrees/docs-v$V v$V
( cd .claude/worktrees/docs-v$V && pasbuild-dev docs )   # [docs] built into .../target/docs
S=.claude/worktrees/docs-v$V/target/docs; D=releases/v$V/docs
mkdir -p $D
cp $S/blaise-$V-*.pdf $S/blaise-$V-*.epub $D/
for H in $S/html/*.html; do cp "$H" "$D/blaise-$V-$(basename "$H")"; done
git worktree remove --force .claude/worktrees/docs-v$V
ls $D        # blaise-<X.Y.Z>-<book>.{html,pdf,epub} for every book
```

Each HTML file is self-contained (styles inlined, no images); it only
loads web fonts.  The file names carry the plain version, with no
`-SNAPSHOT`: if they do not, the build was not from the tag.  PDF and
EPUB embed the build time, so two builds of the same source differ in
bytes; that is expected.

## Step 7 -- refresh the -pre bootstrap dir and README

Rename the rolling `-pre` directory to the cycle being OPENED and refresh it
(plain `mv` -- `releases/` is gitignored):

```bash
NEXT=<next-minor>.0                     # e.g. 0.16.0
mv releases/v$V-pre releases/v$NEXT-pre
cp releases/v$V/blaise releases/v$NEXT-pre/blaise.new && mv -f releases/v$NEXT-pre/blaise.new releases/v$NEXT-pre/blaise
cp target/rel/linux/blaise releases/v$NEXT-pre/blaise.linux
rm -rf releases/v$NEXT-pre/rtl releases/v$NEXT-pre/*.bak
releases/v$NEXT-pre/blaise --help | head -1
```

`blaise` is the macOS stage-1 for local cold bootstraps and
`rolling-bootstrap.sh`; `blaise.linux` is the cross-built Linux compiler kept
beside it.  Removing `rtl/` makes the next compile rebuild the RTL object
cache with the new binary (a stale cache gives false failures).  CI does not
read `releases/`: it cold-starts from the published tarball (Step 8b).

Update `README.adoc`'s Project Status "Testing:" line with the Step 3 total,
and check its platform wording (the targets, the Windows CI wording, the
bundled debugger) still matches what ships.  The tarballs carry this README,
so commit it and **rebuild the archives** (Step 6) before they are uploaded:

```bash
git add README.adoc
git commit -m "docs: update test count to <N> for v<X.Y.Z>"
```

zsh (the macOS login shell) aborts a whole command when a glob matches
nothing, so `rm -rf releases/v$NEXT-pre/rtl releases/v$NEXT-pre/*.bak`
removes nothing at all when there is no `.bak` file.  Check that `rtl/` is
gone.

## Step 8 -- bump to the next dev version

* `Blaise.pas`: `'<X.Y.Z>'` -> `'<next-minor>.0-SNAPSHOT'`
* `project.xml`: `<version>` -> `<next-minor>.0-SNAPSHOT`
* `uCompilerId.pas`: `'blaise-<next-minor>.0-SNAPSHOT+bif<N>'` (same suffix)

```bash
git add compiler/src/main/pascal/Blaise.pas compiler/src/main/pascal/uCompilerId.pas project.xml
git diff --cached --stat   # three files, version lines only
git commit -m "chore: begin v<next-minor>.0-dev cycle"
```

Then commit the results-log entry from Step 3c on its own:

```bash
git add tools/performance/results.txt
git diff --cached --stat   # one file
git commit -m "Record the benchmarks of v<X.Y.Z>"
```

### Step 8b -- advance the CI bootstrap anchor (REQUIRED)

The anchor must always be the release just cut: set `STAGE1_TAG` in
`.github/workflows/bootstrap.yml` to `v<X.Y.Z>`, in its own commit.  CI
downloads that tag's Linux tarball, so this commit lands only **after the
user has published the GitHub release** (`gh release view v<X.Y.Z>` lists
`blaise-v<X.Y.Z>-linux-x86_64.tar.gz`).  Prepare the commit and tell the user
it waits on the upload.  Once the release is published, verify the uploaded
Linux tarball is byte-identical to the local one (`curl -fsSL` it and
compare `shasum -a 256`), commit the anchor, and land it through
`ci-verify-then-master` like any other change.  The anchor once drifted (v0.13.0 shipped while CI
still cold-started from v0.12.0) because this step read as optional.  Never
move the anchor backwards across v0.13.0, where the RTL archive requirement
ended.

## Step 9 -- community post and changelog

Write `releases/community-post-v<X.Y.Z>.md`,
`releases/changelog-v<X.Y.Z>.md`, `releases/reddit-post-v<X.Y.Z>.md` and
`releases/bluesky-post-v<X.Y.Z>.md` (gitignored working files; never
`git add` them).  Both cover only `<prev-tag>..v<X.Y.Z>`:

```bash
PREV=$(git describe --tags --abbrev=0 v<X.Y.Z>^)
git log $PREV..v<X.Y.Z> --oneline | wc -l
git log $PREV..v<X.Y.Z> --oneline | grep ' feat'   # features; also ' fix', ' perf'
```

### community-post

- A warm announcement grouped into themes, headline win up top; not a commit
  log.  Emoji in headings and milestone call-outs; British English.
- Tiny code examples (3-6 lines) for headline language features.  VERIFY each
  compiles and runs: write it to the scratchpad and build it with
  `compiler/target/blaise`; for codegen-sensitive features also cross-compile
  with `--target linux-x86_64` and run it on the VM.
- Include the headline speed-ups against the previous release from
  `releases/benchmarks-v<X.Y.Z>.txt` (Step 3c): a short "faster" call-out
  with the two or three largest runtime gains and the compile-time change,
  in percent.  Quote only figures from that file, and mention none if
  nothing improved noticeably.
- Cover: headline wins, the platforms shipped (macOS arm64 is the primary
  development host from v0.15.0), language/stdlib additions, hardening, notable
  internals, the fixpoint line count and test count, and a call to action
  pointing at the GitHub release.  End with "Onwards to v<next>! 🙌" and point
  at the changelog.

### reddit-post

For readers who have never heard of Blaise (r/pascal, r/Compilers,
r/ProgrammingLanguages), and sceptical of claims:

- Line 1 is the title: `Blaise v<X.Y.Z>: <what Blaise is>, <the one or two
  headlines>`.  The rest is the body, in Reddit markdown.
- Open with one paragraph on what Blaise is: a self-hosting Pascal compiler
  with ARC and a modern Object Pascal dialect, native x86-64 and arm64 code
  from its own assembler and linker (no LLVM, no C compiler), the platforms
  shipped, and the licence (Apache 2.0 with a runtime library exception).
- Then the headlines as a bullet list, one or two sentences each, with at
  most one short code example.  No emoji headings, no exclamation marks.
  Every figure comes from the community post or the benchmarks file, and
  says what it is measured against (e.g. "against v0.16.2 on an Apple
  silicon Mac mini").
- Close with the fixpoint line and test counts, links to the GitHub release
  and the Announcements discussion (Step 11 gives its number: fill it in,
  or leave a placeholder and say so), and an offer to answer questions
  about the design.

### bluesky-post

A thread of two or three posts, separated by `---` lines.  **Each post must
be at most 300 characters**, links included; check with:

```bash
python3 -c "import sys; [print(i, len(p.strip())) for i, p in enumerate(open(sys.argv[1]).read().split('\n---\n'), 1)]" releases/bluesky-post-v<X.Y.Z>.md
```

- Post 1: "Blaise v<X.Y.Z> is out 🎉", what Blaise is in one sentence, the
  headlines in one sentence, and the release link.
- The next posts: one headline each (an emoji to start, the figures from
  the benchmarks file), the books, and the link to the Announcements
  discussion.  End the last post with `#Pascal #compilers`.

### changelog

- Grouped by area (Platforms, Native backend, Toolchain, Language,
  ARC/runtime, stdlib, Codegen, Semantic, Debugging, Performance,
  Tooling/CI); one concise line per entry.
- A "Release artefacts" section listing the four archives and how each
  binary was verified (the table under "Shipped targets"), and which carry
  pdr, then a sentence naming the books attached as HTML, PDF and EPUB
  (Step 6b) and their file names.  pdr's known limitations (Step 5b) go
  under "Debugging".
- Under "Performance", the headline changes against the previous release
  from `releases/benchmarks-v<X.Y.Z>.txt` (Step 3c), and any regression the
  user accepted, with its reason.
- Close with the fixpoint line count and the test count.

## Step 10 -- report to the user

- Tag `v<X.Y.Z>` (local, not pushed); the last 3-4 commits.
- The OK lines: BINARY_FIXPOINT_OK (macos-dev), NATIVE_FIXPOINT_OK (N lines),
  NATIVE_INTERNAL_OK, WARMCACHE_FIXPOINT_OK, BINARY_FIXPOINT_OK (script),
  INITORDER_FIXPOINT_OK, LINUX_SELFHOST_IDENTICAL, WINDOWS_SELFHOST_OK.
- Test counts: macOS suite + stdlib; Linux VM suite + stdlib (and the Rosetta
  artefact).
- The `RESULT:` line of `compare-releases.sh` (Step 3c), the largest changes
  against the previous release, and any accepted regression.
- `releases/v<X.Y.Z>/blaise`; the `-pre` dir renamed and refreshed.
- The four archives to upload:
  `releases/blaise-v<X.Y.Z>-macos-arm64.tar.gz`,
  `releases/blaise-v<X.Y.Z>-linux-x86_64.tar.gz` (the CI anchor reads this
  one), `releases/blaise-v<X.Y.Z>-freebsd-x86_64.tar.gz` (verified by the
  master `freebsd-crosscheck` job, or on a FreeBSD box), and
  `releases/blaise-v<X.Y.Z>-windows-x86_64.zip` (WINDOWS_SELFHOST_OK in the
  guest, or the master `windows-check` job).
- The books in `releases/v<X.Y.Z>/docs/` (Step 6b), three files per book.
- The pdr suite results per platform and any known limitation in the notes.
- The post, changelog, Reddit and Bluesky paths.
- What waits on the user: pushing (via `ci-verify-then-master`), pushing the
  tag, publishing the GitHub release, and only then the Step 8b anchor
  commit.

## Step 11 -- publish and announce (only when the user asks)

1. Land the commits through `ci-verify-then-master` (a `ci/` branch first;
   every job green, including `freebsd-crosscheck`), then
   `git push github v<X.Y.Z>`.
2. The GitHub release, titled `Blaise v<X.Y.Z>`, with the changelog as its
   notes, the four archives and the books from Step 6b:

   ```bash
   gh release create v<X.Y.Z> -R graemeg/blaise --title "Blaise v<X.Y.Z>" \
     --notes-file releases/changelog-v<X.Y.Z>.md --verify-tag \
     releases/blaise-v<X.Y.Z>-{macos-arm64,linux-x86_64,freebsd-x86_64}.tar.gz \
     releases/blaise-v<X.Y.Z>-windows-x86_64.zip \
     releases/v<X.Y.Z>/docs/*
   gh api repos/graemeg/blaise/releases/tags/v<X.Y.Z> --jq '.assets[].name'
   ```

   Check that the asset list holds four archives and three files per book.
   Each asset's `digest` (from `--jq '.assets[] | .digest'`) must match
   `shasum -a 256` of the local file.

3. The community post in the **Announcements** discussion category: its
   `# ` heading is the discussion title and the rest is the body (as for
   v0.15.0, #238).  Re-read the post first; the user may have edited it.
   Look the IDs up rather than hard-coding them:

   ```bash
   gh api graphql -f query='query{repository(owner:"graemeg",name:"blaise"){id
     discussionCategories(first:20){nodes{id name}}}}'
   gh api graphql -f query='mutation($repo:ID!,$cat:ID!,$title:String!,$body:String!){
     createDiscussion(input:{repositoryId:$repo,categoryId:$cat,title:$title,body:$body}){
     discussion{url}}}' -f repo=<id> -f cat=<Announcements id> \
     -f title="$(head -1 post.md | sed 's/^# //')" -f body="$(tail -n +3 post.md)"
   ```

4. Step 8b's anchor commit.
5. Fill the discussion link into the Reddit and Bluesky posts.  The user
   publishes those two by hand: there is no tool for either.

## Common pitfalls

- **Books built from master.**  After Step 8 they come out as
  `blaise-<next>-SNAPSHOT-*`, with that version on their title pages.
  Build them from a worktree of the tag (Step 6b).

- **Overwriting a signed macOS binary in place.**  Exit 137 on every later
  run of that path.  Copy beside it and `mv` over (Steps 5 and 7).
- **Shipping the cc-linked `/tmp/fpn_blaise2` on macOS.**  It is the
  `fixpoint-native.sh` cross-check.  Ship the internally linked stage-2 from
  `macos-dev.sh fixpoint --install`.
- **Building a binary after the dev bump.**  The cross-compiled binaries bake
  in the working tree's `Version`/`COMPILER_ID`.  To rebuild one later:
  `git checkout v<X.Y.Z> -- compiler/src/main/pascal/Blaise.pas
  compiler/src/main/pascal/uCompilerId.pas`, rebuild, then `git checkout HEAD
  -- ` the same two files.  Check with `strings <bin> | grep 'blaise-<X.Y.Z>+'`.
- **A binary-only tarball.**  It cannot compile anything; Step 6's layout is
  mandatory.  `._*` files in a tarball mean `COPYFILE_DISABLE=1` was missing.
- **Renaming the Linux tarball.**  CI's cold start fetches exactly
  `blaise-<tag>-linux-x86_64.tar.gz`.
- **Testing a stale runner.**  `macos-dev.sh test-compile` can fail without
  much noise and leave the previous TestRunner, which still passes.  Check the
  exit code and that the test count rose.
- **Testing the Linux VM against uncommitted state.**  `linux-vm.sh sync`
  resets the VM clone to HEAD (committed state only); run it from a clean
  detached worktree of the tag.
- **COMPILER_ID out of sync with project.xml.**  Their base versions must
  match, or `TestRun_BifCoverage_NoGaps` fails.  Leave `+bif<N>` alone.
- **Forgetting to rename the `-pre` dir.**  The newest `releases/v*-pre/` must
  name the cycle being opened.
- **Missing `timeout` on macOS.**  `fixpoint-native.sh` falls back to
  `gtimeout` or no guard (fixed 2026-10-23); any other script that calls GNU
  `timeout`, `readelf` or `stat -c` needs the same treatment before it runs on
  the Mac.
- **Forgetting `--compiler` with PasBuild.**  Without it PasBuild falls back
  to FPC, which never builds Blaise.  (`macos-dev.sh` always names the
  compiler.)
- **A tarball with macOS extended attributes.**  Without `--no-xattrs
  --no-mac-metadata`, GNU tar warns about `com.apple.provenance` for every
  file a Linux user unpacks (the v0.15.0 tarballs had this).
- **Testing pdr in OrbStack.**  Rosetta has no ptrace: every breakpoint and
  register read fails with "Success".  Cross-build Linux pdr here, test it
  in the QEMU VM.
- **Cross-building pdr without `version.inc`.**  `pdr_main.pas` embeds
  `pdr-cli/target/version.inc`, which only PasBuild writes: build macOS pdr
  first and copy the `.inc` files into each stage.
- **`pdr-dap --help`.**  It is a server: it waits on stdin and never exits.
- **`gtimeout` on macOS.**  The Mac has `timeout`; scripts in this skill use
  that.
- **`blaise_rtl.a` beside a binary.**  Not needed: the compiler source-builds
  the RTL into `rtl/<target>/` beside itself.  A relocated binary needs
  resolvable RTL *source* (`blaise.cfg`, `--rtl-src` or `$BLAISE_RTL_SRC`).
