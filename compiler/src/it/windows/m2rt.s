# Windows milestone M2 stand-in runtime.  The Windows runtime arrives in M3;
# until then the M2 program under test (m2calls.pas) links against this
# instead: the PE entry point, and do-nothing versions of the runtime
# routines every program's main calls.  Everything here except _start uses
# the internal (System V) convention, as the real runtime will.
        .text
        .globl _start
# The loader calls _start with RSP 8 mod 16; 40 bytes realign it and give
# ExitProcess its 32 bytes of home space.
_start:
        subq $40, %rsp
        xorl %edi, %edi
        xorl %esi, %esi
        call main
        movl %eax, %ecx
        call ExitProcess
        hlt

        .globl _SetArgs
_SetArgs:
        ret
        .globl _BlaiseInit
_BlaiseInit:
        ret
        .globl _UnwindInit
_UnwindInit:
        ret
        .globl rtl.platform.layout.windows.0init
rtl.platform.layout.windows.0init:
        ret
        .globl _ThreadVarsRelease
_ThreadVarsRelease:
        ret
        .globl _StaticSlotsRelease
_StaticSlotsRelease:
        ret
        .globl _SetProgramTeardown
_SetProgramTeardown:
        ret
        .globl _RunProgramTeardown
_RunProgramTeardown:
        ret
        .globl TObject_Destroy
TObject_Destroy:
        ret
        .globl TObject_ToString
TObject_ToString:
        xorl %eax, %eax
        ret
        .globl TObject_AfterConstruction
TObject_AfterConstruction:
        ret

# _Raise_RangeError: an index outside an array's bounds (ADR-0134,
# ADR-0144).  The real runtime raises ERangeError or reports runtime error
# 201; this one ends the process with exit code 201.
        .globl _Raise_RangeError
_Raise_RangeError:
        andq $-16, %rsp
        subq $32, %rsp
        movl $201, %ecx
        call ExitProcess
        hlt

# memset(dest, byte, count), System V: the frame zeroing of large locals.
        .globl memset
memset:
        movq %rdi, %rax
        testq %rdx, %rdx
        je .Lmemset_done
.Lmemset_loop:
        movb %sil, (%rdi)
        incq %rdi
        decq %rdx
        jne .Lmemset_loop
.Lmemset_done:
        ret

# memcpy(dest, src, count), System V: record copies.
        .globl memcpy
memcpy:
        movq %rdi, %rax
        testq %rdx, %rdx
        je .Lmemcpy_done
.Lmemcpy_loop:
        movb (%rsi), %cl
        movb %cl, (%rdi)
        incq %rsi
        incq %rdi
        decq %rdx
        jne .Lmemcpy_loop
.Lmemcpy_done:
        ret

        .section .blaise.imports,"",@progbits
        .ascii "ExitProcess"
        .byte 0
        .ascii "kernel32"
        .byte 0
