// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Double scalar multiplication for P-384, variable time, scalar * point +
// bscalar * G for the standard generator G
// Inputs scalar[6], point[18], bscalar[6]; output res[18]
//
// extern void p384_jscalarmuldouble_VARIABLE_TIME
//   (uint64_t res[static 18],
//    const uint64_t scalar[static 6],
//    const uint64_t point[static 18],
//    const uint64_t bscalar[static 6]);
//
// Input and output points are assumed to be in Jacobian form, as for
// p384_jscalarmul: each point argument is a triple (x,y,z) representing
// the affine point (x/z^2,y/z^3) when z is nonzero or the point at infinity
// (group identity) if z = 0. The coordinates are in the usual
// (non-Montgomery) form; the Montgomery-domain analog is
// p384_montjscalarmuldouble_VARIABLE_TIME.
//
// Given scalar = n, point = P and bscalar = m, with P assumed to be on the
// NIST elliptic curve P-384, returns a representation of n * P + m * G,
// where G is the standard generator. The scalars can be any 384-bit numbers
// (they are not reduced modulo n_384). If the result is the point at
// infinity, the output is guaranteed to represent it, i.e. to have its z
// coordinate zero.
//
// The method is one doubling chain shared by the two scalars, in the
// tangent coordinates of p384_jscalarmul, whose local routines it calls
// (from a byte-identical copy of that function):
//
//  - Both scalars are recoded in wNAF form, n with width 7 and m with
//    width 10: 385 signed digits each, zero or odd with |d| < 64 and
//    |d| < 512 respectively, stored as 16-bit words.
//
//  - The table of the 32 odd multiples P, 3P, ..., 63P at one common
//    scale F (each entry (X,2Y) with X = x * F^2 and 2Y = 2 * y * F^3 for
//    the affine (x,y) of the point) is computed by the table routine of
//    p384_jscalarmul. The multiples G, 3G, ..., 511G are a static table of
//    affine points (24576 bytes, its first 32 entries the table of the
//    previous version of this function), and an entry (x,y) is used at the
//    scale F as (x * F^2,+/-2 * y * F^3), by two multiplications.
//
//  - From the top position with a nonzero digit down to position 0, the
//    accumulator (in tangent coordinates (X,N,Z,L,G) as in p384_jscalarmul)
//    is doubled, with the tangent only when both digits at the position
//    are zero, and then each nonzero digit adds its table entry by a mixed
//    addition. Each doubling and each addition negates the point, which
//    the signs of the entries absorb; the end corrects the sign.
//
//  - An addition is exceptional when the accumulator is the entry or its
//    negative, and exactly then the z coordinate of its result is zero.
//    That case, the input point at infinity and the case of no nonzero
//    digit at all are handed to a byte-identical copy of the previous
//    implementation of this function (checked mixed additions of affine
//    table entries to a Jacobian accumulator), which computes the result
//    from the original inputs. It is entered by a jump after the frame of
//    this code has been released, so the stack use is the larger of the
//    two rather than their sum.
//
// This function is NOT constant-time: its run time and its memory access
// pattern depend on all the inputs. It is intended for public data only,
// as in ECDSA signature verification.
//
// This version uses the BMI2 and ADX instruction set extensions (MULX,
// ADCX and ADOX), like bignum_mul_p384.
//
// Standard x86-64 ABI: RDI = res, RSI = scalar, RDX = point, RCX = bscalar
// Microsoft x64 ABI:   RCX = res, RDX = scalar, R8 = point, R9 = bscalar
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86_att.h"



        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p384_jscalarmuldouble_VARIABLE_TIME)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p384_jscalarmuldouble_VARIABLE_TIME)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p384_jscalarmuldouble_VARIABLE_TIME)
        .text
        .balign 64

// The stack frame of the main code: the four argument pointers, the scale
// F of the table of P, F^2, 2 * F^3 and -2 * F^3 (mod p_384), the
// accumulator state (X, N, Z, L, G), an entry for an addition (x, then
// 2y at + 48), the table of P (entry i at TABA + 96 * i) and its
// temporaries, which then hold the digits of the two scalars (DIGP and
// DIGG, 16-bit words), and before that the scalars zero-extended to 7
// words (SCQ and SCG). F^3 is computed in the entry area. The offsets
// are written as numerals since the AWS-LC FIPS delocator rejects
// nested expressions.

#define RESP 0
#define SCALARP 8
#define POINTP 16
#define BSCALARP 24
#define FSCALE 32
#define F2 80
#define F3X2 128
#define NF3X2 176
#define STATE 224
#define ENT 464
#define TABA 560
#define TABB 3632
#define DIGP 3632
#define DIGG 4408
#define SCQ 5184
#define SCG 5240
#define F3 464

#define NSPACE 6712

S2N_BN_SYMBOL(p384_jscalarmuldouble_VARIABLE_TIME):
        CFI_START
        _CET_ENDBR

// The Windows version literally calls the standard ABI version.
// This simplifies the proofs since subroutine offsets are fixed.
// None of the code uses the SIMD registers.

#if WINDOWS_ABI
        CFI_PUSH(%rdi)
        CFI_PUSH(%rsi)
        movq    %rcx, %rdi
        movq    %rdx, %rsi
        movq    %r8, %rdx
        movq    %r9, %rcx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_standard)
        CFI_POP(%rsi)
        CFI_POP(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(p384_jscalarmuldouble_VARIABLE_TIME)

// The standard ABI code starts at 4 mod 64, as without this entry, so
// that the code below is the same (and equally aligned) in both cases.

        .balign 64, 0x90
        .skip   4, 0x90

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_standard)
Lp384_jscalarmuldouble_VARIABLE_TIME_standard:
        CFI_START
#endif

// Real start of the standard ABI code.

        CFI_PUSH(%r15)
        CFI_PUSH(%r14)
        CFI_PUSH(%r13)
        CFI_PUSH(%r12)
        CFI_PUSH(%rbp)
        CFI_PUSH(%rbx)

        CFI_DEC_RSP(NSPACE)

// Preserve the input arguments (for the fallback) and point at the
// table of G multiples

        movq    %rdi, RESP(%rsp)
        movq    %rsi, SCALARP(%rsp)
        movq    %rdx, POINTP(%rsp)
        movq    %rcx, BSCALARP(%rsp)
        leaq    S2N_BN_SYMBOL(p384_jscalarmuldouble_VARIABLE_TIME_table)(%rip), %r15

// If the point is the point at infinity (z = 0), use the fallback

        movq    96(%rdx), %rax
        orq     104(%rdx), %rax
        orq     112(%rdx), %rax
        orq     120(%rdx), %rax
        orq     128(%rdx), %rax
        orq     136(%rdx), %rax
        jz      Lp384_jscalarmuldouble_VARIABLE_TIME_fallback

// The table of P, 3 * P, ..., 63 * P at the scale F, then F^2, F^3,
// 2 * F^3 and -2 * F^3

        leaq    TABA(%rsp), %rdi
        movq    POINTP(%rsp), %rsi
        leaq    TABB(%rsp), %rdx
        leaq    FSCALE(%rsp), %rcx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_table)
        leaq    F2(%rsp), %rdi
        leaq    FSCALE(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr)
        leaq    F3(%rsp), %rdi
        leaq    F2(%rsp), %rsi
        leaq    FSCALE(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
        leaq    F3X2(%rsp), %rdi
        leaq    F3(%rsp), %rsi
        leaq    F3(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_add)
        leaq    NF3X2(%rsp), %rdi
        leaq    F3X2(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_neg)

// Copy the scalars, zero-extended to 7 words, and recode them in wNAF
// form, width 7 for scalar and 10 for bscalar

        movq    SCALARP(%rsp), %rsi
        movq    BSCALARP(%rsp), %rcx
        movq    (%rsi), %rax
        movq    %rax, 5184(%rsp)
        movq    8(%rsi), %rax
        movq    %rax, 5192(%rsp)
        movq    16(%rsi), %rax
        movq    %rax, 5200(%rsp)
        movq    24(%rsi), %rax
        movq    %rax, 5208(%rsp)
        movq    32(%rsi), %rax
        movq    %rax, 5216(%rsp)
        movq    40(%rsi), %rax
        movq    %rax, 5224(%rsp)
        movq    (%rcx), %rax
        movq    %rax, 5240(%rsp)
        movq    8(%rcx), %rax
        movq    %rax, 5248(%rsp)
        movq    16(%rcx), %rax
        movq    %rax, 5256(%rsp)
        movq    24(%rcx), %rax
        movq    %rax, 5264(%rsp)
        movq    32(%rcx), %rax
        movq    %rax, 5272(%rsp)
        movq    40(%rcx), %rax
        movq    %rax, 5280(%rsp)
        xorl    %eax, %eax
        movq    %rax, 5232(%rsp)
        movq    %rax, 5288(%rsp)

        leaq    DIGP(%rsp), %rdi
        leaq    SCQ(%rsp), %rsi
        movl    $7, %edx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_recode16)

        leaq    DIGG(%rsp), %rdi
        leaq    SCG(%rsp), %rsi
        movl    $10, %edx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_recode16)

// Find the top position with a nonzero digit (if there is none, both
// scalars are zero and the fallback is used)

        movl    $384, %r12d
Lp384_jscalarmuldouble_VARIABLE_TIME_top:
        movzwl DIGP(%rsp,%r12,2), %eax
        movzwl DIGG(%rsp,%r12,2), %ecx
        orl     %ecx, %eax
        jnz     Lp384_jscalarmuldouble_VARIABLE_TIME_found
        subq    $1, %r12
        jnc     Lp384_jscalarmuldouble_VARIABLE_TIME_top
        jmp     Lp384_jscalarmuldouble_VARIABLE_TIME_fallback

// The start, with the parity %r13 of the number of doublings and
// additions so far zero: the state of the entry of the top digit of the
// scalar if that is nonzero (it is positive), then the addition of the
// entry of the top digit of bscalar at the same position if any;
// otherwise the state of the scaled entry of the top digit of bscalar
// (positive)

Lp384_jscalarmuldouble_VARIABLE_TIME_found:
        xorl    %r13d, %r13d
        movswl DIGP(%rsp,%r12,2), %r14d
        testl   %r14d, %r14d
        jz      Lp384_jscalarmuldouble_VARIABLE_TIME_startg
        leal    -1(%r14), %eax
        imull   $48, %eax, %eax
        leaq    TABA(%rsp,%rax,1), %rsi
        leaq    STATE(%rsp), %rdi
        leaq    FSCALE(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_start)
        jmp     Lp384_jscalarmuldouble_VARIABLE_TIME_gdigit

Lp384_jscalarmuldouble_VARIABLE_TIME_startg:
        movswl DIGG(%rsp,%r12,2), %r14d
        leal    -1(%r14), %eax
        imull   $48, %eax, %eax
        leaq    (%r15,%rax), %rbx
        leaq    ENT(%rsp), %rdi
        movq    %rbx, %rsi
        leaq    F2(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
        leaq    512(%rsp), %rdi
        leaq    48(%rbx), %rsi
        leaq    F3X2(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
        leaq    STATE(%rsp), %rdi
        leaq    ENT(%rsp), %rsi
        leaq    FSCALE(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_start)

// The main loop over the positions below the top, from the top down:
// %r12 is the position just done. With both digits zero, a doubling
// with the tangent; otherwise a doubling without it, then the addition
// for each nonzero digit. Each operation negates the point, so the
// entry for a digit d is negated iff (d < 0) XOR %r13 (%r13 = the parity
// of the number of operations so far). An addition whose result has
// z = 0 is exceptional and sends the computation to the fallback.

Lp384_jscalarmuldouble_VARIABLE_TIME_loop:
        subq    $1, %r12
        jc      Lp384_jscalarmuldouble_VARIABLE_TIME_done
        movzwl DIGP(%rsp,%r12,2), %eax
        movzwl DIGG(%rsp,%r12,2), %ecx
        orl     %ecx, %eax
        jnz     Lp384_jscalarmuldouble_VARIABLE_TIME_some
        leaq    STATE(%rsp), %rdi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_dbltan)
        xorl    $1, %r13d
        jmp     Lp384_jscalarmuldouble_VARIABLE_TIME_loop

Lp384_jscalarmuldouble_VARIABLE_TIME_some:
        leaq    STATE(%rsp), %rdi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_dbl)
        xorl    $1, %r13d

// The digit of the scalar: the table entry of |d|, with its 2y negated
// (into the entry area) iff (d < 0) XOR %r13

        movswl DIGP(%rsp,%r12,2), %r14d
        testl   %r14d, %r14d
        jz      Lp384_jscalarmuldouble_VARIABLE_TIME_gdigit
        movl    %r14d, %eax
        negl    %eax
        cmovs   %r14d, %eax
        subl    $1, %eax
        imull   $48, %eax, %eax
        leaq    TABA(%rsp,%rax,1), %rbx
        movl    %r14d, %esi
        shrl    $31, %esi
        xorl    %r13d, %esi
        negq    %rsi
        leaq    512(%rsp), %rdi
        leaq    48(%rbx), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_optneg)
        leaq    STATE(%rsp), %rdi
        movq    %rbx, %rsi
        leaq    512(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_madd)
        xorl    $1, %r13d
        movq    320(%rsp), %rax
        orq     328(%rsp), %rax
        orq     336(%rsp), %rax
        orq     344(%rsp), %rax
        orq     352(%rsp), %rax
        orq     360(%rsp), %rax
        jz      Lp384_jscalarmuldouble_VARIABLE_TIME_fallback

// The digit of bscalar: the scaled entry of |d|, (x * F^2, 2y * F^3),
// with 2y negated iff (d < 0) XOR %r13 (using -2 * F^3)

Lp384_jscalarmuldouble_VARIABLE_TIME_gdigit:
        movswl DIGG(%rsp,%r12,2), %r14d
        testl   %r14d, %r14d
        jz      Lp384_jscalarmuldouble_VARIABLE_TIME_loop
        movl    %r14d, %eax
        negl    %eax
        cmovs   %r14d, %eax
        subl    $1, %eax
        imull   $48, %eax, %eax
        leaq    (%r15,%rax), %rbx
        movl    %r14d, %ebp
        shrl    $31, %ebp
        xorl    %r13d, %ebp
        leaq    ENT(%rsp), %rdi
        movq    %rbx, %rsi
        leaq    F2(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
        leaq    F3X2(%rsp), %rdx
        leaq    NF3X2(%rsp), %rax
        testl   %ebp, %ebp
        cmovnzq %rax, %rdx
        leaq    512(%rsp), %rdi
        leaq    48(%rbx), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
        leaq    STATE(%rsp), %rdi
        leaq    ENT(%rsp), %rsi
        leaq    512(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_madd)
        xorl    $1, %r13d
        movq    320(%rsp), %rax
        orq     328(%rsp), %rax
        orq     336(%rsp), %rax
        orq     344(%rsp), %rax
        orq     352(%rsp), %rax
        orq     360(%rsp), %rax
        jz      Lp384_jscalarmuldouble_VARIABLE_TIME_fallback
        jmp     Lp384_jscalarmuldouble_VARIABLE_TIME_loop

// The end: the result (X, N / 2, Z * F), its y negated iff %r13 is odd

Lp384_jscalarmuldouble_VARIABLE_TIME_done:
        movq    RESP(%rsp), %rdi
        leaq    STATE(%rsp), %rsi
        leaq    FSCALE(%rsp), %rdx
        movq    %r13, %rcx
        subq    $1, %rcx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_end)

// Restore stack and registers and return

        CFI_INC_RSP(NSPACE)
        CFI_POP(%rbx)
        CFI_POP(%rbp)
        CFI_POP(%r12)
        CFI_POP(%r13)
        CFI_POP(%r14)
        CFI_POP(%r15)
        CFI_RET

// The fallback: release this frame, restore the registers and the
// arguments and jump to the copy of the previous implementation, which
// returns to the caller. This exit is outside the CFI region of the
// code above, since it is entered with the frame still allocated.

Lp384_jscalarmuldouble_VARIABLE_TIME_fallback:
        movq    RESP(%rsp), %rdi
        movq    SCALARP(%rsp), %rsi
        movq    POINTP(%rsp), %rdx
        movq    BSCALARP(%rsp), %rcx
        addq    $NSPACE, %rsp
        popq    %rbx
        popq    %rbp
        popq    %r12
        popq    %r13
        popq    %r14
        popq    %r15
        jmp     Lp384_jscalarmuldouble_VARIABLE_TIME_fb

#if WINDOWS_ABI
S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_standard)
#else
S2N_BN_SIZE_DIRECTIVE(p384_jscalarmuldouble_VARIABLE_TIME)
#endif

#undef RESP
#undef SCALARP
#undef POINTP
#undef BSCALARP
#undef FSCALE
#undef F2
#undef F3X2
#undef NF3X2
#undef STATE
#undef ENT
#undef TABA
#undef TABB
#undef DIGP
#undef DIGG
#undef SCQ
#undef SCG
#undef F3
#undef NSPACE


// ----------------------------------------------------------------------------
// Local subroutine: wNAF recoding of a scalar k < 2^384. RDI points at the
// output, 385 signed 16-bit words d_0, ..., d_384; RSI at k as 7 words, the
// top one zero; RDX is the width w (2 <= w <= 15). This is the recoding of
// the previous version of this function with 16-bit digit stores (that one
// is in the copy below, with byte stores). The digits are each zero or odd
// with |d_i| < 2^(w-1), and k = sum_i d_i * 2^i. A window "win" of bits of
// the remaining number (between 0 and 2^w) is kept: if it is odd the digit
// is its signed residue mod 2^w and the window becomes 0 or 2^w, otherwise
// the digit is 0; then it is halved and the next bit of k added at the top.
// Registers: %r8 = w, %r9 = 0, %r10 = 2^(w-1), %r11 = i, %rax = win.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_recode16)

Lp384_jscalarmuldouble_VARIABLE_TIME_recode16:
        CFI_START
        movq    %rdx, %r8
        movl    %edx, %ecx
        movl    $1, %r9d
        shlq    %cl, %r9
        decl    %ecx
        movl    $1, %r10d
        shlq    %cl, %r10
        decq    %r9
        movq    (%rsi), %rax
        andq    %r9, %rax
        xorl    %r9d, %r9d
        xorl    %r11d, %r11d
Lp384_jscalarmuldouble_VARIABLE_TIME_recode16_loop:
        movq    %rax, %rcx
        andq    %r10, %rcx
        leaq    (%rcx,%rcx), %rdx
        negq    %rdx
        addq    %rax, %rdx
        shrq    $1, %rax
        cmovcq  %rcx, %rax
        cmovncq %r9, %rdx
        movw    %dx, (%rdi,%r11,2)
        leaq    (%r11,%r8), %rcx
        movq    %rcx, %rdx
        shrq    $6, %rdx
        movq    (%rsi,%rdx,8), %rdx
        shrq    %cl, %rdx
        andl    $1, %edx
        negq    %rdx
        andq    %r10, %rdx
        addq    %rdx, %rax
        incq    %r11
        cmpq    $385, %r11
        jnz     Lp384_jscalarmuldouble_VARIABLE_TIME_recode16_loop
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_recode16)

// ----------------------------------------------------------------------------
// A byte-identical copy of the standard ABI code of p384_jscalarmul, whose
// local routines are called above (its main code is not used). It starts at
// 4 mod 64, the alignment of the library code after its ENDBR64.
// ----------------------------------------------------------------------------

        .balign 64, 0x90
        .skip   4, 0x90

// The stack frame of the main code: the result and point pointers, the
// sign mask, u, the 64 digit bytes, the scale F, the accumulator state
// (X, N, Z, L, G), the table (later the 32 entries looked up for a batch,
// entry i at A + 96 * i, X then 2Y at + 48) and the table temporaries
// (later the byte planes, plane b at B + 32 * b). The offsets are written
// as numerals since the AWS-LC FIPS delocator rejects nested expressions.
#define RES 0
#define PTR 8
#define NEGM 16
#define U 24
#define DIG 72
#define FSCALE 136
#define STATE 192
#define TABA 448
#define TABB 3520

#define NSPACE 6600

Lp384_jscalarmuldouble_VARIABLE_TIME_jsm:
        CFI_START

// Real start of the standard ABI code.

        CFI_PUSH(%r15)
        CFI_PUSH(%r14)
        CFI_PUSH(%r13)
        CFI_PUSH(%r12)
        CFI_PUSH(%rbp)
        CFI_PUSH(%rbx)

        CFI_DEC_RSP(NSPACE)

// Preserve the res and point input arguments

        movq    %rdi, RES(%rsp)
        movq    %rdx, PTR(%rsp)

// Load the scalar and reduce it mod n_384 by one conditional subtraction
// (any 384-bit number is below 2 * n_384): k = n - n_384 unless that
// borrows

        movq    (%rsi), %r8
        movq    8(%rsi), %r9
        movq    16(%rsi), %r10
        movq    24(%rsi), %r11
        movq    32(%rsi), %r12
        movq    40(%rsi), %r13
        movq    %r8, %rbx
        movq    %r9, %rcx
        movq    %r10, %rdx
        movq    %r11, %rbp
        movq    %r12, %rdi
        movq    %r13, %rax
        movq    $0xecec196accc52973, %r14
        subq    %r14, %rbx
        movq    $0x581a0db248b0a77a, %r14
        sbbq    %r14, %rcx
        movq    $0xc7634d81f4372ddf, %r14
        sbbq    %r14, %rdx
        sbbq    $-1, %rbp
        sbbq    $-1, %rdi
        sbbq    $-1, %rax
        cmovncq %rbx, %r8
        cmovncq %rcx, %r9
        cmovncq %rdx, %r10
        cmovncq %rbp, %r11
        cmovncq %rdi, %r12
        cmovncq %rax, %r13

// The other candidate n_384 - k; if k is even, swap: then K = k or
// n_384 - k is odd, the other one is even, and NEGM = -1 iff k was even

        movq    $0xecec196accc52973, %rbx
        movq    $0x581a0db248b0a77a, %rcx
        movq    $0xc7634d81f4372ddf, %rdx
        movq    $-1, %rbp
        movq    $-1, %rdi
        movq    $-1, %rax
        subq    %r8, %rbx
        sbbq    %r9, %rcx
        sbbq    %r10, %rdx
        sbbq    %r11, %rbp
        sbbq    %r12, %rdi
        sbbq    %r13, %rax
        movl    %r8d, %r14d
        andl    $1, %r14d
        subq    $1, %r14
        movq    %r14, NEGM(%rsp)
        movq    %r8, %r15
        cmovcq  %rbx, %r8
        cmovcq  %r15, %rbx
        movq    %r9, %r15
        cmovcq  %rcx, %r9
        cmovcq  %r15, %rcx
        movq    %r10, %r15
        cmovcq  %rdx, %r10
        cmovcq  %r15, %rdx
        movq    %r11, %r15
        cmovcq  %rbp, %r11
        cmovcq  %r15, %rbp
        movq    %r12, %r15
        cmovcq  %rdi, %r12
        cmovcq  %r15, %rdi
        movq    %r13, %r15
        cmovcq  %rax, %r13
        cmovcq  %r15, %rax

// If the other one is below 256, K = n_384 + other instead (K is then
// above n_384 and [K]P = -[k]P or [k]P as before, so NEGM is flipped)

        movq    %rbx, %r14
        shrq    $8, %r14
        orq     %rcx, %r14
        orq     %rdx, %r14
        orq     %rbp, %r14
        orq     %rdi, %r14
        orq     %rax, %r14
        movq    $0xecec196accc52973, %r15
        addq    %rbx, %r15
        cmpq    $1, %r14
        cmovcq  %r15, %r8
        movq    $0x581a0db248b0a77a, %r15
        cmovcq  %r15, %r9
        movq    $0xc7634d81f4372ddf, %r15
        cmovcq  %r15, %r10
        movq    $-1, %r15
        cmovcq  %r15, %r11
        movq    $-1, %r15
        cmovcq  %r15, %r12
        movq    $-1, %r15
        cmovcq  %r15, %r13
        sbbq    %r15, %r15
        xorq    %r15, NEGM(%rsp)

// u = K DIV 2 + 2^383 (K is odd)

        shrdq   $1, %r9, %r8
        shrdq   $1, %r10, %r9
        shrdq   $1, %r11, %r10
        shrdq   $1, %r12, %r11
        shrdq   $1, %r13, %r12
        shrq    $1, %r13
        bts     $63, %r13
        movq    %r8, 24(%rsp)
        movq    %r9, 32(%rsp)
        movq    %r10, 40(%rsp)
        movq    %r11, 48(%rsp)
        movq    %r12, 56(%rsp)
        movq    %r13, 64(%rsp)

// The 64 digit bytes

        leaq    DIG(%rsp), %rdi
        leaq    U(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_digits)

// The table, at the scale F, from the input point

        leaq    TABA(%rsp), %rdi
        movq    PTR(%rsp), %rsi
        leaq    TABB(%rsp), %rdx
        leaq    FSCALE(%rsp), %rcx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_table)

// The byte planes of the table, then the lookups of digits 32..63

        leaq    TABB(%rsp), %rdi
        leaq    TABA(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_planes)
        leaq    TABA(%rsp), %rdi
        leaq    TABB(%rsp), %rsi
        leaq    104(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_select)

// The start: the entry of digit 63 (positive) with Z = 1

        leaq    STATE(%rsp), %rdi
        leaq    3424(%rsp), %rsi
        leaq    FSCALE(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_start)

// Windows 62..32

        leaq    STATE(%rsp), %rdi
        leaq    TABA(%rsp), %rsi
        leaq    104(%rsp), %rdx
        movl    $31, %ecx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_windows)

// The lookups of digits 0..31, then windows 31..0

        leaq    TABA(%rsp), %rdi
        leaq    TABB(%rsp), %rsi
        leaq    DIG(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_select)
        leaq    STATE(%rsp), %rdi
        leaq    TABA(%rsp), %rsi
        leaq    DIG(%rsp), %rdx
        movl    $32, %ecx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_windows)

// The end: the output (X, Y, Z * F) with Y = N / 2, negated unless NEGM

        movq    RES(%rsp), %rdi
        leaq    STATE(%rsp), %rsi
        leaq    FSCALE(%rsp), %rdx
        movq    NEGM(%rsp), %rcx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_end)

// Restore stack and registers and return

        CFI_INC_RSP(NSPACE)
        CFI_POP(%rbx)
        CFI_POP(%rbp)
        CFI_POP(%r12)
        CFI_POP(%r13)
        CFI_POP(%r14)
        CFI_POP(%r15)
        CFI_RET

// ****************************************************************************
// Local routine: the 64 digit bytes. Arguments: %rdi = output (64 bytes),
// %rsi = u (6 words). Byte i, for h = (u >> 6 i) AND 63, is the table index
// (h AND 31) XOR (h < 32 ? 31 : 0) plus 128 if h < 32 (digit 2 h - 63 < 0).
// The loop keeps u >> 6 i in %r8, %r9, %r10, %r11, %rbx, %rbp.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_digits)

Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_digits:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        movq    (%rsi), %r8
        movq    8(%rsi), %r9
        movq    16(%rsi), %r10
        movq    24(%rsi), %r11
        movq    32(%rsi), %rbx
        movq    40(%rsi), %rbp
        xorl    %esi, %esi
Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_digits_loop:
        movl    %r8d, %eax
        andl    $63, %eax
        movl    %eax, %ecx
        shrl    $5, %ecx
        subl    $1, %ecx
        movl    %ecx, %edx
        andl    $31, %edx
        xorl    %edx, %eax
        andl    $31, %eax
        andl    $128, %ecx
        orl     %ecx, %eax
        movb     %al, (%rdi,%rsi)
        shrdq   $6, %r9, %r8
        shrdq   $6, %r10, %r9
        shrdq   $6, %r11, %r10
        shrdq   $6, %rbx, %r11
        shrdq   $6, %rbp, %rbx
        shrq    $6, %rbp
        addq    $1, %rsi
        cmpq    $64, %rsi
        jne     Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_digits_loop
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_digits)

// ****************************************************************************
// Local routine: the table. Arguments: %rdi = the table (entry i = (2i+1)P
// at %rdi + 96 * i: X at + 0, 2Y at + 48), %rsi = the input point (x, y, z),
// %rdx = 3072 bytes of temporaries, %rcx = the scale F (6 words). With the
// input read as the affine point (x, y) of the curve with a = -3 z^4, the
// entries are the odd multiples of P at one common scale F: the doubling
// chain P, 2P, 3P (co-Z), 6P, 12P, 24P, 48P, then 5P..15P from 6P, 12P +- P,
// 3P, and 17P..63P from 24P, 48P +- 1P..15P, each level over the common
// denominator of its additions (a product of the differences of x
// coordinates, by prefix and suffix products), F the product of all the
// denominators and z.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_table)

Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_table:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_DEC_RSP(8)
        movq    %rsi, %rbx
        movq    %rdi, %rbp
        movq    %rdx, %r12
        movq    %rcx, %r13
// The constant 2 (for u = 2 * y as a multiplication, whatever y is)
        movq    $2,  3024(%r12)
        movq    $0,  3032(%r12)
        movq    $0,  3040(%r12)
        movq    $0,  3048(%r12)
        movq    $0,  3056(%r12)
        movq    $0,  3064(%r12)
// tz2 = sqr(z)
        leaq    (%r12), %rdi
        leaq    96(%rbx), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr)
// tu = mul(y, two)
        leaq    48(%r12), %rdi
        leaq    48(%rbx), %rsi
        leaq    3024(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tz4 = sqr(tz2)
        leaq    96(%r12), %rdi
        leaq    (%r12), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr)
// txx = sqr(x)
        leaq    (%r12), %rdi
        leaq    (%rbx), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr)
// tg = sqr(tu)
        leaq    144(%r12), %rdi
        leaq    48(%r12), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr)
// tl0 = sub(txx, tz4)
        leaq    192(%r12), %rdi
        leaq    (%r12), %rsi
        leaq    96(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// tl = triple(tl0)
        leaq    (%r12), %rdi
        leaq    192(%r12), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_triple)
// tb = mul(tg, x)
        leaq    96(%r12), %rdi
        leaq    144(%r12), %rsi
        leaq    (%rbx), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tll = sqr(tl)
        leaq    192(%r12), %rdi
        leaq    (%r12), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr)
// tX0 = sub(tll, tb)
        leaq    240(%r12), %rdi
        leaq    192(%r12), %rsi
        leaq    96(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// tX = sub(tX0, tb)
        leaq    192(%r12), %rdi
        leaq    240(%r12), %rsi
        leaq    96(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// tm = sub(tb, tX)
        leaq    240(%r12), %rdi
        leaq    96(%r12), %rsi
        leaq    192(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// th = sub(tX, tb)
        leaq    288(%r12), %rdi
        leaq    192(%r12), %rsi
        leaq    96(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// tlm = mul(tl, tm)
        leaq    192(%r12), %rdi
        leaq    (%r12), %rsi
        leaq    240(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// th2 = sqr(th)
        leaq    (%r12), %rdi
        leaq    288(%r12), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr)
// tgg = sqr(tg)
        leaq    240(%r12), %rdi
        leaq    144(%r12), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr)
// tx1a = mul(tb, th2)
        leaq    144(%r12), %rdi
        leaq    96(%r12), %rsi
        leaq    (%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// ts = sub(tlm, tgg)
        leaq    96(%r12), %rdi
        leaq    192(%r12), %rsi
        leaq    240(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// tss = sqr(ts)
        leaq    192(%r12), %rdi
        leaq    96(%r12), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr)
// th3 = mul(th, th2)
        leaq    336(%r12), %rdi
        leaq    288(%r12), %rsi
        leaq    (%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tA0 = sub(tss, tx1a)
        leaq    (%r12), %rdi
        leaq    192(%r12), %rsi
        leaq    144(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// tA1 = sub(tA0, tx1a)
        leaq    192(%r12), %rdi
        leaq    (%r12), %rsi
        leaq    144(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// tXa = sub(tA1, th3)
        leaq    (%r12), %rdi
        leaq    192(%r12), %rsi
        leaq    336(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// ts2 = add(ts, ts)
        leaq    192(%r12), %rdi
        leaq    96(%r12), %rsi
        leaq    96(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_add)
// tda = sub(tXa, tx1a)
        leaq    384(%r12), %rdi
        leaq    (%r12), %rsi
        leaq    144(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// tn1a = mul(tgg, th3)
        leaq    432(%r12), %rdi
        leaq    240(%r12), %rsi
        leaq    336(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tsd = mul(ts2, tda)
        leaq    240(%r12), %rdi
        leaq    192(%r12), %rsi
        leaq    384(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tNa = add(tsd, tn1a)
        leaq    192(%r12), %rdi
        leaq    240(%r12), %rsi
        leaq    432(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_add)
// tea = sub(tda, th3)
        leaq    240(%r12), %rdi
        leaq    384(%r12), %rsi
        leaq    336(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// tLa = dot(tda, tea, ts, tNa)
        leaq    336(%r12), %rdi
        leaq    384(%r12), %rsi
        leaq    240(%r12), %rdx
        leaq    96(%r12), %rcx
        leaq    192(%r12), %r8
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_dot)
// tg0 = sqr(tNa)
        leaq    96(%r12), %rdi
        leaq    192(%r12), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr)
// tb0 = mul(tXa, tg0)
        leaq    240(%r12), %rdi
        leaq    (%r12), %rsi
        leaq    96(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tq0 = sqr(tLa)
        leaq    384(%r12), %rdi
        leaq    336(%r12), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr)
// tXb0 = sub(tq0, tb0)
        leaq    480(%r12), %rdi
        leaq    384(%r12), %rsi
        leaq    240(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// tX1 = sub(tXb0, tb0)
        leaq    384(%r12), %rdi
        leaq    480(%r12), %rsi
        leaq    240(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// tD0 = sub(tX1, tb0)
        leaq    480(%r12), %rdi
        leaq    384(%r12), %rsi
        leaq    240(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// tN1 = sqr2dot(tg0, tLa, tD0)
        leaq    240(%r12), %rdi
        leaq    96(%r12), %rsi
        leaq    336(%r12), %rdx
        leaq    480(%r12), %rcx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr2dot)
// tL1 = dotsq(tLa, tN1, tD0)
        leaq    96(%r12), %rdi
        leaq    336(%r12), %rsi
        leaq    240(%r12), %rdx
        leaq    480(%r12), %rcx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_dotsq)
// tg1 = sqr(tN1)
        leaq    336(%r12), %rdi
        leaq    240(%r12), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr)
// tb1 = mul(tX1, tg1)
        leaq    480(%r12), %rdi
        leaq    384(%r12), %rsi
        leaq    336(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tq1 = sqr(tL1)
        leaq    384(%r12), %rdi
        leaq    96(%r12), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr)
// tXb1 = sub(tq1, tb1)
        leaq    528(%r12), %rdi
        leaq    384(%r12), %rsi
        leaq    480(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// tX2 = sub(tXb1, tb1)
        leaq    384(%r12), %rdi
        leaq    528(%r12), %rsi
        leaq    480(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// tLL1 = add(tL1, tL1)
        leaq    528(%r12), %rdi
        leaq    96(%r12), %rsi
        leaq    96(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_add)
// tD1 = sub(tX2, tb1)
        leaq    576(%r12), %rdi
        leaq    384(%r12), %rsi
        leaq    480(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// tLD1 = mul(tLL1, tD1)
        leaq    624(%r12), %rdi
        leaq    528(%r12), %rsi
        leaq    576(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tgg1 = sqr(tg1)
        leaq    528(%r12), %rdi
        leaq    336(%r12), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr)
// tN2 = add(tLD1, tgg1)
        leaq    336(%r12), %rdi
        leaq    624(%r12), %rsi
        leaq    528(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_add)
// tL2 = dotsq(tL1, tN2, tD1)
        leaq    624(%r12), %rdi
        leaq    96(%r12), %rsi
        leaq    336(%r12), %rdx
        leaq    576(%r12), %rcx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_dotsq)
// tg2 = sqr(tN2)
        leaq    96(%r12), %rdi
        leaq    336(%r12), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr)
// tb2 = mul(tX2, tg2)
        leaq    576(%r12), %rdi
        leaq    384(%r12), %rsi
        leaq    96(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tq2 = sqr(tL2)
        leaq    672(%r12), %rdi
        leaq    624(%r12), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr)
// tq = mul(tNa, tN1)
        leaq    720(%r12), %rdi
        leaq    192(%r12), %rsi
        leaq    240(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tXb2 = sub(tq2, tb2)
        leaq    240(%r12), %rdi
        leaq    672(%r12), %rsi
        leaq    576(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// tX3 = sub(tXb2, tb2)
        leaq    672(%r12), %rdi
        leaq    240(%r12), %rsi
        leaq    576(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// tD2 = sub(tX3, tb2)
        leaq    240(%r12), %rdi
        leaq    672(%r12), %rsi
        leaq    576(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// tN3 = sqr2dot(tg2, tL2, tD2)
        leaq    576(%r12), %rdi
        leaq    96(%r12), %rsi
        leaq    624(%r12), %rdx
        leaq    240(%r12), %rcx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr2dot)
// tqq = sqr(tq)
        leaq    96(%r12), %rdi
        leaq    720(%r12), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr)
// te1 = mul(tx1a, tqq)
        leaq    768(%r12), %rdi
        leaq    144(%r12), %rsi
        leaq    96(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// te3 = mul(tXa, tqq)
        leaq    144(%r12), %rdi
        leaq    (%r12), %rsi
        leaq    96(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tmm = mul(tN2, tN3)
        leaq    (%r12), %rdi
        leaq    336(%r12), %rsi
        leaq    576(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tH1 = sub(tb1, te1)
        leaq    816(%r12), %rdi
        leaq    480(%r12), %rsi
        leaq    768(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// tH2 = sub(tX2, te1)
        leaq    864(%r12), %rdi
        leaq    384(%r12), %rsi
        leaq    768(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// tH3 = sub(tX2, te3)
        leaq    912(%r12), %rdi
        leaq    384(%r12), %rsi
        leaq    144(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// taa = mul(tH1, tH3)
        leaq    960(%r12), %rdi
        leaq    816(%r12), %rsi
        leaq    912(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tvv = mul(tH2, tmm)
        leaq    1008(%r12), %rdi
        leaq    864(%r12), %rsi
        leaq    (%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tf0 = mul(taa, tvv)
        leaq    1056(%r12), %rdi
        leaq    960(%r12), %rsi
        leaq    1008(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tqqq = mul(tq, tqq)
        leaq    1104(%r12), %rdi
        leaq    720(%r12), %rsi
        leaq    96(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tf = add(tf0, tf0)
        leaq    96(%r12), %rdi
        leaq    1056(%r12), %rsi
        leaq    1056(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_add)
// tff = sqr(tf)
        leaq    1056(%r12), %rdi
        leaq    96(%r12), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr)
// tu1 = mul(tn1a, tqqq)
        leaq    1152(%r12), %rdi
        leaq    432(%r12), %rsi
        leaq    1104(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tfff = mul(tf, tff)
        leaq    432(%r12), %rdi
        leaq    96(%r12), %rsi
        leaq    1056(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tx1b = mul(te1, tff)
        leaq    1200(%r12), %rdi
        leaq    768(%r12), %rsi
        leaq    1056(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tn1b = mul(tu1, tfff)
        leaq    768(%r12), %rdi
        leaq    1152(%r12), %rsi
        leaq    432(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tc6 = mul(tb1, tff)
        leaq    1248(%r12), %rdi
        leaq    480(%r12), %rsi
        leaq    1056(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tl1 = mul(tH3, tvv)
        leaq    480(%r12), %rdi
        leaq    912(%r12), %rsi
        leaq    1008(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// (tx7b, tn7b, tx5b, tn5b) = conj(tgg1, tu1, tl1, tc6, tx1b, tn1b)
        leaq    1296(%r12), %rdi
        leaq    1392(%r12), %rsi
        leaq    528(%r12), %rdx
        leaq    1152(%r12), %rcx
        leaq    480(%r12), %r8
        leaq    1248(%r12), %r9
        leaq    1200(%r12), %r10
        leaq    768(%r12), %r11
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_conj)
// tu3a = mul(tNa, tqqq)
        leaq    480(%r12), %rdi
        leaq    192(%r12), %rsi
        leaq    1104(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tu3 = neg(tu3a)
        leaq    192(%r12), %rdi
        leaq    480(%r12), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_neg)
// tx3b = mul(te3, tff)
        leaq    480(%r12), %rdi
        leaq    144(%r12), %rsi
        leaq    1056(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tn3b = mul(tu3, tfff)
        leaq    144(%r12), %rdi
        leaq    192(%r12), %rsi
        leaq    432(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tc12 = mul(tX2, tff)
        leaq    432(%r12), %rdi
        leaq    384(%r12), %rsi
        leaq    1056(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tl2 = mul(tmm, taa)
        leaq    384(%r12), %rdi
        leaq    (%r12), %rsi
        leaq    960(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tl3 = mul(tH1, tvv)
        leaq    (%r12), %rdi
        leaq    816(%r12), %rsi
        leaq    1008(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tu12 = neg(tN2)
        leaq    528(%r12), %rdi
        leaq    336(%r12), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_neg)
// (tx13b, tn13b, tx11b, tn11b) = conj(tu12, tu1, tl2, tc12, tx1b, tn1b)
        leaq    1008(%r12), %rdi
        leaq    1488(%r12), %rsi
        leaq    528(%r12), %rdx
        leaq    1152(%r12), %rcx
        leaq    384(%r12), %r8
        leaq    432(%r12), %r9
        leaq    1200(%r12), %r10
        leaq    768(%r12), %r11
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_conj)
// (tx15b, tn15b, tx9b, tn9b) = conj(tu12, tu3, tl3, tc12, tx3b, tn3b)
        leaq    336(%r12), %rdi
        leaq    1104(%r12), %rsi
        leaq    528(%r12), %rdx
        leaq    192(%r12), %rcx
        leaq    (%r12), %r8
        leaq    432(%r12), %r9
        leaq    480(%r12), %r10
        leaq    144(%r12), %r11
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_conj)
// tr0 = mul(tH2, taa)
        leaq    (%r12), %rdi
        leaq    864(%r12), %rsi
        leaq    960(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tg3 = sqr(tN3)
        leaq    192(%r12), %rdi
        leaq    576(%r12), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr)
// tb3 = mul(tX3, tg3)
        leaq    432(%r12), %rdi
        leaq    672(%r12), %rsi
        leaq    192(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tr = add(tr0, tr0)
        leaq    528(%r12), %rdi
        leaq    (%r12), %rsi
        leaq    (%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_add)
// trr = sqr(tr)
        leaq    (%r12), %rdi
        leaq    528(%r12), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr)
// te24 = mul(tb3, trr)
        leaq    672(%r12), %rdi
        leaq    432(%r12), %rsi
        leaq    (%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tL3 = dotsq(tL2, tN3, tD2)
        leaq    816(%r12), %rdi
        leaq    624(%r12), %rsi
        leaq    576(%r12), %rdx
        leaq    240(%r12), %rcx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_dotsq)
// td0 = sub(te24, tx1b)
        leaq    240(%r12), %rdi
        leaq    672(%r12), %rsi
        leaq    1200(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// td1 = sub(te24, tx3b)
        leaq    576(%r12), %rdi
        leaq    672(%r12), %rsi
        leaq    480(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// ta1 = mul(td0, td1)
        leaq    624(%r12), %rdi
        leaq    240(%r12), %rsi
        leaq    576(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tq3 = sqr(tL3)
        leaq    864(%r12), %rdi
        leaq    816(%r12), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr)
// td2 = sub(te24, tx5b)
        leaq    912(%r12), %rdi
        leaq    672(%r12), %rsi
        leaq    1392(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// ta2 = mul(ta1, td2)
        leaq    960(%r12), %rdi
        leaq    624(%r12), %rsi
        leaq    912(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tXb3 = sub(tq3, tb3)
        leaq    1248(%r12), %rdi
        leaq    864(%r12), %rsi
        leaq    432(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// tX4 = sub(tXb3, tb3)
        leaq    864(%r12), %rdi
        leaq    1248(%r12), %rsi
        leaq    432(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// te48 = mul(tX4, trr)
        leaq    1248(%r12), %rdi
        leaq    864(%r12), %rsi
        leaq    (%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// td3 = sub(te24, tx7b)
        leaq    1584(%r12), %rdi
        leaq    672(%r12), %rsi
        leaq    1296(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// ta3 = mul(ta2, td3)
        leaq    1632(%r12), %rdi
        leaq    960(%r12), %rsi
        leaq    1584(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// td4 = sub(te48, tx1b)
        leaq    1680(%r12), %rdi
        leaq    1248(%r12), %rsi
        leaq    1200(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// ta4 = mul(ta3, td4)
        leaq    1728(%r12), %rdi
        leaq    1632(%r12), %rsi
        leaq    1680(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// td5 = sub(te48, tx3b)
        leaq    1776(%r12), %rdi
        leaq    1248(%r12), %rsi
        leaq    480(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// td10 = sub(te48, tx13b)
        leaq    1824(%r12), %rdi
        leaq    1248(%r12), %rsi
        leaq    1008(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// td11 = sub(te48, tx15b)
        leaq    1872(%r12), %rdi
        leaq    1248(%r12), %rsi
        leaq    336(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// ta5 = mul(ta4, td5)
        leaq    1920(%r12), %rdi
        leaq    1728(%r12), %rsi
        leaq    1776(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tbs10 = mul(td11, td10)
        leaq    1968(%r12), %rdi
        leaq    1872(%r12), %rsi
        leaq    1824(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// td6 = sub(te48, tx5b)
        leaq    2016(%r12), %rdi
        leaq    1248(%r12), %rsi
        leaq    1392(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// td9 = sub(te48, tx11b)
        leaq    2064(%r12), %rdi
        leaq    1248(%r12), %rsi
        leaq    1488(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// ta6 = mul(ta5, td6)
        leaq    2112(%r12), %rdi
        leaq    1920(%r12), %rsi
        leaq    2016(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tbs9 = mul(tbs10, td9)
        leaq    2160(%r12), %rdi
        leaq    1968(%r12), %rsi
        leaq    2064(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// td7 = sub(te48, tx7b)
        leaq    2208(%r12), %rdi
        leaq    1248(%r12), %rsi
        leaq    1296(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// td8 = sub(te48, tx9b)
        leaq    2256(%r12), %rdi
        leaq    1248(%r12), %rsi
        leaq    1104(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// ta7 = mul(ta6, td7)
        leaq    2304(%r12), %rdi
        leaq    2112(%r12), %rsi
        leaq    2208(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tbs8 = mul(tbs9, td8)
        leaq    2352(%r12), %rdi
        leaq    2160(%r12), %rsi
        leaq    2256(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// ta8 = mul(ta7, td8)
        leaq    2400(%r12), %rdi
        leaq    2304(%r12), %rsi
        leaq    2256(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tbs7 = mul(tbs8, td7)
        leaq    2256(%r12), %rdi
        leaq    2352(%r12), %rsi
        leaq    2208(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// ta9 = mul(ta8, td9)
        leaq    2208(%r12), %rdi
        leaq    2400(%r12), %rsi
        leaq    2064(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tbs6 = mul(tbs7, td6)
        leaq    2064(%r12), %rdi
        leaq    2256(%r12), %rsi
        leaq    2016(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// ta10 = mul(ta9, td10)
        leaq    2016(%r12), %rdi
        leaq    2208(%r12), %rsi
        leaq    1824(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tbs5 = mul(tbs6, td5)
        leaq    1824(%r12), %rdi
        leaq    2064(%r12), %rsi
        leaq    1776(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// ta11 = mul(ta10, td11)
        leaq    1776(%r12), %rdi
        leaq    2016(%r12), %rsi
        leaq    1872(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tbs4 = mul(tbs5, td4)
        leaq    2448(%r12), %rdi
        leaq    1824(%r12), %rsi
        leaq    1680(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tg3f = add(ta11, ta11)
        leaq    1680(%r12), %rdi
        leaq    1776(%r12), %rsi
        leaq    1776(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_add)
// tbs3 = mul(tbs4, td3)
        leaq    1776(%r12), %rdi
        leaq    2448(%r12), %rsi
        leaq    1584(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tg3ff = sqr(tg3f)
        leaq    1584(%r12), %rdi
        leaq    1680(%r12), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr)
// tLL3 = add(tL3, tL3)
        leaq    2496(%r12), %rdi
        leaq    816(%r12), %rsi
        leaq    816(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_add)
// tD3 = sub(tX4, tb3)
        leaq    816(%r12), %rdi
        leaq    864(%r12), %rsi
        leaq    432(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// tLD3 = mul(tLL3, tD3)
        leaq    432(%r12), %rdi
        leaq    2496(%r12), %rsi
        leaq    816(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tgg3 = sqr(tg3)
        leaq    816(%r12), %rdi
        leaq    192(%r12), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr)
// trrr = mul(tr, trr)
        leaq    192(%r12), %rdi
        leaq    528(%r12), %rsi
        leaq    (%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tg3fff = mul(tg3f, tg3ff)
        leaq    (%r12), %rdi
        leaq    1680(%r12), %rsi
        leaq    1584(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tbs2 = mul(tbs3, td2)
        leaq    528(%r12), %rdi
        leaq    1776(%r12), %rsi
        leaq    912(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tN4 = add(tLD3, tgg3)
        leaq    864(%r12), %rdi
        leaq    432(%r12), %rsi
        leaq    816(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_add)
// tu48a = mul(tN4, trrr)
        leaq    432(%r12), %rdi
        leaq    864(%r12), %rsi
        leaq    192(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tu24 = mul(tgg3, trrr)
        leaq    864(%r12), %rdi
        leaq    816(%r12), %rsi
        leaq    192(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tc24 = mul(te24, tg3ff)
        leaq    192(%r12), %rdi
        leaq    672(%r12), %rsi
        leaq    1584(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tc48 = mul(te48, tg3ff)
        leaq    672(%r12), %rdi
        leaq    1248(%r12), %rsi
        leaq    1584(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tx1 = mul(tx1b, tg3ff)
        leaq    (%rbp), %rdi
        leaq    1200(%r12), %rsi
        leaq    1584(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tn1 = mul(tn1b, tg3fff)
        leaq    48(%rbp), %rdi
        leaq    768(%r12), %rsi
        leaq    (%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tx3 = mul(tx3b, tg3ff)
        leaq    96(%rbp), %rdi
        leaq    480(%r12), %rsi
        leaq    1584(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tn3 = mul(tn3b, tg3fff)
        leaq    144(%rbp), %rdi
        leaq    144(%r12), %rsi
        leaq    (%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tx5 = mul(tx5b, tg3ff)
        leaq    192(%rbp), %rdi
        leaq    1392(%r12), %rsi
        leaq    1584(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tn5 = mul(tn5b, tg3fff)
        leaq    240(%rbp), %rdi
        leaq    1440(%r12), %rsi
        leaq    (%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tx7 = mul(tx7b, tg3ff)
        leaq    288(%rbp), %rdi
        leaq    1296(%r12), %rsi
        leaq    1584(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tn7 = mul(tn7b, tg3fff)
        leaq    336(%rbp), %rdi
        leaq    1344(%r12), %rsi
        leaq    (%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tx9 = mul(tx9b, tg3ff)
        leaq    384(%rbp), %rdi
        leaq    1104(%r12), %rsi
        leaq    1584(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tn9 = mul(tn9b, tg3fff)
        leaq    432(%rbp), %rdi
        leaq    1152(%r12), %rsi
        leaq    (%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tx11 = mul(tx11b, tg3ff)
        leaq    480(%rbp), %rdi
        leaq    1488(%r12), %rsi
        leaq    1584(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tn11 = mul(tn11b, tg3fff)
        leaq    528(%rbp), %rdi
        leaq    1536(%r12), %rsi
        leaq    (%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tx13 = mul(tx13b, tg3ff)
        leaq    576(%rbp), %rdi
        leaq    1008(%r12), %rsi
        leaq    1584(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tn13 = mul(tn13b, tg3fff)
        leaq    624(%rbp), %rdi
        leaq    1056(%r12), %rsi
        leaq    (%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tx15 = mul(tx15b, tg3ff)
        leaq    672(%rbp), %rdi
        leaq    336(%r12), %rsi
        leaq    1584(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tn15 = mul(tn15b, tg3fff)
        leaq    720(%rbp), %rdi
        leaq    384(%r12), %rsi
        leaq    (%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tk10 = mul(ta9, td11)
        leaq    (%r12), %rdi
        leaq    2208(%r12), %rsi
        leaq    1872(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tk9 = mul(ta8, tbs10)
        leaq    336(%r12), %rdi
        leaq    2400(%r12), %rsi
        leaq    1968(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tk8 = mul(ta7, tbs9)
        leaq    480(%r12), %rdi
        leaq    2304(%r12), %rsi
        leaq    2160(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tk7 = mul(ta6, tbs8)
        leaq    816(%r12), %rdi
        leaq    2112(%r12), %rsi
        leaq    2352(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tk6 = mul(ta5, tbs7)
        leaq    912(%r12), %rdi
        leaq    1920(%r12), %rsi
        leaq    2256(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tk5 = mul(ta4, tbs6)
        leaq    1008(%r12), %rdi
        leaq    1728(%r12), %rsi
        leaq    2064(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tk4 = mul(ta3, tbs5)
        leaq    1104(%r12), %rdi
        leaq    1632(%r12), %rsi
        leaq    1824(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tk3 = mul(ta2, tbs4)
        leaq    1200(%r12), %rdi
        leaq    960(%r12), %rsi
        leaq    2448(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tk2 = mul(ta1, tbs3)
        leaq    960(%r12), %rdi
        leaq    624(%r12), %rsi
        leaq    1776(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tk1 = mul(td0, tbs2)
        leaq    624(%r12), %rdi
        leaq    240(%r12), %rsi
        leaq    528(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tbs1 = mul(tbs2, td1)
        leaq    240(%r12), %rdi
        leaq    528(%r12), %rsi
        leaq    576(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tu48 = neg(tu48a)
        leaq    528(%r12), %rdi
        leaq    432(%r12), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_neg)
// (tx63, tn63, tx33, tn33) = conj(tu48, tn15b, ta10, tc48, tx15, tn15)
        leaq    2976(%rbp), %rdi
        leaq    1536(%rbp), %rsi
        leaq    528(%r12), %rdx
        leaq    384(%r12), %rcx
        leaq    2016(%r12), %r8
        leaq    672(%r12), %r9
        leaq    672(%rbp), %r10
        leaq    720(%rbp), %r11
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_conj)
// (tx61, tn61, tx35, tn35) = conj(tu48, tn13b, tk10, tc48, tx13, tn13)
        leaq    2880(%rbp), %rdi
        leaq    1632(%rbp), %rsi
        leaq    528(%r12), %rdx
        leaq    1056(%r12), %rcx
        leaq    (%r12), %r8
        leaq    672(%r12), %r9
        leaq    576(%rbp), %r10
        leaq    624(%rbp), %r11
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_conj)
// (tx59, tn59, tx37, tn37) = conj(tu48, tn11b, tk9, tc48, tx11, tn11)
        leaq    2784(%rbp), %rdi
        leaq    1728(%rbp), %rsi
        leaq    528(%r12), %rdx
        leaq    1536(%r12), %rcx
        leaq    336(%r12), %r8
        leaq    672(%r12), %r9
        leaq    480(%rbp), %r10
        leaq    528(%rbp), %r11
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_conj)
// (tx57, tn57, tx39, tn39) = conj(tu48, tn9b, tk8, tc48, tx9, tn9)
        leaq    2688(%rbp), %rdi
        leaq    1824(%rbp), %rsi
        leaq    528(%r12), %rdx
        leaq    1152(%r12), %rcx
        leaq    480(%r12), %r8
        leaq    672(%r12), %r9
        leaq    384(%rbp), %r10
        leaq    432(%rbp), %r11
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_conj)
// (tx55, tn55, tx41, tn41) = conj(tu48, tn7b, tk7, tc48, tx7, tn7)
        leaq    2592(%rbp), %rdi
        leaq    1920(%rbp), %rsi
        leaq    528(%r12), %rdx
        leaq    1344(%r12), %rcx
        leaq    816(%r12), %r8
        leaq    672(%r12), %r9
        leaq    288(%rbp), %r10
        leaq    336(%rbp), %r11
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_conj)
// (tx53, tn53, tx43, tn43) = conj(tu48, tn5b, tk6, tc48, tx5, tn5)
        leaq    2496(%rbp), %rdi
        leaq    2016(%rbp), %rsi
        leaq    528(%r12), %rdx
        leaq    1440(%r12), %rcx
        leaq    912(%r12), %r8
        leaq    672(%r12), %r9
        leaq    192(%rbp), %r10
        leaq    240(%rbp), %r11
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_conj)
// (tx51, tn51, tx45, tn45) = conj(tu48, tn3b, tk5, tc48, tx3, tn3)
        leaq    2400(%rbp), %rdi
        leaq    2112(%rbp), %rsi
        leaq    528(%r12), %rdx
        leaq    144(%r12), %rcx
        leaq    1008(%r12), %r8
        leaq    672(%r12), %r9
        leaq    96(%rbp), %r10
        leaq    144(%rbp), %r11
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_conj)
// (tx49, tn49, tx47, tn47) = conj(tu48, tn1b, tk4, tc48, tx1, tn1)
        leaq    2304(%rbp), %rdi
        leaq    2208(%rbp), %rsi
        leaq    528(%r12), %rdx
        leaq    768(%r12), %rcx
        leaq    1104(%r12), %r8
        leaq    672(%r12), %r9
        leaq    (%rbp), %r10
        leaq    48(%rbp), %r11
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_conj)
// (tx31, tn31, tx17, tn17) = conj(tu24, tn7b, tk3, tc24, tx7, tn7)
        leaq    1440(%rbp), %rdi
        leaq    768(%rbp), %rsi
        leaq    864(%r12), %rdx
        leaq    1344(%r12), %rcx
        leaq    1200(%r12), %r8
        leaq    192(%r12), %r9
        leaq    288(%rbp), %r10
        leaq    336(%rbp), %r11
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_conj)
// (tx29, tn29, tx19, tn19) = conj(tu24, tn5b, tk2, tc24, tx5, tn5)
        leaq    1344(%rbp), %rdi
        leaq    864(%rbp), %rsi
        leaq    864(%r12), %rdx
        leaq    1440(%r12), %rcx
        leaq    960(%r12), %r8
        leaq    192(%r12), %r9
        leaq    192(%rbp), %r10
        leaq    240(%rbp), %r11
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_conj)
// (tx27, tn27, tx21, tn21) = conj(tu24, tn3b, tk1, tc24, tx3, tn3)
        leaq    1248(%rbp), %rdi
        leaq    960(%rbp), %rsi
        leaq    864(%r12), %rdx
        leaq    144(%r12), %rcx
        leaq    624(%r12), %r8
        leaq    192(%r12), %r9
        leaq    96(%rbp), %r10
        leaq    144(%rbp), %r11
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_conj)
// (tx25, tn25, tx23, tn23) = conj(tu24, tn1b, tbs1, tc24, tx1, tn1)
        leaq    1152(%rbp), %rdi
        leaq    1056(%rbp), %rsi
        leaq    864(%r12), %rdx
        leaq    768(%r12), %rcx
        leaq    240(%r12), %r8
        leaq    192(%r12), %r9
        leaq    (%rbp), %r10
        leaq    48(%rbp), %r11
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_conj)
// tF1 = mul(tu, th)
        leaq    (%r12), %rdi
        leaq    48(%r12), %rsi
        leaq    288(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tF2 = mul(tF1, tq)
        leaq    48(%r12), %rdi
        leaq    (%r12), %rsi
        leaq    720(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tF3 = mul(tF2, tf)
        leaq    (%r12), %rdi
        leaq    48(%r12), %rsi
        leaq    96(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tF4 = mul(tF3, tg3f)
        leaq    48(%r12), %rdi
        leaq    (%r12), %rsi
        leaq    1680(%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// tF = mul(tF4, z)
        leaq    (%r13), %rdi
        leaq    48(%r12), %rsi
        leaq    96(%rbx), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
        CFI_INC_RSP(8)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_table)

// ****************************************************************************
// Local routine: a conjugate pair C + Q, C - Q over one denominator.
// Arguments: %rdi = output C + Q (x, then 2y at + 48), %rsi = output C - Q,
// %rdx = u, %rcx = v (2y of C and of Q at the old scale), %r8 = l (the factor
// of the new scale over the old one divided by twice the difference of the
// x coordinates at the old scale), %r9 = xc, %r10 = xq (x of C and of Q at
// the new scale), %r11 = nq (2y of Q at the new scale). With t = xc + xq:
// s = (u -+ v) l, X = s^2 - t, N = 2 s (xq - X) -+ nq.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_conj)

Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_conj:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(216)
        movq    %rdi, %rbx
        movq    %rsi, %rbp
        movq    %rdx, %r12
        movq    %rcx, %r13
        movq    %r8, %r14
        movq    %r9, %r15
        movq    %r10, (%rsp)
        movq    %r11, 8(%rsp)
// ct = add(cxc, cxq)
        leaq    16(%rsp), %rdi
        leaq    (%r15), %rsi
        movq    (%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_add)
// cs0 = sub(cu, cv)
        leaq    64(%rsp), %rdi
        leaq    (%r12), %rsi
        leaq    (%r13), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// cs1 = mul(cs0, ck)
        leaq    112(%rsp), %rdi
        leaq    64(%rsp), %rsi
        leaq    (%r14), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// cq1 = sqr(cs1)
        leaq    64(%rsp), %rdi
        leaq    112(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr)
// cx1 = sub(cq1, ct)
        leaq    (%rbx), %rdi
        leaq    64(%rsp), %rsi
        leaq    16(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// cd1 = sub(cxq, cx1)
        leaq    64(%rsp), %rdi
        movq    (%rsp), %rsi
        leaq    (%rbx), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// ce1 = add(cs1, cs1)
        leaq    160(%rsp), %rdi
        leaq    112(%rsp), %rsi
        leaq    112(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_add)
// cm1 = mul(ce1, cd1)
        leaq    112(%rsp), %rdi
        leaq    160(%rsp), %rsi
        leaq    64(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// cn1 = sub(cm1, cnq)
        leaq    48(%rbx), %rdi
        leaq    112(%rsp), %rsi
        movq    8(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// cw0 = add(cu, cv)
        leaq    64(%rsp), %rdi
        leaq    (%r12), %rsi
        leaq    (%r13), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_add)
// cs2 = mul(cw0, ck)
        leaq    112(%rsp), %rdi
        leaq    64(%rsp), %rsi
        leaq    (%r14), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// cq2 = sqr(cs2)
        leaq    64(%rsp), %rdi
        leaq    112(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr)
// cx2 = sub(cq2, ct)
        leaq    (%rbp), %rdi
        leaq    64(%rsp), %rsi
        leaq    16(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// cd2 = sub(cxq, cx2)
        leaq    16(%rsp), %rdi
        movq    (%rsp), %rsi
        leaq    (%rbp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// ce2 = add(cs2, cs2)
        leaq    64(%rsp), %rdi
        leaq    112(%rsp), %rsi
        leaq    112(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_add)
// cm2 = mul(ce2, cd2)
        leaq    112(%rsp), %rdi
        leaq    64(%rsp), %rsi
        leaq    16(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// cn2 = add(cm2, cnq)
        leaq    48(%rbp), %rdi
        leaq    112(%rsp), %rsi
        movq    8(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_add)
        CFI_INC_RSP(216)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_conj)

// ****************************************************************************
// Local routine: the byte planes of the table. Arguments: %rdi = output
// (plane b, byte b of the 32 entries, at %rdi + 32 * b, b = 0..95), %rsi =
// the table (32 entries of 96 bytes). Six transpositions of blocks of 16
// bytes of the 32 entries (entries 0..15 in the low halves, 16..31 in the
// high halves).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_planes)

Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_planes:
        CFI_START
        CFI_DEC_RSP(8)
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_transposeP)
        addq    $16, %rsi
        addq    $512, %rdi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_transposeP)
        addq    $16, %rsi
        addq    $512, %rdi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_transposeP)
        addq    $16, %rsi
        addq    $512, %rdi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_transposeP)
        addq    $16, %rsi
        addq    $512, %rdi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_transposeP)
        addq    $16, %rsi
        addq    $512, %rdi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_transposeP)
        vzeroupper
        CFI_INC_RSP(8)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_planes)

// ****************************************************************************
// Local routine: byte transposition for the planes. Arguments: %rsi = 16
// rows of two 16-byte halves (row r at %rsi + 96 * r and %rsi + 96 * r +
// 1536), %rdi = output (column w, 32 bytes, at %rdi + 32 * w). In each
// half: 4 x 4 dword transposes of each group of four rows, a fixed byte
// shuffle within each dword quadruple, and 4 x 4 dword transposes again
// (C4A's transposition). Modifies %rax, %ymm0-ymm5, %ymm15 and its frame.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_transposeP)

Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_transposeP:
        CFI_START
        CFI_DEC_RSP(520)
        movq    $0x0d0905010c080400, %rax
        vmovq   %rax, %xmm15
        movq    $0x0f0b07030e0a0602, %rax
        vpinsrq $1, %rax, %xmm15, %xmm15
        vinserti128 $1, %xmm15, %ymm15, %ymm15
        vmovdqu (%rsi), %xmm0
        vinserti128 $1, 1536(%rsi), %ymm0, %ymm0
        vmovdqu 96(%rsi), %xmm1
        vinserti128 $1, 1632(%rsi), %ymm1, %ymm1
        vmovdqu 192(%rsi), %xmm2
        vinserti128 $1, 1728(%rsi), %ymm2, %ymm2
        vmovdqu 288(%rsi), %xmm3
        vinserti128 $1, 1824(%rsi), %ymm3, %ymm3
        vpshufd $0xb1, %ymm1, %ymm4
        vpshufd $0xb1, %ymm0, %ymm5
        vpblendd $0xaa, %ymm4, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm5, %ymm1
        vpshufd $0xb1, %ymm3, %ymm4
        vpshufd $0xb1, %ymm2, %ymm5
        vpblendd $0xaa, %ymm4, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm5, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm4
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm5
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm4, %ymm0
        vmovdqa %ymm5, %ymm1
        vpshufb %ymm15, %ymm0, %ymm0
        vmovdqu %ymm0, (%rsp)
        vpshufb %ymm15, %ymm1, %ymm1
        vmovdqu %ymm1, 32(%rsp)
        vpshufb %ymm15, %ymm2, %ymm2
        vmovdqu %ymm2, 64(%rsp)
        vpshufb %ymm15, %ymm3, %ymm3
        vmovdqu %ymm3, 96(%rsp)
        vmovdqu 384(%rsi), %xmm0
        vinserti128 $1, 1920(%rsi), %ymm0, %ymm0
        vmovdqu 480(%rsi), %xmm1
        vinserti128 $1, 2016(%rsi), %ymm1, %ymm1
        vmovdqu 576(%rsi), %xmm2
        vinserti128 $1, 2112(%rsi), %ymm2, %ymm2
        vmovdqu 672(%rsi), %xmm3
        vinserti128 $1, 2208(%rsi), %ymm3, %ymm3
        vpshufd $0xb1, %ymm1, %ymm4
        vpshufd $0xb1, %ymm0, %ymm5
        vpblendd $0xaa, %ymm4, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm5, %ymm1
        vpshufd $0xb1, %ymm3, %ymm4
        vpshufd $0xb1, %ymm2, %ymm5
        vpblendd $0xaa, %ymm4, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm5, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm4
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm5
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm4, %ymm0
        vmovdqa %ymm5, %ymm1
        vpshufb %ymm15, %ymm0, %ymm0
        vmovdqu %ymm0, 128(%rsp)
        vpshufb %ymm15, %ymm1, %ymm1
        vmovdqu %ymm1, 160(%rsp)
        vpshufb %ymm15, %ymm2, %ymm2
        vmovdqu %ymm2, 192(%rsp)
        vpshufb %ymm15, %ymm3, %ymm3
        vmovdqu %ymm3, 224(%rsp)
        vmovdqu 768(%rsi), %xmm0
        vinserti128 $1, 2304(%rsi), %ymm0, %ymm0
        vmovdqu 864(%rsi), %xmm1
        vinserti128 $1, 2400(%rsi), %ymm1, %ymm1
        vmovdqu 960(%rsi), %xmm2
        vinserti128 $1, 2496(%rsi), %ymm2, %ymm2
        vmovdqu 1056(%rsi), %xmm3
        vinserti128 $1, 2592(%rsi), %ymm3, %ymm3
        vpshufd $0xb1, %ymm1, %ymm4
        vpshufd $0xb1, %ymm0, %ymm5
        vpblendd $0xaa, %ymm4, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm5, %ymm1
        vpshufd $0xb1, %ymm3, %ymm4
        vpshufd $0xb1, %ymm2, %ymm5
        vpblendd $0xaa, %ymm4, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm5, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm4
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm5
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm4, %ymm0
        vmovdqa %ymm5, %ymm1
        vpshufb %ymm15, %ymm0, %ymm0
        vmovdqu %ymm0, 256(%rsp)
        vpshufb %ymm15, %ymm1, %ymm1
        vmovdqu %ymm1, 288(%rsp)
        vpshufb %ymm15, %ymm2, %ymm2
        vmovdqu %ymm2, 320(%rsp)
        vpshufb %ymm15, %ymm3, %ymm3
        vmovdqu %ymm3, 352(%rsp)
        vmovdqu 1152(%rsi), %xmm0
        vinserti128 $1, 2688(%rsi), %ymm0, %ymm0
        vmovdqu 1248(%rsi), %xmm1
        vinserti128 $1, 2784(%rsi), %ymm1, %ymm1
        vmovdqu 1344(%rsi), %xmm2
        vinserti128 $1, 2880(%rsi), %ymm2, %ymm2
        vmovdqu 1440(%rsi), %xmm3
        vinserti128 $1, 2976(%rsi), %ymm3, %ymm3
        vpshufd $0xb1, %ymm1, %ymm4
        vpshufd $0xb1, %ymm0, %ymm5
        vpblendd $0xaa, %ymm4, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm5, %ymm1
        vpshufd $0xb1, %ymm3, %ymm4
        vpshufd $0xb1, %ymm2, %ymm5
        vpblendd $0xaa, %ymm4, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm5, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm4
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm5
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm4, %ymm0
        vmovdqa %ymm5, %ymm1
        vpshufb %ymm15, %ymm0, %ymm0
        vmovdqu %ymm0, 384(%rsp)
        vpshufb %ymm15, %ymm1, %ymm1
        vmovdqu %ymm1, 416(%rsp)
        vpshufb %ymm15, %ymm2, %ymm2
        vmovdqu %ymm2, 448(%rsp)
        vpshufb %ymm15, %ymm3, %ymm3
        vmovdqu %ymm3, 480(%rsp)
        vmovdqu (%rsp), %ymm0
        vmovdqu 128(%rsp), %ymm1
        vmovdqu 256(%rsp), %ymm2
        vmovdqu 384(%rsp), %ymm3
        vpshufd $0xb1, %ymm1, %ymm4
        vpshufd $0xb1, %ymm0, %ymm5
        vpblendd $0xaa, %ymm4, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm5, %ymm1
        vpshufd $0xb1, %ymm3, %ymm4
        vpshufd $0xb1, %ymm2, %ymm5
        vpblendd $0xaa, %ymm4, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm5, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm4
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm5
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm4, %ymm0
        vmovdqa %ymm5, %ymm1
        vmovdqu %ymm0, (%rdi)
        vmovdqu %ymm1, 32(%rdi)
        vmovdqu %ymm2, 64(%rdi)
        vmovdqu %ymm3, 96(%rdi)
        vmovdqu 32(%rsp), %ymm0
        vmovdqu 160(%rsp), %ymm1
        vmovdqu 288(%rsp), %ymm2
        vmovdqu 416(%rsp), %ymm3
        vpshufd $0xb1, %ymm1, %ymm4
        vpshufd $0xb1, %ymm0, %ymm5
        vpblendd $0xaa, %ymm4, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm5, %ymm1
        vpshufd $0xb1, %ymm3, %ymm4
        vpshufd $0xb1, %ymm2, %ymm5
        vpblendd $0xaa, %ymm4, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm5, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm4
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm5
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm4, %ymm0
        vmovdqa %ymm5, %ymm1
        vmovdqu %ymm0, 128(%rdi)
        vmovdqu %ymm1, 160(%rdi)
        vmovdqu %ymm2, 192(%rdi)
        vmovdqu %ymm3, 224(%rdi)
        vmovdqu 64(%rsp), %ymm0
        vmovdqu 192(%rsp), %ymm1
        vmovdqu 320(%rsp), %ymm2
        vmovdqu 448(%rsp), %ymm3
        vpshufd $0xb1, %ymm1, %ymm4
        vpshufd $0xb1, %ymm0, %ymm5
        vpblendd $0xaa, %ymm4, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm5, %ymm1
        vpshufd $0xb1, %ymm3, %ymm4
        vpshufd $0xb1, %ymm2, %ymm5
        vpblendd $0xaa, %ymm4, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm5, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm4
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm5
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm4, %ymm0
        vmovdqa %ymm5, %ymm1
        vmovdqu %ymm0, 256(%rdi)
        vmovdqu %ymm1, 288(%rdi)
        vmovdqu %ymm2, 320(%rdi)
        vmovdqu %ymm3, 352(%rdi)
        vmovdqu 96(%rsp), %ymm0
        vmovdqu 224(%rsp), %ymm1
        vmovdqu 352(%rsp), %ymm2
        vmovdqu 480(%rsp), %ymm3
        vpshufd $0xb1, %ymm1, %ymm4
        vpshufd $0xb1, %ymm0, %ymm5
        vpblendd $0xaa, %ymm4, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm5, %ymm1
        vpshufd $0xb1, %ymm3, %ymm4
        vpshufd $0xb1, %ymm2, %ymm5
        vpblendd $0xaa, %ymm4, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm5, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm4
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm5
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm4, %ymm0
        vmovdqa %ymm5, %ymm1
        vmovdqu %ymm0, 384(%rdi)
        vmovdqu %ymm1, 416(%rdi)
        vmovdqu %ymm2, 448(%rdi)
        vmovdqu %ymm3, 480(%rdi)
        CFI_INC_RSP(520)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_transposeP)

// ****************************************************************************
// Local routine: 32 lookups. Arguments: %rdi = output (the entry of digit j
// at %rdi + 96 * j), %rsi = the byte planes, %rdx = the 32 digit bytes (index
// in bits 0..4). Six blocks of 16 planes (unrolled): the selected bytes
// (selrows), then a transposition (transposeS) to bytes 16 k .. 16 k + 15 of
// the entries.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_select)

Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_select:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_DEC_RSP(520)
        movq    %rdi, %rbx
        movq    %rsi, %rbp
// The controls: %ymm8 for digits 0..15, %ymm9 for digits 16..31
        movl    $0x1f1f1f1f, %eax
        vmovd   %eax, %xmm10
        vpbroadcastd %xmm10, %ymm10
        movl    $0x10101010, %eax
        vmovd   %eax, %xmm11
        vpbroadcastd %xmm11, %xmm11
        vpxor   %xmm12, %xmm12, %xmm12
        vinserti128 $1, %xmm11, %ymm12, %ymm11
        movl    $0x70707070, %eax
        vmovd   %eax, %xmm12
        vpbroadcastd %xmm12, %ymm12
        vmovdqu (%rdx), %xmm8
        vinserti128 $1, %xmm8, %ymm8, %ymm8
        vpand   %ymm10, %ymm8, %ymm8
        vpxor   %ymm11, %ymm8, %ymm8
        vpaddb  %ymm12, %ymm8, %ymm8
        vmovdqu 16(%rdx), %xmm9
        vinserti128 $1, %xmm9, %ymm9, %ymm9
        vpand   %ymm10, %ymm9, %ymm9
        vpxor   %ymm11, %ymm9, %ymm9
        vpaddb  %ymm12, %ymm9, %ymm9
// Block 0: planes 0..15, bytes 0..15 of the entries
        movq    %rsp, %rdi
        leaq    (%rbp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_selrows)
        movq    %rsp, %rsi
        leaq    (%rbx), %rdi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_transposeS)
// Block 1: planes 16..31, bytes 16..31 of the entries
        movq    %rsp, %rdi
        leaq    512(%rbp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_selrows)
        movq    %rsp, %rsi
        leaq    16(%rbx), %rdi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_transposeS)
// Block 2: planes 32..47, bytes 32..47 of the entries
        movq    %rsp, %rdi
        leaq    1024(%rbp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_selrows)
        movq    %rsp, %rsi
        leaq    32(%rbx), %rdi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_transposeS)
// Block 3: planes 48..63, bytes 48..63 of the entries
        movq    %rsp, %rdi
        leaq    1536(%rbp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_selrows)
        movq    %rsp, %rsi
        leaq    48(%rbx), %rdi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_transposeS)
// Block 4: planes 64..79, bytes 64..79 of the entries
        movq    %rsp, %rdi
        leaq    2048(%rbp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_selrows)
        movq    %rsp, %rsi
        leaq    64(%rbx), %rdi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_transposeS)
// Block 5: planes 80..95, bytes 80..95 of the entries
        movq    %rsp, %rdi
        leaq    2560(%rbp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_selrows)
        movq    %rsp, %rsi
        leaq    80(%rbx), %rdi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_transposeS)
        vzeroupper
        CFI_INC_RSP(520)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_select)

// ****************************************************************************
// Local routine: the selected bytes of 16 planes. Arguments: %rdi = output
// (16 rows of 32 bytes), %rsi = the 16 planes (32 bytes each), %ymm8 and %ymm9
// = the controls of digits 0..15 and 16..31: for a digit with index t,
// byte j of the low lane is (t XOR 0) + 0x70 and of the high lane (t XOR
// 16) + 0x70, so vpshufb gives byte t of the low group (entries 0..15) in
// the low lane if t < 16 and byte t - 16 of the high group in the high lane
// if t >= 16, and zero otherwise. The two lanes are combined by XOR: row
// r = [the bytes of digits 0..15 | of digits 16..31] of plane r.
// Modifies %ymm0-ymm3.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_selrows)

Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_selrows:
        CFI_START
        vmovdqu (%rsi), %ymm0
        vpshufb %ymm8, %ymm0, %ymm1
        vpshufb %ymm9, %ymm0, %ymm0
        vperm2i128 $0x20, %ymm0, %ymm1, %ymm2
        vperm2i128 $0x31, %ymm0, %ymm1, %ymm3
        vpxor   %ymm3, %ymm2, %ymm2
        vmovdqu %ymm2, (%rdi)
        vmovdqu 32(%rsi), %ymm0
        vpshufb %ymm8, %ymm0, %ymm1
        vpshufb %ymm9, %ymm0, %ymm0
        vperm2i128 $0x20, %ymm0, %ymm1, %ymm2
        vperm2i128 $0x31, %ymm0, %ymm1, %ymm3
        vpxor   %ymm3, %ymm2, %ymm2
        vmovdqu %ymm2, 32(%rdi)
        vmovdqu 64(%rsi), %ymm0
        vpshufb %ymm8, %ymm0, %ymm1
        vpshufb %ymm9, %ymm0, %ymm0
        vperm2i128 $0x20, %ymm0, %ymm1, %ymm2
        vperm2i128 $0x31, %ymm0, %ymm1, %ymm3
        vpxor   %ymm3, %ymm2, %ymm2
        vmovdqu %ymm2, 64(%rdi)
        vmovdqu 96(%rsi), %ymm0
        vpshufb %ymm8, %ymm0, %ymm1
        vpshufb %ymm9, %ymm0, %ymm0
        vperm2i128 $0x20, %ymm0, %ymm1, %ymm2
        vperm2i128 $0x31, %ymm0, %ymm1, %ymm3
        vpxor   %ymm3, %ymm2, %ymm2
        vmovdqu %ymm2, 96(%rdi)
        vmovdqu 128(%rsi), %ymm0
        vpshufb %ymm8, %ymm0, %ymm1
        vpshufb %ymm9, %ymm0, %ymm0
        vperm2i128 $0x20, %ymm0, %ymm1, %ymm2
        vperm2i128 $0x31, %ymm0, %ymm1, %ymm3
        vpxor   %ymm3, %ymm2, %ymm2
        vmovdqu %ymm2, 128(%rdi)
        vmovdqu 160(%rsi), %ymm0
        vpshufb %ymm8, %ymm0, %ymm1
        vpshufb %ymm9, %ymm0, %ymm0
        vperm2i128 $0x20, %ymm0, %ymm1, %ymm2
        vperm2i128 $0x31, %ymm0, %ymm1, %ymm3
        vpxor   %ymm3, %ymm2, %ymm2
        vmovdqu %ymm2, 160(%rdi)
        vmovdqu 192(%rsi), %ymm0
        vpshufb %ymm8, %ymm0, %ymm1
        vpshufb %ymm9, %ymm0, %ymm0
        vperm2i128 $0x20, %ymm0, %ymm1, %ymm2
        vperm2i128 $0x31, %ymm0, %ymm1, %ymm3
        vpxor   %ymm3, %ymm2, %ymm2
        vmovdqu %ymm2, 192(%rdi)
        vmovdqu 224(%rsi), %ymm0
        vpshufb %ymm8, %ymm0, %ymm1
        vpshufb %ymm9, %ymm0, %ymm0
        vperm2i128 $0x20, %ymm0, %ymm1, %ymm2
        vperm2i128 $0x31, %ymm0, %ymm1, %ymm3
        vpxor   %ymm3, %ymm2, %ymm2
        vmovdqu %ymm2, 224(%rdi)
        vmovdqu 256(%rsi), %ymm0
        vpshufb %ymm8, %ymm0, %ymm1
        vpshufb %ymm9, %ymm0, %ymm0
        vperm2i128 $0x20, %ymm0, %ymm1, %ymm2
        vperm2i128 $0x31, %ymm0, %ymm1, %ymm3
        vpxor   %ymm3, %ymm2, %ymm2
        vmovdqu %ymm2, 256(%rdi)
        vmovdqu 288(%rsi), %ymm0
        vpshufb %ymm8, %ymm0, %ymm1
        vpshufb %ymm9, %ymm0, %ymm0
        vperm2i128 $0x20, %ymm0, %ymm1, %ymm2
        vperm2i128 $0x31, %ymm0, %ymm1, %ymm3
        vpxor   %ymm3, %ymm2, %ymm2
        vmovdqu %ymm2, 288(%rdi)
        vmovdqu 320(%rsi), %ymm0
        vpshufb %ymm8, %ymm0, %ymm1
        vpshufb %ymm9, %ymm0, %ymm0
        vperm2i128 $0x20, %ymm0, %ymm1, %ymm2
        vperm2i128 $0x31, %ymm0, %ymm1, %ymm3
        vpxor   %ymm3, %ymm2, %ymm2
        vmovdqu %ymm2, 320(%rdi)
        vmovdqu 352(%rsi), %ymm0
        vpshufb %ymm8, %ymm0, %ymm1
        vpshufb %ymm9, %ymm0, %ymm0
        vperm2i128 $0x20, %ymm0, %ymm1, %ymm2
        vperm2i128 $0x31, %ymm0, %ymm1, %ymm3
        vpxor   %ymm3, %ymm2, %ymm2
        vmovdqu %ymm2, 352(%rdi)
        vmovdqu 384(%rsi), %ymm0
        vpshufb %ymm8, %ymm0, %ymm1
        vpshufb %ymm9, %ymm0, %ymm0
        vperm2i128 $0x20, %ymm0, %ymm1, %ymm2
        vperm2i128 $0x31, %ymm0, %ymm1, %ymm3
        vpxor   %ymm3, %ymm2, %ymm2
        vmovdqu %ymm2, 384(%rdi)
        vmovdqu 416(%rsi), %ymm0
        vpshufb %ymm8, %ymm0, %ymm1
        vpshufb %ymm9, %ymm0, %ymm0
        vperm2i128 $0x20, %ymm0, %ymm1, %ymm2
        vperm2i128 $0x31, %ymm0, %ymm1, %ymm3
        vpxor   %ymm3, %ymm2, %ymm2
        vmovdqu %ymm2, 416(%rdi)
        vmovdqu 448(%rsi), %ymm0
        vpshufb %ymm8, %ymm0, %ymm1
        vpshufb %ymm9, %ymm0, %ymm0
        vperm2i128 $0x20, %ymm0, %ymm1, %ymm2
        vperm2i128 $0x31, %ymm0, %ymm1, %ymm3
        vpxor   %ymm3, %ymm2, %ymm2
        vmovdqu %ymm2, 448(%rdi)
        vmovdqu 480(%rsi), %ymm0
        vpshufb %ymm8, %ymm0, %ymm1
        vpshufb %ymm9, %ymm0, %ymm0
        vperm2i128 $0x20, %ymm0, %ymm1, %ymm2
        vperm2i128 $0x31, %ymm0, %ymm1, %ymm3
        vpxor   %ymm3, %ymm2, %ymm2
        vmovdqu %ymm2, 480(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_selrows)

// ****************************************************************************
// Local routine: byte transposition for the lookups. Arguments: %rsi = 16
// rows of 32 bytes (row r at %rsi + 32 * r), %rdi = output: the low half of
// column w at %rdi + 96 * w and the high half at %rdi + 96 * w + 1536. As
// for transposeP. Modifies %rax, %ymm0-ymm5, %ymm15 and its frame.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_transposeS)

Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_transposeS:
        CFI_START
        CFI_DEC_RSP(520)
        movq    $0x0d0905010c080400, %rax
        vmovq   %rax, %xmm15
        movq    $0x0f0b07030e0a0602, %rax
        vpinsrq $1, %rax, %xmm15, %xmm15
        vinserti128 $1, %xmm15, %ymm15, %ymm15
        vmovdqu (%rsi), %ymm0
        vmovdqu 32(%rsi), %ymm1
        vmovdqu 64(%rsi), %ymm2
        vmovdqu 96(%rsi), %ymm3
        vpshufd $0xb1, %ymm1, %ymm4
        vpshufd $0xb1, %ymm0, %ymm5
        vpblendd $0xaa, %ymm4, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm5, %ymm1
        vpshufd $0xb1, %ymm3, %ymm4
        vpshufd $0xb1, %ymm2, %ymm5
        vpblendd $0xaa, %ymm4, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm5, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm4
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm5
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm4, %ymm0
        vmovdqa %ymm5, %ymm1
        vpshufb %ymm15, %ymm0, %ymm0
        vmovdqu %ymm0, (%rsp)
        vpshufb %ymm15, %ymm1, %ymm1
        vmovdqu %ymm1, 32(%rsp)
        vpshufb %ymm15, %ymm2, %ymm2
        vmovdqu %ymm2, 64(%rsp)
        vpshufb %ymm15, %ymm3, %ymm3
        vmovdqu %ymm3, 96(%rsp)
        vmovdqu 128(%rsi), %ymm0
        vmovdqu 160(%rsi), %ymm1
        vmovdqu 192(%rsi), %ymm2
        vmovdqu 224(%rsi), %ymm3
        vpshufd $0xb1, %ymm1, %ymm4
        vpshufd $0xb1, %ymm0, %ymm5
        vpblendd $0xaa, %ymm4, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm5, %ymm1
        vpshufd $0xb1, %ymm3, %ymm4
        vpshufd $0xb1, %ymm2, %ymm5
        vpblendd $0xaa, %ymm4, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm5, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm4
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm5
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm4, %ymm0
        vmovdqa %ymm5, %ymm1
        vpshufb %ymm15, %ymm0, %ymm0
        vmovdqu %ymm0, 128(%rsp)
        vpshufb %ymm15, %ymm1, %ymm1
        vmovdqu %ymm1, 160(%rsp)
        vpshufb %ymm15, %ymm2, %ymm2
        vmovdqu %ymm2, 192(%rsp)
        vpshufb %ymm15, %ymm3, %ymm3
        vmovdqu %ymm3, 224(%rsp)
        vmovdqu 256(%rsi), %ymm0
        vmovdqu 288(%rsi), %ymm1
        vmovdqu 320(%rsi), %ymm2
        vmovdqu 352(%rsi), %ymm3
        vpshufd $0xb1, %ymm1, %ymm4
        vpshufd $0xb1, %ymm0, %ymm5
        vpblendd $0xaa, %ymm4, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm5, %ymm1
        vpshufd $0xb1, %ymm3, %ymm4
        vpshufd $0xb1, %ymm2, %ymm5
        vpblendd $0xaa, %ymm4, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm5, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm4
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm5
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm4, %ymm0
        vmovdqa %ymm5, %ymm1
        vpshufb %ymm15, %ymm0, %ymm0
        vmovdqu %ymm0, 256(%rsp)
        vpshufb %ymm15, %ymm1, %ymm1
        vmovdqu %ymm1, 288(%rsp)
        vpshufb %ymm15, %ymm2, %ymm2
        vmovdqu %ymm2, 320(%rsp)
        vpshufb %ymm15, %ymm3, %ymm3
        vmovdqu %ymm3, 352(%rsp)
        vmovdqu 384(%rsi), %ymm0
        vmovdqu 416(%rsi), %ymm1
        vmovdqu 448(%rsi), %ymm2
        vmovdqu 480(%rsi), %ymm3
        vpshufd $0xb1, %ymm1, %ymm4
        vpshufd $0xb1, %ymm0, %ymm5
        vpblendd $0xaa, %ymm4, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm5, %ymm1
        vpshufd $0xb1, %ymm3, %ymm4
        vpshufd $0xb1, %ymm2, %ymm5
        vpblendd $0xaa, %ymm4, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm5, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm4
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm5
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm4, %ymm0
        vmovdqa %ymm5, %ymm1
        vpshufb %ymm15, %ymm0, %ymm0
        vmovdqu %ymm0, 384(%rsp)
        vpshufb %ymm15, %ymm1, %ymm1
        vmovdqu %ymm1, 416(%rsp)
        vpshufb %ymm15, %ymm2, %ymm2
        vmovdqu %ymm2, 448(%rsp)
        vpshufb %ymm15, %ymm3, %ymm3
        vmovdqu %ymm3, 480(%rsp)
        vmovdqu (%rsp), %ymm0
        vmovdqu 128(%rsp), %ymm1
        vmovdqu 256(%rsp), %ymm2
        vmovdqu 384(%rsp), %ymm3
        vpshufd $0xb1, %ymm1, %ymm4
        vpshufd $0xb1, %ymm0, %ymm5
        vpblendd $0xaa, %ymm4, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm5, %ymm1
        vpshufd $0xb1, %ymm3, %ymm4
        vpshufd $0xb1, %ymm2, %ymm5
        vpblendd $0xaa, %ymm4, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm5, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm4
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm5
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm4, %ymm0
        vmovdqa %ymm5, %ymm1
        vmovdqu %xmm0, (%rdi)
        vextracti128 $1, %ymm0, 1536(%rdi)
        vmovdqu %xmm1, 96(%rdi)
        vextracti128 $1, %ymm1, 1632(%rdi)
        vmovdqu %xmm2, 192(%rdi)
        vextracti128 $1, %ymm2, 1728(%rdi)
        vmovdqu %xmm3, 288(%rdi)
        vextracti128 $1, %ymm3, 1824(%rdi)
        vmovdqu 32(%rsp), %ymm0
        vmovdqu 160(%rsp), %ymm1
        vmovdqu 288(%rsp), %ymm2
        vmovdqu 416(%rsp), %ymm3
        vpshufd $0xb1, %ymm1, %ymm4
        vpshufd $0xb1, %ymm0, %ymm5
        vpblendd $0xaa, %ymm4, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm5, %ymm1
        vpshufd $0xb1, %ymm3, %ymm4
        vpshufd $0xb1, %ymm2, %ymm5
        vpblendd $0xaa, %ymm4, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm5, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm4
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm5
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm4, %ymm0
        vmovdqa %ymm5, %ymm1
        vmovdqu %xmm0, 384(%rdi)
        vextracti128 $1, %ymm0, 1920(%rdi)
        vmovdqu %xmm1, 480(%rdi)
        vextracti128 $1, %ymm1, 2016(%rdi)
        vmovdqu %xmm2, 576(%rdi)
        vextracti128 $1, %ymm2, 2112(%rdi)
        vmovdqu %xmm3, 672(%rdi)
        vextracti128 $1, %ymm3, 2208(%rdi)
        vmovdqu 64(%rsp), %ymm0
        vmovdqu 192(%rsp), %ymm1
        vmovdqu 320(%rsp), %ymm2
        vmovdqu 448(%rsp), %ymm3
        vpshufd $0xb1, %ymm1, %ymm4
        vpshufd $0xb1, %ymm0, %ymm5
        vpblendd $0xaa, %ymm4, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm5, %ymm1
        vpshufd $0xb1, %ymm3, %ymm4
        vpshufd $0xb1, %ymm2, %ymm5
        vpblendd $0xaa, %ymm4, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm5, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm4
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm5
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm4, %ymm0
        vmovdqa %ymm5, %ymm1
        vmovdqu %xmm0, 768(%rdi)
        vextracti128 $1, %ymm0, 2304(%rdi)
        vmovdqu %xmm1, 864(%rdi)
        vextracti128 $1, %ymm1, 2400(%rdi)
        vmovdqu %xmm2, 960(%rdi)
        vextracti128 $1, %ymm2, 2496(%rdi)
        vmovdqu %xmm3, 1056(%rdi)
        vextracti128 $1, %ymm3, 2592(%rdi)
        vmovdqu 96(%rsp), %ymm0
        vmovdqu 224(%rsp), %ymm1
        vmovdqu 352(%rsp), %ymm2
        vmovdqu 480(%rsp), %ymm3
        vpshufd $0xb1, %ymm1, %ymm4
        vpshufd $0xb1, %ymm0, %ymm5
        vpblendd $0xaa, %ymm4, %ymm0, %ymm0
        vpblendd $0xaa, %ymm1, %ymm5, %ymm1
        vpshufd $0xb1, %ymm3, %ymm4
        vpshufd $0xb1, %ymm2, %ymm5
        vpblendd $0xaa, %ymm4, %ymm2, %ymm2
        vpblendd $0xaa, %ymm3, %ymm5, %ymm3
        vpunpcklqdq %ymm2, %ymm0, %ymm4
        vpunpckhqdq %ymm2, %ymm0, %ymm2
        vpunpcklqdq %ymm3, %ymm1, %ymm5
        vpunpckhqdq %ymm3, %ymm1, %ymm3
        vmovdqa %ymm4, %ymm0
        vmovdqa %ymm5, %ymm1
        vmovdqu %xmm0, 1152(%rdi)
        vextracti128 $1, %ymm0, 2688(%rdi)
        vmovdqu %xmm1, 1248(%rdi)
        vextracti128 $1, %ymm1, 2784(%rdi)
        vmovdqu %xmm2, 1344(%rdi)
        vextracti128 $1, %ymm2, 2880(%rdi)
        vmovdqu %xmm3, 1440(%rdi)
        vextracti128 $1, %ymm3, 2976(%rdi)
        CFI_INC_RSP(520)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_transposeS)

// ****************************************************************************
// Local routine: the start of the chain. Arguments: %rdi = the state
// (X, N, Z, L, G), %rsi = the entry (X, 2Y), %rdx = the scale F. X, N := the
// entry, Z := 1, L := 3 (X - F^2) (X + F^2), G := -N^2.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_start)

Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_start:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_DEC_RSP(192)
        movq    %rdi, %rbx
        movq    %rsi, %rbp
        movq    %rdx, %r12
        movq    (%rbp), %rax
        movq    %rax, (%rbx)
        movq    8(%rbp), %rax
        movq    %rax, 8(%rbx)
        movq    16(%rbp), %rax
        movq    %rax, 16(%rbx)
        movq    24(%rbp), %rax
        movq    %rax, 24(%rbx)
        movq    32(%rbp), %rax
        movq    %rax, 32(%rbx)
        movq    40(%rbp), %rax
        movq    %rax, 40(%rbx)
        movq    48(%rbp), %rax
        movq    %rax, 48(%rbx)
        movq    56(%rbp), %rax
        movq    %rax, 56(%rbx)
        movq    64(%rbp), %rax
        movq    %rax, 64(%rbx)
        movq    72(%rbp), %rax
        movq    %rax, 72(%rbx)
        movq    80(%rbp), %rax
        movq    %rax, 80(%rbx)
        movq    88(%rbp), %rax
        movq    %rax, 88(%rbx)
        movq    $1,  96(%rbx)
        movq    $0,  104(%rbx)
        movq    $0,  112(%rbx)
        movq    $0,  120(%rbx)
        movq    $0,  128(%rbx)
        movq    $0,  136(%rbx)
// ssf = sqr(Fs)
        leaq    (%rsp), %rdi
        leaq    (%r12), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr)
// ssa = sub(xe, ssf)
        leaq    48(%rsp), %rdi
        leaq    (%rbx), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// ssb = add(xe, ssf)
        leaq    96(%rsp), %rdi
        leaq    (%rbx), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_add)
// sst = mul(ssa, ssb)
        leaq    (%rsp), %rdi
        leaq    48(%rsp), %rsi
        leaq    96(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// ssL = triple(sst)
        leaq    144(%rbx), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_triple)
// ssG = negsqr(ne)
        leaq    192(%rbx), %rdi
        leaq    48(%rbx), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_negsqr)
        CFI_INC_RSP(192)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_start)

// ****************************************************************************
// Local routine: the windows of one batch. Arguments: %rdi = the state, %rsi =
// the 32 entries looked up (entry j at %rsi + 96 * j), %rdx = their 32 digit
// bytes, %rcx = the number of windows c (31 or 32). For j = c - 1 down to 0:
// window j, with the entry negated iff (digit byte j >= 128) XOR (j odd)
// (each doubling and addition negates the accumulator, and the windows of a
// batch have the parity of their position in the scalar).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_windows)

Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_windows:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_DEC_RSP(8)
        movq    %rdi, %rbx
        movq    %rsi, %rbp
        movq    %rdx, %r12
        movq    %rcx, %r13
Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_windows_loop:
        subq    $1, %r13
        movzbl (%r12,%r13), %eax
        shrl    $7, %eax
        movl    %r13d, %edx
        andl    $1, %edx
        xorl    %eax, %edx
        negq    %rdx
        leaq    (%r13,%r13,2), %rsi
        shlq    $5, %rsi
        addq    %rbp, %rsi
        movq    %rbx, %rdi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_window)
        testq   %r13, %r13
        jnz     Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_windows_loop
        CFI_INC_RSP(8)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_windows)

// ****************************************************************************
// Local routine: one window. Arguments: %rdi = the state, %rsi = the entry
// looked up (X, 2Y), %rdx = 0 or -1 (negate the entry). Five doublings with
// the tangent, a doubling, the entry's 2Y negated mod p_384 (optneg) if
// %rdx = -1, and the mixed addition.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_window)

Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_window:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_DEC_RSP(48)
        movq    %rdi, %rbx
        movq    %rsi, %rbp
        movq    %rdx, %r12
        movq    %rbx, %rdi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_dbltan)
        movq    %rbx, %rdi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_dbltan)
        movq    %rbx, %rdi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_dbltan)
        movq    %rbx, %rdi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_dbltan)
        movq    %rbx, %rdi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_dbltan)
        movq    %rbx, %rdi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_dbl)
// ne = optneg(%rdx, 2Y): the entry's 2Y, negated if %rdx is nonzero
        leaq    (%rsp), %rdi
        movq    %r12, %rsi
        leaq    48(%rbp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_optneg)
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        movq    %rsp, %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_madd)
        CFI_INC_RSP(48)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_window)

// ****************************************************************************
// Local routine: a doubling with the tangent. Argument: %rdi = the state
// (X, N, Z, L, G), updated to the state of -2 times the point: v = X G,
// X := L^2 + 2 v, D = X + v (not reduced), Z := Z N, N := G^2 + 2 L D,
// L := L N + D^2, G := -N^2.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_dbltan)

Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_dbltan:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_DEC_RSP(96)
        movq    %rdi, %rbx
// dv = mul(X, G)
        leaq    (%rsp), %rdi
        leaq    (%rbx), %rsi
        leaq    192(%rbx), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// dX = sqrplus(L, dv)
        leaq    (%rbx), %rdi
        leaq    144(%rbx), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqrplus)
// dD = lazyadd(dX, dv)
        leaq    48(%rsp), %rdi
        leaq    (%rbx), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_lazyadd)
// dZ = mul(Z, N)
        leaq    96(%rbx), %rdi
        leaq    96(%rbx), %rsi
        leaq    48(%rbx), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// dN = sqr2dot(G, L, dD)
        leaq    48(%rbx), %rdi
        leaq    192(%rbx), %rsi
        leaq    144(%rbx), %rdx
        leaq    48(%rsp), %rcx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr2dot)
// dL = dotsq(L, dN, dD)
        leaq    144(%rbx), %rdi
        leaq    144(%rbx), %rsi
        leaq    48(%rbx), %rdx
        leaq    48(%rsp), %rcx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_dotsq)
// dG = negsqr(dN)
        leaq    192(%rbx), %rdi
        leaq    48(%rbx), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_negsqr)
        CFI_INC_RSP(96)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_dbltan)

// ****************************************************************************
// Local routine: a doubling without the tangent (before an addition).
// Argument: %rdi = the state; X, N, Z updated as in dbltan, L and G not.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_dbl)

Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_dbl:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_DEC_RSP(96)
        movq    %rdi, %rbx
// dv = mul(X, G)
        leaq    (%rsp), %rdi
        leaq    (%rbx), %rsi
        leaq    192(%rbx), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// dX = sqrplus(L, dv)
        leaq    (%rbx), %rdi
        leaq    144(%rbx), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqrplus)
// dD = lazyadd(dX, dv)
        leaq    48(%rsp), %rdi
        leaq    (%rbx), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_lazyadd)
// dZ = mul(Z, N)
        leaq    96(%rbx), %rdi
        leaq    96(%rbx), %rsi
        leaq    48(%rbx), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// dN = sqr2dot(G, L, dD)
        leaq    48(%rbx), %rdi
        leaq    192(%rbx), %rsi
        leaq    144(%rbx), %rdx
        leaq    48(%rsp), %rcx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr2dot)
        CFI_INC_RSP(96)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_dbl)

// ****************************************************************************
// Local routine: the mixed addition with the tangent. Arguments: %rdi = the
// state (X, N, Z) (L, G are outputs only), %rsi = the X of the entry, %rdx =
// its 2Y. The state becomes that of -(R + T) for R the state point and T
// the entry point, with L and G: zz = Z^2, h = x zz - X, zzz = Z zz, r =
// n zzz - N, R = r / 2, hh = h^2, V = X hh, J = h hh, X := R^2 - 2 V - J,
// w = X - V, vv = w - J, Z := Z h, N := r w + N J, L := w vv + R N,
// G := -N^2.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_madd)

Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_madd:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_DEC_RSP(336)
        movq    %rdi, %rbx
        movq    %rsi, %rbp
        movq    %rdx, %r12
// mzz = sqr(Z)
        leaq    (%rsp), %rdi
        leaq    96(%rbx), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr)
// mt1 = mul(xe, mzz)
        leaq    48(%rsp), %rdi
        leaq    (%rbp), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// mh = sub(mt1, X)
        leaq    96(%rsp), %rdi
        leaq    48(%rsp), %rsi
        leaq    (%rbx), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// mzzz = mul(Z, mzz)
        leaq    48(%rsp), %rdi
        leaq    96(%rbx), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// mhh = sqr(mh)
        leaq    (%rsp), %rdi
        leaq    96(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr)
// mt2 = mul(ne, mzzz)
        leaq    144(%rsp), %rdi
        leaq    (%r12), %rsi
        leaq    48(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// mr = sub(mt2, N)
        leaq    48(%rsp), %rdi
        leaq    144(%rsp), %rsi
        leaq    48(%rbx), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// mR = half(mr)
        leaq    144(%rsp), %rdi
        leaq    48(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_half)
// mV = mul(X, mhh)
        leaq    192(%rsp), %rdi
        leaq    (%rbx), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// mJ = mul(mh, mhh)
        leaq    240(%rsp), %rdi
        leaq    96(%rsp), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// mt3 = sqr(mR)
        leaq    (%rsp), %rdi
        leaq    144(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr)
// mX1 = sub(mt3, mV)
        leaq    288(%rsp), %rdi
        leaq    (%rsp), %rsi
        leaq    192(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// mX2 = sub(mX1, mV)
        leaq    (%rsp), %rdi
        leaq    288(%rsp), %rsi
        leaq    192(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// mX = sub(mX2, mJ)
        leaq    (%rbx), %rdi
        leaq    (%rsp), %rsi
        leaq    240(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// mw = sub(mX, mV)
        leaq    (%rsp), %rdi
        leaq    (%rbx), %rsi
        leaq    192(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// mvv = sub(mw, mJ)
        leaq    192(%rsp), %rdi
        leaq    (%rsp), %rsi
        leaq    240(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)
// mZ = mul(Z, mh)
        leaq    96(%rbx), %rdi
        leaq    96(%rbx), %rsi
        leaq    96(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// mN = dot(mr, mw, N, mJ)
        leaq    48(%rbx), %rdi
        leaq    48(%rsp), %rsi
        leaq    (%rsp), %rdx
        leaq    48(%rbx), %rcx
        leaq    240(%rsp), %r8
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_dot)
// mL = dot(mw, mvv, mR, mN)
        leaq    144(%rbx), %rdi
        leaq    (%rsp), %rsi
        leaq    192(%rsp), %rdx
        leaq    144(%rsp), %rcx
        leaq    48(%rbx), %r8
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_dot)
// mG = negsqr(mN)
        leaq    192(%rbx), %rdi
        leaq    48(%rbx), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_negsqr)
        CFI_INC_RSP(336)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_madd)

// ****************************************************************************
// Local routine: the end. Arguments: %rdi = res, %rsi = the state, %rdx = F,
// %rcx = NEGM. res := (X, Y, Z F) with Y = N / 2, negated if NEGM = 0.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_end)

Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_end:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_DEC_RSP(56)
        movq    %rdi, %rbx
        movq    %rsi, %rbp
        movq    %rdx, %r12
        movq    %rcx, %r13
// zo = mul(Z, F): res.z
        leaq    96(%rbx), %rdi
        leaq    96(%rbp), %rsi
        leaq    (%r12), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)
// t = half(N)
        leaq    (%rsp), %rdi
        leaq    48(%rbp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_half)
// yo = optneg(t): res.y = -t if NEGM = 0, else t
        leaq    48(%rbx), %rdi
        movq    %r13, %rsi
        notq    %rsi
        movq    %rsp, %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_optneg)
// res.x = X
        movq    (%rbp), %rax
        movq    %rax, (%rbx)
        movq    8(%rbp), %rax
        movq    %rax, 8(%rbx)
        movq    16(%rbp), %rax
        movq    %rax, 16(%rbx)
        movq    24(%rbp), %rax
        movq    %rax, 24(%rbx)
        movq    32(%rbp), %rax
        movq    %rax, 32(%rbx)
        movq    40(%rbp), %rax
        movq    %rax, 40(%rbx)
        CFI_INC_RSP(56)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_end)

// ****************************************************************************
// Local copy of bignum_mul_p384
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)

Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(48)
        movq    %rdx, %rcx
        movq    (%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %r8, %r9
        movq    %r8, (%rsp)
        mulxq   8(%rsi), %rbx, %r10
        adcxq   %rbx, %r9
        mulxq   16(%rsi), %rbx, %r11
        adcxq   %rbx, %r10
        mulxq   24(%rsi), %rbx, %r12
        adcxq   %rbx, %r11
        mulxq   32(%rsi), %rbx, %r13
        adcxq   %rbx, %r12
        mulxq   40(%rsi), %rbx, %r8
        adcxq   %rbx, %r13
        adcxq   %rbp, %r8
        movq    8(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        movq    %r9, 8(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   40(%rsi), %rax, %r9
        adcxq   %rax, %r8
        adoxq   %rbp, %r9
        adcxq   %rbp, %r9
        movq    16(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        movq    %r10, 16(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   40(%rsi), %rax, %r10
        adcxq   %rax, %r9
        adoxq   %rbp, %r10
        adcxq   %rbp, %r10
        movq    24(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        movq    %r11, 24(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   40(%rsi), %rax, %r11
        adcxq   %rax, %r10
        adoxq   %rbp, %r11
        adcxq   %rbp, %r11
        movq    32(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movq    %r12, 32(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   40(%rsi), %rax, %r12
        adcxq   %rax, %r11
        adoxq   %rbp, %r12
        adcxq   %rbp, %r12
        movq    40(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        movq    %r13, 40(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   40(%rsi), %rax, %r13
        adcxq   %rax, %r12
        adoxq   %rbp, %r13
        adcxq   %rbp, %r13
        movq    24(%rsp), %rbx
        movq    32(%rsp), %rcx
        movq    40(%rsp), %rdx
        xorl    %ebp, %ebp
        movl    $1, %esi
        movq    %rbp, %r14
        addq    %r11, %rbx
        adcq    %r12, %rcx
        adcq    %r13, %rdx
        adcq    %r12, %r8
        adcq    %r13, %r9
        adcq    $0, %r14
        movq    %r11, %rax
        shldq   $32, %r13, %rbp
        shldq   $32, %r12, %r13
        shldq   $32, %r11, %r12
        shlq    $32, %rax
        subq    %rax, %rbx
        sbbq    %r12, %rax
        sbbq    %r13, %r12
        sbbq    %rbp, %r13
        sbbq    $0, %rbp
        addq    %r11, %r12
        adcq    %rsi, %r13
        adcq    $0, %rbp
        addq    %rax, %rcx
        adcq    %r12, %rdx
        adcq    %r13, %r8
        adcq    %rbp, %r9
        adcq    %r14, %r10
        movl    $0, %ebp
        adcq    $0, %rbp
        movq    %rbp, %rsi
        movq    (%rsp), %r11
        movq    8(%rsp), %r12
        movq    16(%rsp), %r13
        movq    %rbp, %r14
        addq    %r8, %r11
        adcq    %r9, %r12
        adcq    %r10, %r13
        adcq    %r9, %rbx
        adcq    %r10, %rcx
        adcq    $0, %r14
        movq    %r8, %rax
        shldq   $32, %r10, %rbp
        shldq   $32, %r9, %r10
        shldq   $32, %r8, %r9
        shlq    $32, %rax
        subq    %rax, %r11
        sbbq    %r9, %rax
        sbbq    %r10, %r9
        sbbq    %rbp, %r10
        sbbq    $0, %rbp
        addq    %r8, %r9
        adcq    %rsi, %r10
        adcq    $0, %rbp
        addq    %rax, %r12
        adcq    %r9, %r13
        adcq    %r10, %rbx
        adcq    %rbp, %rcx
        adcq    %r14, %rdx
        movq    $-1, %rax
        adcq    $0, %rax
        movl    %eax, %r8d
        movq    %rax, %r9
        xorq    %r8, %r9
        leaq    (%rax,%rax), %r10
        addq    %r8, %r11
        adcq    %r9, %r12
        adcq    %r10, %r13
        adcq    %rax, %rbx
        adcq    %rax, %rcx
        adcq    %rax, %rdx
        movq    %r11, (%rdi)
        movq    %r12, 8(%rdi)
        movq    %r13, 16(%rdi)
        movq    %rbx, 24(%rdi)
        movq    %rcx, 32(%rdi)
        movq    %rdx, 40(%rdi)
        CFI_INC_RSP(48)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_mul)

// ****************************************************************************
// Local copy of bignum_sqr_p384
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr)

Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(48)
        movq    (%rsi), %rdx
        mulxq   8(%rsi), %rbx, %rbp
        mulxq   24(%rsi), %r14, %r15
        mulxq   40(%rsi), %r13, %r8
        movq    24(%rsi), %rdx
        mulxq   32(%rsi), %r9, %r10
        xorl    %r12d, %r12d
        movq    16(%rsi), %rdx
        mulxq   (%rsi), %rax, %rcx
        adcxq   %rax, %rbp
        adoxq   %rcx, %r14
        mulxq   8(%rsi), %rax, %rcx
        adcxq   %rax, %r14
        adoxq   %rcx, %r15
        movq    8(%rsi), %rdx
        mulxq   24(%rsi), %rax, %rcx
        adcxq   %rax, %r15
        adoxq   %rcx, %r13
        mulxq   32(%rsi), %rax, %rcx
        adcxq   %rax, %r13
        adoxq   %rcx, %r8
        mulxq   40(%rsi), %rax, %rcx
        adcxq   %rax, %r8
        adoxq   %rcx, %r9
        adcxq   %r12, %r9
        adoxq   %r12, %r10
        adcxq   %r12, %r10
        xorl    %r12d, %r12d
        movq    32(%rsi), %rdx
        mulxq   (%rsi), %rax, %rcx
        adcxq   %rax, %r15
        adoxq   %rcx, %r13
        movq    16(%rsi), %rdx
        mulxq   24(%rsi), %rax, %rcx
        adcxq   %rax, %r13
        adoxq   %rcx, %r8
        mulxq   32(%rsi), %rax, %rcx
        adcxq   %rax, %r8
        adoxq   %rcx, %r9
        mulxq   40(%rsi), %rax, %rcx
        adcxq   %rax, %r9
        adoxq   %rcx, %r10
        movq    24(%rsi), %rdx
        mulxq   40(%rsi), %rax, %r11
        adcxq   %rax, %r10
        adoxq   %r12, %r11
        movq    32(%rsi), %rdx
        mulxq   40(%rsi), %rax, %r12
        adcxq   %rax, %r11
        movl    $0, %eax
        adoxq   %rax, %r12
        adcxq   %rax, %r12
        xorl    %eax, %eax
        movq    (%rsi), %rdx
        mulxq   %rdx, %rax, %rdx
        movq    %rax, (%rsp)
        adcxq   %rbx, %rbx
        adoxq   %rdx, %rbx
        movq    8(%rsi), %rdx
        movq    %rbx, 8(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %rbp, %rbp
        adoxq   %rax, %rbp
        adcxq   %r14, %r14
        adoxq   %rdx, %r14
        movq    16(%rsi), %rdx
        movq    %rbp, 16(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %r15, %r15
        adoxq   %rax, %r15
        adcxq   %r13, %r13
        adoxq   %rdx, %r13
        movq    24(%rsi), %rdx
        movq    %r14, 24(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %r8, %r8
        adoxq   %rax, %r8
        adcxq   %r9, %r9
        adoxq   %rdx, %r9
        movq    32(%rsi), %rdx
        movq    %r15, 32(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %r10, %r10
        adoxq   %rax, %r10
        adcxq   %r11, %r11
        adoxq   %rdx, %r11
        movq    40(%rsi), %rdx
        movq    %r13, 40(%rsp)
        mulxq   %rdx, %rax, %r13
        adcxq   %r12, %r12
        adoxq   %rax, %r12
        movl    $0, %eax
        adcxq   %rax, %r13
        adoxq   %rax, %r13
        movq    24(%rsp), %rbx
        movq    32(%rsp), %rcx
        movq    40(%rsp), %rdx
        xorl    %ebp, %ebp
        movl    $1, %esi
        movq    %rbp, %r14
        addq    %r11, %rbx
        adcq    %r12, %rcx
        adcq    %r13, %rdx
        adcq    %r12, %r8
        adcq    %r13, %r9
        adcq    $0, %r14
        movq    %r11, %rax
        shldq   $32, %r13, %rbp
        shldq   $32, %r12, %r13
        shldq   $32, %r11, %r12
        shlq    $32, %rax
        subq    %rax, %rbx
        sbbq    %r12, %rax
        sbbq    %r13, %r12
        sbbq    %rbp, %r13
        sbbq    $0, %rbp
        addq    %r11, %r12
        adcq    %rsi, %r13
        adcq    $0, %rbp
        addq    %rax, %rcx
        adcq    %r12, %rdx
        adcq    %r13, %r8
        adcq    %rbp, %r9
        adcq    %r14, %r10
        movl    $0, %ebp
        adcq    $0, %rbp
        movq    %rbp, %rsi
        movq    (%rsp), %r11
        movq    8(%rsp), %r12
        movq    16(%rsp), %r13
        movq    %rbp, %r14
        addq    %r8, %r11
        adcq    %r9, %r12
        adcq    %r10, %r13
        adcq    %r9, %rbx
        adcq    %r10, %rcx
        adcq    $0, %r14
        movq    %r8, %rax
        shldq   $32, %r10, %rbp
        shldq   $32, %r9, %r10
        shldq   $32, %r8, %r9
        shlq    $32, %rax
        subq    %rax, %r11
        sbbq    %r9, %rax
        sbbq    %r10, %r9
        sbbq    %rbp, %r10
        sbbq    $0, %rbp
        addq    %r8, %r9
        adcq    %rsi, %r10
        adcq    $0, %rbp
        addq    %rax, %r12
        adcq    %r9, %r13
        adcq    %r10, %rbx
        adcq    %rbp, %rcx
        adcq    %r14, %rdx
        movq    $-1, %rax
        adcq    $0, %rax
        movl    %eax, %r8d
        movq    %rax, %r9
        xorq    %r8, %r9
        leaq    (%rax,%rax), %r10
        addq    %r8, %r11
        adcq    %r9, %r12
        adcq    %r10, %r13
        adcq    %rax, %rbx
        adcq    %rax, %rcx
        adcq    %rax, %rdx
        movq    %r11, (%rdi)
        movq    %r12, 8(%rdi)
        movq    %r13, 16(%rdi)
        movq    %rbx, 24(%rdi)
        movq    %rcx, 32(%rdi)
        movq    %rdx, 40(%rdi)
        CFI_INC_RSP(48)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr)

// ****************************************************************************
// Local copy of bignum_add_p384
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_add)

Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_add:
        CFI_START
        movq    (%rsi), %rax
        addq    (%rdx), %rax
        movq    8(%rsi), %rcx
        adcq    8(%rdx), %rcx
        movq    16(%rsi), %r8
        adcq    16(%rdx), %r8
        movq    24(%rsi), %r9
        adcq    24(%rdx), %r9
        movq    32(%rsi), %r10
        adcq    32(%rdx), %r10
        movq    40(%rsi), %r11
        adcq    40(%rdx), %r11
        movl    $0, %edx
        adcq    %rdx, %rdx
        movq    $0xffffffff00000001, %rsi
        addq    %rsi, %rax
        movl    $0x00000000ffffffff, %esi
        adcq    %rsi, %rcx
        adcq    $1, %r8
        adcq    $0, %r9
        adcq    $0, %r10
        adcq    $0, %r11
        adcq    $-1, %rdx
        andq    %rsi, %rdx
        xorq    %rsi, %rsi
        subq    %rdx, %rsi
        subq    %rsi, %rax
        movq    %rax, (%rdi)
        sbbq    %rdx, %rcx
        movq    %rcx, 8(%rdi)
        sbbq    %rax, %rax
        andq    %rsi, %rdx
        negq    %rax
        sbbq    %rdx, %r8
        movq    %r8, 16(%rdi)
        sbbq    $0, %r9
        movq    %r9, 24(%rdi)
        sbbq    $0, %r10
        movq    %r10, 32(%rdi)
        sbbq    $0, %r11
        movq    %r11, 40(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_add)

// ****************************************************************************
// Local copy of bignum_sub_p384
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)

Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub:
        CFI_START
        movq    (%rsi), %rax
        subq    (%rdx), %rax
        movq    8(%rsi), %rcx
        sbbq    8(%rdx), %rcx
        movq    16(%rsi), %r8
        sbbq    16(%rdx), %r8
        movq    24(%rsi), %r9
        sbbq    24(%rdx), %r9
        movq    32(%rsi), %r10
        sbbq    32(%rdx), %r10
        movq    40(%rsi), %r11
        sbbq    40(%rdx), %r11
        sbbq    %rdx, %rdx
        movl    $0x00000000ffffffff, %esi
        andq    %rsi, %rdx
        xorq    %rsi, %rsi
        subq    %rdx, %rsi
        subq    %rsi, %rax
        movq    %rax, (%rdi)
        sbbq    %rdx, %rcx
        movq    %rcx, 8(%rdi)
        sbbq    %rax, %rax
        andq    %rsi, %rdx
        negq    %rax
        sbbq    %rdx, %r8
        movq    %r8, 16(%rdi)
        sbbq    $0, %r9
        movq    %r9, 24(%rdi)
        sbbq    $0, %r10
        movq    %r10, 32(%rdi)
        sbbq    $0, %r11
        movq    %r11, 40(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sub)

// ****************************************************************************
// Local copy of bignum_neg_p384
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_neg)

Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_neg:
        CFI_START
        movq    (%rsi), %rax
        orq     8(%rsi), %rax
        movq    16(%rsi), %rcx
        orq     24(%rsi), %rcx
        movq    32(%rsi), %rdx
        orq     40(%rsi), %rdx
        orq     %rcx, %rax
        orq     %rdx, %rax
        negq    %rax
        sbbq    %r10, %r10
        movl    $0x00000000ffffffff, %eax
        andq    %r10, %rax
        movq    $0xffffffff00000000, %rcx
        andq    %r10, %rcx
        movq    $0xfffffffffffffffe, %rdx
        andq    %r10, %rdx
        movq    %r10, %r8
        movq    %r10, %r9
        subq    (%rsi), %rax
        sbbq    8(%rsi), %rcx
        sbbq    16(%rsi), %rdx
        sbbq    24(%rsi), %r8
        sbbq    32(%rsi), %r9
        sbbq    40(%rsi), %r10
        movq    %rax, (%rdi)
        movq    %rcx, 8(%rdi)
        movq    %rdx, 16(%rdi)
        movq    %r8, 24(%rdi)
        movq    %r9, 32(%rdi)
        movq    %r10, 40(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_neg)

// ****************************************************************************
// Local copy of bignum_half_p384
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_half)

Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_half:
        CFI_START
        movq    (%rsi), %rax
        movl    $1, %r9d
        andq    %rax, %r9
        negq    %r9
        movl    $0x00000000ffffffff, %ecx
        andq    %r9, %rcx
        movq    %rcx, %rdx
        xorq    %r9, %rdx
        movq    %r9, %r8
        addq    %r8, %r8
        andq    %r9, %r8
        movq    %r9, %r10
        movq    %r9, %r11
        addq    %rax, %rcx
        adcq    8(%rsi), %rdx
        adcq    16(%rsi), %r8
        adcq    24(%rsi), %r9
        adcq    32(%rsi), %r10
        adcq    40(%rsi), %r11
        sbbq    %rax, %rax
        shrdq   $1, %rdx, %rcx
        movq    %rcx, (%rdi)
        shrdq   $1, %r8, %rdx
        movq    %rdx, 8(%rdi)
        shrdq   $1, %r9, %r8
        movq    %r8, 16(%rdi)
        shrdq   $1, %r10, %r9
        movq    %r9, 24(%rdi)
        shrdq   $1, %r11, %r10
        movq    %r10, 32(%rdi)
        shrdq   $1, %rax, %r11
        movq    %r11, 40(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_half)

// ****************************************************************************
// Local copy of bignum_triple_p384
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_triple)

Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_triple:
        CFI_START
        CFI_PUSH(%rbx)
        xorl    %eax, %eax
        movq    (%rsi), %rdx
        movq    %rdx, %r8
        adcxq   %rdx, %rdx
        adoxq   %rdx, %r8
        movq    8(%rsi), %rdx
        movq    %rdx, %r9
        adcxq   %rdx, %rdx
        adoxq   %rdx, %r9
        movq    16(%rsi), %rdx
        movq    %rdx, %r10
        adcxq   %rdx, %rdx
        adoxq   %rdx, %r10
        movq    24(%rsi), %rdx
        movq    %rdx, %r11
        adcxq   %rdx, %rdx
        adoxq   %rdx, %r11
        movq    32(%rsi), %rdx
        movq    %rdx, %rbx
        adcxq   %rdx, %rdx
        adoxq   %rdx, %rbx
        movq    40(%rsi), %rdx
        movq    %rdx, %rsi
        adcxq   %rdx, %rdx
        adoxq   %rdx, %rsi
        movl    $1, %edx
        adcxq   %rax, %rdx
        adoxq   %rax, %rdx
        movq    %rdx, %rcx
        shlq    $32, %rcx
        movq    %rdx, %rax
        subq    %rcx, %rax
        sbbq    $0, %rcx
        addq    %rax, %r8
        adcq    %rcx, %r9
        adcq    %rdx, %r10
        adcq    $0, %r11
        adcq    $0, %rbx
        adcq    $0, %rsi
        sbbq    %rcx, %rcx
        notq    %rcx
        movl    $0x00000000ffffffff, %edx
        xorl    %eax, %eax
        andq    %rcx, %rdx
        subq    %rdx, %rax
        negq    %rcx
        subq    %rax, %r8
        movq    %r8, (%rdi)
        sbbq    %rdx, %r9
        movq    %r9, 8(%rdi)
        sbbq    %rcx, %r10
        movq    %r10, 16(%rdi)
        sbbq    $0, %r11
        movq    %r11, 24(%rdi)
        sbbq    $0, %rbx
        movq    %rbx, 32(%rdi)
        sbbq    $0, %rsi
        movq    %rsi, 40(%rdi)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_triple)

// ****************************************************************************
// Local copy of bignum_optneg_p384
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_optneg)

Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_optneg:
        CFI_START
        movq    (%rdx), %rax
        orq     8(%rdx), %rax
        movq    16(%rdx), %rcx
        orq     24(%rdx), %rcx
        movq    32(%rdx), %r8
        orq     40(%rdx), %r8
        orq     %rcx, %rax
        orq     %r8, %rax
        negq    %rax
        sbbq    %rax, %rax
        andq    %rax, %rsi
        negq    %rsi
        sbbq    %rsi, %rsi
        notq    %rsi
        movl    $0x00000000ffffffff, %eax
        orq     %rsi, %rax
        movq    $0xffffffff00000000, %rcx
        orq     %rsi, %rcx
        movq    $0xfffffffffffffffe, %r8
        orq     %rsi, %r8
        movq    $0xffffffffffffffff, %r9
        movq    %r9, %r10
        movq    %r9, %r11
        subq    (%rdx), %rax
        sbbq    8(%rdx), %rcx
        sbbq    16(%rdx), %r8
        sbbq    24(%rdx), %r9
        sbbq    32(%rdx), %r10
        sbbq    40(%rdx), %r11
        xorq    %rsi, %rax
        movq    %rax, (%rdi)
        xorq    %rsi, %rcx
        movq    %rcx, 8(%rdi)
        xorq    %rsi, %r8
        movq    %r8, 16(%rdi)
        xorq    %rsi, %r9
        movq    %r9, 24(%rdi)
        xorq    %rsi, %r10
        movq    %r10, 32(%rdi)
        xorq    %rsi, %r11
        movq    %r11, 40(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_optneg)

// ****************************************************************************
// Local routine dot:
// z = (a * b + c * d) mod p_384 (%rdi = z, %rsi = a, %rdx = b, %rcx = c,
// %r8 = d; inputs < 2^384): c * d, then the rows of a * b with it added,
// and one reduction of the 13-word sum (top word <= 1).
// The reduction: two 3-word folds of the words above 2^384 (2^384 ==
// 2^128 + 2^96 - 2^32 + 1 mod p_384), the first with a bias of 2^384,
// then p_384 added unless the second carries out (removing the bias).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_dot)

Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_dot:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(176)
        movq    %rsi, 64(%rsp)
        movq    %rdx, 72(%rsp)
        movq    %rcx, %rsi
        movq    %r8, %rcx
        movq    (%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %r8, %r9
        movq    %r8, 80(%rsp)
        mulxq   8(%rsi), %rbx, %r10
        adcxq   %rbx, %r9
        mulxq   16(%rsi), %rbx, %r11
        adcxq   %rbx, %r10
        mulxq   24(%rsi), %rbx, %r12
        adcxq   %rbx, %r11
        mulxq   32(%rsi), %rbx, %r13
        adcxq   %rbx, %r12
        mulxq   40(%rsi), %rbx, %r8
        adcxq   %rbx, %r13
        adcxq   %rbp, %r8
        movq    8(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        movq    %r9, 88(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   40(%rsi), %rax, %r9
        adcxq   %rax, %r8
        adoxq   %rbp, %r9
        adcxq   %rbp, %r9
        movq    16(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        movq    %r10, 96(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   40(%rsi), %rax, %r10
        adcxq   %rax, %r9
        adoxq   %rbp, %r10
        adcxq   %rbp, %r10
        movq    24(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        movq    %r11, 104(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   40(%rsi), %rax, %r11
        adcxq   %rax, %r10
        adoxq   %rbp, %r11
        adcxq   %rbp, %r11
        movq    32(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movq    %r12, 112(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   40(%rsi), %rax, %r12
        adcxq   %rax, %r11
        adoxq   %rbp, %r12
        adcxq   %rbp, %r12
        movq    40(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        movq    %r13, 120(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   40(%rsi), %rax, %r13
        adcxq   %rax, %r12
        adoxq   %rbp, %r13
        adcxq   %rbp, %r13
        movq    %r8, 128(%rsp)
        movq    %r9, 136(%rsp)
        movq    %r10, 144(%rsp)
        movq    %r11, 152(%rsp)
        movq    %r12, 160(%rsp)
        movq    %r13, 168(%rsp)
        movq    64(%rsp), %rsi
        movq    72(%rsp), %rcx
        movq    (%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %r8, %r9
        adoxq   80(%rsp), %r8
        movq    %r8, (%rsp)
        mulxq   8(%rsi), %rbx, %r10
        adcxq   %rbx, %r9
        adoxq   88(%rsp), %r9
        mulxq   16(%rsi), %rbx, %r11
        adcxq   %rbx, %r10
        adoxq   96(%rsp), %r10
        mulxq   24(%rsi), %rbx, %r12
        adcxq   %rbx, %r11
        adoxq   104(%rsp), %r11
        mulxq   32(%rsi), %rbx, %r13
        adcxq   %rbx, %r12
        adoxq   112(%rsp), %r12
        mulxq   40(%rsi), %rbx, %r8
        adcxq   %rbx, %r13
        adoxq   120(%rsp), %r13
        adcxq   %rbp, %r8
        adoxq   %rbp, %r8
        movq    8(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        movq    %r9, 8(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   40(%rsi), %rax, %r9
        adcxq   %rax, %r8
        adoxq   %rbp, %r9
        adcxq   %rbp, %r9
        movq    16(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        movq    %r10, 16(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   40(%rsi), %rax, %r10
        adcxq   %rax, %r9
        adoxq   %rbp, %r10
        adcxq   %rbp, %r10
        movq    24(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        movq    %r11, 24(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   40(%rsi), %rax, %r11
        adcxq   %rax, %r10
        adoxq   %rbp, %r11
        adcxq   %rbp, %r11
        movq    32(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movq    %r12, 32(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   40(%rsi), %rax, %r12
        adcxq   %rax, %r11
        adoxq   %rbp, %r12
        adcxq   %rbp, %r12
        movq    40(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        movq    %r13, 40(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   40(%rsi), %rax, %r13
        adcxq   %rax, %r12
        adoxq   %rbp, %r13
        adcxq   %rbp, %r13
        addq    128(%rsp), %r8
        adcq    136(%rsp), %r9
        adcq    144(%rsp), %r10
        adcq    152(%rsp), %r11
        adcq    160(%rsp), %r12
        adcq    168(%rsp), %r13
        movl    $0, %eax
        adcq    $0, %rax
        movq    %rax, 48(%rsp)
        movq    24(%rsp), %rbx
        movq    32(%rsp), %rcx
        movq    40(%rsp), %rdx
        movq    48(%rsp), %rbp
        leaq    1(%rbp), %rsi
        movq    %rbp, %r14
        addq    %r11, %rbx
        adcq    %r12, %rcx
        adcq    %r13, %rdx
        adcq    %r12, %r8
        adcq    %r13, %r9
        adcq    $0, %r14
        movq    %r11, %rax
        shldq   $32, %r13, %rbp
        shldq   $32, %r12, %r13
        shldq   $32, %r11, %r12
        shlq    $32, %rax
        subq    %rax, %rbx
        sbbq    %r12, %rax
        sbbq    %r13, %r12
        sbbq    %rbp, %r13
        sbbq    $0, %rbp
        addq    %r11, %r12
        adcq    %rsi, %r13
        adcq    $0, %rbp
        addq    %rax, %rcx
        adcq    %r12, %rdx
        adcq    %r13, %r8
        adcq    %rbp, %r9
        adcq    %r14, %r10
        movl    $0, %ebp
        adcq    $0, %rbp
        movq    %rbp, %rsi
        movq    (%rsp), %r11
        movq    8(%rsp), %r12
        movq    16(%rsp), %r13
        movq    %rbp, %r14
        addq    %r8, %r11
        adcq    %r9, %r12
        adcq    %r10, %r13
        adcq    %r9, %rbx
        adcq    %r10, %rcx
        adcq    $0, %r14
        movq    %r8, %rax
        shldq   $32, %r10, %rbp
        shldq   $32, %r9, %r10
        shldq   $32, %r8, %r9
        shlq    $32, %rax
        subq    %rax, %r11
        sbbq    %r9, %rax
        sbbq    %r10, %r9
        sbbq    %rbp, %r10
        sbbq    $0, %rbp
        addq    %r8, %r9
        adcq    %rsi, %r10
        adcq    $0, %rbp
        addq    %rax, %r12
        adcq    %r9, %r13
        adcq    %r10, %rbx
        adcq    %rbp, %rcx
        adcq    %r14, %rdx
        movq    $-1, %rax
        adcq    $0, %rax
        movl    %eax, %r8d
        movq    %rax, %r9
        xorq    %r8, %r9
        leaq    (%rax,%rax), %r10
        addq    %r8, %r11
        adcq    %r9, %r12
        adcq    %r10, %r13
        adcq    %rax, %rbx
        adcq    %rax, %rcx
        adcq    %rax, %rdx
        movq    %r11, (%rdi)
        movq    %r12, 8(%rdi)
        movq    %r13, 16(%rdi)
        movq    %rbx, 24(%rdi)
        movq    %rcx, 32(%rdi)
        movq    %rdx, 40(%rdi)
        CFI_INC_RSP(176)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_dot)

// ****************************************************************************
// Local routine dotsq:
// z = (a * b + c^2) mod p_384 (%rdi = z, %rsi = a, %rdx = b, %rcx = c; inputs
// < 2^384): c^2 (the code of bignum_sqr_p384), then the rows of a * b with
// it added, and one reduction.
// The reduction: two 3-word folds of the words above 2^384 (2^384 ==
// 2^128 + 2^96 - 2^32 + 1 mod p_384), the first with a bias of 2^384,
// then p_384 added unless the second carries out (removing the bias).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_dotsq)

Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_dotsq:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(176)
        movq    %rsi, 64(%rsp)
        movq    %rdx, 72(%rsp)
        movq    %rcx, %rsi
        movq    (%rsi), %rdx
        mulxq   8(%rsi), %rbx, %rbp
        mulxq   24(%rsi), %r14, %r15
        mulxq   40(%rsi), %r13, %r8
        movq    24(%rsi), %rdx
        mulxq   32(%rsi), %r9, %r10
        xorl    %r12d, %r12d
        movq    16(%rsi), %rdx
        mulxq   (%rsi), %rax, %rcx
        adcxq   %rax, %rbp
        adoxq   %rcx, %r14
        mulxq   8(%rsi), %rax, %rcx
        adcxq   %rax, %r14
        adoxq   %rcx, %r15
        movq    8(%rsi), %rdx
        mulxq   24(%rsi), %rax, %rcx
        adcxq   %rax, %r15
        adoxq   %rcx, %r13
        mulxq   32(%rsi), %rax, %rcx
        adcxq   %rax, %r13
        adoxq   %rcx, %r8
        mulxq   40(%rsi), %rax, %rcx
        adcxq   %rax, %r8
        adoxq   %rcx, %r9
        adcxq   %r12, %r9
        adoxq   %r12, %r10
        adcxq   %r12, %r10
        xorl    %r12d, %r12d
        movq    32(%rsi), %rdx
        mulxq   (%rsi), %rax, %rcx
        adcxq   %rax, %r15
        adoxq   %rcx, %r13
        movq    16(%rsi), %rdx
        mulxq   24(%rsi), %rax, %rcx
        adcxq   %rax, %r13
        adoxq   %rcx, %r8
        mulxq   32(%rsi), %rax, %rcx
        adcxq   %rax, %r8
        adoxq   %rcx, %r9
        mulxq   40(%rsi), %rax, %rcx
        adcxq   %rax, %r9
        adoxq   %rcx, %r10
        movq    24(%rsi), %rdx
        mulxq   40(%rsi), %rax, %r11
        adcxq   %rax, %r10
        adoxq   %r12, %r11
        movq    32(%rsi), %rdx
        mulxq   40(%rsi), %rax, %r12
        adcxq   %rax, %r11
        movl    $0, %eax
        adoxq   %rax, %r12
        adcxq   %rax, %r12
        xorl    %eax, %eax
        movq    (%rsi), %rdx
        mulxq   %rdx, %rax, %rdx
        movq    %rax, 80(%rsp)
        adcxq   %rbx, %rbx
        adoxq   %rdx, %rbx
        movq    8(%rsi), %rdx
        movq    %rbx, 88(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %rbp, %rbp
        adoxq   %rax, %rbp
        adcxq   %r14, %r14
        adoxq   %rdx, %r14
        movq    16(%rsi), %rdx
        movq    %rbp, 96(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %r15, %r15
        adoxq   %rax, %r15
        adcxq   %r13, %r13
        adoxq   %rdx, %r13
        movq    24(%rsi), %rdx
        movq    %r14, 104(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %r8, %r8
        adoxq   %rax, %r8
        adcxq   %r9, %r9
        adoxq   %rdx, %r9
        movq    32(%rsi), %rdx
        movq    %r15, 112(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %r10, %r10
        adoxq   %rax, %r10
        adcxq   %r11, %r11
        adoxq   %rdx, %r11
        movq    40(%rsi), %rdx
        movq    %r13, 120(%rsp)
        mulxq   %rdx, %rax, %r13
        adcxq   %r12, %r12
        adoxq   %rax, %r12
        movl    $0, %eax
        adcxq   %rax, %r13
        adoxq   %rax, %r13
        movq    %r8, 128(%rsp)
        movq    %r9, 136(%rsp)
        movq    %r10, 144(%rsp)
        movq    %r11, 152(%rsp)
        movq    %r12, 160(%rsp)
        movq    %r13, 168(%rsp)
        movq    64(%rsp), %rsi
        movq    72(%rsp), %rcx
        movq    (%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %r8, %r9
        adoxq   80(%rsp), %r8
        movq    %r8, (%rsp)
        mulxq   8(%rsi), %rbx, %r10
        adcxq   %rbx, %r9
        adoxq   88(%rsp), %r9
        mulxq   16(%rsi), %rbx, %r11
        adcxq   %rbx, %r10
        adoxq   96(%rsp), %r10
        mulxq   24(%rsi), %rbx, %r12
        adcxq   %rbx, %r11
        adoxq   104(%rsp), %r11
        mulxq   32(%rsi), %rbx, %r13
        adcxq   %rbx, %r12
        adoxq   112(%rsp), %r12
        mulxq   40(%rsi), %rbx, %r8
        adcxq   %rbx, %r13
        adoxq   120(%rsp), %r13
        adcxq   %rbp, %r8
        adoxq   %rbp, %r8
        movq    8(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        movq    %r9, 8(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   40(%rsi), %rax, %r9
        adcxq   %rax, %r8
        adoxq   %rbp, %r9
        adcxq   %rbp, %r9
        movq    16(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        movq    %r10, 16(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   40(%rsi), %rax, %r10
        adcxq   %rax, %r9
        adoxq   %rbp, %r10
        adcxq   %rbp, %r10
        movq    24(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        movq    %r11, 24(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   40(%rsi), %rax, %r11
        adcxq   %rax, %r10
        adoxq   %rbp, %r11
        adcxq   %rbp, %r11
        movq    32(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movq    %r12, 32(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   40(%rsi), %rax, %r12
        adcxq   %rax, %r11
        adoxq   %rbp, %r12
        adcxq   %rbp, %r12
        movq    40(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        movq    %r13, 40(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   40(%rsi), %rax, %r13
        adcxq   %rax, %r12
        adoxq   %rbp, %r13
        adcxq   %rbp, %r13
        addq    128(%rsp), %r8
        adcq    136(%rsp), %r9
        adcq    144(%rsp), %r10
        adcq    152(%rsp), %r11
        adcq    160(%rsp), %r12
        adcq    168(%rsp), %r13
        movl    $0, %eax
        adcq    $0, %rax
        movq    %rax, 48(%rsp)
        movq    24(%rsp), %rbx
        movq    32(%rsp), %rcx
        movq    40(%rsp), %rdx
        movq    48(%rsp), %rbp
        leaq    1(%rbp), %rsi
        movq    %rbp, %r14
        addq    %r11, %rbx
        adcq    %r12, %rcx
        adcq    %r13, %rdx
        adcq    %r12, %r8
        adcq    %r13, %r9
        adcq    $0, %r14
        movq    %r11, %rax
        shldq   $32, %r13, %rbp
        shldq   $32, %r12, %r13
        shldq   $32, %r11, %r12
        shlq    $32, %rax
        subq    %rax, %rbx
        sbbq    %r12, %rax
        sbbq    %r13, %r12
        sbbq    %rbp, %r13
        sbbq    $0, %rbp
        addq    %r11, %r12
        adcq    %rsi, %r13
        adcq    $0, %rbp
        addq    %rax, %rcx
        adcq    %r12, %rdx
        adcq    %r13, %r8
        adcq    %rbp, %r9
        adcq    %r14, %r10
        movl    $0, %ebp
        adcq    $0, %rbp
        movq    %rbp, %rsi
        movq    (%rsp), %r11
        movq    8(%rsp), %r12
        movq    16(%rsp), %r13
        movq    %rbp, %r14
        addq    %r8, %r11
        adcq    %r9, %r12
        adcq    %r10, %r13
        adcq    %r9, %rbx
        adcq    %r10, %rcx
        adcq    $0, %r14
        movq    %r8, %rax
        shldq   $32, %r10, %rbp
        shldq   $32, %r9, %r10
        shldq   $32, %r8, %r9
        shlq    $32, %rax
        subq    %rax, %r11
        sbbq    %r9, %rax
        sbbq    %r10, %r9
        sbbq    %rbp, %r10
        sbbq    $0, %rbp
        addq    %r8, %r9
        adcq    %rsi, %r10
        adcq    $0, %rbp
        addq    %rax, %r12
        adcq    %r9, %r13
        adcq    %r10, %rbx
        adcq    %rbp, %rcx
        adcq    %r14, %rdx
        movq    $-1, %rax
        adcq    $0, %rax
        movl    %eax, %r8d
        movq    %rax, %r9
        xorq    %r8, %r9
        leaq    (%rax,%rax), %r10
        addq    %r8, %r11
        adcq    %r9, %r12
        adcq    %r10, %r13
        adcq    %rax, %rbx
        adcq    %rax, %rcx
        adcq    %rax, %rdx
        movq    %r11, (%rdi)
        movq    %r12, 8(%rdi)
        movq    %r13, 16(%rdi)
        movq    %rbx, 24(%rdi)
        movq    %rcx, 32(%rdi)
        movq    %rdx, 40(%rdi)
        CFI_INC_RSP(176)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_dotsq)

// ****************************************************************************
// Local routine sqr2dot:
// z = (a^2 + 2 * b * c) mod p_384 (%rdi = z, %rsi = a, %rdx = b, %rcx = c;
// inputs < 2^384): b * c, then the off-diagonal products of a^2 with it
// added before the doubling, the diagonal, and one reduction.
// The reduction: two 3-word folds of the words above 2^384 (2^384 ==
// 2^128 + 2^96 - 2^32 + 1 mod p_384), the first with a bias of 2^384,
// then p_384 added unless the second carries out (removing the bias).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr2dot)

Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr2dot:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(176)
        movq    %rdi, 56(%rsp)
        movq    %rsi, 64(%rsp)
        movq    %rdx, %rsi
        movq    (%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %r8, %r9
        movq    %r8, 80(%rsp)
        mulxq   8(%rsi), %rbx, %r10
        adcxq   %rbx, %r9
        mulxq   16(%rsi), %rbx, %r11
        adcxq   %rbx, %r10
        mulxq   24(%rsi), %rbx, %r12
        adcxq   %rbx, %r11
        mulxq   32(%rsi), %rbx, %r13
        adcxq   %rbx, %r12
        mulxq   40(%rsi), %rbx, %r8
        adcxq   %rbx, %r13
        adcxq   %rbp, %r8
        movq    8(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        movq    %r9, 88(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   40(%rsi), %rax, %r9
        adcxq   %rax, %r8
        adoxq   %rbp, %r9
        adcxq   %rbp, %r9
        movq    16(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        movq    %r10, 96(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   40(%rsi), %rax, %r10
        adcxq   %rax, %r9
        adoxq   %rbp, %r10
        adcxq   %rbp, %r10
        movq    24(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        movq    %r11, 104(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   40(%rsi), %rax, %r11
        adcxq   %rax, %r10
        adoxq   %rbp, %r11
        adcxq   %rbp, %r11
        movq    32(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movq    %r12, 112(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   40(%rsi), %rax, %r12
        adcxq   %rax, %r11
        adoxq   %rbp, %r12
        adcxq   %rbp, %r12
        movq    40(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        movq    %r13, 120(%rsp)
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   32(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   40(%rsi), %rax, %r13
        adcxq   %rax, %r12
        adoxq   %rbp, %r13
        adcxq   %rbp, %r13
        movq    %r8, 128(%rsp)
        movq    %r9, 136(%rsp)
        movq    %r10, 144(%rsp)
        movq    %r11, 152(%rsp)
        movq    %r12, 160(%rsp)
        movq    %r13, 168(%rsp)
        movq    64(%rsp), %rsi
        movq    (%rsi), %rdx
        mulxq   8(%rsi), %rbx, %rbp
        mulxq   24(%rsi), %r14, %r15
        mulxq   40(%rsi), %r13, %r8
        movq    24(%rsi), %rdx
        mulxq   32(%rsi), %r9, %r10
        xorl    %r12d, %r12d
        movq    16(%rsi), %rdx
        mulxq   (%rsi), %rax, %rcx
        adcxq   %rax, %rbp
        adoxq   %rcx, %r14
        mulxq   8(%rsi), %rax, %rcx
        adcxq   %rax, %r14
        adoxq   %rcx, %r15
        movq    8(%rsi), %rdx
        mulxq   24(%rsi), %rax, %rcx
        adcxq   %rax, %r15
        adoxq   %rcx, %r13
        mulxq   32(%rsi), %rax, %rcx
        adcxq   %rax, %r13
        adoxq   %rcx, %r8
        mulxq   40(%rsi), %rax, %rcx
        adcxq   %rax, %r8
        adoxq   %rcx, %r9
        adcxq   %r12, %r9
        adoxq   %r12, %r10
        adcxq   %r12, %r10
        xorl    %r12d, %r12d
        movq    32(%rsi), %rdx
        mulxq   (%rsi), %rax, %rcx
        adcxq   %rax, %r15
        adoxq   %rcx, %r13
        movq    16(%rsi), %rdx
        mulxq   24(%rsi), %rax, %rcx
        adcxq   %rax, %r13
        adoxq   %rcx, %r8
        mulxq   32(%rsi), %rax, %rcx
        adcxq   %rax, %r8
        adoxq   %rcx, %r9
        mulxq   40(%rsi), %rax, %rcx
        adcxq   %rax, %r9
        adoxq   %rcx, %r10
        movq    24(%rsi), %rdx
        mulxq   40(%rsi), %rax, %r11
        adcxq   %rax, %r10
        adoxq   %r12, %r11
        movq    32(%rsi), %rdx
        mulxq   40(%rsi), %rax, %r12
        adcxq   %rax, %r11
        movl    $0, %eax
        adoxq   %rax, %r12
        adcxq   %rax, %r12
        movq    80(%rsp), %rcx
        addq    88(%rsp), %rbx
        adcq    96(%rsp), %rbp
        adcq    104(%rsp), %r14
        adcq    112(%rsp), %r15
        adcq    120(%rsp), %r13
        adcq    128(%rsp), %r8
        adcq    136(%rsp), %r9
        adcq    144(%rsp), %r10
        adcq    152(%rsp), %r11
        adcq    160(%rsp), %r12
        movq    168(%rsp), %rdi
        adcq    $0, %rdi
        movl    $0, %eax
        adcq    $0, %rax
        movq    %rax, 48(%rsp)
        xorl    %eax, %eax
        movq    (%rsi), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %rcx, %rcx
        adoxq   %rax, %rcx
        movq    %rcx, (%rsp)
        adcxq   %rbx, %rbx
        adoxq   %rdx, %rbx
        movq    8(%rsi), %rdx
        movq    %rbx, 8(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %rbp, %rbp
        adoxq   %rax, %rbp
        adcxq   %r14, %r14
        adoxq   %rdx, %r14
        movq    16(%rsi), %rdx
        movq    %rbp, 16(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %r15, %r15
        adoxq   %rax, %r15
        adcxq   %r13, %r13
        adoxq   %rdx, %r13
        movq    24(%rsi), %rdx
        movq    %r14, 24(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %r8, %r8
        adoxq   %rax, %r8
        adcxq   %r9, %r9
        adoxq   %rdx, %r9
        movq    32(%rsi), %rdx
        movq    %r15, 32(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %r10, %r10
        adoxq   %rax, %r10
        adcxq   %r11, %r11
        adoxq   %rdx, %r11
        movq    40(%rsi), %rdx
        movq    %r13, 40(%rsp)
        mulxq   %rdx, %rax, %r13
        adcxq   %r12, %r12
        adoxq   %rax, %r12
        adcxq   %rdi, %rdi
        adoxq   %r13, %rdi
        movq    %rdi, %r13
        movq    48(%rsp), %rax
        movl    $0, %ecx
        adcxq   %rax, %rax
        adoxq   %rcx, %rax
        movq    %rax, 48(%rsp)
        movq    56(%rsp), %rdi
        movq    24(%rsp), %rbx
        movq    32(%rsp), %rcx
        movq    40(%rsp), %rdx
        movq    48(%rsp), %rbp
        leaq    1(%rbp), %rsi
        movq    %rbp, %r14
        addq    %r11, %rbx
        adcq    %r12, %rcx
        adcq    %r13, %rdx
        adcq    %r12, %r8
        adcq    %r13, %r9
        adcq    $0, %r14
        movq    %r11, %rax
        shldq   $32, %r13, %rbp
        shldq   $32, %r12, %r13
        shldq   $32, %r11, %r12
        shlq    $32, %rax
        subq    %rax, %rbx
        sbbq    %r12, %rax
        sbbq    %r13, %r12
        sbbq    %rbp, %r13
        sbbq    $0, %rbp
        addq    %r11, %r12
        adcq    %rsi, %r13
        adcq    $0, %rbp
        addq    %rax, %rcx
        adcq    %r12, %rdx
        adcq    %r13, %r8
        adcq    %rbp, %r9
        adcq    %r14, %r10
        movl    $0, %ebp
        adcq    $0, %rbp
        movq    %rbp, %rsi
        movq    (%rsp), %r11
        movq    8(%rsp), %r12
        movq    16(%rsp), %r13
        movq    %rbp, %r14
        addq    %r8, %r11
        adcq    %r9, %r12
        adcq    %r10, %r13
        adcq    %r9, %rbx
        adcq    %r10, %rcx
        adcq    $0, %r14
        movq    %r8, %rax
        shldq   $32, %r10, %rbp
        shldq   $32, %r9, %r10
        shldq   $32, %r8, %r9
        shlq    $32, %rax
        subq    %rax, %r11
        sbbq    %r9, %rax
        sbbq    %r10, %r9
        sbbq    %rbp, %r10
        sbbq    $0, %rbp
        addq    %r8, %r9
        adcq    %rsi, %r10
        adcq    $0, %rbp
        addq    %rax, %r12
        adcq    %r9, %r13
        adcq    %r10, %rbx
        adcq    %rbp, %rcx
        adcq    %r14, %rdx
        movq    $-1, %rax
        adcq    $0, %rax
        movl    %eax, %r8d
        movq    %rax, %r9
        xorq    %r8, %r9
        leaq    (%rax,%rax), %r10
        addq    %r8, %r11
        adcq    %r9, %r12
        adcq    %r10, %r13
        adcq    %rax, %rbx
        adcq    %rax, %rcx
        adcq    %rax, %rdx
        movq    %r11, (%rdi)
        movq    %r12, 8(%rdi)
        movq    %r13, 16(%rdi)
        movq    %rbx, 24(%rdi)
        movq    %rcx, 32(%rdi)
        movq    %rdx, 40(%rdi)
        CFI_INC_RSP(176)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqr2dot)

// ****************************************************************************
// Local routine sqrplus:
// z = (a^2 + 2 * s) mod p_384 (%rdi = z, %rsi = a, %rdx = s; inputs
// < 2^384): s added to the off-diagonal products of a^2 before the
// doubling, the diagonal, and one reduction.
// The reduction: two 3-word folds of the words above 2^384 (2^384 ==
// 2^128 + 2^96 - 2^32 + 1 mod p_384), the first with a bias of 2^384,
// then p_384 added unless the second carries out (removing the bias).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqrplus)

Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqrplus:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(176)
        movq    %rdi, 56(%rsp)
        movq    %rdx, 72(%rsp)
        movq    (%rsi), %rdx
        mulxq   8(%rsi), %rbx, %rbp
        mulxq   24(%rsi), %r14, %r15
        mulxq   40(%rsi), %r13, %r8
        movq    24(%rsi), %rdx
        mulxq   32(%rsi), %r9, %r10
        xorl    %r12d, %r12d
        movq    16(%rsi), %rdx
        mulxq   (%rsi), %rax, %rcx
        adcxq   %rax, %rbp
        adoxq   %rcx, %r14
        mulxq   8(%rsi), %rax, %rcx
        adcxq   %rax, %r14
        adoxq   %rcx, %r15
        movq    8(%rsi), %rdx
        mulxq   24(%rsi), %rax, %rcx
        adcxq   %rax, %r15
        adoxq   %rcx, %r13
        mulxq   32(%rsi), %rax, %rcx
        adcxq   %rax, %r13
        adoxq   %rcx, %r8
        mulxq   40(%rsi), %rax, %rcx
        adcxq   %rax, %r8
        adoxq   %rcx, %r9
        adcxq   %r12, %r9
        adoxq   %r12, %r10
        adcxq   %r12, %r10
        xorl    %r12d, %r12d
        movq    32(%rsi), %rdx
        mulxq   (%rsi), %rax, %rcx
        adcxq   %rax, %r15
        adoxq   %rcx, %r13
        movq    16(%rsi), %rdx
        mulxq   24(%rsi), %rax, %rcx
        adcxq   %rax, %r13
        adoxq   %rcx, %r8
        mulxq   32(%rsi), %rax, %rcx
        adcxq   %rax, %r8
        adoxq   %rcx, %r9
        mulxq   40(%rsi), %rax, %rcx
        adcxq   %rax, %r9
        adoxq   %rcx, %r10
        movq    24(%rsi), %rdx
        mulxq   40(%rsi), %rax, %r11
        adcxq   %rax, %r10
        adoxq   %r12, %r11
        movq    32(%rsi), %rdx
        mulxq   40(%rsi), %rax, %r12
        adcxq   %rax, %r11
        movl    $0, %eax
        adoxq   %rax, %r12
        adcxq   %rax, %r12
        movq    72(%rsp), %rdi
        movq    (%rdi), %rcx
        addq    8(%rdi), %rbx
        adcq    16(%rdi), %rbp
        adcq    24(%rdi), %r14
        adcq    32(%rdi), %r15
        adcq    40(%rdi), %r13
        adcq    $0, %r8
        adcq    $0, %r9
        adcq    $0, %r10
        adcq    $0, %r11
        adcq    $0, %r12
        movl    $0, %edi
        adcq    $0, %rdi
        movl    $0, %eax
        adcq    $0, %rax
        movq    %rax, 48(%rsp)
        xorl    %eax, %eax
        movq    (%rsi), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %rcx, %rcx
        adoxq   %rax, %rcx
        movq    %rcx, (%rsp)
        adcxq   %rbx, %rbx
        adoxq   %rdx, %rbx
        movq    8(%rsi), %rdx
        movq    %rbx, 8(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %rbp, %rbp
        adoxq   %rax, %rbp
        adcxq   %r14, %r14
        adoxq   %rdx, %r14
        movq    16(%rsi), %rdx
        movq    %rbp, 16(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %r15, %r15
        adoxq   %rax, %r15
        adcxq   %r13, %r13
        adoxq   %rdx, %r13
        movq    24(%rsi), %rdx
        movq    %r14, 24(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %r8, %r8
        adoxq   %rax, %r8
        adcxq   %r9, %r9
        adoxq   %rdx, %r9
        movq    32(%rsi), %rdx
        movq    %r15, 32(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %r10, %r10
        adoxq   %rax, %r10
        adcxq   %r11, %r11
        adoxq   %rdx, %r11
        movq    40(%rsi), %rdx
        movq    %r13, 40(%rsp)
        mulxq   %rdx, %rax, %r13
        adcxq   %r12, %r12
        adoxq   %rax, %r12
        adcxq   %rdi, %rdi
        adoxq   %r13, %rdi
        movq    %rdi, %r13
        movq    48(%rsp), %rax
        movl    $0, %ecx
        adcxq   %rax, %rax
        adoxq   %rcx, %rax
        movq    %rax, 48(%rsp)
        movq    56(%rsp), %rdi
        movq    24(%rsp), %rbx
        movq    32(%rsp), %rcx
        movq    40(%rsp), %rdx
        movq    48(%rsp), %rbp
        leaq    1(%rbp), %rsi
        movq    %rbp, %r14
        addq    %r11, %rbx
        adcq    %r12, %rcx
        adcq    %r13, %rdx
        adcq    %r12, %r8
        adcq    %r13, %r9
        adcq    $0, %r14
        movq    %r11, %rax
        shldq   $32, %r13, %rbp
        shldq   $32, %r12, %r13
        shldq   $32, %r11, %r12
        shlq    $32, %rax
        subq    %rax, %rbx
        sbbq    %r12, %rax
        sbbq    %r13, %r12
        sbbq    %rbp, %r13
        sbbq    $0, %rbp
        addq    %r11, %r12
        adcq    %rsi, %r13
        adcq    $0, %rbp
        addq    %rax, %rcx
        adcq    %r12, %rdx
        adcq    %r13, %r8
        adcq    %rbp, %r9
        adcq    %r14, %r10
        movl    $0, %ebp
        adcq    $0, %rbp
        movq    %rbp, %rsi
        movq    (%rsp), %r11
        movq    8(%rsp), %r12
        movq    16(%rsp), %r13
        movq    %rbp, %r14
        addq    %r8, %r11
        adcq    %r9, %r12
        adcq    %r10, %r13
        adcq    %r9, %rbx
        adcq    %r10, %rcx
        adcq    $0, %r14
        movq    %r8, %rax
        shldq   $32, %r10, %rbp
        shldq   $32, %r9, %r10
        shldq   $32, %r8, %r9
        shlq    $32, %rax
        subq    %rax, %r11
        sbbq    %r9, %rax
        sbbq    %r10, %r9
        sbbq    %rbp, %r10
        sbbq    $0, %rbp
        addq    %r8, %r9
        adcq    %rsi, %r10
        adcq    $0, %rbp
        addq    %rax, %r12
        adcq    %r9, %r13
        adcq    %r10, %rbx
        adcq    %rbp, %rcx
        adcq    %r14, %rdx
        movq    $-1, %rax
        adcq    $0, %rax
        movl    %eax, %r8d
        movq    %rax, %r9
        xorq    %r8, %r9
        leaq    (%rax,%rax), %r10
        addq    %r8, %r11
        adcq    %r9, %r12
        adcq    %r10, %r13
        adcq    %rax, %rbx
        adcq    %rax, %rcx
        adcq    %rax, %rdx
        movq    %r11, (%rdi)
        movq    %r12, 8(%rdi)
        movq    %r13, 16(%rdi)
        movq    %rbx, 24(%rdi)
        movq    %rcx, 32(%rdi)
        movq    %rdx, 40(%rdi)
        CFI_INC_RSP(176)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_sqrplus)

// ****************************************************************************
// Local routine negsqr:
// z = p_384 - (a^2 mod p_384), in (0, p_384] (%rdi = z, %rsi = a; a < 2^384):
// the square of bignum_sqr_p384 and the reduction with a negated end.
// The reduction: two 3-word folds of the words above 2^384 (2^384 ==
// 2^128 + 2^96 - 2^32 + 1 mod p_384), the first with a bias of 2^384,
// then p_384 added unless the second carries out (removing the bias).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_negsqr)

Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_negsqr:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(56)
        movq    (%rsi), %rdx
        mulxq   8(%rsi), %rbx, %rbp
        mulxq   24(%rsi), %r14, %r15
        mulxq   40(%rsi), %r13, %r8
        movq    24(%rsi), %rdx
        mulxq   32(%rsi), %r9, %r10
        xorl    %r12d, %r12d
        movq    16(%rsi), %rdx
        mulxq   (%rsi), %rax, %rcx
        adcxq   %rax, %rbp
        adoxq   %rcx, %r14
        mulxq   8(%rsi), %rax, %rcx
        adcxq   %rax, %r14
        adoxq   %rcx, %r15
        movq    8(%rsi), %rdx
        mulxq   24(%rsi), %rax, %rcx
        adcxq   %rax, %r15
        adoxq   %rcx, %r13
        mulxq   32(%rsi), %rax, %rcx
        adcxq   %rax, %r13
        adoxq   %rcx, %r8
        mulxq   40(%rsi), %rax, %rcx
        adcxq   %rax, %r8
        adoxq   %rcx, %r9
        adcxq   %r12, %r9
        adoxq   %r12, %r10
        adcxq   %r12, %r10
        xorl    %r12d, %r12d
        movq    32(%rsi), %rdx
        mulxq   (%rsi), %rax, %rcx
        adcxq   %rax, %r15
        adoxq   %rcx, %r13
        movq    16(%rsi), %rdx
        mulxq   24(%rsi), %rax, %rcx
        adcxq   %rax, %r13
        adoxq   %rcx, %r8
        mulxq   32(%rsi), %rax, %rcx
        adcxq   %rax, %r8
        adoxq   %rcx, %r9
        mulxq   40(%rsi), %rax, %rcx
        adcxq   %rax, %r9
        adoxq   %rcx, %r10
        movq    24(%rsi), %rdx
        mulxq   40(%rsi), %rax, %r11
        adcxq   %rax, %r10
        adoxq   %r12, %r11
        movq    32(%rsi), %rdx
        mulxq   40(%rsi), %rax, %r12
        adcxq   %rax, %r11
        movl    $0, %eax
        adoxq   %rax, %r12
        adcxq   %rax, %r12
        xorl    %eax, %eax
        movq    (%rsi), %rdx
        mulxq   %rdx, %rax, %rdx
        movq    %rax, (%rsp)
        adcxq   %rbx, %rbx
        adoxq   %rdx, %rbx
        movq    8(%rsi), %rdx
        movq    %rbx, 8(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %rbp, %rbp
        adoxq   %rax, %rbp
        adcxq   %r14, %r14
        adoxq   %rdx, %r14
        movq    16(%rsi), %rdx
        movq    %rbp, 16(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %r15, %r15
        adoxq   %rax, %r15
        adcxq   %r13, %r13
        adoxq   %rdx, %r13
        movq    24(%rsi), %rdx
        movq    %r14, 24(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %r8, %r8
        adoxq   %rax, %r8
        adcxq   %r9, %r9
        adoxq   %rdx, %r9
        movq    32(%rsi), %rdx
        movq    %r15, 32(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %r10, %r10
        adoxq   %rax, %r10
        adcxq   %r11, %r11
        adoxq   %rdx, %r11
        movq    40(%rsi), %rdx
        movq    %r13, 40(%rsp)
        mulxq   %rdx, %rax, %r13
        adcxq   %r12, %r12
        adoxq   %rax, %r12
        movl    $0, %eax
        adcxq   %rax, %r13
        adoxq   %rax, %r13
        movq    $0,  48(%rsp)
        movq    24(%rsp), %rbx
        movq    32(%rsp), %rcx
        movq    40(%rsp), %rdx
        movq    48(%rsp), %rbp
        leaq    1(%rbp), %rsi
        movq    %rbp, %r14
        addq    %r11, %rbx
        adcq    %r12, %rcx
        adcq    %r13, %rdx
        adcq    %r12, %r8
        adcq    %r13, %r9
        adcq    $0, %r14
        movq    %r11, %rax
        shldq   $32, %r13, %rbp
        shldq   $32, %r12, %r13
        shldq   $32, %r11, %r12
        shlq    $32, %rax
        subq    %rax, %rbx
        sbbq    %r12, %rax
        sbbq    %r13, %r12
        sbbq    %rbp, %r13
        sbbq    $0, %rbp
        addq    %r11, %r12
        adcq    %rsi, %r13
        adcq    $0, %rbp
        addq    %rax, %rcx
        adcq    %r12, %rdx
        adcq    %r13, %r8
        adcq    %rbp, %r9
        adcq    %r14, %r10
        movl    $0, %ebp
        adcq    $0, %rbp
        movq    %rbp, %rsi
        movq    (%rsp), %r11
        movq    8(%rsp), %r12
        movq    16(%rsp), %r13
        movq    %rbp, %r14
        addq    %r8, %r11
        adcq    %r9, %r12
        adcq    %r10, %r13
        adcq    %r9, %rbx
        adcq    %r10, %rcx
        adcq    $0, %r14
        movq    %r8, %rax
        shldq   $32, %r10, %rbp
        shldq   $32, %r9, %r10
        shldq   $32, %r8, %r9
        shlq    $32, %rax
        subq    %rax, %r11
        sbbq    %r9, %rax
        sbbq    %r10, %r9
        sbbq    %rbp, %r10
        sbbq    $0, %rbp
        addq    %r8, %r9
        adcq    %rsi, %r10
        adcq    $0, %rbp
        addq    %rax, %r12
        adcq    %r9, %r13
        adcq    %r10, %rbx
        adcq    %rbp, %rcx
        adcq    %r14, %rdx
        movq    $-1, %rax
        adcq    $0, %rax
        notq    %rax
        movl    %eax, %r8d
        movq    %rax, %r9
        xorq    %r8, %r9
        leaq    (%rax,%rax), %r10
        subq    %r11, %r8
        sbbq    %r12, %r9
        sbbq    %r13, %r10
        movq    %rax, %r11
        sbbq    %rbx, %r11
        movq    %rax, %rbx
        sbbq    %rcx, %rbx
        sbbq    %rdx, %rax
        movq    %r8, (%rdi)
        movq    %r9, 8(%rdi)
        movq    %r10, 16(%rdi)
        movq    %r11, 24(%rdi)
        movq    %rbx, 32(%rdi)
        movq    %rax, 40(%rdi)
        CFI_INC_RSP(56)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_negsqr)

// ****************************************************************************
// Local routine lazyadd:
// z = a + b if that is below 2^384, else a + b - p_384 (%rdi = z, %rsi = a,
// %rdx = b; a <= p_384, b < 2^384), so z < 2^384 and z == a + b.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_lazyadd)

Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_lazyadd:
        CFI_START
        CFI_PUSH(%rbx)
        movq    (%rsi), %rax
        movq    8(%rsi), %rcx
        movq    16(%rsi), %r8
        movq    24(%rsi), %r9
        movq    32(%rsi), %r10
        movq    40(%rsi), %r11
        addq    (%rdx), %rax
        adcq    8(%rdx), %rcx
        adcq    16(%rdx), %r8
        adcq    24(%rdx), %r9
        adcq    32(%rdx), %r10
        adcq    40(%rdx), %r11
        sbbq    %rdx, %rdx
        movl    %edx, %esi
        movq    %rsi, %rbx
        negq    %rbx
        negq    %rdx
        addq    %rbx, %rax
        adcq    %rsi, %rcx
        adcq    %rdx, %r8
        adcq    $0, %r9
        adcq    $0, %r10
        adcq    $0, %r11
        movq    %rax, (%rdi)
        movq    %rcx, 8(%rdi)
        movq    %r8, 16(%rdi)
        movq    %r9, 24(%rdi)
        movq    %r10, 32(%rdi)
        movq    %r11, 40(%rdi)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_jsm_lazyadd)

#undef DIG
#undef FSCALE
#undef NEGM
#undef NSPACE
#undef PTR
#undef RES
#undef STATE
#undef TABA
#undef TABB
#undef U

// ----------------------------------------------------------------------------
// The fallback: a byte-identical copy of the standard ABI code of the previous
// version of this function, up to the address of its table, which is the
// first 3072 bytes (G, 3G, ..., 63G) of the table of this function. It is
// entered by a jump with the original arguments and returns to the caller.
// ----------------------------------------------------------------------------

        .balign 64, 0x90
        .skip   4, 0x90

// Size of individual field elements and points

#define NUMSIZE 48
#define JACSIZE (3*NUMSIZE)
#define AFFSIZE (2*NUMSIZE)

// Variables kept in callee-saved registers across the local subroutine calls

#define gtab %rbx
#define j %rbp
#define res %r12
#define digq %r13
#define digg %r14

// Intermediate variables on the stack. The first five are the ones used by
// the local subroutine "addchk" (checked mixed addition). Inside addchk the
// stack pointer is 8 lower because of the pushed return address, so those
// five also have "_C" versions with the offsets adjusted.

#define ACC 0
#define TMP 144
#define TABENT 288
#define ZZ2 384
#define ZZ3 432

#define ACC_C (8+ACC)
#define TMP_C (8+TMP)
#define TABENT_C (8+TABENT)
#define ZZ2_C (8+ZZ2)
#define ZZ3_C (8+ZZ3)

// The Jacobian table of P, 3 * P, ..., 15 * P, the same points in affine form,
// and the temporaries used for the conversion to affine form: the prefix
// products of the z coordinates, the running inverse and the inverse of the
// current z coordinate together with its square and cube.

#define JTAB 480
#define ATAB 1632
#define PRODZ 2400
#define INVP 2736
#define INVZ 2784
#define INVZ2 2832
#define INVZ3 2880

// Copies of the scalars, zero-extended to 7 words, and their wNAF digits
// (one signed byte per digit, 385 digits each)

#define SCALARQ 2928
#define SCALARG 2992
#define DIGQ 3056
#define DIGG 3456

#define NSPACE 3856

Lp384_jscalarmuldouble_VARIABLE_TIME_fb:
        CFI_START

// Real start of the standard ABI code.

        CFI_PUSH(%r15)
        CFI_PUSH(%r14)
        CFI_PUSH(%r13)
        CFI_PUSH(%r12)
        CFI_PUSH(%rbp)
        CFI_PUSH(%rbx)

        CFI_DEC_RSP(NSPACE)

// Preserve the "res" input argument and point at the table of G multiples

        movq    %rdi, res
        leaq    S2N_BN_SYMBOL(p384_jscalarmuldouble_VARIABLE_TIME_table)(%rip), gtab

// Copy bscalar to "scalarg", zero-extended to 7 words, and zero the top
// word of "scalarq"

        movq    (%rcx), %rax
        movq    %rax, SCALARG(%rsp)
        movq    8(%rcx), %rax
        movq    %rax, SCALARG+8(%rsp)
        movq    16(%rcx), %rax
        movq    %rax, SCALARG+16(%rsp)
        movq    24(%rcx), %rax
        movq    %rax, SCALARG+24(%rsp)
        movq    32(%rcx), %rax
        movq    %rax, SCALARG+32(%rsp)
        movq    40(%rcx), %rax
        movq    %rax, SCALARG+40(%rsp)
        xorl    %eax, %eax
        movq    %rax, SCALARG+48(%rsp)
        movq    %rax, SCALARQ+48(%rsp)

// Test whether the input point is the point at infinity (z = 0). In that
// case replace the point by G and the scalar by 0: this gives the same
// result, and the point used for the table then always has order n_384.
// In the following, ZF is set iff the point is at infinity, and then %rax
// is zero.

        movq    96(%rdx), %rax
        orq     104(%rdx), %rax
        orq     112(%rdx), %rax
        orq     120(%rdx), %rax
        orq     128(%rdx), %rax
        orq     136(%rdx), %rax

// Copy the scalar, or 0, to the low 6 words of "scalarq"

        movq    (%rsi), %r8
        cmovzq  %rax, %r8
        movq    %r8, SCALARQ(%rsp)
        movq    8(%rsi), %r8
        cmovzq  %rax, %r8
        movq    %r8, SCALARQ+8(%rsp)
        movq    16(%rsi), %r8
        cmovzq  %rax, %r8
        movq    %r8, SCALARQ+16(%rsp)
        movq    24(%rsi), %r8
        cmovzq  %rax, %r8
        movq    %r8, SCALARQ+24(%rsp)
        movq    32(%rsi), %r8
        cmovzq  %rax, %r8
        movq    %r8, SCALARQ+32(%rsp)
        movq    40(%rsi), %r8
        cmovzq  %rax, %r8
        movq    %r8, SCALARQ+40(%rsp)

// Set the first Jacobian table entry to the point, or to G with z = 1

        movq    (%rdx), %r8
        cmovzq  (gtab), %r8
        movq    %r8, JTAB(%rsp)
        movq    8(%rdx), %r8
        cmovzq  8(gtab), %r8
        movq    %r8, JTAB+8(%rsp)
        movq    16(%rdx), %r8
        cmovzq  16(gtab), %r8
        movq    %r8, JTAB+16(%rsp)
        movq    24(%rdx), %r8
        cmovzq  24(gtab), %r8
        movq    %r8, JTAB+24(%rsp)
        movq    32(%rdx), %r8
        cmovzq  32(gtab), %r8
        movq    %r8, JTAB+32(%rsp)
        movq    40(%rdx), %r8
        cmovzq  40(gtab), %r8
        movq    %r8, JTAB+40(%rsp)
        movq    48(%rdx), %r8
        cmovzq  48(gtab), %r8
        movq    %r8, JTAB+48(%rsp)
        movq    56(%rdx), %r8
        cmovzq  56(gtab), %r8
        movq    %r8, JTAB+56(%rsp)
        movq    64(%rdx), %r8
        cmovzq  64(gtab), %r8
        movq    %r8, JTAB+64(%rsp)
        movq    72(%rdx), %r8
        cmovzq  72(gtab), %r8
        movq    %r8, JTAB+72(%rsp)
        movq    80(%rdx), %r8
        cmovzq  80(gtab), %r8
        movq    %r8, JTAB+80(%rsp)
        movq    88(%rdx), %r8
        cmovzq  88(gtab), %r8
        movq    %r8, JTAB+88(%rsp)
        movq    96(%rdx), %r8
        movq    $0x0000000000000001, %r9
        cmovzq  %r9, %r8
        movq    %r8, JTAB+96(%rsp)
        movq    104(%rdx), %r8
        cmovzq  %rax, %r8
        movq    %r8, JTAB+104(%rsp)
        movq    112(%rdx), %r8
        cmovzq  %rax, %r8
        movq    %r8, JTAB+112(%rsp)
        movq    120(%rdx), %r8
        cmovzq  %rax, %r8
        movq    %r8, JTAB+120(%rsp)
        movq    128(%rdx), %r8
        cmovzq  %rax, %r8
        movq    %r8, JTAB+128(%rsp)
        movq    136(%rdx), %r8
        cmovzq  %rax, %r8
        movq    %r8, JTAB+136(%rsp)

// Recode the scalars in wNAF form, width 5 for scalar and 7 for bscalar

        leaq    DIGQ(%rsp), %rdi
        leaq    SCALARQ(%rsp), %rsi
        movl    $5, %edx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_recode)

        leaq    DIGG(%rsp), %rdi
        leaq    SCALARG(%rsp), %rsi
        movl    $7, %edx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_recode)

// Compute the odd multiples P, 3 * P, ..., 15 * P in Jacobian form as
// successive sums with 2 * P, which is put in "tmp". Since P has order
// n_384, none of these additions is exceptional.

        leaq    TMP(%rsp), %rdi
        leaq    JTAB(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_p384_jdouble)

        leaq    JTAB+JACSIZE*1(%rsp), %rdi
        leaq    JTAB(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_p384_jadd)

        leaq    JTAB+JACSIZE*2(%rsp), %rdi
        leaq    JTAB+JACSIZE*1(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_p384_jadd)

        leaq    JTAB+JACSIZE*3(%rsp), %rdi
        leaq    JTAB+JACSIZE*2(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_p384_jadd)

        leaq    JTAB+JACSIZE*4(%rsp), %rdi
        leaq    JTAB+JACSIZE*3(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_p384_jadd)

        leaq    JTAB+JACSIZE*5(%rsp), %rdi
        leaq    JTAB+JACSIZE*4(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_p384_jadd)

        leaq    JTAB+JACSIZE*6(%rsp), %rdi
        leaq    JTAB+JACSIZE*5(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_p384_jadd)

        leaq    JTAB+JACSIZE*7(%rsp), %rdi
        leaq    JTAB+JACSIZE*6(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_p384_jadd)

// Convert the table entries to affine form in "atab" with a single modular
// inversion (Montgomery's simultaneous inversion trick). All of them are
// finite, so all their z coordinates are nonzero. First compute the prefix
// products z_0 * ... * z_k for k = 1, ..., 7 (modular multiplications).

        leaq    PRODZ(%rsp), %rdi
        leaq    JTAB+2*NUMSIZE(%rsp), %rsi
        leaq    JTAB+JACSIZE*1+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    PRODZ+NUMSIZE*1(%rsp), %rdi
        leaq    PRODZ(%rsp), %rsi
        leaq    JTAB+JACSIZE*2+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    PRODZ+NUMSIZE*2(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*1(%rsp), %rsi
        leaq    JTAB+JACSIZE*3+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    PRODZ+NUMSIZE*3(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*2(%rsp), %rsi
        leaq    JTAB+JACSIZE*4+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    PRODZ+NUMSIZE*4(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*3(%rsp), %rsi
        leaq    JTAB+JACSIZE*5+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    PRODZ+NUMSIZE*5(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*4(%rsp), %rsi
        leaq    JTAB+JACSIZE*6+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    PRODZ+NUMSIZE*6(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*5(%rsp), %rsi
        leaq    JTAB+JACSIZE*7+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

// Invert the full product

        leaq    INVP(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*6(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_inv_p384)

// Now for k = 7, ..., 1 get the inverse of z_k as invp * (z_0 * ... * z_{k-1})
// and update invp := invp * z_k, the inverse of z_0 * ... * z_{k-1}. Use the
// inverse of z_k to convert entry k, x := x / z_k^2 and y := y / z_k^3,
// and finally convert entry 0 the same way using invp = 1 / z_0.

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*5(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*7+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

// Convert entry 7

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    ATAB+AFFSIZE*7(%rsp), %rdi
        leaq    JTAB+JACSIZE*7(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    ATAB+AFFSIZE*7+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*7+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*4(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*6+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

// Convert entry 6

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    ATAB+AFFSIZE*6(%rsp), %rdi
        leaq    JTAB+JACSIZE*6(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    ATAB+AFFSIZE*6+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*6+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*3(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*5+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

// Convert entry 5

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    ATAB+AFFSIZE*5(%rsp), %rdi
        leaq    JTAB+JACSIZE*5(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    ATAB+AFFSIZE*5+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*5+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*2(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*4+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

// Convert entry 4

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    ATAB+AFFSIZE*4(%rsp), %rdi
        leaq    JTAB+JACSIZE*4(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    ATAB+AFFSIZE*4+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*4+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*1(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*3+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

// Convert entry 3

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    ATAB+AFFSIZE*3(%rsp), %rdi
        leaq    JTAB+JACSIZE*3(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    ATAB+AFFSIZE*3+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*3+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*2+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

// Convert entry 2

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    ATAB+AFFSIZE*2(%rsp), %rdi
        leaq    JTAB+JACSIZE*2(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    ATAB+AFFSIZE*2+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*2+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*1+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

// Convert entry 1

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    ATAB+AFFSIZE*1(%rsp), %rdi
        leaq    JTAB+JACSIZE*1(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    ATAB+AFFSIZE*1+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*1+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

// Convert entry 0

        leaq    INVZ2(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    INVP(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVP(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    ATAB(%rsp), %rdi
        leaq    JTAB(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    ATAB+NUMSIZE(%rsp), %rdi
        leaq    JTAB+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

// Initialize the accumulator to the point at infinity (all zeros)

        xorl    %eax, %eax
        movq    %rax, ACC(%rsp)
        movq    %rax, ACC+8(%rsp)
        movq    %rax, ACC+16(%rsp)
        movq    %rax, ACC+24(%rsp)
        movq    %rax, ACC+32(%rsp)
        movq    %rax, ACC+40(%rsp)
        movq    %rax, ACC+48(%rsp)
        movq    %rax, ACC+56(%rsp)
        movq    %rax, ACC+64(%rsp)
        movq    %rax, ACC+72(%rsp)
        movq    %rax, ACC+80(%rsp)
        movq    %rax, ACC+88(%rsp)
        movq    %rax, ACC+96(%rsp)
        movq    %rax, ACC+104(%rsp)
        movq    %rax, ACC+112(%rsp)
        movq    %rax, ACC+120(%rsp)
        movq    %rax, ACC+128(%rsp)
        movq    %rax, ACC+136(%rsp)

// Main loop over the digit positions from the top, j = 384, ..., 0: double
// the accumulator, then add the signed table entries for the two digits
// at position j (if they are nonzero) with checked mixed additions. The
// digit bytes are loaded zero-extended and then sign-extended arithmetically.

        leaq    DIGQ(%rsp), digq
        leaq    DIGG(%rsp), digg
        movl    $384, %ebp

Lp384_jscalarmuldouble_VARIABLE_TIME_fb_mainloop:
        leaq    ACC(%rsp), %rdi
        leaq    ACC(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_p384_jdouble)

        movzbl (digq,j), %esi
        testl   %esi, %esi
        jz      Lp384_jscalarmuldouble_VARIABLE_TIME_fb_skipq
        xorl    $0x80, %esi
        subq    $0x80, %rsi
        leaq    ATAB(%rsp), %rdi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_addchk)
Lp384_jscalarmuldouble_VARIABLE_TIME_fb_skipq:

        movzbl (digg,j), %esi
        testl   %esi, %esi
        jz      Lp384_jscalarmuldouble_VARIABLE_TIME_fb_skipg
        xorl    $0x80, %esi
        subq    $0x80, %rsi
        movq    gtab, %rdi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_addchk)
Lp384_jscalarmuldouble_VARIABLE_TIME_fb_skipg:

        subq    $1, j
        jnc     Lp384_jscalarmuldouble_VARIABLE_TIME_fb_mainloop

// Copy the result to the output

        movq    ACC(%rsp), %rax
        movq    %rax, (res)
        movq    ACC+8(%rsp), %rax
        movq    %rax, 8(res)
        movq    ACC+16(%rsp), %rax
        movq    %rax, 16(res)
        movq    ACC+24(%rsp), %rax
        movq    %rax, 24(res)
        movq    ACC+32(%rsp), %rax
        movq    %rax, 32(res)
        movq    ACC+40(%rsp), %rax
        movq    %rax, 40(res)
        movq    ACC+48(%rsp), %rax
        movq    %rax, 48(res)
        movq    ACC+56(%rsp), %rax
        movq    %rax, 56(res)
        movq    ACC+64(%rsp), %rax
        movq    %rax, 64(res)
        movq    ACC+72(%rsp), %rax
        movq    %rax, 72(res)
        movq    ACC+80(%rsp), %rax
        movq    %rax, 80(res)
        movq    ACC+88(%rsp), %rax
        movq    %rax, 88(res)
        movq    ACC+96(%rsp), %rax
        movq    %rax, 96(res)
        movq    ACC+104(%rsp), %rax
        movq    %rax, 104(res)
        movq    ACC+112(%rsp), %rax
        movq    %rax, 112(res)
        movq    ACC+120(%rsp), %rax
        movq    %rax, 120(res)
        movq    ACC+128(%rsp), %rax
        movq    %rax, 128(res)
        movq    ACC+136(%rsp), %rax
        movq    %rax, 136(res)

// Restore stack and registers and return

        CFI_INC_RSP(NSPACE)
        CFI_POP(%rbx)
        CFI_POP(%rbp)
        CFI_POP(%r12)
        CFI_POP(%r13)
        CFI_POP(%r14)
        CFI_POP(%r15)
        CFI_RET

// ----------------------------------------------------------------------------
// Local subroutine: wNAF recoding of a scalar k < 2^384. RDI points at the
// output, 385 signed bytes d_0, ..., d_384; RSI at k as 7 words, the top one
// zero; RDX is the width w (2 <= w <= 8). The digits are each zero or odd
// with |d_i| < 2^(w-1), and k = sum_i d_i * 2^i. A window "win" of bits of
// the remaining number (between 0 and 2^w) is kept: if it is odd the digit
// is its signed residue mod 2^w and the window becomes 0 or 2^w, otherwise
// the digit is 0; then it is halved and the next bit of k added at the top.
// Registers: %r8 = w, %r9 = 0, %r10 = 2^(w-1), %r11 = i, %rax = win.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_recode)

Lp384_jscalarmuldouble_VARIABLE_TIME_fb_recode:
        CFI_START
        movq    %rdx, %r8
        movl    %edx, %ecx
        movl    $1, %r9d
        shlq    %cl, %r9
        decl    %ecx
        movl    $1, %r10d
        shlq    %cl, %r10
        decq    %r9
        movq    (%rsi), %rax
        andq    %r9, %rax
        xorl    %r9d, %r9d
        xorl    %r11d, %r11d
Lp384_jscalarmuldouble_VARIABLE_TIME_fb_recode_loop:
        movq    %rax, %rcx
        andq    %r10, %rcx
        leaq    (%rcx,%rcx), %rdx
        negq    %rdx
        addq    %rax, %rdx
        shrq    $1, %rax
        cmovcq  %rcx, %rax
        cmovncq %r9, %rdx
        movb     %dl, (%rdi,%r11)
        leaq    (%r11,%r8), %rcx
        movq    %rcx, %rdx
        shrq    $6, %rdx
        movq    (%rsi,%rdx,8), %rdx
        shrq    %cl, %rdx
        andl    $1, %edx
        negq    %rdx
        andq    %r10, %rdx
        addq    %rdx, %rax
        incq    %r11
        cmpq    $385, %r11
        jnz     Lp384_jscalarmuldouble_VARIABLE_TIME_fb_recode_loop
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_recode)

// ----------------------------------------------------------------------------
// Local subroutine: checked mixed addition acc := acc + T or acc - T, where
// RDI points at an affine table whose entry i (at RDI + 96 * i) is (2 * i + 1)
// times some point, RSI is a nonzero odd digit d, and T is the entry
// (|d| - 1) / 2, subtracted if d < 0. All cases are handled (in variable
// time): the mixed addition gives z = 0 exactly when acc = T or acc = -T,
// and those two cases are distinguished by comparing the y coordinates.
// Only %rax, %rcx, %rdx, %rsi, %rdi and %r8-r10 are modified here; the local
// subroutines called preserve %rbx, %rbp and %r12-r15.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_addchk)

Lp384_jscalarmuldouble_VARIABLE_TIME_fb_addchk:
        CFI_START

// Point at the table entry, RDI + 96 * (|d| >> 1)

        movq    %rsi, %rax
        negq    %rax
        cmovs   %rsi, %rax
        shrq    $1, %rax
        leaq    (%rax,%rax,2), %rax
        shlq    $5, %rax
        addq    %rax, %rdi

// Copy it to "tabent", with y replaced by p_384 - y if d < 0

        movq    (%rdi), %rax
        movq    %rax, TABENT_C(%rsp)
        movq    8(%rdi), %rax
        movq    %rax, TABENT_C+8(%rsp)
        movq    16(%rdi), %rax
        movq    %rax, TABENT_C+16(%rsp)
        movq    24(%rdi), %rax
        movq    %rax, TABENT_C+24(%rsp)
        movq    32(%rdi), %rax
        movq    %rax, TABENT_C+32(%rsp)
        movq    40(%rdi), %rax
        movq    %rax, TABENT_C+40(%rsp)
        movq    $0x00000000ffffffff, %rax
        subq    48(%rdi), %rax
        movq    $0xffffffff00000000, %rcx
        sbbq    56(%rdi), %rcx
        movq    $0xfffffffffffffffe, %rdx
        sbbq    64(%rdi), %rdx
        movq    $0xffffffffffffffff, %r8
        sbbq    72(%rdi), %r8
        movq    $0xffffffffffffffff, %r9
        sbbq    80(%rdi), %r9
        movq    $0xffffffffffffffff, %r10
        sbbq    88(%rdi), %r10
        testq   %rsi, %rsi
        cmovns  48(%rdi), %rax
        cmovns  56(%rdi), %rcx
        cmovns  64(%rdi), %rdx
        cmovns  72(%rdi), %r8
        cmovns  80(%rdi), %r9
        cmovns  88(%rdi), %r10
        movq    %rax, TABENT_C+48(%rsp)
        movq    %rcx, TABENT_C+56(%rsp)
        movq    %rdx, TABENT_C+64(%rsp)
        movq    %r8, TABENT_C+72(%rsp)
        movq    %r9, TABENT_C+80(%rsp)
        movq    %r10, TABENT_C+88(%rsp)

// Mixed addition tmp := acc + tabent

        leaq    TMP_C(%rsp), %rdi
        leaq    ACC_C(%rsp), %rsi
        leaq    TABENT_C(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_p384_jmixadd)

// If its z coordinate is nonzero, it is the sum: copy it to acc

        movq    TMP_C+96(%rsp), %rax
        orq     TMP_C+104(%rsp), %rax
        orq     TMP_C+112(%rsp), %rax
        orq     TMP_C+120(%rsp), %rax
        orq     TMP_C+128(%rsp), %rax
        orq     TMP_C+136(%rsp), %rax
        jnz     Lp384_jscalarmuldouble_VARIABLE_TIME_fb_addchk_copy

// Otherwise acc = T or acc = -T. If y(acc) = y(T) * z(acc)^3 then acc = T
// and the sum is 2 * acc, computed in place. Otherwise acc = -T and the sum
// is the point at infinity, which "tmp" already represents (z = 0).

        leaq    ZZ2_C(%rsp), %rdi
        leaq    ACC_C+96(%rsp), %rsi
        leaq    ACC_C+96(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    ZZ3_C(%rsp), %rdi
        leaq    ZZ2_C(%rsp), %rsi
        leaq    ACC_C+96(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        leaq    ZZ2_C(%rsp), %rdi
        leaq    TABENT_C+48(%rsp), %rsi
        leaq    ZZ3_C(%rsp), %rdx
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

        movq    ZZ2_C(%rsp), %rax
        xorq    ACC_C+48(%rsp), %rax
        movq    ZZ2_C+8(%rsp), %rcx
        xorq    ACC_C+56(%rsp), %rcx
        movq    ZZ2_C+16(%rsp), %rdx
        xorq    ACC_C+64(%rsp), %rdx
        movq    ZZ2_C+24(%rsp), %r8
        xorq    ACC_C+72(%rsp), %r8
        movq    ZZ2_C+32(%rsp), %r9
        xorq    ACC_C+80(%rsp), %r9
        movq    ZZ2_C+40(%rsp), %r10
        xorq    ACC_C+88(%rsp), %r10
        orq     %rcx, %rax
        orq     %r8, %rdx
        orq     %r10, %r9
        orq     %rdx, %rax
        orq     %r9, %rax
        jnz     Lp384_jscalarmuldouble_VARIABLE_TIME_fb_addchk_copy

        leaq    ACC_C(%rsp), %rdi
        leaq    ACC_C(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_p384_jdouble)
        jmp     Lp384_jscalarmuldouble_VARIABLE_TIME_fb_addchk_end

Lp384_jscalarmuldouble_VARIABLE_TIME_fb_addchk_copy:
        movq    TMP_C(%rsp), %rax
        movq    %rax, ACC_C(%rsp)
        movq    TMP_C+8(%rsp), %rax
        movq    %rax, ACC_C+8(%rsp)
        movq    TMP_C+16(%rsp), %rax
        movq    %rax, ACC_C+16(%rsp)
        movq    TMP_C+24(%rsp), %rax
        movq    %rax, ACC_C+24(%rsp)
        movq    TMP_C+32(%rsp), %rax
        movq    %rax, ACC_C+32(%rsp)
        movq    TMP_C+40(%rsp), %rax
        movq    %rax, ACC_C+40(%rsp)
        movq    TMP_C+48(%rsp), %rax
        movq    %rax, ACC_C+48(%rsp)
        movq    TMP_C+56(%rsp), %rax
        movq    %rax, ACC_C+56(%rsp)
        movq    TMP_C+64(%rsp), %rax
        movq    %rax, ACC_C+64(%rsp)
        movq    TMP_C+72(%rsp), %rax
        movq    %rax, ACC_C+72(%rsp)
        movq    TMP_C+80(%rsp), %rax
        movq    %rax, ACC_C+80(%rsp)
        movq    TMP_C+88(%rsp), %rax
        movq    %rax, ACC_C+88(%rsp)
        movq    TMP_C+96(%rsp), %rax
        movq    %rax, ACC_C+96(%rsp)
        movq    TMP_C+104(%rsp), %rax
        movq    %rax, ACC_C+104(%rsp)
        movq    TMP_C+112(%rsp), %rax
        movq    %rax, ACC_C+112(%rsp)
        movq    TMP_C+120(%rsp), %rax
        movq    %rax, ACC_C+120(%rsp)
        movq    TMP_C+128(%rsp), %rax
        movq    %rax, ACC_C+128(%rsp)
        movq    TMP_C+136(%rsp), %rax
        movq    %rax, ACC_C+136(%rsp)

Lp384_jscalarmuldouble_VARIABLE_TIME_fb_addchk_end:
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_addchk)

// Local copies of subroutines. The point operations p384_jadd, p384_jdouble
// and p384_jmixadd are the library code with each field multiplication and
// squaring done by a call of the local copy of bignum_mul_p384 or
// bignum_sqr_p384, followed by a reload of the pointers that the call
// overwrites; the other subroutines are complete clones.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_p384_jadd)

Lp384_jscalarmuldouble_VARIABLE_TIME_fb_p384_jadd:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(408)
        movq    %rsi, 0x150(%rsp)
        movq    %rdx, 0x158(%rsp)
        movq    %rdi, 0x190(%rsp)
        movq    0x158(%rsp), %rcx
        leaq    0x30(%rcx), %rdx
        leaq    (%rsp), %rdi
        leaq    0x60(%rsi), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        movq    0x150(%rsp), %rsi
        leaq    0x30(%rsp), %rdi
        leaq    0x60(%rsi), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_sqr_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        leaq    0x30(%rsi), %rdx
        leaq    0x60(%rsp), %rdi
        leaq    0x60(%rcx), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        movq    0x158(%rsp), %rsi
        leaq    0x90(%rsp), %rdi
        leaq    0x60(%rsi), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_sqr_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        movq    0x158(%rsp), %rcx
        leaq    (%rcx), %rdx
        leaq    0xc0(%rsp), %rdi
        leaq    0x30(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        movq    0x150(%rsp), %rsi
        leaq    (%rsi), %rdx
        leaq    0xf0(%rsp), %rdi
        leaq    0x90(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        leaq    0x60(%rsp), %rdx
        leaq    0x60(%rsp), %rdi
        leaq    0x90(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        movq    0xc0(%rsp), %rax
        subq    0xf0(%rsp), %rax
        movq    0xc8(%rsp), %rdx
        sbbq    0xf8(%rsp), %rdx
        movq    0xd0(%rsp), %r8
        sbbq    0x100(%rsp), %r8
        movq    0xd8(%rsp), %r9
        sbbq    0x108(%rsp), %r9
        movq    0xe0(%rsp), %r10
        sbbq    0x110(%rsp), %r10
        movq    0xe8(%rsp), %r11
        sbbq    0x118(%rsp), %r11
        sbbq    %rcx, %rcx
        movl    $0xffffffff, %esi
        andq    %rsi, %rcx
        xorq    %rsi, %rsi
        subq    %rcx, %rsi
        subq    %rsi, %rax
        movq    %rax, 0x90(%rsp)
        sbbq    %rcx, %rdx
        movq    %rdx, 0x98(%rsp)
        sbbq    %rax, %rax
        andq    %rsi, %rcx
        negq    %rax
        sbbq    %rcx, %r8
        movq    %r8, 0xa0(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0xa8(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0xb0(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0xb8(%rsp)
        leaq    (%rsp), %rdx
        leaq    (%rsp), %rdi
        leaq    0x30(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        movq    (%rsp), %rax
        subq    0x60(%rsp), %rax
        movq    0x8(%rsp), %rdx
        sbbq    0x68(%rsp), %rdx
        movq    0x10(%rsp), %r8
        sbbq    0x70(%rsp), %r8
        movq    0x18(%rsp), %r9
        sbbq    0x78(%rsp), %r9
        movq    0x20(%rsp), %r10
        sbbq    0x80(%rsp), %r10
        movq    0x28(%rsp), %r11
        sbbq    0x88(%rsp), %r11
        sbbq    %rcx, %rcx
        movl    $0xffffffff, %esi
        andq    %rsi, %rcx
        xorq    %rsi, %rsi
        subq    %rcx, %rsi
        subq    %rsi, %rax
        movq    %rax, (%rsp)
        sbbq    %rcx, %rdx
        movq    %rdx, 0x8(%rsp)
        sbbq    %rax, %rax
        andq    %rsi, %rcx
        negq    %rax
        sbbq    %rcx, %r8
        movq    %r8, 0x10(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0x18(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0x20(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x28(%rsp)
        leaq    0x30(%rsp), %rdi
        leaq    0x90(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_sqr_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        leaq    0x120(%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_sqr_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        leaq    0xf0(%rsp), %rdx
        leaq    0xf0(%rsp), %rdi
        leaq    0x30(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        leaq    0xc0(%rsp), %rdx
        leaq    0x30(%rsp), %rdi
        leaq    0x30(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        movq    0x120(%rsp), %rax
        subq    0xf0(%rsp), %rax
        movq    0x128(%rsp), %rdx
        sbbq    0xf8(%rsp), %rdx
        movq    0x130(%rsp), %r8
        sbbq    0x100(%rsp), %r8
        movq    0x138(%rsp), %r9
        sbbq    0x108(%rsp), %r9
        movq    0x140(%rsp), %r10
        sbbq    0x110(%rsp), %r10
        movq    0x148(%rsp), %r11
        sbbq    0x118(%rsp), %r11
        sbbq    %rcx, %rcx
        movl    $0xffffffff, %esi
        andq    %rsi, %rcx
        xorq    %rsi, %rsi
        subq    %rcx, %rsi
        subq    %rsi, %rax
        movq    %rax, 0x120(%rsp)
        sbbq    %rcx, %rdx
        movq    %rdx, 0x128(%rsp)
        sbbq    %rax, %rax
        andq    %rsi, %rcx
        negq    %rax
        sbbq    %rcx, %r8
        movq    %r8, 0x130(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0x138(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0x140(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x148(%rsp)
        movq    0x30(%rsp), %rax
        subq    0xf0(%rsp), %rax
        movq    0x38(%rsp), %rdx
        sbbq    0xf8(%rsp), %rdx
        movq    0x40(%rsp), %r8
        sbbq    0x100(%rsp), %r8
        movq    0x48(%rsp), %r9
        sbbq    0x108(%rsp), %r9
        movq    0x50(%rsp), %r10
        sbbq    0x110(%rsp), %r10
        movq    0x58(%rsp), %r11
        sbbq    0x118(%rsp), %r11
        sbbq    %rcx, %rcx
        movl    $0xffffffff, %esi
        andq    %rsi, %rcx
        xorq    %rsi, %rsi
        subq    %rcx, %rsi
        subq    %rsi, %rax
        movq    %rax, 0xc0(%rsp)
        sbbq    %rcx, %rdx
        movq    %rdx, 0xc8(%rsp)
        sbbq    %rax, %rax
        andq    %rsi, %rcx
        negq    %rax
        sbbq    %rcx, %r8
        movq    %r8, 0xd0(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0xd8(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0xe0(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0xe8(%rsp)
        movq    0x120(%rsp), %rax
        subq    0x30(%rsp), %rax
        movq    0x128(%rsp), %rdx
        sbbq    0x38(%rsp), %rdx
        movq    0x130(%rsp), %r8
        sbbq    0x40(%rsp), %r8
        movq    0x138(%rsp), %r9
        sbbq    0x48(%rsp), %r9
        movq    0x140(%rsp), %r10
        sbbq    0x50(%rsp), %r10
        movq    0x148(%rsp), %r11
        sbbq    0x58(%rsp), %r11
        sbbq    %rcx, %rcx
        movl    $0xffffffff, %esi
        andq    %rsi, %rcx
        xorq    %rsi, %rsi
        subq    %rcx, %rsi
        subq    %rsi, %rax
        movq    %rax, 0x120(%rsp)
        sbbq    %rcx, %rdx
        movq    %rdx, 0x128(%rsp)
        sbbq    %rax, %rax
        andq    %rsi, %rcx
        negq    %rax
        sbbq    %rcx, %r8
        movq    %r8, 0x130(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0x138(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0x140(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x148(%rsp)
        movq    0x150(%rsp), %rsi
        leaq    0x60(%rsi), %rdx
        leaq    0x90(%rsp), %rdi
        leaq    0x90(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        movq    0xf0(%rsp), %rax
        subq    0x120(%rsp), %rax
        movq    0xf8(%rsp), %rdx
        sbbq    0x128(%rsp), %rdx
        movq    0x100(%rsp), %r8
        sbbq    0x130(%rsp), %r8
        movq    0x108(%rsp), %r9
        sbbq    0x138(%rsp), %r9
        movq    0x110(%rsp), %r10
        sbbq    0x140(%rsp), %r10
        movq    0x118(%rsp), %r11
        sbbq    0x148(%rsp), %r11
        sbbq    %rcx, %rcx
        movl    $0xffffffff, %esi
        andq    %rsi, %rcx
        xorq    %rsi, %rsi
        subq    %rcx, %rsi
        subq    %rsi, %rax
        movq    %rax, 0xf0(%rsp)
        sbbq    %rcx, %rdx
        movq    %rdx, 0xf8(%rsp)
        sbbq    %rax, %rax
        andq    %rsi, %rcx
        negq    %rax
        sbbq    %rcx, %r8
        movq    %r8, 0x100(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0x108(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0x110(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x118(%rsp)
        leaq    0x60(%rsp), %rdx
        leaq    0xc0(%rsp), %rdi
        leaq    0xc0(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        leaq    0xf0(%rsp), %rdx
        leaq    0xf0(%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        movq    0x158(%rsp), %rcx
        leaq    0x60(%rcx), %rdx
        leaq    0x90(%rsp), %rdi
        leaq    0x90(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)
        movq    0x150(%rsp), %rsi
        movq    0x158(%rsp), %rcx
        movq    0xf0(%rsp), %rax
        subq    0xc0(%rsp), %rax
        movq    0xf8(%rsp), %rdx
        sbbq    0xc8(%rsp), %rdx
        movq    0x100(%rsp), %r8
        sbbq    0xd0(%rsp), %r8
        movq    0x108(%rsp), %r9
        sbbq    0xd8(%rsp), %r9
        movq    0x110(%rsp), %r10
        sbbq    0xe0(%rsp), %r10
        movq    0x118(%rsp), %r11
        sbbq    0xe8(%rsp), %r11
        sbbq    %rcx, %rcx
        movl    $0xffffffff, %esi
        andq    %rsi, %rcx
        xorq    %rsi, %rsi
        subq    %rcx, %rsi
        subq    %rsi, %rax
        movq    %rax, 0xf0(%rsp)
        sbbq    %rcx, %rdx
        movq    %rdx, 0xf8(%rsp)
        sbbq    %rax, %rax
        andq    %rsi, %rcx
        negq    %rax
        sbbq    %rcx, %r8
        movq    %r8, 0x100(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0x108(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0x110(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x118(%rsp)
        movq    0x190(%rsp), %rdi
        movq    0x158(%rsp), %rcx
        movq    0x60(%rcx), %r8
        movq    0x68(%rcx), %r9
        movq    0x70(%rcx), %r10
        movq    0x78(%rcx), %r11
        movq    0x80(%rcx), %rbx
        movq    0x88(%rcx), %rbp
        movq    %r8, %rax
        movq    %r9, %rdx
        orq     %r10, %rax
        orq     %r11, %rdx
        orq     %rbx, %rax
        orq     %rbp, %rdx
        orq     %rdx, %rax
        negq    %rax
        sbbq    %rax, %rax
        movq    0x150(%rsp), %rsi
        movq    0x60(%rsi), %r12
        movq    0x68(%rsi), %r13
        movq    0x70(%rsi), %r14
        movq    0x78(%rsi), %r15
        movq    0x80(%rsi), %rdx
        movq    0x88(%rsi), %rcx
        cmovzq  %r12, %r8
        cmovzq  %r13, %r9
        cmovzq  %r14, %r10
        cmovzq  %r15, %r11
        cmovzq  %rdx, %rbx
        cmovzq  %rcx, %rbp
        orq     %r13, %r12
        orq     %r15, %r14
        orq     %rcx, %rdx
        orq     %r14, %r12
        orq     %r12, %rdx
        negq    %rdx
        sbbq    %rdx, %rdx
        cmpq    %rdx, %rax
        cmovzq  0x90(%rsp), %r8
        cmovzq  0x98(%rsp), %r9
        cmovzq  0xa0(%rsp), %r10
        cmovzq  0xa8(%rsp), %r11
        cmovzq  0xb0(%rsp), %rbx
        cmovzq  0xb8(%rsp), %rbp
        movq    %r8, 0x90(%rsp)
        movq    %r9, 0x98(%rsp)
        movq    %r10, 0xa0(%rsp)
        movq    %r11, 0xa8(%rsp)
        movq    %rbx, 0xb0(%rsp)
        movq    %rbp, 0xb8(%rsp)
        movq    0x158(%rsp), %rcx
        movq    0x150(%rsp), %rsi
        movq    0x120(%rsp), %r8
        cmovbq  (%rsi), %r8
        cmovnbe (%rcx), %r8
        movq    0x128(%rsp), %r9
        cmovbq  0x8(%rsi), %r9
        cmovnbe 0x8(%rcx), %r9
        movq    0x130(%rsp), %r10
        cmovbq  0x10(%rsi), %r10
        cmovnbe 0x10(%rcx), %r10
        movq    0x138(%rsp), %r11
        cmovbq  0x18(%rsi), %r11
        cmovnbe 0x18(%rcx), %r11
        movq    0x140(%rsp), %rbx
        cmovbq  0x20(%rsi), %rbx
        cmovnbe 0x20(%rcx), %rbx
        movq    0x148(%rsp), %rbp
        cmovbq  0x28(%rsi), %rbp
        cmovnbe 0x28(%rcx), %rbp
        movq    0xf0(%rsp), %r12
        cmovbq  0x30(%rsi), %r12
        cmovnbe 0x30(%rcx), %r12
        movq    0xf8(%rsp), %r13
        cmovbq  0x38(%rsi), %r13
        cmovnbe 0x38(%rcx), %r13
        movq    0x100(%rsp), %r14
        cmovbq  0x40(%rsi), %r14
        cmovnbe 0x40(%rcx), %r14
        movq    0x108(%rsp), %r15
        cmovbq  0x48(%rsi), %r15
        cmovnbe 0x48(%rcx), %r15
        movq    0x110(%rsp), %rdx
        cmovbq  0x50(%rsi), %rdx
        cmovnbe 0x50(%rcx), %rdx
        movq    0x118(%rsp), %rax
        cmovbq  0x58(%rsi), %rax
        cmovnbe 0x58(%rcx), %rax
        movq    %r8, (%rdi)
        movq    %r9, 0x8(%rdi)
        movq    %r10, 0x10(%rdi)
        movq    %r11, 0x18(%rdi)
        movq    %rbx, 0x20(%rdi)
        movq    %rbp, 0x28(%rdi)
        movq    0x90(%rsp), %r8
        movq    0x98(%rsp), %r9
        movq    0xa0(%rsp), %r10
        movq    0xa8(%rsp), %r11
        movq    0xb0(%rsp), %rbx
        movq    0xb8(%rsp), %rbp
        movq    %r12, 0x30(%rdi)
        movq    %r13, 0x38(%rdi)
        movq    %r14, 0x40(%rdi)
        movq    %r15, 0x48(%rdi)
        movq    %rdx, 0x50(%rdi)
        movq    %rax, 0x58(%rdi)
        movq    %r8, 0x60(%rdi)
        movq    %r9, 0x68(%rdi)
        movq    %r10, 0x70(%rdi)
        movq    %r11, 0x78(%rdi)
        movq    %rbx, 0x80(%rdi)
        movq    %rbp, 0x88(%rdi)
        CFI_INC_RSP(408)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_p384_jadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_p384_jdouble)

Lp384_jscalarmuldouble_VARIABLE_TIME_fb_p384_jdouble:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(360)
        movq    %rdi, 0x120(%rsp)
        movq    %rsi, 0x158(%rsp)
        movq    0x30(%rsi), %rax
        addq    0x60(%rsi), %rax
        movq    0x38(%rsi), %rcx
        adcq    0x68(%rsi), %rcx
        movq    0x40(%rsi), %r8
        adcq    0x70(%rsi), %r8
        movq    0x48(%rsi), %r9
        adcq    0x78(%rsi), %r9
        movq    0x50(%rsi), %r10
        adcq    0x80(%rsi), %r10
        movq    0x58(%rsi), %r11
        adcq    0x88(%rsi), %r11
        movl    $0x0, %edx
        adcq    %rdx, %rdx
        movq    $0xffffffff00000001, %rbp
        addq    %rbp, %rax
        movl    $0xffffffff, %ebp
        adcq    %rbp, %rcx
        adcq    $0x1, %r8
        adcq    $0x0, %r9
        adcq    $0x0, %r10
        adcq    $0x0, %r11
        adcq    $0xffffffffffffffff, %rdx
        movl    $1, %ebx
        andq    %rdx, %rbx
        andq    %rbp, %rdx
        xorq    %rbp, %rbp
        subq    %rdx, %rbp
        subq    %rbp, %rax
        movq    %rax, (%rsp)
        sbbq    %rdx, %rcx
        movq    %rcx, 0x8(%rsp)
        sbbq    %rbx, %r8
        movq    %r8, 0x10(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0x18(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0x20(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x28(%rsp)
        leaq    0x30(%rsp), %rdi
        leaq    0x60(%rsi), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_sqr_p384)
        movq    0x158(%rsp), %rsi
        movq    (%rsi), %rax
        addq    0x30(%rsp), %rax
        movq    0x8(%rsi), %rcx
        adcq    0x38(%rsp), %rcx
        movq    0x10(%rsi), %r8
        adcq    0x40(%rsp), %r8
        movq    0x18(%rsi), %r9
        adcq    0x48(%rsp), %r9
        movq    0x20(%rsi), %r10
        adcq    0x50(%rsp), %r10
        movq    0x28(%rsi), %r11
        adcq    0x58(%rsp), %r11
        sbbq    %rdx, %rdx
        movl    $1, %ebx
        andq    %rdx, %rbx
        movl    $0xffffffff, %ebp
        andq    %rbp, %rdx
        xorq    %rbp, %rbp
        subq    %rdx, %rbp
        addq    %rbp, %rax
        movq    %rax, 0x60(%rsp)
        adcq    %rdx, %rcx
        movq    %rcx, 0x68(%rsp)
        adcq    %rbx, %r8
        movq    %r8, 0x70(%rsp)
        adcq    $0x0, %r9
        movq    %r9, 0x78(%rsp)
        adcq    $0x0, %r10
        movq    %r10, 0x80(%rsp)
        adcq    $0x0, %r11
        movq    %r11, 0x88(%rsp)
        movq    (%rsi), %rax
        subq    0x30(%rsp), %rax
        movq    0x8(%rsi), %rdx
        sbbq    0x38(%rsp), %rdx
        movq    0x10(%rsi), %r8
        sbbq    0x40(%rsp), %r8
        movq    0x18(%rsi), %r9
        sbbq    0x48(%rsp), %r9
        movq    0x20(%rsi), %r10
        sbbq    0x50(%rsp), %r10
        movq    0x28(%rsi), %r11
        sbbq    0x58(%rsp), %r11
        sbbq    %rcx, %rcx
        movl    $0xffffffff, %ebx
        andq    %rbx, %rcx
        xorq    %rbx, %rbx
        subq    %rcx, %rbx
        subq    %rbx, %rax
        movq    %rax, 0x90(%rsp)
        sbbq    %rcx, %rdx
        movq    %rdx, 0x98(%rsp)
        sbbq    %rax, %rax
        andq    %rbx, %rcx
        negq    %rax
        sbbq    %rcx, %r8
        movq    %r8, 0xa0(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0xa8(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0xb0(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0xb8(%rsp)
        leaq    0xc0(%rsp), %rdi
        leaq    0x30(%rsi), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_sqr_p384)
        movq    0x158(%rsp), %rsi
        leaq    0x90(%rsp), %rdx
        leaq    0x60(%rsp), %rdi
        leaq    0x60(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)
        movq    0x158(%rsp), %rsi
        leaq    0xc0(%rsp), %rdx
        leaq    0x90(%rsp), %rdi
        leaq    (%rsi), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)
        movq    0x158(%rsp), %rsi
        leaq    0xf0(%rsp), %rdi
        leaq    0x60(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_sqr_p384)
        movq    0x158(%rsp), %rsi
        leaq    (%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_sqr_p384)
        movq    0x158(%rsp), %rsi
        movq    $0x00000000ffffffff, %r8
        subq    0xf0(%rsp), %r8
        movq    $0xffffffff00000000, %r9
        sbbq    0xf8(%rsp), %r9
        movq    $0xfffffffffffffffe, %r10
        sbbq    0x100(%rsp), %r10
        movq    $0xffffffffffffffff, %r11
        sbbq    0x108(%rsp), %r11
        movq    $0xffffffffffffffff, %r12
        sbbq    0x110(%rsp), %r12
        movq    $0xffffffffffffffff, %r13
        sbbq    0x118(%rsp), %r13
        movq    $9, %rdx
        mulxq   %r8, %r8, %rax
        mulxq   %r9, %r9, %rcx
        addq    %rax, %r9
        mulxq   %r10, %r10, %rax
        adcq    %rcx, %r10
        mulxq   %r11, %r11, %rcx
        adcq    %rax, %r11
        mulxq   %r12, %r12, %rax
        adcq    %rcx, %r12
        mulxq   %r13, %r13, %r14
        adcq    %rax, %r13
        adcq    $1, %r14
        xorl    %ecx, %ecx
        movq    $12, %rdx
        mulxq   0x90(%rsp), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   0x98(%rsp), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   0xa0(%rsp), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0xa8(%rsp), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0xb0(%rsp), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0xb8(%rsp), %rax, %rdx
        adcxq   %rax, %r13
        adoxq   %r14, %rdx
        adcxq   %rcx, %rdx
        xorq    %rcx, %rcx
        movq    $0xffffffff00000001, %rax
        mulxq   %rax, %rax, %rcx
        adcxq   %rax, %r8
        adoxq   %rcx, %r9
        movl    $0xffffffff, %eax
        mulxq   %rax, %rax, %rcx
        adcxq   %rax, %r9
        adoxq   %rcx, %r10
        adcxq   %rdx, %r10
        movl    $0x0, %eax
        movl    $0x0, %ecx
        adoxq   %rax, %rax
        adcq    %rax, %r11
        adcq    %rcx, %r12
        adcq    %rcx, %r13
        adcq    %rcx, %rcx
        subq    $0x1, %rcx
        movl    $0xffffffff, %edx
        xorq    %rax, %rax
        andq    %rcx, %rdx
        subq    %rdx, %rax
        andq    $0x1, %rcx
        subq    %rax, %r8
        movq    %r8, 0xf0(%rsp)
        sbbq    %rdx, %r9
        movq    %r9, 0xf8(%rsp)
        sbbq    %rcx, %r10
        movq    %r10, 0x100(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x108(%rsp)
        sbbq    $0x0, %r12
        movq    %r12, 0x110(%rsp)
        sbbq    $0x0, %r13
        movq    %r13, 0x118(%rsp)
        movq    (%rsp), %rax
        subq    0x30(%rsp), %rax
        movq    0x8(%rsp), %rdx
        sbbq    0x38(%rsp), %rdx
        movq    0x10(%rsp), %r8
        sbbq    0x40(%rsp), %r8
        movq    0x18(%rsp), %r9
        sbbq    0x48(%rsp), %r9
        movq    0x20(%rsp), %r10
        sbbq    0x50(%rsp), %r10
        movq    0x28(%rsp), %r11
        sbbq    0x58(%rsp), %r11
        sbbq    %rcx, %rcx
        movl    $0xffffffff, %ebx
        andq    %rbx, %rcx
        xorq    %rbx, %rbx
        subq    %rcx, %rbx
        subq    %rbx, %rax
        movq    %rax, (%rsp)
        sbbq    %rcx, %rdx
        movq    %rdx, 0x8(%rsp)
        sbbq    %rax, %rax
        andq    %rbx, %rcx
        negq    %rax
        sbbq    %rcx, %r8
        movq    %r8, 0x10(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0x18(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0x20(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x28(%rsp)
        leaq    0x30(%rsp), %rdi
        leaq    0xc0(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_sqr_p384)
        movq    0x158(%rsp), %rsi
        leaq    0x60(%rsp), %rdx
        leaq    0x60(%rsp), %rdi
        leaq    0xf0(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)
        movq    0x158(%rsp), %rsi
        movq    0x120(%rsp), %rdi
        movq    0xb8(%rsp), %rdx
        movq    %rdx, %r13
        shrq    $62, %rdx
        movq    0xb0(%rsp), %r12
        shldq   $2, %r12, %r13
        movq    0xa8(%rsp), %r11
        shldq   $2, %r11, %r12
        movq    0xa0(%rsp), %r10
        shldq   $2, %r10, %r11
        movq    0x98(%rsp), %r9
        shldq   $2, %r9, %r10
        movq    0x90(%rsp), %r8
        shldq   $2, %r8, %r9
        shlq    $2, %r8
        addq    $1, %rdx
        subq    0xf0(%rsp), %r8
        sbbq    0xf8(%rsp), %r9
        sbbq    0x100(%rsp), %r10
        sbbq    0x108(%rsp), %r11
        sbbq    0x110(%rsp), %r12
        sbbq    0x118(%rsp), %r13
        sbbq    $0, %rdx
        xorq    %rcx, %rcx
        movq    $0xffffffff00000001, %rax
        mulxq   %rax, %rax, %rcx
        adcxq   %rax, %r8
        adoxq   %rcx, %r9
        movl    $0xffffffff, %eax
        mulxq   %rax, %rax, %rcx
        adcxq   %rax, %r9
        adoxq   %rcx, %r10
        adcxq   %rdx, %r10
        movl    $0x0, %eax
        movl    $0x0, %ecx
        adoxq   %rax, %rax
        adcq    %rax, %r11
        adcq    %rcx, %r12
        adcq    %rcx, %r13
        adcq    %rcx, %rcx
        subq    $0x1, %rcx
        movl    $0xffffffff, %edx
        xorq    %rax, %rax
        andq    %rcx, %rdx
        subq    %rdx, %rax
        andq    $0x1, %rcx
        subq    %rax, %r8
        movq    %r8, (%rdi)
        sbbq    %rdx, %r9
        movq    %r9, 0x8(%rdi)
        sbbq    %rcx, %r10
        movq    %r10, 0x10(%rdi)
        sbbq    $0x0, %r11
        movq    %r11, 0x18(%rdi)
        sbbq    $0x0, %r12
        movq    %r12, 0x20(%rdi)
        sbbq    $0x0, %r13
        movq    %r13, 0x28(%rdi)
        movq    (%rsp), %rax
        subq    0xc0(%rsp), %rax
        movq    0x8(%rsp), %rdx
        sbbq    0xc8(%rsp), %rdx
        movq    0x10(%rsp), %r8
        sbbq    0xd0(%rsp), %r8
        movq    0x18(%rsp), %r9
        sbbq    0xd8(%rsp), %r9
        movq    0x20(%rsp), %r10
        sbbq    0xe0(%rsp), %r10
        movq    0x28(%rsp), %r11
        sbbq    0xe8(%rsp), %r11
        sbbq    %rcx, %rcx
        movl    $0xffffffff, %ebx
        andq    %rbx, %rcx
        xorq    %rbx, %rbx
        subq    %rcx, %rbx
        subq    %rbx, %rax
        movq    %rax, 0x60(%rdi)
        sbbq    %rcx, %rdx
        movq    %rdx, 0x68(%rdi)
        sbbq    %rax, %rax
        andq    %rbx, %rcx
        negq    %rax
        sbbq    %rcx, %r8
        movq    %r8, 0x70(%rdi)
        sbbq    $0x0, %r9
        movq    %r9, 0x78(%rdi)
        sbbq    $0x0, %r10
        movq    %r10, 0x80(%rdi)
        sbbq    $0x0, %r11
        movq    %r11, 0x88(%rdi)
        movq    $0x00000000ffffffff, %r8
        subq    0x30(%rsp), %r8
        movq    $0xffffffff00000000, %r9
        sbbq    0x38(%rsp), %r9
        movq    $0xfffffffffffffffe, %r10
        sbbq    0x40(%rsp), %r10
        movq    $0xffffffffffffffff, %r11
        sbbq    0x48(%rsp), %r11
        movq    $0xffffffffffffffff, %r12
        sbbq    0x50(%rsp), %r12
        movq    $0xffffffffffffffff, %r13
        sbbq    0x58(%rsp), %r13
        movq    %r13, %r14
        shrq    $61, %r14
        shldq   $3, %r12, %r13
        shldq   $3, %r11, %r12
        shldq   $3, %r10, %r11
        shldq   $3, %r9, %r10
        shldq   $3, %r8, %r9
        shlq    $3, %r8
        addq    $1, %r14
        xorl    %ecx, %ecx
        movq    $3, %rdx
        mulxq   0x60(%rsp), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   0x68(%rsp), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   0x70(%rsp), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0x78(%rsp), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0x80(%rsp), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0x88(%rsp), %rax, %rdx
        adcxq   %rax, %r13
        adoxq   %r14, %rdx
        adcxq   %rcx, %rdx
        xorq    %rcx, %rcx
        movq    $0xffffffff00000001, %rax
        mulxq   %rax, %rax, %rcx
        adcxq   %rax, %r8
        adoxq   %rcx, %r9
        movl    $0xffffffff, %eax
        mulxq   %rax, %rax, %rcx
        adcxq   %rax, %r9
        adoxq   %rcx, %r10
        adcxq   %rdx, %r10
        movl    $0x0, %eax
        movl    $0x0, %ecx
        adoxq   %rax, %rax
        adcq    %rax, %r11
        adcq    %rcx, %r12
        adcq    %rcx, %r13
        adcq    %rcx, %rcx
        subq    $0x1, %rcx
        movl    $0xffffffff, %edx
        xorq    %rax, %rax
        andq    %rcx, %rdx
        subq    %rdx, %rax
        andq    $0x1, %rcx
        subq    %rax, %r8
        movq    %r8, 0x30(%rdi)
        sbbq    %rdx, %r9
        movq    %r9, 0x38(%rdi)
        sbbq    %rcx, %r10
        movq    %r10, 0x40(%rdi)
        sbbq    $0x0, %r11
        movq    %r11, 0x48(%rdi)
        sbbq    $0x0, %r12
        movq    %r12, 0x50(%rdi)
        sbbq    $0x0, %r13
        movq    %r13, 0x58(%rdi)
        CFI_INC_RSP(360)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_p384_jdouble)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_p384_jmixadd)

Lp384_jscalarmuldouble_VARIABLE_TIME_fb_p384_jmixadd:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(360)
        movq    %rsi, 0x120(%rsp)
        movq    %rdx, 0x128(%rsp)
        movq    %rdi, 0x160(%rsp)
        leaq    (%rsp), %rdi
        leaq    0x60(%rsi), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_sqr_p384)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
        leaq    0x30(%rcx), %rdx
        leaq    0x30(%rsp), %rdi
        leaq    0x60(%rsi), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
        movq    0x128(%rsp), %rcx
        leaq    (%rcx), %rdx
        leaq    0x60(%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
        movq    0x120(%rsp), %rsi
        movq    0x60(%rsp), %rax
        subq    (%rsi), %rax
        movq    0x68(%rsp), %rdx
        sbbq    0x8(%rsi), %rdx
        movq    0x70(%rsp), %r8
        sbbq    0x10(%rsi), %r8
        movq    0x78(%rsp), %r9
        sbbq    0x18(%rsi), %r9
        movq    0x80(%rsp), %r10
        sbbq    0x20(%rsi), %r10
        movq    0x88(%rsp), %r11
        sbbq    0x28(%rsi), %r11
        sbbq    %rcx, %rcx
        movl    $0xffffffff, %esi
        andq    %rsi, %rcx
        xorq    %rsi, %rsi
        subq    %rcx, %rsi
        subq    %rsi, %rax
        movq    %rax, 0x90(%rsp)
        sbbq    %rcx, %rdx
        movq    %rdx, 0x98(%rsp)
        sbbq    %rax, %rax
        andq    %rsi, %rcx
        negq    %rax
        sbbq    %rcx, %r8
        movq    %r8, 0xa0(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0xa8(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0xb0(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0xb8(%rsp)
        leaq    0x30(%rsp), %rdx
        leaq    0x30(%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
        movq    0x120(%rsp), %rsi
        movq    0x30(%rsp), %rax
        subq    0x30(%rsi), %rax
        movq    0x38(%rsp), %rdx
        sbbq    0x38(%rsi), %rdx
        movq    0x40(%rsp), %r8
        sbbq    0x40(%rsi), %r8
        movq    0x48(%rsp), %r9
        sbbq    0x48(%rsi), %r9
        movq    0x50(%rsp), %r10
        sbbq    0x50(%rsi), %r10
        movq    0x58(%rsp), %r11
        sbbq    0x58(%rsi), %r11
        sbbq    %rcx, %rcx
        movl    $0xffffffff, %esi
        andq    %rsi, %rcx
        xorq    %rsi, %rsi
        subq    %rcx, %rsi
        subq    %rsi, %rax
        movq    %rax, 0x30(%rsp)
        sbbq    %rcx, %rdx
        movq    %rdx, 0x38(%rsp)
        sbbq    %rax, %rax
        andq    %rsi, %rcx
        negq    %rax
        sbbq    %rcx, %r8
        movq    %r8, 0x40(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0x48(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0x50(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x58(%rsp)
        leaq    (%rsp), %rdi
        leaq    0x90(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_sqr_p384)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
        leaq    0xc0(%rsp), %rdi
        leaq    0x30(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_sqr_p384)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
        movq    0x120(%rsp), %rsi
        leaq    (%rsi), %rdx
        leaq    0xf0(%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
        leaq    0x60(%rsp), %rdx
        leaq    (%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
        movq    0xc0(%rsp), %rax
        subq    0xf0(%rsp), %rax
        movq    0xc8(%rsp), %rdx
        sbbq    0xf8(%rsp), %rdx
        movq    0xd0(%rsp), %r8
        sbbq    0x100(%rsp), %r8
        movq    0xd8(%rsp), %r9
        sbbq    0x108(%rsp), %r9
        movq    0xe0(%rsp), %r10
        sbbq    0x110(%rsp), %r10
        movq    0xe8(%rsp), %r11
        sbbq    0x118(%rsp), %r11
        sbbq    %rcx, %rcx
        movl    $0xffffffff, %esi
        andq    %rsi, %rcx
        xorq    %rsi, %rsi
        subq    %rcx, %rsi
        subq    %rsi, %rax
        movq    %rax, 0xc0(%rsp)
        sbbq    %rcx, %rdx
        movq    %rdx, 0xc8(%rsp)
        sbbq    %rax, %rax
        andq    %rsi, %rcx
        negq    %rax
        sbbq    %rcx, %r8
        movq    %r8, 0xd0(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0xd8(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0xe0(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0xe8(%rsp)
        movq    (%rsp), %rax
        subq    0xf0(%rsp), %rax
        movq    0x8(%rsp), %rdx
        sbbq    0xf8(%rsp), %rdx
        movq    0x10(%rsp), %r8
        sbbq    0x100(%rsp), %r8
        movq    0x18(%rsp), %r9
        sbbq    0x108(%rsp), %r9
        movq    0x20(%rsp), %r10
        sbbq    0x110(%rsp), %r10
        movq    0x28(%rsp), %r11
        sbbq    0x118(%rsp), %r11
        sbbq    %rcx, %rcx
        movl    $0xffffffff, %esi
        andq    %rsi, %rcx
        xorq    %rsi, %rsi
        subq    %rcx, %rsi
        subq    %rsi, %rax
        movq    %rax, 0x60(%rsp)
        sbbq    %rcx, %rdx
        movq    %rdx, 0x68(%rsp)
        sbbq    %rax, %rax
        andq    %rsi, %rcx
        negq    %rax
        sbbq    %rcx, %r8
        movq    %r8, 0x70(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0x78(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0x80(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x88(%rsp)
        movq    0xc0(%rsp), %rax
        subq    (%rsp), %rax
        movq    0xc8(%rsp), %rdx
        sbbq    0x8(%rsp), %rdx
        movq    0xd0(%rsp), %r8
        sbbq    0x10(%rsp), %r8
        movq    0xd8(%rsp), %r9
        sbbq    0x18(%rsp), %r9
        movq    0xe0(%rsp), %r10
        sbbq    0x20(%rsp), %r10
        movq    0xe8(%rsp), %r11
        sbbq    0x28(%rsp), %r11
        sbbq    %rcx, %rcx
        movl    $0xffffffff, %esi
        andq    %rsi, %rcx
        xorq    %rsi, %rsi
        subq    %rcx, %rsi
        subq    %rsi, %rax
        movq    %rax, 0xc0(%rsp)
        sbbq    %rcx, %rdx
        movq    %rdx, 0xc8(%rsp)
        sbbq    %rax, %rax
        andq    %rsi, %rcx
        negq    %rax
        sbbq    %rcx, %r8
        movq    %r8, 0xd0(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0xd8(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0xe0(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0xe8(%rsp)
        movq    0x120(%rsp), %rsi
        leaq    0x60(%rsi), %rdx
        leaq    0x90(%rsp), %rdi
        leaq    0x90(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
        movq    0xf0(%rsp), %rax
        subq    0xc0(%rsp), %rax
        movq    0xf8(%rsp), %rdx
        sbbq    0xc8(%rsp), %rdx
        movq    0x100(%rsp), %r8
        sbbq    0xd0(%rsp), %r8
        movq    0x108(%rsp), %r9
        sbbq    0xd8(%rsp), %r9
        movq    0x110(%rsp), %r10
        sbbq    0xe0(%rsp), %r10
        movq    0x118(%rsp), %r11
        sbbq    0xe8(%rsp), %r11
        sbbq    %rcx, %rcx
        movl    $0xffffffff, %esi
        andq    %rsi, %rcx
        xorq    %rsi, %rsi
        subq    %rcx, %rsi
        subq    %rsi, %rax
        movq    %rax, 0xf0(%rsp)
        sbbq    %rcx, %rdx
        movq    %rdx, 0xf8(%rsp)
        sbbq    %rax, %rax
        andq    %rsi, %rcx
        negq    %rax
        sbbq    %rcx, %r8
        movq    %r8, 0x100(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0x108(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0x110(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x118(%rsp)
        movq    0x120(%rsp), %rsi
        leaq    0x30(%rsi), %rdx
        leaq    0x60(%rsp), %rdi
        leaq    0x60(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
        leaq    0xf0(%rsp), %rdx
        leaq    0xf0(%rsp), %rdi
        leaq    0x30(%rsp), %rsi
        CFI_CALL(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)
        movq    0x120(%rsp), %rsi
        movq    0x128(%rsp), %rcx
        movq    0xf0(%rsp), %rax
        subq    0x60(%rsp), %rax
        movq    0xf8(%rsp), %rdx
        sbbq    0x68(%rsp), %rdx
        movq    0x100(%rsp), %r8
        sbbq    0x70(%rsp), %r8
        movq    0x108(%rsp), %r9
        sbbq    0x78(%rsp), %r9
        movq    0x110(%rsp), %r10
        sbbq    0x80(%rsp), %r10
        movq    0x118(%rsp), %r11
        sbbq    0x88(%rsp), %r11
        sbbq    %rcx, %rcx
        movl    $0xffffffff, %esi
        andq    %rsi, %rcx
        xorq    %rsi, %rsi
        subq    %rcx, %rsi
        subq    %rsi, %rax
        movq    %rax, 0xf0(%rsp)
        sbbq    %rcx, %rdx
        movq    %rdx, 0xf8(%rsp)
        sbbq    %rax, %rax
        andq    %rsi, %rcx
        negq    %rax
        sbbq    %rcx, %r8
        movq    %r8, 0x100(%rsp)
        sbbq    $0x0, %r9
        movq    %r9, 0x108(%rsp)
        sbbq    $0x0, %r10
        movq    %r10, 0x110(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x118(%rsp)
        movq    0x160(%rsp), %rdi
        movq    0x120(%rsp), %rsi
        movq    0x60(%rsi), %rax
        movq    0x68(%rsi), %rdx
        orq     0x70(%rsi), %rax
        orq     0x78(%rsi), %rdx
        orq     0x80(%rsi), %rax
        orq     0x88(%rsi), %rdx
        orq     %rdx, %rax
        movq    0x128(%rsp), %rcx
        movq    (%rcx), %rax
        movq    0xc0(%rsp), %r8
        cmovzq  %rax, %r8
        movq    0x8(%rcx), %rax
        movq    0xc8(%rsp), %r9
        cmovzq  %rax, %r9
        movq    0x10(%rcx), %rax
        movq    0xd0(%rsp), %r10
        cmovzq  %rax, %r10
        movq    0x18(%rcx), %rax
        movq    0xd8(%rsp), %r11
        cmovzq  %rax, %r11
        movq    0x20(%rcx), %rax
        movq    0xe0(%rsp), %rbx
        cmovzq  %rax, %rbx
        movq    0x28(%rcx), %rax
        movq    0xe8(%rsp), %rbp
        cmovzq  %rax, %rbp
        movq    0x30(%rcx), %rax
        movq    0xf0(%rsp), %r12
        cmovzq  %rax, %r12
        movq    0x38(%rcx), %rax
        movq    0xf8(%rsp), %r13
        cmovzq  %rax, %r13
        movq    0x40(%rcx), %rax
        movq    0x100(%rsp), %r14
        cmovzq  %rax, %r14
        movq    0x48(%rcx), %rax
        movq    0x108(%rsp), %r15
        cmovzq  %rax, %r15
        movq    0x50(%rcx), %rax
        movq    0x110(%rsp), %rdx
        cmovzq  %rax, %rdx
        movq    0x58(%rcx), %rax
        movq    0x118(%rsp), %rcx
        cmovzq  %rax, %rcx
        movq    %r8, (%rdi)
        movq    %r9, 0x8(%rdi)
        movq    %r10, 0x10(%rdi)
        movq    %r11, 0x18(%rdi)
        movq    %rbx, 0x20(%rdi)
        movq    %rbp, 0x28(%rdi)
        movq    %r12, 0x30(%rdi)
        movq    %r13, 0x38(%rdi)
        movq    %r14, 0x40(%rdi)
        movq    %r15, 0x48(%rdi)
        movq    %rdx, 0x50(%rdi)
        movq    %rcx, 0x58(%rdi)
        movq    0x90(%rsp), %r8
        movq    0x98(%rsp), %r9
        movq    0xa0(%rsp), %r10
        movq    0xa8(%rsp), %r11
        movq    0xb0(%rsp), %rbx
        movq    0xb8(%rsp), %rbp
        movl    $1, %eax
        cmovzq  %rax, %r8
        movl    $0, %eax
        cmovzq  %rax, %r9
        cmovzq  %rax, %r10
        cmovzq  %rax, %r11
        cmovzq  %rax, %rbx
        cmovzq  %rax, %rbp
        movq    %r8, 0x60(%rdi)
        movq    %r9, 0x68(%rdi)
        movq    %r10, 0x70(%rdi)
        movq    %r11, 0x78(%rdi)
        movq    %rbx, 0x80(%rdi)
        movq    %rbp, 0x88(%rdi)
        CFI_INC_RSP(360)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_p384_jmixadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_inv_p384)

Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_inv_p384:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(336)
        movq    %rdi, 0x140(%rsp)
        movl    $0xffffffff, %eax
        movq    %rax, (%rsp)
        movq    %rax, %rbx
        notq    %rbx
        movq    %rbx, 0x8(%rsp)
        xorl    %ebp, %ebp
        leaq    -0x2(%rbp), %rcx
        movq    %rcx, 0x10(%rsp)
        leaq    -0x1(%rbp), %rdx
        movq    %rdx, 0x18(%rsp)
        movq    %rdx, 0x20(%rsp)
        movq    %rdx, 0x28(%rsp)
        movq    %rbp, 0x30(%rsp)
        movq    (%rsi), %r8
        subq    %rax, %r8
        movq    0x8(%rsi), %r9
        sbbq    %rbx, %r9
        movq    0x10(%rsi), %r10
        sbbq    %rcx, %r10
        movq    0x18(%rsi), %r11
        sbbq    %rdx, %r11
        movq    0x20(%rsi), %r12
        sbbq    %rdx, %r12
        movq    0x28(%rsi), %r13
        sbbq    %rdx, %r13
        cmovbq  (%rsi), %r8
        cmovbq  0x8(%rsi), %r9
        cmovbq  0x10(%rsi), %r10
        cmovbq  0x18(%rsi), %r11
        cmovbq  0x20(%rsi), %r12
        cmovbq  0x28(%rsi), %r13
        movq    %r8, 0x40(%rsp)
        movq    %r9, 0x48(%rsp)
        movq    %r10, 0x50(%rsp)
        movq    %r11, 0x58(%rsp)
        movq    %r12, 0x60(%rsp)
        movq    %r13, 0x68(%rsp)
        movq    %rbp, 0x70(%rsp)
        xorl    %eax, %eax
        movq    %rax, 0x80(%rsp)
        movq    %rax, 0x88(%rsp)
        movq    %rax, 0x90(%rsp)
        movq    %rax, 0x98(%rsp)
        movq    %rax, 0xa0(%rsp)
        movq    %rax, 0xa8(%rsp)
        movl    $0x800, %ecx
        movq    %rax, 0xc0(%rsp)
        movq    %rcx, 0xc8(%rsp)
        movq    %rax, 0xd0(%rsp)
        movq    %rax, 0xd8(%rsp)
        movq    %rax, 0xe0(%rsp)
        movq    %rax, 0xe8(%rsp)
        movq    $0xf,  0x110(%rsp)
        movq    $0x1,  0x118(%rsp)
        jmp     Lp384_jscalarmuldouble_VARIABLE_TIME_fb_inv_midloop
Lp384_jscalarmuldouble_VARIABLE_TIME_fb_inv_loop:
        movq    %r8, %r9
        sarq    $0x3f, %r9
        xorq    %r9, %r8
        subq    %r9, %r8
        movq    %r10, %r11
        sarq    $0x3f, %r11
        xorq    %r11, %r10
        subq    %r11, %r10
        movq    %r12, %r13
        sarq    $0x3f, %r13
        xorq    %r13, %r12
        subq    %r13, %r12
        movq    %r14, %r15
        sarq    $0x3f, %r15
        xorq    %r15, %r14
        subq    %r15, %r14
        movq    %r8, %rax
        andq    %r9, %rax
        movq    %r10, %rdi
        andq    %r11, %rdi
        addq    %rax, %rdi
        movq    %rdi, 0x100(%rsp)
        movq    %r12, %rax
        andq    %r13, %rax
        movq    %r14, %rsi
        andq    %r15, %rsi
        addq    %rax, %rsi
        movq    %rsi, 0x108(%rsp)
        xorl    %ebx, %ebx
        movq    (%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        movq    0x40(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        xorl    %ebp, %ebp
        movq    (%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    0x40(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        xorl    %ecx, %ecx
        movq    0x8(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0x48(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        shrdq   $0x3b, %rbx, %rdi
        movq    %rdi, (%rsp)
        xorl    %edi, %edi
        movq    0x8(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        addq    %rax, %rbp
        adcq    %rdx, %rdi
        movq    0x48(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rdx, %rdi
        shrdq   $0x3b, %rbp, %rsi
        movq    %rsi, 0x40(%rsp)
        xorl    %esi, %esi
        movq    0x10(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rsi
        movq    0x50(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rcx
        adcq    %rdx, %rsi
        shrdq   $0x3b, %rcx, %rbx
        movq    %rbx, 0x8(%rsp)
        xorl    %ebx, %ebx
        movq    0x10(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        movq    0x50(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        shrdq   $0x3b, %rdi, %rbp
        movq    %rbp, 0x48(%rsp)
        xorl    %ebp, %ebp
        movq    0x18(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    0x58(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        shrdq   $0x3b, %rsi, %rcx
        movq    %rcx, 0x10(%rsp)
        xorl    %ecx, %ecx
        movq    0x18(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0x58(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        shrdq   $0x3b, %rbx, %rdi
        movq    %rdi, 0x50(%rsp)
        xorl    %edi, %edi
        movq    0x20(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbp
        adcq    %rdx, %rdi
        movq    0x60(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rbp
        adcq    %rdx, %rdi
        shrdq   $0x3b, %rbp, %rsi
        movq    %rsi, 0x18(%rsp)
        xorl    %esi, %esi
        movq    0x20(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        addq    %rax, %rcx
        adcq    %rdx, %rsi
        movq    0x60(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rcx
        adcq    %rdx, %rsi
        shrdq   $0x3b, %rcx, %rbx
        movq    %rbx, 0x58(%rsp)
        movq    0x28(%rsp), %rax
        xorq    %r9, %rax
        movq    0x30(%rsp), %rbx
        xorq    %r9, %rbx
        andq    %r8, %rbx
        negq    %rbx
        mulq    %r8
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        movq    0x68(%rsp), %rax
        xorq    %r11, %rax
        movq    0x70(%rsp), %rdx
        xorq    %r11, %rdx
        andq    %r10, %rdx
        subq    %rdx, %rbx
        mulq    %r10
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        shrdq   $0x3b, %rdi, %rbp
        movq    %rbp, 0x20(%rsp)
        shrdq   $0x3b, %rbx, %rdi
        sarq    $0x3b, %rbx
        movq    0x28(%rsp), %rax
        movq    %rdi, 0x28(%rsp)
        movq    0x30(%rsp), %rdi
        movq    %rbx, 0x30(%rsp)
        xorq    %r13, %rax
        xorq    %r13, %rdi
        andq    %r12, %rdi
        negq    %rdi
        mulq    %r12
        addq    %rax, %rsi
        adcq    %rdx, %rdi
        movq    0x68(%rsp), %rax
        xorq    %r15, %rax
        movq    0x70(%rsp), %rdx
        xorq    %r15, %rdx
        andq    %r14, %rdx
        subq    %rdx, %rdi
        mulq    %r14
        addq    %rax, %rsi
        adcq    %rdx, %rdi
        shrdq   $0x3b, %rsi, %rcx
        movq    %rcx, 0x60(%rsp)
        shrdq   $0x3b, %rdi, %rsi
        movq    %rsi, 0x68(%rsp)
        sarq    $0x3b, %rdi
        movq    %rdi, 0x70(%rsp)
        movq    0x100(%rsp), %rbx
        movq    0x108(%rsp), %rbp
        xorl    %ecx, %ecx
        movq    0x80(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0xc0(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        xorl    %esi, %esi
        movq    0x80(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rbx, 0x80(%rsp)
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    0xc0(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    %rbp, 0xc0(%rsp)
        xorl    %ebx, %ebx
        movq    0x88(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        movq    0xc8(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        xorl    %ebp, %ebp
        movq    0x88(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rcx, 0x88(%rsp)
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    0xc8(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    %rsi, 0xc8(%rsp)
        xorl    %ecx, %ecx
        movq    0x90(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0xd0(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        xorl    %esi, %esi
        movq    0x90(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rbx, 0x90(%rsp)
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    0xd0(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    %rbp, 0xd0(%rsp)
        xorl    %ebx, %ebx
        movq    0x98(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        movq    0xd8(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        xorl    %ebp, %ebp
        movq    0x98(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rcx, 0x98(%rsp)
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    0xd8(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    %rsi, 0xd8(%rsp)
        xorl    %ecx, %ecx
        movq    0xa0(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0xe0(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        xorl    %esi, %esi
        movq    0xa0(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rbx, 0xa0(%rsp)
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    0xe0(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    %rbp, 0xe0(%rsp)
        movq    0xa8(%rsp), %rax
        xorq    %r9, %rax
        movq    %r9, %rbx
        andq    %r8, %rbx
        negq    %rbx
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        movq    0xe8(%rsp), %rax
        xorq    %r11, %rax
        movq    %r11, %rdx
        andq    %r10, %rdx
        subq    %rdx, %rbx
        mulq    %r10
        addq    %rax, %rcx
        adcq    %rbx, %rdx
        movq    0xa8(%rsp), %rax
        movq    %rcx, 0xa8(%rsp)
        movq    %rdx, 0xb0(%rsp)
        xorq    %r13, %rax
        movq    %r13, %rcx
        andq    %r12, %rcx
        negq    %rcx
        mulq    %r12
        addq    %rax, %rsi
        adcq    %rdx, %rcx
        movq    0xe8(%rsp), %rax
        xorq    %r15, %rax
        movq    %r15, %rdx
        andq    %r14, %rdx
        subq    %rdx, %rcx
        mulq    %r14
        addq    %rax, %rsi
        adcq    %rcx, %rdx
        movq    %rsi, 0xe8(%rsp)
        movq    %rdx, 0xf0(%rsp)
        movabsq $0xe000000000000000, %r8
        xorl    %eax, %eax
        addq    0x80(%rsp), %r8
        movq    $0x1fffffff, %r9
        leaq    -0x1(%rax), %rax
        adcq    0x88(%rsp), %r9
        movabsq $0xdfffffffe0000000, %r10
        adcq    0x90(%rsp), %r10
        movq    0x98(%rsp), %r11
        adcq    %rax, %r11
        movq    0xa0(%rsp), %r12
        adcq    %rax, %r12
        movq    0xa8(%rsp), %r13
        adcq    %rax, %r13
        movabsq $0x1fffffffffffffff, %r14
        adcq    0xb0(%rsp), %r14
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r8, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r9
        sbbq    %rdx, %r10
        sbbq    %rbp, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r14
        sbbq    %rax, %rax
        addq    %rbx, %r14
        adcq    $0x0, %rax
        negq    %rax
        movabsq $0xffffffff, %rbx
        andq    %rax, %rbx
        movabsq $0xffffffff00000000, %rcx
        andq    %rax, %rcx
        movq    $0xfffffffffffffffe, %rdx
        andq    %rax, %rdx
        subq    %rbx, %r9
        movq    %r9, 0x80(%rsp)
        sbbq    %rcx, %r10
        movq    %r10, 0x88(%rsp)
        sbbq    %rdx, %r11
        movq    %r11, 0x90(%rsp)
        sbbq    %rax, %r12
        movq    %r12, 0x98(%rsp)
        sbbq    %rax, %r13
        movq    %r13, 0xa0(%rsp)
        sbbq    %rax, %r14
        movq    %r14, 0xa8(%rsp)
        movabsq $0xe000000000000000, %r8
        xorl    %eax, %eax
        addq    0xc0(%rsp), %r8
        movq    $0x1fffffff, %r9
        leaq    -0x1(%rax), %rax
        adcq    0xc8(%rsp), %r9
        movabsq $0xdfffffffe0000000, %r10
        adcq    0xd0(%rsp), %r10
        movq    0xd8(%rsp), %r11
        adcq    %rax, %r11
        movq    0xe0(%rsp), %r12
        adcq    %rax, %r12
        movq    0xe8(%rsp), %r13
        adcq    %rax, %r13
        movabsq $0x1fffffffffffffff, %r14
        adcq    0xf0(%rsp), %r14
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r8, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r9
        sbbq    %rdx, %r10
        sbbq    %rbp, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r14
        sbbq    %rax, %rax
        addq    %rbx, %r14
        adcq    $0x0, %rax
        negq    %rax
        movabsq $0xffffffff, %rbx
        andq    %rax, %rbx
        movabsq $0xffffffff00000000, %rcx
        andq    %rax, %rcx
        movq    $0xfffffffffffffffe, %rdx
        andq    %rax, %rdx
        subq    %rbx, %r9
        movq    %r9, 0xc0(%rsp)
        sbbq    %rcx, %r10
        movq    %r10, 0xc8(%rsp)
        sbbq    %rdx, %r11
        movq    %r11, 0xd0(%rsp)
        sbbq    %rax, %r12
        movq    %r12, 0xd8(%rsp)
        sbbq    %rax, %r13
        movq    %r13, 0xe0(%rsp)
        sbbq    %rax, %r14
        movq    %r14, 0xe8(%rsp)
Lp384_jscalarmuldouble_VARIABLE_TIME_fb_inv_midloop:
        movq    0x118(%rsp), %rsi
        movq    (%rsp), %r12
        movq    0x40(%rsp), %r13
        sarq    $1, %rsi
        movq    %r12, %r8
        andq    $0x1ffff, %r8
        shlq    $6, %r8
        movabsq $0x40000000000, %rax
        addq    %rax, %r8
        movq    %r13, %r9
        andq    $0x1ffff, %r9
        shlq    $7, %r9
        movabsq $0x4000000000000000, %rax
        addq    %rax, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movabsq $0x80000000000, %rbx
        addq    %r8, %rbx
        sarq    $44, %rbx
        movabsq $0x100000000000, %r9
        addq    %r10, %r9
        sarq    $45, %r9
        movl    $0x1000000, %eax
        addq    %r8, %rax
        shlq    $20, %rax
        sarq    $45, %rax
        movl    $0x2000000, %ebp
        addq    %r10, %rbp
        shlq    $19, %rbp
        sarq    $45, %rbp
        movq    %r12, %rcx
        imulq   %rax, %rcx
        movq    %r13, %rdx
        imulq   %rbx, %rdx
        addq    %rdx, %rcx
        imulq   %rbp, %r12
        imulq   %r9, %r13
        addq    %r12, %r13
        sarq    $17, %r13
        movq    %rcx, %r12
        sarq    $17, %r12
        negq    %rax
        negq    %rbx
        negq    %rbp
        negq    %r9
        movq    %rax, 0x120(%rsp)
        movq    %rbx, 0x128(%rsp)
        movq    %rbp, 0x130(%rsp)
        movq    %r9, 0x138(%rsp)
        movq    %r12, %r8
        andq    $0x1ffff, %r8
        shlq    $6, %r8
        movabsq $0x40000000000, %rax
        addq    %rax, %r8
        movq    %r13, %r10
        andq    $0x1ffff, %r10
        shlq    $7, %r10
        movabsq $0x4000000000000000, %rax
        addq    %rax, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movabsq $0x80000000000, %rbx
        addq    %r8, %rbx
        sarq    $44, %rbx
        movabsq $0x100000000000, %r10
        addq    %r9, %r10
        sarq    $45, %r10
        movl    $0x1000000, %eax
        addq    %r8, %rax
        shlq    $20, %rax
        sarq    $45, %rax
        movl    $0x2000000, %ebp
        addq    %r9, %rbp
        shlq    $19, %rbp
        sarq    $45, %rbp
        movq    %r12, %rcx
        imulq   %rax, %rcx
        movq    %r13, %rdx
        imulq   %rbx, %rdx
        addq    %rdx, %rcx
        imulq   %rbp, %r12
        imulq   %r10, %r13
        addq    %r12, %r13
        sarq    $17, %r13
        movq    %rcx, %r12
        sarq    $17, %r12
        movq    0x120(%rsp), %rcx
        imulq   %rax, %rcx
        movq    0x130(%rsp), %rdx
        imulq   %rbx, %rdx
        addq    %rdx, %rcx
        imulq   0x128(%rsp), %rax
        imulq   0x138(%rsp), %rbx
        addq    %rbx, %rax
        movq    0x120(%rsp), %rbx
        imulq   %rbp, %rbx
        movq    0x130(%rsp), %rdx
        imulq   %r10, %rdx
        addq    %rdx, %rbx
        imulq   0x128(%rsp), %rbp
        imulq   0x138(%rsp), %r10
        addq    %r10, %rbp
        movq    %rcx, 0x120(%rsp)
        movq    %rax, 0x128(%rsp)
        movq    %rbx, 0x130(%rsp)
        movq    %rbp, 0x138(%rsp)
        movq    %r12, %r8
        andq    $0x1ffff, %r8
        shlq    $6, %r8
        movabsq $0x40000000000, %rax
        addq    %rax, %r8
        movq    %r13, %r9
        andq    $0x1ffff, %r9
        shlq    $7, %r9
        movabsq $0x4000000000000000, %rax
        addq    %rax, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movabsq $0x80000000000, %rbx
        addq    %r8, %rbx
        sarq    $44, %rbx
        movabsq $0x100000000000, %r9
        addq    %r10, %r9
        sarq    $45, %r9
        movl    $0x1000000, %eax
        addq    %r8, %rax
        shlq    $20, %rax
        sarq    $45, %rax
        movl    $0x2000000, %ebp
        addq    %r10, %rbp
        shlq    $19, %rbp
        sarq    $45, %rbp
        movq    %r12, %rcx
        imulq   %rax, %rcx
        movq    %r13, %rdx
        imulq   %rbx, %rdx
        addq    %rdx, %rcx
        imulq   %rbp, %r12
        imulq   %r9, %r13
        addq    %r12, %r13
        sarq    $17, %r13
        movq    %rcx, %r12
        sarq    $17, %r12
        movq    0x120(%rsp), %rcx
        imulq   %rax, %rcx
        movq    0x130(%rsp), %rdx
        imulq   %rbx, %rdx
        addq    %rdx, %rcx
        imulq   0x128(%rsp), %rax
        imulq   0x138(%rsp), %rbx
        addq    %rbx, %rax
        movq    0x120(%rsp), %rbx
        imulq   %rbp, %rbx
        movq    0x130(%rsp), %rdx
        imulq   %r9, %rdx
        addq    %rdx, %rbx
        imulq   0x128(%rsp), %rbp
        imulq   0x138(%rsp), %r9
        addq    %r9, %rbp
        movq    %rcx, 0x120(%rsp)
        movq    %rax, 0x128(%rsp)
        movq    %rbx, 0x130(%rsp)
        movq    %rbp, 0x138(%rsp)
        movq    %r12, %r8
        andq    $0xff, %r8
        shlq    $6, %r8
        movl    $0x1000000, %eax
        addq    %rax, %r8
        movq    %r13, %r10
        andq    $0xff, %r10
        shlq    $7, %r10
        movabsq $0x800000000, %rax
        addq    %rax, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movq    %r11, %rdx
        sarq    $63, %rdx
        movq    %r10, %r9
        leaq    1(%r11), %rsi
        bzhi    %r10, %r8, %rcx
        negq    %r11
        sarq    $1, %r9
        cmpq    %rcx, %rdx
        cmovcq  %r11, %rsi
        cmovcq  %r9, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r9
        movq    %rsi, %rdx
        sarq    $63, %rdx
        movq    %r9, %r10
        leaq    1(%rsi), %r11
        bzhi    %r9, %r8, %rcx
        negq    %rsi
        sarq    $1, %r10
        cmpq    %rcx, %rdx
        cmovcq  %rsi, %r11
        cmovcq  %r10, %r8
        xorq    %rdx, %rcx
        subq    %rcx, %r10
        movl    $0x2000000, %ebx
        addq    %r8, %rbx
        sarq    $26, %rbx
        movl    $0x4000000, %r9d
        addq    %r10, %r9
        sarq    $27, %r9
        movl    $0x8000, %eax
        addq    %r8, %rax
        shlq    $38, %rax
        sarq    $54, %rax
        movl    $0x10000, %ebp
        addq    %r10, %rbp
        shlq    $37, %rbp
        sarq    $54, %rbp
        movq    0x120(%rsp), %rcx
        imulq   %rax, %rcx
        movq    0x130(%rsp), %rdx
        imulq   %rbx, %rdx
        addq    %rdx, %rcx
        imulq   0x128(%rsp), %rax
        imulq   0x138(%rsp), %rbx
        addq    %rbx, %rax
        movq    0x120(%rsp), %rbx
        imulq   %rbp, %rbx
        movq    0x130(%rsp), %rdx
        imulq   %r9, %rdx
        addq    %rdx, %rbx
        imulq   0x128(%rsp), %rbp
        imulq   0x138(%rsp), %r9
        addq    %r9, %rbp
        leaq    1(%r11,%r11,1), %rsi
        movq    %rcx, %r8
        movq    %rax, %r10
        movq    %rbx, %r12
        movq    %rbp, %r14
        movq    %rsi, 0x118(%rsp)
        decq     0x110(%rsp)
        jne     Lp384_jscalarmuldouble_VARIABLE_TIME_fb_inv_loop
        movq    (%rsp), %rax
        movq    0x40(%rsp), %rcx
        imulq   %r8, %rax
        imulq   %r10, %rcx
        addq    %rcx, %rax
        sarq    $0x3f, %rax
        movq    %r8, %r9
        sarq    $0x3f, %r9
        xorq    %r9, %r8
        subq    %r9, %r8
        xorq    %rax, %r9
        movq    %r10, %r11
        sarq    $0x3f, %r11
        xorq    %r11, %r10
        subq    %r11, %r10
        xorq    %rax, %r11
        movq    %r12, %r13
        sarq    $0x3f, %r13
        xorq    %r13, %r12
        subq    %r13, %r12
        xorq    %rax, %r13
        movq    %r14, %r15
        sarq    $0x3f, %r15
        xorq    %r15, %r14
        subq    %r15, %r14
        xorq    %rax, %r15
        movq    %r8, %rax
        andq    %r9, %rax
        movq    %r10, %r12
        andq    %r11, %r12
        addq    %rax, %r12
        xorl    %r13d, %r13d
        movq    0x80(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %r12
        adcq    %rdx, %r13
        movq    0xc0(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %r12
        movq    %r12, 0x80(%rsp)
        adcq    %rdx, %r13
        xorl    %r14d, %r14d
        movq    0x88(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %r13
        adcq    %rdx, %r14
        movq    0xc8(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %r13
        movq    %r13, 0x88(%rsp)
        adcq    %rdx, %r14
        xorl    %r15d, %r15d
        movq    0x90(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %r14
        adcq    %rdx, %r15
        movq    0xd0(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %r14
        movq    %r14, 0x90(%rsp)
        adcq    %rdx, %r15
        xorl    %r14d, %r14d
        movq    0x98(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %r15
        adcq    %rdx, %r14
        movq    0xd8(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %r15
        movq    %r15, 0x98(%rsp)
        adcq    %rdx, %r14
        xorl    %r15d, %r15d
        movq    0xa0(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %r14
        adcq    %rdx, %r15
        movq    0xe0(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %r14
        movq    %r14, 0xa0(%rsp)
        adcq    %rdx, %r15
        movq    0xa8(%rsp), %rax
        xorq    %r9, %rax
        andq    %r8, %r9
        negq    %r9
        mulq    %r8
        addq    %rax, %r15
        adcq    %rdx, %r9
        movq    0xe8(%rsp), %rax
        xorq    %r11, %rax
        movq    %r11, %rdx
        andq    %r10, %rdx
        subq    %rdx, %r9
        mulq    %r10
        addq    %rax, %r15
        movq    %r15, 0xa8(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0xb0(%rsp)
        movabsq $0xe000000000000000, %r8
        xorl    %eax, %eax
        addq    0x80(%rsp), %r8
        movq    $0x1fffffff, %r9
        leaq    -0x1(%rax), %rax
        adcq    0x88(%rsp), %r9
        movabsq $0xdfffffffe0000000, %r10
        adcq    0x90(%rsp), %r10
        movq    0x98(%rsp), %r11
        adcq    %rax, %r11
        movq    0xa0(%rsp), %r12
        adcq    %rax, %r12
        movq    0xa8(%rsp), %r13
        adcq    %rax, %r13
        movabsq $0x1fffffffffffffff, %r14
        adcq    0xb0(%rsp), %r14
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        addq    %r8, %rbx
        xorl    %ebp, %ebp
        movabsq $0xffffffff00000001, %rax
        mulq    %rbx
        movq    %rdx, %r8
        movabsq $0xffffffff, %rax
        mulq    %rbx
        addq    %r8, %rax
        adcq    %rbx, %rdx
        adcl    %ebp, %ebp
        subq    %rax, %r9
        sbbq    %rdx, %r10
        sbbq    %rbp, %r11
        sbbq    $0x0, %r12
        sbbq    $0x0, %r13
        sbbq    $0x0, %r14
        sbbq    %rax, %rax
        addq    %rbx, %r14
        adcq    $0x0, %rax
        negq    %rax
        movabsq $0xffffffff, %rbx
        andq    %rax, %rbx
        movabsq $0xffffffff00000000, %rcx
        andq    %rax, %rcx
        movq    $0xfffffffffffffffe, %rdx
        andq    %rax, %rdx
        subq    %rbx, %r9
        movq    %r9, 0x80(%rsp)
        sbbq    %rcx, %r10
        movq    %r10, 0x88(%rsp)
        sbbq    %rdx, %r11
        movq    %r11, 0x90(%rsp)
        sbbq    %rax, %r12
        movq    %r12, 0x98(%rsp)
        sbbq    %rax, %r13
        movq    %r13, 0xa0(%rsp)
        sbbq    %rax, %r14
        movq    %r14, 0xa8(%rsp)
        movl    $0xffffffff, %eax
        movq    %rax, %rbx
        notq    %rbx
        xorl    %ebp, %ebp
        leaq    -0x2(%rbp), %rcx
        leaq    -0x1(%rbp), %rdx
        movq    0x80(%rsp), %r8
        subq    %rax, %r8
        movq    0x88(%rsp), %r9
        sbbq    %rbx, %r9
        movq    0x90(%rsp), %r10
        sbbq    %rcx, %r10
        movq    0x98(%rsp), %r11
        sbbq    %rdx, %r11
        movq    0xa0(%rsp), %r12
        sbbq    %rdx, %r12
        movq    0xa8(%rsp), %r13
        sbbq    %rdx, %r13
        cmovbq  0x80(%rsp), %r8
        cmovbq  0x88(%rsp), %r9
        cmovbq  0x90(%rsp), %r10
        cmovbq  0x98(%rsp), %r11
        cmovbq  0xa0(%rsp), %r12
        cmovbq  0xa8(%rsp), %r13
        movq    0x140(%rsp), %rdi
        movq    %r8, (%rdi)
        movq    %r9, 0x8(%rdi)
        movq    %r10, 0x10(%rdi)
        movq    %r11, 0x18(%rdi)
        movq    %r12, 0x20(%rdi)
        movq    %r13, 0x28(%rdi)
        CFI_INC_RSP(336)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_inv_p384)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(48)
        movq    %rdx, %rcx
        movq    (%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %r8, %r9
        movq    %r8, (%rsp)
        mulxq   0x8(%rsi), %rbx, %r10
        adcxq   %rbx, %r9
        mulxq   0x10(%rsi), %rbx, %r11
        adcxq   %rbx, %r10
        mulxq   0x18(%rsi), %rbx, %r12
        adcxq   %rbx, %r11
        mulxq   0x20(%rsi), %rbx, %r13
        adcxq   %rbx, %r12
        mulxq   0x28(%rsi), %rbx, %r8
        adcxq   %rbx, %r13
        adcxq   %rbp, %r8
        movq    0x8(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        movq    %r9, 0x8(%rsp)
        mulxq   0x8(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0x10(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0x18(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0x20(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   0x28(%rsi), %rax, %r9
        adcxq   %rax, %r8
        adoxq   %rbp, %r9
        adcxq   %rbp, %r9
        movq    0x10(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        movq    %r10, 0x10(%rsp)
        mulxq   0x8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0x10(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0x18(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   0x20(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   0x28(%rsi), %rax, %r10
        adcxq   %rax, %r9
        adoxq   %rbp, %r10
        adcxq   %rbp, %r10
        movq    0x18(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        movq    %r11, 0x18(%rsp)
        mulxq   0x8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0x10(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   0x18(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   0x20(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   0x28(%rsi), %rax, %r11
        adcxq   %rax, %r10
        adoxq   %rbp, %r11
        adcxq   %rbp, %r11
        movq    0x20(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movq    %r12, 0x20(%rsp)
        mulxq   0x8(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        mulxq   0x10(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   0x18(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   0x20(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0x28(%rsi), %rax, %r12
        adcxq   %rax, %r11
        adoxq   %rbp, %r12
        adcxq   %rbp, %r12
        movq    0x28(%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r8
        movq    %r13, 0x28(%rsp)
        mulxq   0x8(%rsi), %rax, %rbx
        adcxq   %rax, %r8
        adoxq   %rbx, %r9
        mulxq   0x10(%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   0x18(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0x20(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0x28(%rsi), %rax, %r13
        adcxq   %rax, %r12
        adoxq   %rbp, %r13
        adcxq   %rbp, %r13
        movq    0x18(%rsp), %rbx
        movq    0x20(%rsp), %rcx
        movq    0x28(%rsp), %rdx
        xorl    %ebp, %ebp
        movl    $0x1, %esi
        movq    %rbp, %r14
        addq    %r11, %rbx
        adcq    %r12, %rcx
        adcq    %r13, %rdx
        adcq    %r12, %r8
        adcq    %r13, %r9
        adcq    $0x0, %r14
        movq    %r11, %rax
        shldq   $0x20, %r13, %rbp
        shldq   $0x20, %r12, %r13
        shldq   $0x20, %r11, %r12
        shlq    $0x20, %rax
        subq    %rax, %rbx
        sbbq    %r12, %rax
        sbbq    %r13, %r12
        sbbq    %rbp, %r13
        sbbq    $0x0, %rbp
        addq    %r11, %r12
        adcq    %rsi, %r13
        adcq    $0x0, %rbp
        addq    %rax, %rcx
        adcq    %r12, %rdx
        adcq    %r13, %r8
        adcq    %rbp, %r9
        adcq    %r14, %r10
        movl    $0x0, %ebp
        adcq    $0x0, %rbp
        movq    %rbp, %rsi
        movq    (%rsp), %r11
        movq    0x8(%rsp), %r12
        movq    0x10(%rsp), %r13
        movq    %rbp, %r14
        addq    %r8, %r11
        adcq    %r9, %r12
        adcq    %r10, %r13
        adcq    %r9, %rbx
        adcq    %r10, %rcx
        adcq    $0x0, %r14
        movq    %r8, %rax
        shldq   $0x20, %r10, %rbp
        shldq   $0x20, %r9, %r10
        shldq   $0x20, %r8, %r9
        shlq    $0x20, %rax
        subq    %rax, %r11
        sbbq    %r9, %rax
        sbbq    %r10, %r9
        sbbq    %rbp, %r10
        sbbq    $0x0, %rbp
        addq    %r8, %r9
        adcq    %rsi, %r10
        adcq    $0x0, %rbp
        addq    %rax, %r12
        adcq    %r9, %r13
        adcq    %r10, %rbx
        adcq    %rbp, %rcx
        adcq    %r14, %rdx
        movq    $0xffffffffffffffff, %rax
        adcq    $0x0, %rax
        movl    %eax, %r8d
        movq    %rax, %r9
        xorq    %r8, %r9
        leaq    (%rax,%rax), %r10
        addq    %r8, %r11
        adcq    %r9, %r12
        adcq    %r10, %r13
        adcq    %rax, %rbx
        adcq    %rax, %rcx
        adcq    %rax, %rdx
        movq    %r11, (%rdi)
        movq    %r12, 0x8(%rdi)
        movq    %r13, 0x10(%rdi)
        movq    %rbx, 0x18(%rdi)
        movq    %rcx, 0x20(%rdi)
        movq    %rdx, 0x28(%rdi)
        CFI_INC_RSP(48)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_mul_p384)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_sqr_p384)

Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_sqr_p384:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(48)
        movq    (%rsi), %rdx
        mulxq   0x8(%rsi), %rbx, %rbp
        mulxq   0x18(%rsi), %r14, %r15
        mulxq   0x28(%rsi), %r13, %r8
        movq    0x18(%rsi), %rdx
        mulxq   0x20(%rsi), %r9, %r10
        xorl    %r12d, %r12d
        movq    0x10(%rsi), %rdx
        mulxq   (%rsi), %rax, %rcx
        adcxq   %rax, %rbp
        adoxq   %rcx, %r14
        mulxq   0x8(%rsi), %rax, %rcx
        adcxq   %rax, %r14
        adoxq   %rcx, %r15
        movq    0x8(%rsi), %rdx
        mulxq   0x18(%rsi), %rax, %rcx
        adcxq   %rax, %r15
        adoxq   %rcx, %r13
        mulxq   0x20(%rsi), %rax, %rcx
        adcxq   %rax, %r13
        adoxq   %rcx, %r8
        mulxq   0x28(%rsi), %rax, %rcx
        adcxq   %rax, %r8
        adoxq   %rcx, %r9
        adcxq   %r12, %r9
        adoxq   %r12, %r10
        adcxq   %r12, %r10
        xorl    %r12d, %r12d
        movq    0x20(%rsi), %rdx
        mulxq   (%rsi), %rax, %rcx
        adcxq   %rax, %r15
        adoxq   %rcx, %r13
        movq    0x10(%rsi), %rdx
        mulxq   0x18(%rsi), %rax, %rcx
        adcxq   %rax, %r13
        adoxq   %rcx, %r8
        mulxq   0x20(%rsi), %rax, %rcx
        adcxq   %rax, %r8
        adoxq   %rcx, %r9
        mulxq   0x28(%rsi), %rax, %rcx
        adcxq   %rax, %r9
        adoxq   %rcx, %r10
        movq    0x18(%rsi), %rdx
        mulxq   0x28(%rsi), %rax, %r11
        adcxq   %rax, %r10
        adoxq   %r12, %r11
        movq    0x20(%rsi), %rdx
        mulxq   0x28(%rsi), %rax, %r12
        adcxq   %rax, %r11
        movl    $0x0, %eax
        adoxq   %rax, %r12
        adcxq   %rax, %r12
        xorl    %eax, %eax
        movq    (%rsi), %rdx
        mulxq   %rdx, %rax, %rdx
        movq    %rax, (%rsp)
        adcxq   %rbx, %rbx
        adoxq   %rdx, %rbx
        movq    0x8(%rsi), %rdx
        movq    %rbx, 0x8(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %rbp, %rbp
        adoxq   %rax, %rbp
        adcxq   %r14, %r14
        adoxq   %rdx, %r14
        movq    0x10(%rsi), %rdx
        movq    %rbp, 0x10(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %r15, %r15
        adoxq   %rax, %r15
        adcxq   %r13, %r13
        adoxq   %rdx, %r13
        movq    0x18(%rsi), %rdx
        movq    %r14, 0x18(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %r8, %r8
        adoxq   %rax, %r8
        adcxq   %r9, %r9
        adoxq   %rdx, %r9
        movq    0x20(%rsi), %rdx
        movq    %r15, 0x20(%rsp)
        mulxq   %rdx, %rax, %rdx
        adcxq   %r10, %r10
        adoxq   %rax, %r10
        adcxq   %r11, %r11
        adoxq   %rdx, %r11
        movq    0x28(%rsi), %rdx
        movq    %r13, 0x28(%rsp)
        mulxq   %rdx, %rax, %r13
        adcxq   %r12, %r12
        adoxq   %rax, %r12
        movl    $0x0, %eax
        adcxq   %rax, %r13
        adoxq   %rax, %r13
        movq    0x18(%rsp), %rbx
        movq    0x20(%rsp), %rcx
        movq    0x28(%rsp), %rdx
        xorl    %ebp, %ebp
        movl    $0x1, %esi
        movq    %rbp, %r14
        addq    %r11, %rbx
        adcq    %r12, %rcx
        adcq    %r13, %rdx
        adcq    %r12, %r8
        adcq    %r13, %r9
        adcq    $0x0, %r14
        movq    %r11, %rax
        shldq   $0x20, %r13, %rbp
        shldq   $0x20, %r12, %r13
        shldq   $0x20, %r11, %r12
        shlq    $0x20, %rax
        subq    %rax, %rbx
        sbbq    %r12, %rax
        sbbq    %r13, %r12
        sbbq    %rbp, %r13
        sbbq    $0x0, %rbp
        addq    %r11, %r12
        adcq    %rsi, %r13
        adcq    $0x0, %rbp
        addq    %rax, %rcx
        adcq    %r12, %rdx
        adcq    %r13, %r8
        adcq    %rbp, %r9
        adcq    %r14, %r10
        movl    $0x0, %ebp
        adcq    $0x0, %rbp
        movq    %rbp, %rsi
        movq    (%rsp), %r11
        movq    0x8(%rsp), %r12
        movq    0x10(%rsp), %r13
        movq    %rbp, %r14
        addq    %r8, %r11
        adcq    %r9, %r12
        adcq    %r10, %r13
        adcq    %r9, %rbx
        adcq    %r10, %rcx
        adcq    $0x0, %r14
        movq    %r8, %rax
        shldq   $0x20, %r10, %rbp
        shldq   $0x20, %r9, %r10
        shldq   $0x20, %r8, %r9
        shlq    $0x20, %rax
        subq    %rax, %r11
        sbbq    %r9, %rax
        sbbq    %r10, %r9
        sbbq    %rbp, %r10
        sbbq    $0x0, %rbp
        addq    %r8, %r9
        adcq    %rsi, %r10
        adcq    $0x0, %rbp
        addq    %rax, %r12
        adcq    %r9, %r13
        adcq    %r10, %rbx
        adcq    %rbp, %rcx
        adcq    %r14, %rdx
        movq    $0xffffffffffffffff, %rax
        adcq    $0x0, %rax
        movl    %eax, %r8d
        movq    %rax, %r9
        xorq    %r8, %r9
        leaq    (%rax,%rax), %r10
        addq    %r8, %r11
        adcq    %r9, %r12
        adcq    %r10, %r13
        adcq    %rax, %rbx
        adcq    %rax, %rcx
        adcq    %rax, %rdx
        movq    %r11, (%rdi)
        movq    %r12, 0x8(%rdi)
        movq    %r13, 0x10(%rdi)
        movq    %rbx, 0x18(%rdi)
        movq    %rcx, 0x20(%rdi)
        movq    %rdx, 0x28(%rdi)
        CFI_INC_RSP(48)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmuldouble_VARIABLE_TIME_fb_bignum_sqr_p384)

#undef ACC
#undef ACC_C
#undef AFFSIZE
#undef ATAB
#undef DIGG
#undef DIGQ
#undef INVP
#undef INVZ
#undef INVZ2
#undef INVZ3
#undef JACSIZE
#undef JTAB
#undef NSPACE
#undef NUMSIZE
#undef PRODZ
#undef SCALARG
#undef SCALARQ
#undef TABENT
#undef TABENT_C
#undef TMP
#undef TMP_C
#undef ZZ2
#undef ZZ2_C
#undef ZZ3
#undef ZZ3_C
#undef digg
#undef digq
#undef gtab
#undef j
#undef res

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif

// ****************************************************************************
// The precomputed table (read-only): the 256 affine points (2 * i + 1) * G for
// i = 0, ..., 255, each as x then y, both in plain form (6 little-endian
// words each), 24576 bytes in all. The first 32 entries are the table of the
// previous version, which the fallback uses.
// ****************************************************************************

#if defined(__ELF__)
.section .rodata
.type S2N_BN_SYMBOL(p384_jscalarmuldouble_VARIABLE_TIME_table), %object
.size S2N_BN_SYMBOL(p384_jscalarmuldouble_VARIABLE_TIME_table), 24576
#elif defined(__APPLE__)
.const_data
#endif

        .balign 64
S2N_BN_SYMBOL(p384_jscalarmuldouble_VARIABLE_TIME_table):

// 1 * G

        .quad   0x3a545e3872760ab7, 0x5502f25dbf55296c
        .quad   0x59f741e082542a38, 0x6e1d3b628ba79b98
        .quad   0x8eb1c71ef320ad74, 0xaa87ca22be8b0537
        .quad   0x7a431d7c90ea0e5f, 0x0a60b1ce1d7e819d
        .quad   0xe9da3113b5f0b8c0, 0xf8f41dbd289a147c
        .quad   0x5d9e98bf9292dc29, 0x3617de4a96262c6f

// 3 * G

        .quad   0x02d7e5c70500c831, 0xb408bbae5026580d
        .quad   0xbea4f240d3566da6, 0xcb9d3910202dcd06
        .quad   0x64793c7e5fdc7d98, 0x077a41d4606ffa14
        .quad   0xb65f28600a2f1df1, 0xc24abd6be4b5d298
        .quad   0xf7684c0edc111eac, 0x8520b41c85115aa5
        .quad   0x7d0bbe9602a9fc99, 0xc995f7ca0b0c4283

// 5 * G

        .quad   0x0abcdbc3836d84bc, 0x37882f4a1ca297e6
        .quad   0x4f6661cbe56583b0, 0xf208e51dbff98fc5
        .quad   0x573cac5ea025e467, 0x11de24a2c251c777
        .quad   0x184414abe6c1713a, 0x3177686d0ae8fb33
        .quad   0x8c986533b6901aeb, 0x284b447754d5dee8
        .quad   0x0f5837e90a00e7c5, 0x8fa696c77440f92d

// 7 * G

        .quad   0x040f05b48fb6d0e1, 0x8b05526f55b9ebb2
        .quad   0x2d58cc9dfa7b1c50, 0xad6fe997fbea5ffa
        .quad   0xf29f8ebf234edffe, 0x283c1d7365ce4788
        .quad   0x64664cdac512ef8c, 0x30d84ede32a78f9e
        .quad   0xd9c92cd01dbd2256, 0x1a61d867ed799729
        .quad   0xba52efdb8c169047, 0x9475c99061e41b88

// 9 * G

        .quad   0x5c55e4461079118b, 0xc388528bfee2b953
        .quad   0xc6cb1ee285fb6e21, 0x2216f7291e6fd3ba
        .quad   0xf1bf29b8b025b78f, 0x8f0a39a4049bcb3e
        .quad   0x262da4f9ac664af8, 0x9e743efedfd51b68
        .quad   0xb7678854aed9b302, 0x9a9b3d7ca3c400c6
        .quad   0x452c4a5322c3a979, 0x62c77e1438b601d6

// 11 * G

        .quad   0x26356f3b55b4ddd8, 0x4749b66e3afb81d6
        .quad   0x56c9fd14892d3f8c, 0x7fe935ed5837c374
        .quad   0xda1eeec2904816c5, 0x099056e27da7b998
        .quad   0x7d5dba8138c5e0bb, 0x5466d51263aaff35
        .quad   0x43ff93f41b52a325, 0x6fc4eed8dfc363fd
        .quad   0x688505544ac5e039, 0x2e4c0c234e30ab96

// 13 * G

        .quad   0xaaf1ca1e3b5cbce7, 0x9ee5f441abd99f1b
        .quad   0x6267bcd1f0f11c13, 0x9632bff9f01f873f
        .quad   0xafdaf5002ffcc6ab, 0xa567ba97b67aea5b
        .quad   0x6423a12736f429cc, 0x776bcb8272218a7d
        .quad   0x86329be057857d66, 0x5185595046932ec0
        .quad   0x644e4147af164ecc, 0xde1b38b3989f3318

// 15 * G

        .quad   0x4b88701a9606860b, 0xa849557a10b6383b
        .quad   0x5b21f9f7da7c4e9c, 0x22a94156fff01c20
        .quad   0x8cc15c11d8135255, 0xb3d13fc8b32b0105
        .quad   0x985d588d33f7bd62, 0x838d24f8b284af50
        .quad   0x84d1114373dfbfd9, 0xeebac4a11d749af4
        .quad   0x1b049b2536164b1b, 0x152919e7df9162a6

// 17 * G

        .quad   0xcaf3a9add9ffcc03, 0x17012a991af1f486
        .quad   0xdcc614e42e5805f8, 0x692befb0733b41e6
        .quad   0x00a5ebbcb13e1a32, 0x4099952208b48896
        .quad   0xfa650ef5e23b09a0, 0x04da4d2faa9680ec
        .quad   0x9b797d277f2388b3, 0x163ad3f8008ad0cd
        .quad   0x39474594af603598, 0x5ecf947778330598

// 19 * G

        .quad   0x9599e68713f5d41b, 0x59c8651060801c0e
        .quad   0x12390b430467aabf, 0xe07dbecca86cd9b0
        .quad   0x16858a211d750b77, 0x8d481dab912bc8ab
        .quad   0x6995b07e75e52245, 0x11ffba5608004e64
        .quad   0x594b32fd7adc0e8c, 0xb2291b68a1039aa0
        .quad   0x7be99f2a60669050, 0xa1592ff012146085

// 21 * G

        .quad   0x626b4c175eb77422, 0x46a37313df88fd64
        .quad   0xf9936136bf42cdb7, 0x606290985f8283f5
        .quad   0xc7817121057d46e1, 0x27935df4e25c6f47
        .quad   0x9d5606eb10c69f84, 0x2b6f8d9838ef0c13
        .quad   0x585d9c4e6c615b53, 0xa4f2d4aec079c6b7
        .quad   0x9ab1a3798d1e3524, 0x380a1a3b4898d4cd

// 23 * G

        .quad   0x1e555ebc684aac81, 0x84a900a91f7c4ab5
        .quad   0xa68749c30c7f9aa4, 0x22c0102fd4293a78
        .quad   0xe741a4a8000d5eb8, 0x3cb647a5df014c23
        .quad   0x79b65fea0d5a2b14, 0x09be21f6414b9be2
        .quad   0x7afbf0557ead6368, 0x6103c7b0218bc837
        .quad   0x4966f85ebdc18cb4, 0x28300479a8f88dd0

// 25 * G

        .quad   0x46f41be83716be9a, 0x31a8a58b3dcb2ca4
        .quad   0x555746bd28fda974, 0x07c4d76fab5ce0a3
        .quad   0x9ee9eb5267946762, 0xe4c6d5cb9183a670
        .quad   0xffaf54d7e6aac897, 0x09a957bbac49722c
        .quad   0x6280b8afe5d6a5a2, 0x5942e18d15922f20
        .quad   0xc0027f165dd74ca9, 0xa37245523aa57845

// 27 * G

        .quad   0x6b4eedfa23e2e546, 0x20761bc15898e1b0
        .quad   0x4acb49c0d7ba04e2, 0x08e3acaa2b4a8d3a
        .quad   0x3c316d5a82c8b705, 0x9c5fa2c13f418e62
        .quad   0x529fb56479f48752, 0x0ef2c4b2213f519b
        .quad   0x6f015651bd9218e3, 0x94fdf1b7da9e5955
        .quad   0x5afe81503cb7bf61, 0xf641de0cb075851a

// 29 * G

        .quad   0x977bb83b1eb1a373, 0xad69e407f57b1e27
        .quad   0xfa46d04f4d4dfca2, 0x6e0af4f41cbcde50
        .quad   0xd7b75810ce554ee5, 0xf1bc35f9656c6eea
        .quad   0x53e0d05ef28faf29, 0x3ffe8f5147848a0e
        .quad   0x531f70960a30e838, 0x8d7aec776d94fc70
        .quad   0xf733c547c0f2b3dc, 0x2458497a559bcdcc

// 31 * G

        .quad   0x0c8361dba9eb28b9, 0x061fa485bd1b8a65
        .quad   0x9d3993124d374e62, 0xc73e3336394c98c5
        .quad   0x04fcfa12c087d446, 0xf2e6f06f0ea533e8
        .quad   0x3152f5ba7852680c, 0x3e8802c6d2fc9ebf
        .quad   0x3fb0b9ac114251cd, 0x4a041a8651780d31
        .quad   0xf9e442612fcffbd1, 0x8f86e464c200bc46

// 33 * G

        .quad   0xaefd7fec482c802a, 0x631eaed97add3fe2
        .quad   0xaf246b3f70bec90d, 0x55492715879f54bd
        .quad   0xa92758f2773bb6c9, 0x38dbd58238c21bbc
        .quad   0x599a066726d333bb, 0xd3145ea7abbf4370
        .quad   0x7b86f2aba9bd9527, 0xeff54a716511f5f1
        .quad   0x12a77e148373d30f, 0x828c26694df81889

// 35 * G

        .quad   0x29e4ae10ae1410ea, 0xc998b7fd7b3813ca
        .quad   0x55a0270e5859145d, 0xc3675bf4f728f3ac
        .quad   0x9b9863d46535a5ab, 0x77c12dceca498ff9
        .quad   0x35747e089cbeef77, 0xc20c5f0bbef22673
        .quad   0x00487a48cee2b22c, 0x396e7fb8964f4304
        .quad   0xd302f0d0bd10269e, 0xeee351bc34276d3a

// 37 * G

        .quad   0x2a07272d05de389d, 0xe56ba2d9cafcb448
        .quad   0x41c36c0122a10654, 0xd850ac1e45c8fcb9
        .quad   0xfdb4300af2deaadc, 0x1221b1e1be96dfe8
        .quad   0x533ffb21939dd273, 0x5f4f2a9231bf6723
        .quad   0xb233124188d17ebb, 0x059953dd8965d97d
        .quad   0x1ad8460e2e216618, 0x50b225fa8a5ed838

// 39 * G

        .quad   0x15ac797ea8f8fedb, 0x4983e9bc8a47b24d
        .quad   0x35b72c15f264347c, 0x31c65d0bd2d3642c
        .quad   0x8224c2dcc11702de, 0x9bc6b65436262167
        .quad   0xc0979304abbcfcd4, 0x6ad799aed585d888
        .quad   0x22e5893043a248bf, 0xdba18218185770c7
        .quad   0x7147eed091efb368, 0x4482f093849864ec

// 41 * G

        .quad   0x10f3f39e87c76293, 0x077b05ca6a94f76d
        .quad   0x10d10234b609b8c7, 0x5185d456b279a184
        .quad   0x411a5ed920a88b09, 0x2ce37b2917ad0d5c
        .quad   0xcf8a7d7be2a7607e, 0x4dda48b4fa5d1dfd
        .quad   0x8208f6db859227bb, 0xbab5b7b88f803547
        .quad   0xdabde6f484adc04f, 0xbf27e3e07ba0ebb9

// 43 * G

        .quad   0x80dddc249a26a33d, 0xaa49a4148fbebc67
        .quad   0xaba8ddfa4745a605, 0x4de52ef9689a5eb5
        .quad   0xa5a2ff485cf5a64f, 0x9c3adb9111fe252c
        .quad   0x344000dc47355061, 0xdbae5b8175af7420
        .quad   0x4c69c4c0108a6a32, 0x69dcb8452f057663
        .quad   0x50b9f80b22b4829a, 0x83e8d95f813af4db

// 45 * G

        .quad   0xa5b68a56bbfef50f, 0xb03d491de84ea016
        .quad   0x258449c2e28cd17c, 0xadd9c644fd8393e3
        .quad   0x3bce43bec4f4609e, 0x6ce3bf11431d1d9c
        .quad   0x36dde9917c570471, 0x8105da32421e5cfe
        .quad   0x58d74fe2bc8777e0, 0x918800e37b4e4aa8
        .quad   0x7c76075539542abd, 0xc3325e274b23604e

// 47 * G

        .quad   0xd5254db0689a30fe, 0x21e9e8ccc22e6b2c
        .quad   0xe2a9530742a384f1, 0xc870bf64c76762c0
        .quad   0xa06f4ca5fa30e0bc, 0x1273f595eaba5df1
        .quad   0xcbdaf9963d58f4ce, 0xa7147a032edfc8b0
        .quad   0x13cce2421581486c, 0xa1afe32ae0ca83c2
        .quad   0xa0db552ca682b49f, 0x62737fc8fe0818cb

// 49 * G

        .quad   0x9da43e8e5a0e8cf2, 0x8828f5b191d03d1c
        .quad   0xdd74d976a4911734, 0x7486cc53003ed182
        .quad   0xf504f32fc1211afd, 0xa6c36459d1243ff7
        .quad   0x2e6ddb768c63b40a, 0x38a1bc0bc57b89f6
        .quad   0x22899f57821ad25b, 0x0bd72553fa3365b4
        .quad   0x1cebd105c28a71d0, 0x58279fcdf96c71d9

// 51 * G

        .quad   0xffe06fbae0068fb0, 0xa618a8cc08d1b992
        .quad   0x7126ed3b510b0341, 0x0b4a2a1247e8f2cc
        .quad   0xa86d2c9e23c2f5bc, 0x8bc6057da46fdafb
        .quad   0x6cb597b8e22c2ce9, 0x54c6d084dd6077f5
        .quad   0x42fed20299ce9705, 0x777fe7595994ae0d
        .quad   0xfbf2a22fd1f1985d, 0xfea19f27f6881a60

// 53 * G

        .quad   0x90903c9d776e9fa3, 0xff2ca2a90bdc08ac
        .quad   0x8f41cbe07c3e20b6, 0x88e935bdd5f169ba
        .quad   0x92288353932cf408, 0xa0e5cd10144167c5
        .quad   0xfc5c555ade9e587e, 0x0c9dcbea9d4197aa
        .quad   0xe7dbf0ae17f7fd0a, 0xd6396c943a16024e
        .quad   0xaa542f5c1e7ce4be, 0x120de79718d154fe

// 55 * G

        .quad   0x3bb25771ff2b4f85, 0x30d0a0e2e2ee7c87
        .quad   0xf22f519eeae1eb01, 0xf36d925a4f0112f5
        .quad   0x307d064e7750ab08, 0xa059cd75571b3507
        .quad   0xaec87aa569c8d6cc, 0xa880c76b8849bcd5
        .quad   0x0fa0147d878235aa, 0xfc311351556408ff
        .quad   0x026d8cebfcdfc32e, 0x40f6ae62c5a75f70

// 57 * G

        .quad   0x709d6a38b6ecb8bd, 0x07fd3823a2b10416
        .quad   0x78baa65996532279, 0x6c3eb8b272461fc7
        .quad   0x4f1cec9879cabece, 0x8654ddc7eb10d5a8
        .quad   0xb867bea8e3578549, 0x88d6dbd5abb99b51
        .quad   0x7d1d13d1aa1c7e40, 0x742599e648fd7ea4
        .quad   0x830567af763ec9d0, 0x3127066c11092e88

// 59 * G

        .quad   0xba77d70f99fe20b0, 0xbbf7b15b29f59772
        .quad   0xa2b93e41e5a75d8a, 0x91e7691569202b98
        .quad   0x4296f482176d1b01, 0xcc42cb6ad9f7161a
        .quad   0xda74d5345e24d63f, 0x182916746338781d
        .quad   0xc23168cdfb54deb9, 0xea4223f449e3895e
        .quad   0x91646e65069fa685, 0xbbd6bb6bad8516d3

// 61 * G

        .quad   0x5c24cc10bda2cc75, 0xb5e5a6d1fb4071db
        .quad   0xa92542dbf5872edc, 0x5f729644b4fa011f
        .quad   0x870b7900c1c47689, 0x0a12151e620a81a2
        .quad   0xa13e157ec5a3e83c, 0x84fb986767fb8c48
        .quad   0xcf6593451a9a0698, 0x4479d4c75bb1d9f1
        .quad   0xe15002475bc0a80c, 0x857c802960eaebb7

// 63 * G

        .quad   0xafd574f7e008f8af, 0x941560583def5431
        .quad   0x3c968cfbb83c8f7b, 0xac334769de358b33
        .quad   0x2cae508f5164ca6c, 0xb32e89eb942aab11
        .quad   0xc81abe0944e11e2c, 0x35daedff59e74a1a
        .quad   0x79cddd7a04990095, 0xa770fc48b73edc06
        .quad   0x24e2bf69603ffd5b, 0xb1e3ae7166d97103

// 65 * G

        .quad   0x6dfdfc9d07d6c3e7, 0xd1602978c69cc18b
        .quad   0x51273a44b269db68, 0xcec9289d95cc77ab
        .quad   0xd452d40530433542, 0x88d136b5cf915a2b
        .quad   0x51156170ed6f32c9, 0x42df7f37b8e75467
        .quad   0x6028fcb86db0ebca, 0x1b74e2086f4485f9
        .quad   0xe9add37f1694ea0c, 0xbcb5765b04501d46

// 67 * G

        .quad   0x32962c17b60e52f1, 0x2730200698894498
        .quad   0xeba618fa8559a895, 0x5ae87b2beffb49a2
        .quad   0x988732717a7956c1, 0x3df769592ef670fd
        .quad   0xef2c7aadd113ef3a, 0xf47a74591c2b8135
        .quad   0x9cf3da157dfbb5c5, 0x5602cff71fa7189e
        .quad   0x9b457f504e760614, 0xb0bed5cdd214e04e

// 69 * G

        .quad   0xfc74fad8e09412d4, 0x1721b49845c63b6d
        .quad   0xaa732cee3eddcff9, 0x77abf22dd87d5f6d
        .quad   0x87ce93cade383210, 0xdf8eb15ddb9c7823
        .quad   0x087ced234c258534, 0x8924f9ec25f4dc36
        .quad   0x5d9e9206d105aeb7, 0x13d041617aac16a8
        .quad   0xef2470b158427ad5, 0x17801aeb87c5d621

// 71 * G

        .quad   0x55031162056fb793, 0xfe53fbff2fd5387a
        .quad   0xf044c2c670975725, 0x1e24ee5996377ba6
        .quad   0x60042b12bb6e3247, 0x30e3183bff268e82
        .quad   0xd64fc2ae7185e15a, 0x8e9f5fe38657489c
        .quad   0x75409794f8556a17, 0x2ae2db01fab2c937
        .quad   0x122632dcc4606ebb, 0x6a1fff2b5fbb5ec0

// 73 * G

        .quad   0xdbf3f2f719da355c, 0x286152ae4e8963e5
        .quad   0xfd241373f6938d0c, 0x74b78f9fe6050fa6
        .quad   0x372f242469ca96f1, 0xe28249700866ec1a
        .quad   0xc51974056cd8c070, 0x90f2f2cbd8691f7c
        .quad   0xc4831cb10cab2613, 0x8d288da4bf615c62
        .quad   0xcae3a94243b2ae52, 0x997cd3e0faf2609c

// 75 * G

        .quad   0x10c6b6cdcdb731ea, 0x66f4f5d6c07c5b76
        .quad   0xc4c29e898f450ed4, 0xabb0dcd153e375ff
        .quad   0x7ce9b2f04b10e53b, 0x0f3ec637641fda34
        .quad   0x9f738a2a39843afa, 0xcf63da9ed3fb1690
        .quad   0xac5613ed11f8243e, 0x1f5ce803ed04ad05
        .quad   0x34bad36cf68e941d, 0x512e000769d6a3c6

// 77 * G

        .quad   0xc1134cb107e7ef95, 0x604c9f0f2f029c95
        .quad   0x72bee0a7111c5b8e, 0x42fa847b2b2112f9
        .quad   0xbe0e80d6e7c06e6c, 0x8366c4994a4f8178
        .quad   0xa98f6368e395d26b, 0xc62625ec09ac49e5
        .quad   0xf4b160c099d8b3d6, 0xd31ac9082f584ed6
        .quad   0x46120a649bb9f616, 0xd942410a73cbefb4

// 79 * G

        .quad   0xd6f5d6d7e27a09e1, 0xb210c1a347cc2cba
        .quad   0xdc6f5d22220ed8f7, 0xe82212837bb89bf0
        .quad   0xb5b2305d5a0da7e5, 0x08932000271094c3
        .quad   0x8eed430b0f759e87, 0xe08928a3f5a65602
        .quad   0xd28cc14674223c8b, 0xb6a5d10fcd0ea19c
        .quad   0x577a591d62f95536, 0x23389b77f14098c6

// 81 * G

        .quad   0x187a3e46d072aa44, 0xb1ba877e2dc9ea82
        .quad   0xb1f416fb8f72fdba, 0x1e28cc8d5c9c5b48
        .quad   0x7e983fc77c052786, 0xf0091b1080b24c40
        .quad   0xb58810f8cfddcfb8, 0xe7ed6077a9a08429
        .quad   0x352071d69af769f4, 0x94ec8ccc18f16f8f
        .quad   0x82cd63a572fbb7a7, 0x022492b56c351fc8

// 83 * G

        .quad   0x75324ed6dec13d4e, 0xc15dffe3490a1672
        .quad   0xe354e034d853f73b, 0xcedee8855e9c2712
        .quad   0xe5ab3cf665409a3a, 0xe4c3d40e786da563
        .quad   0x85062071b43c3cdb, 0x2652005c7ce206c2
        .quad   0x912eb4d0d0789a52, 0xd33588150aa8dbe6
        .quad   0xe31d9deec7cab1d5, 0x4b4b1bdc6f0d56ec

// 85 * G

        .quad   0x8cc6ac7ac1354b1c, 0x547e6f408d84edfb
        .quad   0x0f63a7fa72744890, 0xcba390739b713bf8
        .quad   0x60e5bad85b1a0ee9, 0xe22e9eb140b73bba
        .quad   0xe7f8690100501f82, 0x2d3184d072bcf3ab
        .quad   0xe62abd34b55af7d2, 0xa0bf6405253c5849
        .quad   0x7e8d6eb4e7c30093, 0x65c4cd738225a479

// 87 * G

        .quad   0x3200bc9aee21919a, 0xab62b87ab5a2712c
        .quad   0xfb2d7d6b6018e1de, 0x0c3e5c9332370ab7
        .quad   0x8092e374e9736878, 0x0d87a658e71e374c
        .quad   0xf54d7c2759f1932a, 0xe196409571bd2f32
        .quad   0x21a0d1013ad4dea0, 0xde5c19291060a112
        .quad   0x1c0cc6b29061b73d, 0x472daa2816e70ae0

// 89 * G

        .quad   0x752be5ef7582d838, 0xaa0727dbaab998b3
        .quad   0x90ed9fc00a48cc82, 0x4fa8371c6315ac5c
        .quad   0xb08d340fce52ad8f, 0xc6f0e52b141ac3f8
        .quad   0x803426d2319512f2, 0x7a7153709ad7b2ea
        .quad   0x386fb1d4c2717aba, 0x909a12b8bd106f52
        .quad   0xfe1a4c10d6724902, 0x040a8f77694f01f8

// 91 * G

        .quad   0xce44488c1da9cdf8, 0xf338ad170e894df9
        .quad   0x67bee640ccbed257, 0x2e1aee36f2e8eb2d
        .quad   0xe0b8db0e53797455, 0xb52215034ba7255a
        .quad   0x55e244068fab54bf, 0xd1ea7aad8c148760
        .quad   0xfac3805b82983f14, 0x6c6b20a3cc977ddf
        .quad   0xcd769b2d89c7e5ab, 0xd7228440858ac38b

// 93 * G

        .quad   0x98d6ee4c1498007c, 0x8b69a76c7e8b8896
        .quad   0x8488aee159a36b1c, 0x4abc15f08498b24f
        .quad   0x6139029f3c614d46, 0xcf04cfb2d4eedd36
        .quad   0xe525b6f7d508f7c6, 0xb47bb12411e75b6d
        .quad   0xcf8b2315eae8910d, 0x8e3434f9f2ed25e6
        .quad   0x6905da136462e9bb, 0x1c7ef1164ea41c3c

// 95 * G

        .quad   0x1d888e8fb19b9882, 0x0602b146661cfa3b
        .quad   0xa25bf8212eb6a61d, 0xd2e07e7240a4a0ca
        .quad   0xf1c776deaf4d0414, 0x44f3d6e40e2d2985
        .quad   0x6590264ff01cef8a, 0x1a0be81c21bfa65d
        .quad   0x388582516c4bd841, 0xffe66e120c750f06
        .quad   0xd0fc640eb0c0a778, 0x1246457f07800f64

// 97 * G

        .quad   0x0a68888ffe611017, 0xc4a55ce9e774c885
        .quad   0xbf2a4e8672a90a00, 0x740510735f96232d
        .quad   0x5729c168ee384e01, 0xc466ca9f9a9c0e47
        .quad   0xb6386cea70aa4f67, 0x6ce10e8e0164edcb
        .quad   0x7b2e87a6b36aa3aa, 0xa0c7033044abc4de
        .quad   0xc387195037234143, 0x4ee0f462a3048147

// 99 * G

        .quad   0xe012255279ce8be4, 0x01904f19f229c7e0
        .quad   0xa92ddc1e0cc65085, 0x993dc3625783183a
        .quad   0x3a0f272d66236d7c, 0x69a19bed04766dcb
        .quad   0x226e6aad933d3804, 0xb551bad4a7cea8cf
        .quad   0x550bd4ce3539f901, 0xdabcb242bdc5114d
        .quad   0xd3339fa0c68ff20a, 0xcf74050b6cdf3fcd

// 101 * G

        .quad   0x61dcc97f1851aba4, 0x7a21a1192a6a107e
        .quad   0xccebb5a7fdb7a131, 0x8e7429424957d52b
        .quad   0x920c62db0b725979, 0x1a45894c36087948
        .quad   0x90879d048faf043d, 0x421c8e57c2c60ac2
        .quad   0x55f2a9194f0d3932, 0x2afae48181613048
        .quad   0x81514f47c809c33a, 0x6c7aa1d6ebf81c5c

// 103 * G

        .quad   0x533ed22727f5125e, 0x53647de7587ee5dc
        .quad   0xb20fd36374f716f0, 0xe700d150a10aed22
        .quad   0x61f3f286a3d43a09, 0x0c87e18f3e4f445b
        .quad   0xb9b03b596a18c5c9, 0x9efa553ea116366b
        .quad   0x57f325c6b438bf3c, 0x05537dbb4e9740ab
        .quad   0x57640d3e270b9e0a, 0x562c803775ed2ac5

// 105 * G

        .quad   0x98af4960770c2403, 0x3606cf93f4a1ff49
        .quad   0x444057337c75aba0, 0x5f98eda7a712979d
        .quad   0xd03cd689b9635016, 0x1b2c225d637d21e0
        .quad   0xbc8bc6899f06cf00, 0xe6e0babb960307fe
        .quad   0x250ad7e4457bf7d6, 0x6016e2459ea198a4
        .quad   0x15cdac6a0abf2bad, 0xe6037e5f849ea526

// 107 * G

        .quad   0x52bf1cf00a741bc1, 0xb14ea5762e47a0b7
        .quad   0xbc85993c7ad311b0, 0x345f48f57cae81e3
        .quad   0x7514e5535dafb42a, 0xe902761c037b25c2
        .quad   0xb41102def5b5aa8a, 0xc2b46718497cbe9c
        .quad   0xaca01c3e1e586aaf, 0x52f4bce838a8d54a
        .quad   0x4bd072234f3fc433, 0x9a7df3deeb2fcde3

// 109 * G

        .quad   0xc4938afbf707b545, 0x41b6aa8a713d06cb
        .quad   0xb428950d1c5da7a2, 0x62a4dd57be2b5b65
        .quad   0x166c34f04bee992f, 0xa683d16ae6db2036
        .quad   0x5130cc477ac8415d, 0xd33bb714e393523d
        .quad   0xf92519f6aab18a38, 0x55abee606fe080f1
        .quad   0x502dbeff3151bf99, 0x11f4850ea42dc6b2

// 111 * G

        .quad   0x2339ae6b273d4af8, 0x33b7071be6ec9a3d
        .quad   0x8e0830c44e1e7664, 0x6c68de432a3ccbd8
        .quad   0x26901c4e1b449d99, 0x6353902749a86147
        .quad   0x7f843fc68c415011, 0x2a80d2fe8bbf9db2
        .quad   0x1f292ff69e2555b6, 0xd973beb64919e6f3
        .quad   0x9d2e43d63f261307, 0x73f8e18082c83bd6

// 113 * G

        .quad   0xe28eddded5ac615c, 0x2014c616f20421eb
        .quad   0xe22d8989ddbd6aa0, 0xa438bd831f79a016
        .quad   0xba821b7f71cd6a1b, 0x66f00ce4f656676b
        .quad   0x061221bdf46a5f13, 0x34d3e54154b8e810
        .quad   0x5ead1b1f542187a3, 0xa64649c7fd86999f
        .quad   0x060b3b1a25301e5c, 0x8dcac1cbb835ebfe

// 115 * G

        .quad   0x6eb40bcd64c0767e, 0xb5d6fc01f42bfbca
        .quad   0xc5eadcfeef75a69b, 0x7befea9c9d9d68a0
        .quad   0x0b1052e9ea546e48, 0x25dba85a64d397da
        .quad   0x852ed64af1e8657d, 0x2540e790e4b654c3
        .quad   0x0aa5c851840b1e25, 0xf0866468f1380642
        .quad   0xaa0c6c9530e79cf5, 0x36ffd05d97a813c5

// 117 * G

        .quad   0x4b05937ce6737f2a, 0x65804cf8024d1f3e
        .quad   0xdccf594d279b51ac, 0xec500bc59b7653ff
        .quad   0xe4c6d9800b921b1e, 0xcfa91e2ed523d045
        .quad   0x96e891bb8731c73a, 0x99de996c041c5c77
        .quad   0x59b8dc345c60132d, 0x9ba11bd897ed3ae2
        .quad   0x2e27d33da57984d1, 0xac800dfc7d4a13f6

// 119 * G

        .quad   0x636322e4a8f1f4c1, 0xb1c90accc568587d
        .quad   0x962bfe8340e8b08d, 0xfe1e257f1336246a
        .quad   0x7d5ac80613a66b3a, 0xc6c94f3105918393
        .quad   0x4667365d41aaeeac, 0x505595a3c04720aa
        .quad   0xb7349d42939d8c45, 0x63ea51453ba7a76d
        .quad   0x52794c5cab39df60, 0xdf68fefa3d27f977

// 121 * G

        .quad   0x0bd34e6ccd9e105c, 0x449f8ca1cf4af485
        .quad   0xad8bd2eabe5c11cc, 0x08dcdc0d8b676e47
        .quad   0x5d0aea9a301eef37, 0x4229efa001587bc6
        .quad   0xa94bf92dc460db77, 0x1c42bc32f233e76c
        .quad   0x45792ec2dd88641e, 0xde18fda9c87194fa
        .quad   0xec901083b33dc646, 0x8caab0a70c5286f5

// 123 * G

        .quad   0x1032b09d96749836, 0x605290a3a9a8138e
        .quad   0xea87732142a90fc3, 0xde9e936a5bdccbcf
        .quad   0x94e4e7df06722957, 0x257f9dec7c460b4b
        .quad   0x23cb8cc02c1915cd, 0xbe4c0613624cf007
        .quad   0xbfcdc9d8507ecad9, 0xf54692e2cb62d148
        .quad   0x1fe0ef2fa756cd63, 0x51d8188779b115e1

// 125 * G

        .quad   0xe662ff69216ded14, 0xf41dfa583caed5eb
        .quad   0xe8c04c9faf8f4cbd, 0xcbc781af5fc29fac
        .quad   0x6932eb5e36deebfd, 0x84847fb5837812b0
        .quad   0xdb036359a38f527b, 0x76d6cf22c259d071
        .quad   0x65c806352b7aac27, 0x84b9f6894939aaf4
        .quad   0x71549250a3809c2e, 0x774d7adc16544d9e

// 127 * G

        .quad   0xe4b45d2a4b2327f1, 0x436ed1011b3d9d93
        .quad   0xca5d7fbbfa2d5d9d, 0xaf348afd8b1c33a5
        .quad   0x153c9bfbc18a9e41, 0x35496041ea253b0d
        .quad   0xb02ada1cb3426158, 0x8ec3ce9ba7c171b9
        .quad   0x30a5057c7d62de8f, 0x8dd2ce266f9db6c3
        .quad   0x69d9e09d164619ae, 0x73ce1eaa4ffddc1d

// 129 * G

        .quad   0xc97f55fe1f21063f, 0x58844eda558a1333
        .quad   0xf86247a65fd0372c, 0xdcb70248c30ed059
        .quad   0xd2a937fe99c59943, 0x755585b868f9f72a
        .quad   0xa6e130794f9e9cd4, 0x8385bd9ac53c24f8
        .quad   0x5d3e718a0d91879a, 0x5d3431ed8046c923
        .quad   0x0f2dcafdaa385c46, 0x1947d7e9eae800ab

// 131 * G

        .quad   0x84c7775378a2bdbb, 0x55dca2d968d5c13e
        .quad   0xdd7cda46ccb94af9, 0x82d9cf77f648e5bf
        .quad   0xb6b484b20795281f, 0x7fb0e33310bbbf87
        .quad   0xadd45e4b650f7dc8, 0x1dbf347d2e73bcf1
        .quad   0x8be89b6edd0d0e0e, 0x8223dc2b23737d22
        .quad   0x40c8877a00c43131, 0xc64af60646475f0c

// 133 * G

        .quad   0x696f2ba77d8f3d71, 0x80c7baf7828f17e2
        .quad   0xe20ec2c139d8d768, 0xf0d0ed9411f37e7d
        .quad   0xecaec077673e1411, 0x944f73e0c2edde17
        .quad   0x2ec50ac8734b3fd1, 0xb4200f6d1397c2bf
        .quad   0x8f557e5ce11b567f, 0x62308cb21b4ae527
        .quad   0x4d2a01722ccf618f, 0x9c865bd957ee6d4a

// 135 * G

        .quad   0x4cfdb61c196c3371, 0xc055e72741a751a1
        .quad   0xc8d02ccabdff355c, 0xdb8796606b9d3e7e
        .quad   0x672c620e5fb49199, 0xa88c6814dc8f4e94
        .quad   0x806aa8181a5242cf, 0x3c971d1db4880a8d
        .quad   0x00efd02c7319c11a, 0x741a5d3ea520ac3f
        .quad   0x6cde729d323a1770, 0x38661329c5ee31ba

// 137 * G

        .quad   0xd913bfab46c8a081, 0xff1c586408bc0dfb
        .quad   0x6d71e86b4f2a4b9d, 0xc3475db43042e46c
        .quad   0x9289086a9dd43039, 0x2140188bc5876ad6
        .quad   0xc8364ef9270b4099, 0x7082e9098fa21b8b
        .quad   0xad24a28650b42b2a, 0xe5c7ccfee346eec9
        .quad   0x9b74989298731a75, 0x8e63af4f133d0e47

// 139 * G

        .quad   0x79536a679cc567b3, 0x7d3e4d81a24b0574
        .quad   0x5f1e76b6115f8952, 0xb766097da73e8367
        .quad   0xf5191dfc28a22bcb, 0x18489fa768c6e7c9
        .quad   0x31401a6e79969d8d, 0xc5d151e6a3125385
        .quad   0x3d09880a01c12ce8, 0x6b5bd4c5ea73fde5
        .quad   0x877cdd3e2ba86b40, 0x400f89028a79b27e

// 141 * G

        .quad   0x1f41b291b7f9663d, 0x0c4fdd3fcc4497ad
        .quad   0xb64a63a7bc0ee350, 0x54d942dd98b908a7
        .quad   0x1cc9d263cac8a451, 0xc7e0a33baf6e62dc
        .quad   0x081983e49ae26d19, 0xf9f99fd494765bbb
        .quad   0x342d49880774f6b7, 0x13296e710ef3409a
        .quad   0x6ba97b25ada89449, 0xf82481cc99b56a75

// 143 * G

        .quad   0x1b1a090e204032a1, 0x7864b67e80d0e86b
        .quad   0x97802012c8fe97b6, 0xeb2104615f0b511f
        .quad   0x3515002d218dcede, 0x037f027717cb6c1b
        .quad   0x44acb9d8c252e20b, 0xea28178056067f08
        .quad   0x7f849a684822729f, 0xb48c6901e738194f
        .quad   0xe9680e9faceab282, 0x1fb8209206d5860a

// 145 * G

        .quad   0x927feafc44989c3b, 0xde3dc1e18a133869
        .quad   0xbbf6fefaf9b88603, 0x4292f09fadf2fe8d
        .quad   0x247495be99234de4, 0x1f1dfa831e4474e4
        .quad   0x8760b79261077f9d, 0x1b0fe52d22f7f91b
        .quad   0x4f3294a4226096a2, 0x6ca44cc723a184a5
        .quad   0xf94000364ef21484, 0x489da921109587da

// 147 * G

        .quad   0xa6c95f384a8de7a8, 0x05d40d22ad362f2c
        .quad   0x980fd5535161e503, 0x88bdec7b9fe90e45
        .quad   0x97fb8e1c76703b3c, 0x88a21c7640bdfab8
        .quad   0xde47d82c35a00aa5, 0x2a0f50c4aea085fa
        .quad   0x7ed74204e1eb7112, 0x0aa658ee002fbb67
        .quad   0x0b7e988351aec34e, 0x449db50e202dd073

// 149 * G

        .quad   0x450cfdff2bef08fd, 0x3616c9bf62397bd8
        .quad   0xca7382950d8db232, 0x07c20356b7e77f9b
        .quad   0x58acd1cc1468c01f, 0xe07144c1f1bc3f5a
        .quad   0xb02259b1cf665d94, 0xd806357b1688a4d0
        .quad   0x3492219bafcee49f, 0x4993b32d940c2560
        .quad   0xcaeedae25b593a04, 0x65d7f9807427fab6

// 151 * G

        .quad   0x339b55bf4238ec25, 0x862413555058ea79
        .quad   0xa190f17af696ff46, 0x3bb9f074136b0a26
        .quad   0x15ffdc748e32030f, 0x2a3df515fe3689cb
        .quad   0xca02c6951a90c4f6, 0x243a9675bd3da550
        .quad   0x8721cc2dbda45229, 0x6a39cc034cf2d410
        .quad   0xde520af68226faf7, 0x04b5293798c1c4a4

// 153 * G

        .quad   0xe54d9dc550cc3a77, 0x821dcb91ef40ff27
        .quad   0x60d934ec26644fb2, 0xc50414d26db5204f
        .quad   0x5c58594eac784883, 0xeee42466a209a138
        .quad   0xd8e8074cd26584fb, 0xd9aff65dade664c9
        .quad   0x9767229d12404dd0, 0x73c05dc398015308
        .quad   0xb7e0341d759dc145, 0xf12def5d5d52d824

// 155 * G

        .quad   0xd71c322a8e361cde, 0x0c5e05638ae7a2ac
        .quad   0xc9ee2d6db83fac28, 0xe1212baf8dee778a
        .quad   0x8b12402ffaf0abc4, 0x73897aa0eb3cfdca
        .quad   0x4cc12f4cf8646d0d, 0xdd658037ed0c854e
        .quad   0x8a4af4b626e5684c, 0xee4e216ce979dd51
        .quad   0x73d1cc6caab2cc0a, 0xb9f69c4302b9dd8d

// 157 * G

        .quad   0x14842f872dbe6851, 0xb51dc726ac7a3ed2
        .quad   0x5bdb6316a2520d57, 0x490e35f76a1422fe
        .quad   0xceb9bf60defc34c8, 0x787267f70d3d5312
        .quad   0xf2a367675969bda2, 0x28d9dc28d6b4d023
        .quad   0x0e48f17f71ed57c7, 0x219e9b00cb7c742c
        .quad   0x47779379e1f78098, 0x73c9daa19a73e418

// 159 * G

        .quad   0x5453dafa5eb076b6, 0x49c7ef7e4facaf1f
        .quad   0xee262b9b328c5b92, 0xa25b5a38947e597e
        .quad   0x8d49f10277f3be56, 0xf46a6d84c26ec5ae
        .quad   0xed386bf1d4e3ba08, 0x96bd26aabf6d9ae9
        .quad   0x719f53c852294da6, 0xba37ab3347711c03
        .quad   0x0b3928414c7fa5a2, 0x0200921d6a53b0e0

// 161 * G

        .quad   0x2ef43dbfb17a3713, 0x5e051c7a73d4bd0d
        .quad   0xa040920829036c52, 0x34c4c94fbb59ee28
        .quad   0x1bef2df6e37f6d6d, 0xe8b591b754a94008
        .quad   0x171f11e3479572af, 0x4e14789083fa42f4
        .quad   0xf8c38ac8adacf7f1, 0x4885216f73cfb67c
        .quad   0xbed9f06c107fb9cd, 0x1bd5400d0378e5d6

// 163 * G

        .quad   0x46ded5912db96a95, 0x3864510ef8ec9201
        .quad   0x32c69ec294335fd6, 0xb3ca783ada373b81
        .quad   0xee342024c9b0fb08, 0xc85a90cfb1820779
        .quad   0x5914806768daae92, 0x17a2975ba696bac4
        .quad   0x15e7f87f26af4692, 0x2b772895e4fee35d
        .quad   0x6b3305e0a46e96ce, 0x0fd68bd9b9e1f45d

// 165 * G

        .quad   0x60d8e2b1723fc03d, 0x65c62ae21241f850
        .quad   0x31a62fb8ddf67a8a, 0xeed74818f415b572
        .quad   0xfbaa09e26ddfea36, 0x07f71eee09119b15
        .quad   0xb912ccb0ba3fe946, 0x88e148c95f69ddf2
        .quad   0x625f26d80e3c5840, 0x2ed70c6988764283
        .quad   0xbbf532533d058aed, 0xc2ba7da6d9d09d56

// 167 * G

        .quad   0x395fee57a7c85a19, 0xf95f971c9d25ef6b
        .quad   0xd73640d2e2747224, 0x708fc12b0f323179
        .quad   0x2c21b43a45157577, 0x2be4287639f41d71
        .quad   0x6da506d0c1e13391, 0x287e7d975786385b
        .quad   0x9101f19e6bfc31e5, 0x6e64a2230791ad9b
        .quad   0x64ad5e6f0f6098dd, 0xe66d439d3a99dacc

// 169 * G

        .quad   0xd728ea2aef9126b7, 0x321419662b559137
        .quad   0xbb962bbb82abf99a, 0x05cd02b9f9ebf3d7
        .quad   0xbd799c5d0c09f52b, 0x47a2f26745f1c744
        .quad   0xef36899bfae32d3d, 0x0be43e1b66911ac0
        .quad   0x6d38560155f07f1b, 0x6f6b6e5999102b71
        .quad   0x516c7872ceb34143, 0xd9beace95f940ae4

// 171 * G

        .quad   0x9924094aa610af79, 0xf08f73daccdc3e7a
        .quad   0xf8865f26be89f77f, 0x95c72dbfb2aea212
        .quad   0x4ac5f31bbdb83f0c, 0xd337cf8fc520439e
        .quad   0x9bad99165904ed91, 0xce28eb3c8f0f362d
        .quad   0x95f1a76e22cc31c8, 0xfb3cbc64b0b5f89d
        .quad   0xa8d2b6795d510fd8, 0xa14ea8b4e4b59c3d

// 173 * G

        .quad   0x0f78fcc984f3a2e4, 0xe0bcf4441926c9fa
        .quad   0x94305b0a2c3d3ec9, 0xdb8ca5c901548beb
        .quad   0x9f7eb71f3d8575c6, 0x5baa456bf95e95b4
        .quad   0x30cad1dbc12cb32c, 0x8e457fbc408989b7
        .quad   0xf85f759f347efded, 0x67cfdeded4eb298f
        .quad   0x1ff1f3b01eb17c63, 0x3044da6a8e3b5066

// 175 * G

        .quad   0x84b21d7b6d7a2f35, 0xfcad5d0c3f0dd190
        .quad   0x7a8f830346ef269a, 0x2e18cb798c161b9e
        .quad   0x06abc7dfdea3a554, 0xa5cb94c1c89bc9e9
        .quad   0x180381f75e29af68, 0x0798253d7a78da6a
        .quad   0x56723af73b34322a, 0xfb4fefc50abb62bd
        .quad   0x0dee07b1a26885f1, 0x0650fc79f273c073

// 177 * G

        .quad   0x54030664c1e04e3b, 0x9c1a6c269aee2593
        .quad   0xee61a736bbc46cb7, 0x6e695e376377a50e
        .quad   0xc49ea7dbccf023ef, 0xfd1a17bfff9e8e68
        .quad   0xcc41daf691abeb0c, 0xa09595a37a52d1b3
        .quad   0xdfbf9ed310d5be31, 0x8253471215877b74
        .quad   0x2ed8f686706b60d9, 0x1b1636e63b4136fb

// 179 * G

        .quad   0x5052a7ea4c1823d9, 0xdc13913bde52bb9f
        .quad   0xfe4f5190a6d3a86f, 0xe3eccab3cadcc813
        .quad   0x7065b35f79f5c058, 0x5ee4bc9daaac3601
        .quad   0x9d2b4b4490b69703, 0x585cd01912fc9d89
        .quad   0x439cd9c4f3399fbf, 0x61a404e4510efb6b
        .quad   0xbbe6c148206128d7, 0x4e69036c086554c8

// 181 * G

        .quad   0x843ac49c2bdc084c, 0xae310cfb3f3b7a55
        .quad   0x49308951fa640a08, 0x9849dd4af41ef4e8
        .quad   0x8a23d33c9314ba26, 0x973dc130e76dac88
        .quad   0x8e617cf9f3a04df4, 0x3d445f84d8ce0f02
        .quad   0x2b15f92b643422d6, 0xa76721af2e2a7762
        .quad   0x2aff00dd33a6054b, 0x851774447efa283b

// 183 * G

        .quad   0xc3571cefbc77fe60, 0xf72eebee48addf67
        .quad   0x8f9c905d974f1751, 0x0d5075eb66d3d312
        .quad   0xb62427805b120fef, 0x7f25d144d75aae22
        .quad   0x6fe60cf5bfd7e126, 0xe6fc56be344aeff4
        .quad   0x8791acc478f48272, 0x44ab8cd180f759a7
        .quad   0xeb390ae36bac8f62, 0xa24d4f32cb0ef673

// 185 * G

        .quad   0x0d3e4a949619e8bc, 0xb4cbc37c1a877100
        .quad   0x78a9d913e2083852, 0x25fe3dce434a8445
        .quad   0xf23625eb136e527a, 0xfe208ee2667b1449
        .quad   0x2317a9c843051665, 0x6cc0db1b2b7db0b7
        .quad   0xe5c3eb2368d49918, 0x3db7f88e3e39f4db
        .quad   0x480bc80de29a96e9, 0xdb3997e988d862de

// 187 * G

        .quad   0xf78599aeb55d0ba3, 0x26328710b9ae263f
        .quad   0x25d8f9a35404416b, 0x24bb9c0bfdc25d0b
        .quad   0xc0b2a4c81fda7ab4, 0x431794396965e358
        .quad   0xfd8fa0e6e6f9bebc, 0x9039263e465617f5
        .quad   0x3985890d05193827, 0xa32d0cce4e5728cd
        .quad   0xb373b62ec9edbf6c, 0x4ae5454ccb6f4947

// 189 * G

        .quad   0xcebfd2b398acc1d2, 0x5a8755aec4ec90f9
        .quad   0x85ba0b6ea09442c1, 0x983a4e4c87800046
        .quad   0x458a9a292601103e, 0x26e318686ad04899
        .quad   0xe70763cbe8e60fa1, 0x030924b20f4ac2aa
        .quad   0x4c889f689d8f2445, 0x0aebf61faac671fa
        .quad   0x7840a44f94e8674d, 0x38f1295d91649838

// 191 * G

        .quad   0x8652b2a0627ed179, 0x0b8cd5d122d91aa4
        .quad   0xbdcb41925cbf2c92, 0x097845f4442f437e
        .quad   0x480ab2fcbf5bc554, 0xe78a05b369441f11
        .quad   0x750ccc3816691f62, 0x4e93abad0dd7da46
        .quad   0xf88267ea9c52e006, 0x7551cb80faf74d73
        .quad   0xe35a071679045b0a, 0x209c572cff586690

// 193 * G

        .quad   0x283186729777de1a, 0xa10644cda0912a46
        .quad   0x1b73ec7f2a04d5b2, 0x3c97503d386b670e
        .quad   0xbc6a5657c46e32bb, 0x9e70d16988aaddb8
        .quad   0x0b67cc38632515d9, 0x4883e5bbf80fc454
        .quad   0xe9defb9fccf7a6d0, 0xf0c399e72b86251d
        .quad   0x676fba7a8d4f48dd, 0xec6fbc6775fd1d5f

// 195 * G

        .quad   0x8ceab0a97e93d133, 0x216c2059489c16aa
        .quad   0xe2bbba679ce1e637, 0x4cd3675a4bcb597c
        .quad   0x7c60721e3af1c403, 0x0ee171ebe186afad
        .quad   0x09b0a0b7ea525144, 0xb38b6f872e285265
        .quad   0xa0b3e29de839857a, 0x805f108e5b88571b
        .quad   0x1efccdeeb6843ee6, 0x92eb74dd9c6531c1

// 197 * G

        .quad   0x51d5d93a37cbc90e, 0x2b6f0d5896d8431c
        .quad   0xbaa341b12631b9e3, 0x65d285e2516161b7
        .quad   0xf72c10c986841d3e, 0x004d104b26ee5671
        .quad   0x3200b9f25599f29f, 0x53886eef3865ec93
        .quad   0x65c7a8b11e2f8868, 0xe2ee25541607d8fb
        .quad   0x8ee42cc00ee934a6, 0xf11a1e3f8b7b9053

// 199 * G

        .quad   0x0f40b37cf5d3dc75, 0x21251acf0e4f386a
        .quad   0x262cfcb6d5d7f582, 0xb561ebbb7a258bd5
        .quad   0xa919e43eaa7d0948, 0xc405d87d3893f7e3
        .quad   0xf6a64761262b5e06, 0x32c4b68c6bac84a4
        .quad   0xcc964d6921ee30d3, 0x5897104701793fbc
        .quad   0xd1a922f93a417dbc, 0x10fdd381d76c6695

// 201 * G

        .quad   0x18520bb9d0f2291f, 0x31c987605892ad7b
        .quad   0xa06d74e51e300f7d, 0x8e5f4faae0721581
        .quad   0x1f72b3a1c52fe780, 0x88a8597d911bc170
        .quad   0x31b4040c318a801e, 0x96292aa537c3bc9d
        .quad   0x587035e5ce0e5647, 0x17fd9db64f0a2d3b
        .quad   0x3e6d7e4ae6d76eae, 0x7127fdc8317a323d

// 203 * G

        .quad   0xdfaf123391955b55, 0xa61efccd67585f42
        .quad   0x9e74d419ac2d6fc6, 0x9e4fe52951a6936a
        .quad   0x0cdba7d1f05e967d, 0x2c12572e3a07cc8e
        .quad   0xd5508c846ae5bc75, 0xfabfdc5705b17d49
        .quad   0x92d491a1b6749713, 0xc8ce8292649d0052
        .quad   0x7b073802313fd3ba, 0x2922f2be978b844f

// 205 * G

        .quad   0x1f9d1cae32eaaa61, 0xb10e1c638c4967f3
        .quad   0x6c5a43b2e5bfec80, 0x2dc20883cb77477a
        .quad   0x2e16f982f117fc1d, 0x3be5d58da4510f03
        .quad   0xa6583006f1eb0f99, 0x9fa9424af51b4b2d
        .quad   0x9455e0aa7258cfd9, 0x69d1e0906ae3d493
        .quad   0x34c9fa513c9e3932, 0x0b0a3e76bb76ffcf

// 207 * G

        .quad   0xc7781ba60f319d61, 0x31a1f27163f0a54c
        .quad   0x1b5842304e8736e5, 0x23dd9c9abaa30495
        .quad   0x97ee25f87dd57652, 0x305c56243e0b0163
        .quad   0xf17304f0b4137845, 0xd25835565f08173c
        .quad   0xbc1612696fe9338c, 0x1508449076e69776
        .quad   0xfcfd3fce68d0daa2, 0x2727a1316287f4a5

// 209 * G

        .quad   0x9086ebecdd180177, 0x58fcebb132eac3ec
        .quad   0xd2d277368cbe05ea, 0x97ac8b55eeeeb309
        .quad   0x6fe64697876d3618, 0x93931e430eb60543
        .quad   0x41bcf66876c01811, 0x144065325c4332f3
        .quad   0x07da86dec0ccba91, 0xa886469e1aee5be7
        .quad   0xacc15fe3004a8aee, 0x44311885f85fbee4

// 211 * G

        .quad   0xe3cbdf86e0109caa, 0x2dcec8d27e7b0f83
        .quad   0xc70142626d2924a5, 0x71789468bf76d46c
        .quad   0xec3b823e9973d05d, 0xf5f3d313f588cd8c
        .quad   0x6dfbbde27cc3267d, 0xdcccb12af0c6c411
        .quad   0xd9541f5e1dcfcdba, 0x2ff9dc5d9b473fd0
        .quad   0x2dac8262d9c31de1, 0x2466d805372312dc

// 213 * G

        .quad   0x6c97c8eaf021171c, 0x496e14c2c7775437
        .quad   0xac3b627a78074bb9, 0x777c040910bf7d44
        .quad   0x858ac3b02e611b7f, 0x172ca4c9f6b79d4b
        .quad   0xc2d832e80dfac3a9, 0xe8cb40876f2acf44
        .quad   0x6588b3e58ef4bc1c, 0x47484be650f76333
        .quad   0xf9bd849d0214f443, 0xe073051430ca6ece

// 215 * G

        .quad   0x938e698a95617ba7, 0xe2d99d35e654bcd3
        .quad   0x7df8802b2e1920ed, 0xdf40e055a2ff02ed
        .quad   0xe770e548f5b95400, 0x60677a5d482576da
        .quad   0x83045078bd5aefff, 0xc0b4188f9d6c0387
        .quad   0x34171997cde0cb25, 0x4f2d6cc4c493ac8a
        .quad   0x3b903dd239219ee8, 0x390882c59f1a2108

// 217 * G

        .quad   0x084daaa7f70d0555, 0xa78cbb647e97e816
        .quad   0x157ba216755ae80d, 0xf1c4a683800e7d6f
        .quad   0x0faf4f05f9c0dd64, 0xe23662236cb7c4fa
        .quad   0x33f724f47c5aa88d, 0x3cb82b09599cd23c
        .quad   0xb633bec2d4782bff, 0xaeda684c1b31e8ae
        .quad   0xa098e7c89e4640d1, 0x7eef7735652e6b25

// 219 * G

        .quad   0x420fe4ff74304eb2, 0xa06eef52e7e8f6c9
        .quad   0x4cb5d7ab4f8137ce, 0xecfe634966b86ba5
        .quad   0x5693259214dfc6b9, 0x23fd22960c46f46a
        .quad   0x329e13a9bfbb4dac, 0xc4d33bf74fbf247e
        .quad   0xce5bb1e83f983e79, 0xf355aa78f124f94e
        .quad   0xd63d4e8803da3d1f, 0xdc0e1329ad68f252

// 221 * G

        .quad   0xfc95bb95bc28e23d, 0xc65a6f2d351b8622
        .quad   0x219e15fd9a656a23, 0xc692955c92fba6e2
        .quad   0xc74d129c229c4a61, 0xfb0a62b2be97d4e0
        .quad   0x659b80e510d1b45a, 0xea4127f19fe3ee41
        .quad   0xc0665270602435f6, 0x6cb306a604b2ee54
        .quad   0xb1f0a1312e7ba1bc, 0xae48e06269b4db49

// 223 * G

        .quad   0x748d6142264dbe5f, 0xffd549a3d5323d0e
        .quad   0xcaafb98b4473ba6e, 0xbd028f2adb0b7e3f
        .quad   0x81cc12e5b466ebef, 0x1e3140df79f4f915
        .quad   0x7dc32d96ec4f00a6, 0x842bd6408f01b87f
        .quad   0x072bbb5f39102b4d, 0xb8a3965e0c7af5e6
        .quad   0x1841f941ce18b305, 0x8cc1a8a35a926a3a

// 225 * G

        .quad   0x995b6e12af7bbbf1, 0xd872c5b18aec681b
        .quad   0xb0a9862f404f4f23, 0x66090d0206e2ea88
        .quad   0x86474413eed47ba7, 0x8427229221421242
        .quad   0xbb134bcecf74581e, 0xdaed17814e5d9920
        .quad   0x74456e1aef38807b, 0xb0e1505c4ec68f72
        .quad   0x13d538a63b21bfd8, 0x137029a30c6b7f38

// 227 * G

        .quad   0xf8b861eca0b8999e, 0x4ee054b3bd0af5e2
        .quad   0xc9f3ddc2758ee0db, 0xb05a326809e5234b
        .quad   0x5e7938c5214bbd3f, 0x82d0ae68a5a6e2a8
        .quad   0xd5b4beacc87399ee, 0xf5b4049550210da6
        .quad   0xfbf66dd2e24b14d5, 0x49622493cb5503fd
        .quad   0x1da66f7d39d7cfda, 0x73b6801d700abaf9

// 229 * G

        .quad   0x8aff6fe472ff8cbf, 0xcd879561f4f5d3c9
        .quad   0xbe1f0083eeae9e6b, 0x3f15ef591bbf923c
        .quad   0x924aa37a53a2a10e, 0x78c146a988dea393
        .quad   0x6fa54db61e0abffa, 0x2c12b9bd622544d2
        .quad   0xee3fc47c93ff3915, 0xfa9ca8c16f95ba11
        .quad   0x4dbcea7f32c6502a, 0xd5f984a1846d08fd

// 231 * G

        .quad   0x773872bc4dfad2ec, 0xafcf04e8787e5ccf
        .quad   0xf29ce3ef7698723f, 0x2d587fa0d56e1d03
        .quad   0x18987157ed3e365d, 0xc37016e7214f9796
        .quad   0xc665fa828a07e8af, 0x14f3537f11efe6a6
        .quad   0xe53e264d2f0dc636, 0xce658e7bfc64e767
        .quad   0xc8275419eeb7411d, 0x1e8e4baafce1000a

// 233 * G

        .quad   0x17601a62426ab5ea, 0x40019796a96b896e
        .quad   0xbd86832905240ab5, 0xdf0f20aa42101d55
        .quad   0x085aa51d930420f8, 0x2d317b69333906dd
        .quad   0xe1cfbe6d902de417, 0xedc4eb59fe9fa661
        .quad   0x6a6879e949be431e, 0x897b12a2212c2a63
        .quad   0xa139ab689f26512f, 0x286386187052c470

// 235 * G

        .quad   0x4d3f3385e6015ee4, 0xd721967deac3b3fd
        .quad   0x5b0ce0cbeb3d7955, 0xd55eeed9630fb34b
        .quad   0xd7c506319c177131, 0x8f6cf92545ba5637
        .quad   0xa49a095570fc23f3, 0x111ef73fb80cdef2
        .quad   0x33954065a0d1c822, 0xa479eb383810539d
        .quad   0xcb5c820fc269b7db, 0x8b9832c04a4df45f

// 237 * G

        .quad   0xf483061f265dc2a5, 0x6afb3e34c2fd3bc5
        .quad   0x7974e7691a126fb9, 0x1b9ba4b20924697d
        .quad   0xa6aadd443cfd62c4, 0xb9f0e0634702a69c
        .quad   0xe7787208e4b8faef, 0xa1ef496f741b5fde
        .quad   0x6546235a7165a259, 0x7980e2503e02532d
        .quad   0xb28f04f386236306, 0x8436347323510436

// 239 * G

        .quad   0x7bee6ad2116e2225, 0x8b95b70aeed87626
        .quad   0x144a2e4bea521534, 0x7be3513fc1449a4e
        .quad   0x1f97cb4cc129ad65, 0x827eea9cd00992b3
        .quad   0x49f6b84828e0325c, 0xbc788dfb492f716c
        .quad   0x8becaba80480ac2f, 0xef462a92526d9e0b
        .quad   0xa9a11ea317fa2c2c, 0x43c1d533e8b9253f

// 241 * G

        .quad   0x8137a43153b03fda, 0x7c9668d725fbc1f5
        .quad   0x34b823bd73f9cdd3, 0x885892e34a96a875
        .quad   0x59b3a6a7a5d3178a, 0x54a5e4abbd1681ce
        .quad   0xc0feb8f8f463f9e0, 0xc7c5995931bdd791
        .quad   0xabdab2f73cf2e413, 0x421b24cbad65f3f6
        .quad   0x48744dc29d6635e0, 0xac954e3e7b1e6856

// 243 * G

        .quad   0x63baa6f3ab3d0087, 0xa1856a11cf7ba5d5
        .quad   0x9230f66a356158c4, 0x0d68b92b05eca284
        .quad   0xd155bc729b098c81, 0x5a815d846315e5db
        .quad   0xcf8159381f038e7c, 0xfb9fc97561a63c71
        .quad   0x8ea0d2abc5042f0e, 0x1981406857f03f6c
        .quad   0xb70191837cc45985, 0x0fb880f0d6f85075

// 245 * G

        .quad   0xb9f950ca95378b85, 0x523dcf6ceeba1448
        .quad   0x3dc6d3d5e2c47ffc, 0x602dde004821b72b
        .quad   0xb634e7bb1a453b45, 0xde7fda4b5a8896af
        .quad   0xd08e3a7f12a88c73, 0x6bedbff97da972c5
        .quad   0x36d1aefbded4a880, 0x9ae41ed1b559495b
        .quad   0x73984db79fffb364, 0x36afd068fdcc9602

// 247 * G

        .quad   0x204a3d96324736e1, 0x25a7c1e1170dcdad
        .quad   0x2286327997290ac4, 0xde3c12fd92c55322
        .quad   0x7a6f6e7025d2ad0c, 0xd0fd77f9326f19fb
        .quad   0x71f5fd0f176f2c14, 0x6f075ee2d9a4915e
        .quad   0x97f4da26df43860f, 0x7e63b3ac944fdf17
        .quad   0x0ec7cc5dc939856d, 0x28f0a1221680662e

// 249 * G

        .quad   0x5fb434d6271f4dbc, 0x2cff3378a71e001a
        .quad   0x0951b8083b615506, 0x40154816dad0f6df
        .quad   0xa5cc92f94c0008d3, 0x4481fbc3dcadb4ef
        .quad   0xfd0a5b638cfe1581, 0x124f6d566e4b5ced
        .quad   0xb6cf917dc63649e9, 0x7484e5a2fa162557
        .quad   0x9ea42cef603925d8, 0x0eb706af00fe8593

// 251 * G

        .quad   0x416db7e6e6f9318e, 0xb36881a13030a9d1
        .quad   0xf795ff91add49643, 0x25520adda0bf73c1
        .quad   0x1bf7cb8e262ca1c7, 0x99eff2c1f74a4a95
        .quad   0x75d27168b35f01d2, 0x6b3783a90dbfd616
        .quad   0x6c5670372640d28d, 0x75900cfe1fbb6cf0
        .quad   0xef0db89a1d8eb484, 0x1c9743ae7eb53c8e

// 253 * G

        .quad   0x7ee80e661e87b52f, 0x7b1de93ad5865082
        .quad   0x04948eae0166d69b, 0x2edc56434bcf9c05
        .quad   0x70997bc8abf68b46, 0x04c3d32562bccb23
        .quad   0x09ebd5b54692a5ce, 0x0365e91c098c5a21
        .quad   0x5d2f555a1f6319b6, 0x5504876e26ec267d
        .quad   0x88ca65423f3cf1c6, 0x378af2d0afff1746

// 255 * G

        .quad   0x6c679238031e49a5, 0x7d44704af137e6fa
        .quad   0x9cdc23c662401ae2, 0x874e4ba0f45c6c0d
        .quad   0x78366888055f6e18, 0x913ee585ac491387
        .quad   0xfa62d8e7487db3b1, 0x6265211771ae52c5
        .quad   0x1a136f3dd8a15c1e, 0xca65c8aec1f2f223
        .quad   0x51adc3846990cca4, 0x122fb8a513074100

// 257 * G

        .quad   0xbbc45e5a14b87345, 0x93553c4e46337919
        .quad   0x3f79df652cb2b7b6, 0xd743ab002f887510
        .quad   0xbbdf28c3b9baa72b, 0x68d44fd597926192
        .quad   0x1b67810ccde106e1, 0x7f57ae960c216c15
        .quad   0x2c74200a1aa98958, 0xe5ed9d888edaf8e4
        .quad   0x59493e1a7e5be9fc, 0x106ccad485ba3b69

// 259 * G

        .quad   0x55b383151aeb5cfd, 0xe9d93f52ab766b8b
        .quad   0xffab2e3bb6f0f94d, 0x9822eb7fc559fd26
        .quad   0x24396bbe02047a2d, 0x398e8540279cce34
        .quad   0x3eab49cf58622724, 0x8e0c085d73e81467
        .quad   0xd7eb7e351863b344, 0xed92d841ba46514c
        .quad   0x92c8a04f64d6a61c, 0x2a95f4a5c97ec3c9

// 261 * G

        .quad   0x9bcb19bb15109c3e, 0x1bd5cc241f6591c9
        .quad   0xa0987169ec6a6452, 0x383767f019f3b747
        .quad   0xcf39e9ce4a557881, 0x33a887f63b955bb6
        .quad   0xa1a2748ebb01ec80, 0xa0ee6da8027b57c2
        .quad   0x855eae12de94022d, 0xbffd269d27de95b4
        .quad   0xb853bab844e6db43, 0x588dfb1d215b816c

// 263 * G

        .quad   0xe46d3264a2d8966f, 0x323c8e6c2c50f0f2
        .quad   0xd6882fc3ad6a2116, 0xd2459b66ed8e8595
        .quad   0x11c5940c7ea34b7d, 0x4a28adad215f250c
        .quad   0xfc23197acfc27718, 0x287f12130c588a83
        .quad   0x15e92724d9b27942, 0x96c028e54f9de914
        .quad   0x9f97985aa7a736c5, 0x591e94fbc04d1a37

// 265 * G

        .quad   0xa96aa6bc33e13499, 0xb71e53e3edc8a8ac
        .quad   0x8ef55e863561653a, 0xf62fa840c0e8990f
        .quad   0x233c6951046e780a, 0xdae66040e98500b7
        .quad   0x8b1bb885b301c8e2, 0xd1a2dd1c6cbec0d4
        .quad   0x53992975b07d1a7c, 0x49972175399fd74e
        .quad   0x809da2f95398b574, 0xaa6f6d3df3e170d5

// 267 * G

        .quad   0xff910570c86c83d3, 0x11a5b5de533cd6ac
        .quad   0x8b2a881ac690ef62, 0xca0e650597b7d825
        .quad   0xcb7d94734353a076, 0x4b3e8526048c5be9
        .quad   0x92251d9868a9f1b9, 0x5e194599a25fdea2
        .quad   0x85ed2f4193abbff0, 0x56db9f4806e211cd
        .quad   0x12d731b88ea938b4, 0xba473a12a6ff4479

// 269 * G

        .quad   0x3e5a39f3d39ba4c2, 0x2e6a79b989dd4f88
        .quad   0x398e3d81abdfce42, 0x831f4d6b679b9e7f
        .quad   0xe5b7ca55117ade2b, 0xc71b9b5c1950cb6c
        .quad   0xe58d644493c39473, 0xf2225fadadd3dbb7
        .quad   0xc666a6e7f7706b39, 0x3c9cd7d0b8356659
        .quad   0x5841d207c6ed4db9, 0x2db3fa9ce78bae9f

// 271 * G

        .quad   0xc9ebad17ee26911f, 0xcec097d0d576e54a
        .quad   0xc312032c373e6ce0, 0x52aafd195090d520
        .quad   0x67ca40a80924f7a2, 0x616d16f310034170
        .quad   0xb6d8fc5b7e843b4b, 0xe2285fa556b95dbf
        .quad   0x9fe0068f7120b19a, 0x8f3a12c8ad1ea300
        .quad   0x77e2aad495ef9f32, 0x34e3b2f2ab09873c

// 273 * G

        .quad   0xe29ca7063fe71635, 0xad2120f2b173d1f1
        .quad   0x4bf51a82296eb9a3, 0x6fc19d47612bd179
        .quad   0xeecbb3bf57acf2d0, 0x0e6031dda99bfb12
        .quad   0xcc73f9067e756c60, 0xe33d47c7ed43d6c7
        .quad   0xe507a129dd5c3c1a, 0x1d8e8f244c600b19
        .quad   0xa53bb252b92a5ed7, 0x3c88d82e3eb1e740

// 275 * G

        .quad   0x92235f21ddb55a74, 0xa6475c80ffaff9e2
        .quad   0xa863db36924bfe1b, 0x448eca6a6f506bd4
        .quad   0xacf07cb183baded4, 0xa6339cf327e49914
        .quad   0x2c104982d8b81c8f, 0xfada975df4819276
        .quad   0xb787bd6421ecb4c3, 0xea21271e2925953d
        .quad   0xee270954bc6eb181, 0x68e6769dea08ffff

// 277 * G

        .quad   0x6f5d9f672348dd6b, 0x337a64eda6056675
        .quad   0xf1503d879ad7aea5, 0x22af0618fa49fc00
        .quad   0xd755eebd67b93751, 0x4a5f5dfee4b0046f
        .quad   0x509ba0aac67a8e69, 0x322a1dc57bdbc0d4
        .quad   0x87ee847d8b76c416, 0x3400cb0c20e26c4d
        .quad   0x56f5654ae5f4421f, 0xbc9b98ecb952236e

// 279 * G

        .quad   0xd7c294097ce8aba6, 0x1be23d28666ae629
        .quad   0x6f54aa218ade4989, 0x20b13fa84c51079e
        .quad   0x7367a316b5f2d2f2, 0x0a4ccc78b631b066
        .quad   0x6e9f01b9c36c2ddd, 0x30d032b9c9c1bb0c
        .quad   0xbdd1aa53126ac32a, 0x1bbd78015ae7ee75
        .quad   0x1b3aef41e570f96f, 0xb100a4800052bb87

// 281 * G

        .quad   0x1d06a0bdee5eada8, 0xd355743d32218c11
        .quad   0x3fc7686077c77eb9, 0x221bde686d6a4947
        .quad   0xea158c8c171958e6, 0xdb7b2940a05edc68
        .quad   0x8d8af9ac1580bf7b, 0x3319bad8f37b2cd7
        .quad   0xb9986beb6e6c6c11, 0x16ec726e74b50208
        .quad   0x7110177bb7657eb2, 0x5d4f1c557aaa9b04

// 283 * G

        .quad   0xefce10e8d3a277af, 0xe30dc6a6ba1f1b15
        .quad   0x31da6b249f9e1f24, 0x3aee5ad82590cbad
        .quad   0xf6f11cb5910823ca, 0xe8ec8d190017543a
        .quad   0xe0aedc02d75c1f05, 0x379015cc705c4bd8
        .quad   0x04cbe0d2bc050a59, 0x059ec38e320c1c91
        .quad   0x50b37daf417e75d5, 0xbaee0035e9c7a9bf

// 285 * G

        .quad   0x0e2b1a97eb189196, 0xb6b04d67ee9f5a4d
        .quad   0x194ede1d992c64db, 0x87c6f75f8ab97d46
        .quad   0x4123aa3e8bd9394b, 0x48ec8abb9e319225
        .quad   0x4ccbd8339056c883, 0xb27c261a583722a0
        .quad   0x3d2d3dc9a9c95f26, 0x611bc366a11a94b3
        .quad   0xdb22c1f31cb2284b, 0xb6f92f361415931d

// 287 * G

        .quad   0xb3a7ae5f64f1ed47, 0xee1bc2786e0bee15
        .quad   0x0bdc55cfe7e3bf18, 0xb2f34550b3a2e1ec
        .quad   0x862969918cd37fcb, 0x31b55a9275f34f66
        .quad   0xac264308d5cfc805, 0x1ce4554e7889588c
        .quad   0xff7b9fd91464df14, 0x229db998b7979e83
        .quad   0x8a2624fac8edd0d7, 0x27f249b1e257a6e4

// 289 * G

        .quad   0x8028c8129a364f3a, 0xcf4f515655da078c
        .quad   0x8d15722538a499ed, 0x6a2b4606f5cd54c5
        .quad   0x5532ccf3b9f99415, 0x92fb0a4e42918f42
        .quad   0x6fedd7a41e45e659, 0xabe80ed70bcb99ec
        .quad   0x8635b38f01123dd4, 0xddbb40a761e2e016
        .quad   0x8ec46b063a2f9641, 0x51bd5493c929fac7

// 291 * G

        .quad   0xd45d8a0ec3f40bcf, 0x902e615e2a425a2c
        .quad   0xbe095b066344fb44, 0x44980d4943ee868b
        .quad   0x2c319d3f86c3c8ba, 0x73b32dcfa2fdfe42
        .quad   0x988d2eae5871904f, 0x1a76dca84412d6f4
        .quad   0x3f55a62f39c5dfeb, 0x7bba1e1964d821a7
        .quad   0x3162bd031e6e7800, 0x1895a16f0a03bed2

// 293 * G

        .quad   0x9f60aa46b298cf79, 0xa35fc37f65db367f
        .quad   0xef4a369d1b73788c, 0x8b323a289d91fc30
        .quad   0xe1460e67b8127054, 0x715c8434dfd69cd1
        .quad   0x4ee258b3bf0108fb, 0xddd2bfac29942030
        .quad   0x6c2de6f61d1e7cdf, 0x291cfa4612358ddd
        .quad   0xc0283f7460a9b03e, 0xc214dfad66714bfa

// 295 * G

        .quad   0x9f2704de5077ca9b, 0x73b7b9ad7c7613d6
        .quad   0xd179dae0d929fdd8, 0x13f3f76c72d08dca
        .quad   0xc0495dd15f2e3e0d, 0xf4cbc30dc740d548
        .quad   0x171a3dbec2d86176, 0xa7c7e4d20212a211
        .quad   0x39643ed6af205acd, 0xb4dfeee668b77f18
        .quad   0x2c2e0dfa52b65ebd, 0x3919a782562757ce

// 297 * G

        .quad   0xa48a3593bb433e30, 0xe0c8b7836a78f4dd
        .quad   0xfde477c5724e9e31, 0xeab85ea42c0d770c
        .quad   0x3052b5bb8c16c5d3, 0xf03cb62a888a1f98
        .quad   0xbad37faefd0648bb, 0x26c8b732e5734387
        .quad   0xb8d5929aaa71868b, 0xe7bb8dca46028808
        .quad   0x6c9cb56c5af8aab9, 0x27edaa0b251f44ec

// 299 * G

        .quad   0xc1c13092367b4b7e, 0x268983b9b1ae6b4a
        .quad   0x9f6fd390dea09999, 0xf42b71963ef071c7
        .quad   0x2fbb446396860980, 0xbdb204042227fc4d
        .quad   0x5246115022d275df, 0xf099419254ee2a9b
        .quad   0xa7ddd8d5c5e36bc4, 0x43d9c888da031992
        .quad   0x64fbd48743e1c29b, 0xe38a2678c1aae807

// 301 * G

        .quad   0xce69c3a51064dcf0, 0x19d42b6bb9734a4d
        .quad   0xd6c27b477e05bef3, 0xdee27fefafbab331
        .quad   0x5b42b103feb75d05, 0x5ac829e8bbe4368f
        .quad   0x864d026fdb870a54, 0x6418e24107202e19
        .quad   0xda3e60e95611e782, 0xc835a6019d89e15a
        .quad   0x5a8a9a02b6690962, 0x8175abf451b0e5aa

// 303 * G

        .quad   0x3263130440dae856, 0xab3a61045223283f
        .quad   0x67b0613fd6bdf751, 0x740e5c891fcab3c4
        .quad   0xc57284b12e4860d9, 0x3411220b7240b93a
        .quad   0xe954a59792f8fb7c, 0x52fcf5ac38118ff2
        .quad   0x20fe19534ebf8032, 0x77b807c10ee080df
        .quad   0x01266855cde042a5, 0x9eab44f47b06f5f8

// 305 * G

        .quad   0xa75e4227119b2c0f, 0xb0ddcf236d0a441b
        .quad   0x05ddfa5bc13d8147, 0xfa5ce1cb3a8751b8
        .quad   0x5dd276c8732ba8a3, 0x62ae9e72787ac566
        .quad   0x2955a82a50ae322f, 0x64174d99efbac66c
        .quad   0x9da8739968c5072c, 0x06d8ea89d0a8e556
        .quad   0x983c8e78c604b127, 0x25fb20d8992f400c

// 307 * G

        .quad   0xd20b363bc455fef4, 0x156854f1c73039b2
        .quad   0x1712cc77434be3f3, 0xd453c85431d9cb33
        .quad   0xefb04da58e030920, 0xc56d96c8d1992396
        .quad   0xb27d857993d7806d, 0x12b6f71fae87ff91
        .quad   0xe1b5c0fa45310165, 0x4f6efb5b9552d109
        .quad   0x8b4eb5617253a094, 0x90864129c49e24cd

// 309 * G

        .quad   0x470d3a9087bf3b9d, 0x56b3e051f3813de5
        .quad   0x36f562f302fc8c59, 0x41bde0aa6a5bd51a
        .quad   0x5c221c5deba923be, 0x81b1c4445124c8f3
        .quad   0x2cfbb05559cf3340, 0xb65825521a61fbf9
        .quad   0xe7a60ef1f7c0a368, 0x3acacadaf03bc42f
        .quad   0x4282ad4042109a01, 0xe0178582f2866480

// 311 * G

        .quad   0xb4890b66df60d561, 0x73ea4010d66fb30b
        .quad   0xd26fa8b293fe0d31, 0x7644f7e5abe9870f
        .quad   0x6bc1e16f1d7b7c4c, 0x5ac4f969f41654a7
        .quad   0x825d30a88bd010a6, 0x9b62d8220069c76c
        .quad   0x3a4e8801f75e29e5, 0xde50b20b0981b63c
        .quad   0xd5f2cf58b23ed9a2, 0xab2d872be943f41f

// 313 * G

        .quad   0xc2b62434e1b07e0a, 0xfe0a56997119ab49
        .quad   0xabc707e38c2c0a19, 0x8d4726d26595483d
        .quad   0xcc94c222edec4b08, 0x5067fdcd54219a48
        .quad   0xc26dca3fae6b04ea, 0xc5b8b4450fdf9375
        .quad   0x179ed9c909b2971b, 0x50d7a2c26ff54b13
        .quad   0xbeb383efcf918368, 0xe2729dd121ad0d36

// 315 * G

        .quad   0xc904e313d6fc606d, 0x74c636256e5ffff8
        .quad   0xf00e4411f500b2a1, 0x9b5d06d79758f1e1
        .quad   0x42d4e8b30fce02a8, 0xeb859459df58e75c
        .quad   0x9d36f217b45bb180, 0xb869a93c7911b21e
        .quad   0xb1edf3eb77f0a516, 0x43b9846ded184076
        .quad   0xba91c62525acaf48, 0x7d974b977ff07b6e

// 317 * G

        .quad   0x9543d8b91c8429d9, 0x4140be6393018abb
        .quad   0x1066058445dc4ea1, 0x7193d0c45773628c
        .quad   0x267d93f1dba9a820, 0xfec23d5ab1abe7f6
        .quad   0x00e825150e9ef9ae, 0x7a489129292acf41
        .quad   0xa01596057fb0ea1a, 0xbe3916865ffb1400
        .quad   0xe8bdc52eab9b9440, 0x8ed5f70fb81ff18b

// 319 * G

        .quad   0x4fa7b0134f20cc8c, 0x13fdc0cb6a226fed
        .quad   0xedc0c26140b3c66b, 0x9a7b19a4f54770b0
        .quad   0x4314aaf3f47b6582, 0xf343b10b23767814
        .quad   0x4c36f99c4cdc48e8, 0x8de67f536eb6b5d4
        .quad   0xdd3d39aec06d60c8, 0xb4a10fcbc46f75ae
        .quad   0x9d5ed655a5927b54, 0x831969d2f0a0dcde

// 321 * G

        .quad   0x71798b6067e9bce8, 0x88dc85b931f65ef9
        .quad   0x83f5d0482f9c852b, 0x7e95a2c357552943
        .quad   0xf6b1c770f62a8f63, 0xe788a91e77943426
        .quad   0xc6271f8c7cc01285, 0x8d1e7dc2714a8f23
        .quad   0x51c01e451f08b8ab, 0xf86ec4fcbfc05cf2
        .quad   0xb3cd1b155f840756, 0xc98fb0b8ca268045

// 323 * G

        .quad   0xcfc07cfd55abbe01, 0xd7904a2cd8cf42ff
        .quad   0x43fb2b9a1faaa213, 0xfb8e73805aae79f9
        .quad   0x5e93427cf50e646c, 0x2c26b054bf55a7ad
        .quad   0xcd01981181b06c83, 0xbf21b721050a5c78
        .quad   0x6830a5aba777e615, 0x1b0206d344f9a906
        .quad   0xe48900e6a3835ca4, 0x5aa868896eabb027

// 325 * G

        .quad   0x328dbc422e7fe103, 0x7e90f0bf32e167b1
        .quad   0x1204804f1d3f5015, 0x5fea52a822867322
        .quad   0x9037979084effbdb, 0xe6844d7c571af1b6
        .quad   0x6eb4b672ee4d0325, 0x01082da76328ee3b
        .quad   0x6f218f223c32de08, 0x1a555489bdc484d6
        .quad   0x2ddb3d16b6c060ae, 0x3db32ba9aa731aed

// 327 * G

        .quad   0xc7bedd3e7f5d919a, 0x42f4ccf58ac7b95f
        .quad   0x04a502ef4f100e9d, 0x0de14c6ff90febf0
        .quad   0x41cacb9e35f68bed, 0x3e1fa41dfd357cb4
        .quad   0x58022daa7e3e9782, 0x963b55aff8e53a8f
        .quad   0x30c7f410fff5527d, 0xaf6438ff2002c713
        .quad   0x54c321a03d5a0a2e, 0x58f005a4f8c53a6a

// 329 * G

        .quad   0x1d1f1fbbb304f36c, 0xd81053c95c65334b
        .quad   0x1b1bc608389d25fd, 0x0441e62dfe6b7dc3
        .quad   0x79b3bdac936e9d53, 0x38c9f16376c40af0
        .quad   0xb0f53180eafd2804, 0x723de0892a50db89
        .quad   0x3d29008326d8921d, 0x741bc9801ab26ed7
        .quad   0xef28161603a74ea3, 0x5923223c8310bd79

// 331 * G

        .quad   0x37698c00ad85c317, 0x40810440c29f3e9a
        .quad   0xfe659270c59c4d7f, 0x2a5f67247b2d29b2
        .quad   0x6ee448d8f4d5bbaf, 0x1143202cfb73e0bb
        .quad   0x775e92d962d992a9, 0xc9414db63e417ee8
        .quad   0x44a539eeacff6c89, 0x90561c66e8c1970d
        .quad   0xc39dd0a5e9910912, 0x1fafd570eacf497c

// 333 * G

        .quad   0x75db45c5d6e51a93, 0x9d60797388155ed0
        .quad   0x7dceb744bdbf94a2, 0xfbb4bbfe80b9f910
        .quad   0x75ceea290aea5746, 0x843448b824308cc4
        .quad   0x6679f00aa93af57e, 0xb36fac9b375ba964
        .quad   0xc9efe42adeae231a, 0x047c9b53e5c01e2d
        .quad   0xb812db26d5429a1d, 0x525d70ee5718c55b

// 335 * G

        .quad   0xa929a55026f4424f, 0x5e6dbb4e41f8dbf6
        .quad   0xd93d621a560d5147, 0x56abf5bcc26185f3
        .quad   0x4d7818a00c66604a, 0xc1beb6860829161f
        .quad   0x3db8c2654cc31b8c, 0xc7da383e0282d2e2
        .quad   0x502a9d075ff7cb6f, 0xf433a1bd17257192
        .quad   0xda500a09b9aece2e, 0xbc9d73db696250ab

// 337 * G

        .quad   0x257377260ab9283f, 0xebdab93ec9189492
        .quad   0xa9736afdd06793c2, 0xa85cc665b60b8fe3
        .quad   0x2531db3654e964d8, 0x2def2c26fc752af9
        .quad   0x9ba4e9ecabee0392, 0xc57b4b0e2a526a33
        .quad   0x44b4934379165141, 0x48f9083fe766f3d3
        .quad   0x2a58595d1bb0d3c1, 0xd3948aa0a188a791

// 339 * G

        .quad   0x8769115300e8ef2d, 0x8f1c917f633d6c21
        .quad   0x2559e3a485c74e44, 0x72a6e8838593aae7
        .quad   0x1490a99c5733c4bc, 0x145237bb9774f83c
        .quad   0x309a118979af93ed, 0x2b8f5bfc5d8093f8
        .quad   0x68fb7f0b5378f3f3, 0xa7d3e37981e09acc
        .quad   0x68b199a376c73a44, 0x7ad4f7fe9520dd14

// 341 * G

        .quad   0xd0098e00c6061a5e, 0xe6a0a9483c19e984
        .quad   0x05fbc2fb8024abe7, 0x6359a4234bd44c95
        .quad   0x7a9bc80873f5a270, 0x2aa34b8d8bf2fabe
        .quad   0x0dc6fa7f9f82b57b, 0x4d4dc5f44c0bc606
        .quad   0x38ccc2de0597494f, 0x183c731661699b95
        .quad   0x4f1b3056cd8ad792, 0x31fdaa9994519f2b

// 343 * G

        .quad   0x05915ebf027bab08, 0x8734ac24c16782fb
        .quad   0xec9fded828352f72, 0xc84e0169e5a93073
        .quad   0x09a227da1d611d15, 0x0e692dd6a1f4ced6
        .quad   0x66fe76fe3416a77f, 0xf418dcb8c9a73dc7
        .quad   0x1446cbe7b2b80658, 0x7a16ec085f4f9043
        .quad   0xf3b7d18b3fbfaa08, 0x7bce518f7efd23e6

// 345 * G

        .quad   0x06ef95e68d7e4308, 0x757674cc8611bc24
        .quad   0x33bf6aaa3df314b7, 0x263e88bbc714269c
        .quad   0x81066f0080274e8f, 0x7a86ac5c58d59ea2
        .quad   0x002858773ac77c44, 0xb0ef017e63b36bee
        .quad   0xd8131d8ebb2c905b, 0x84ae5484819c220d
        .quad   0x84bf86639c04f0a2, 0x811f62d7425a34b7

// 347 * G

        .quad   0x7cd7c881fa922424, 0xaee6ebcda6fb592e
        .quad   0x0d614af870d3b7a8, 0x9d07fdb90afa03bf
        .quad   0x4df1fcc9933eb682, 0x8e11a40ecc47c779
        .quad   0x27cb982d276195df, 0x60597512738db404
        .quad   0x14467caef45dd968, 0x3895a40a99843cc9
        .quad   0x292bea773f371d12, 0xdcdbddc1649a6f3f

// 349 * G

        .quad   0x5581485207a50b32, 0x86064976c8c7979c
        .quad   0x5661b8bd7a4bfa95, 0x7e988f46ffecc125
        .quad   0x0fe38b5784ab4ee3, 0xfbef7fe8a32bcc02
        .quad   0xbf1083ff2c27a815, 0x96e4617fc2a4336a
        .quad   0xf4fefb2872ff309f, 0x027c3a78052f3f46
        .quad   0x723d0f348874417a, 0x01231116692202a7

// 351 * G

        .quad   0x6eaf6036eeff930a, 0x3070022640e6b637
        .quad   0x0407b76172b516dd, 0x5d7c65b09d3d0f86
        .quad   0x7efacd9a29545f0b, 0xfc2a4838a0e22f63
        .quad   0x1e38885315b2e569, 0xdc7e371946dceaf4
        .quad   0xd3e38acb45617c11, 0x3900ac97bec2e985
        .quad   0xa8c5588738664f53, 0xff877634499ad92d

// 353 * G

        .quad   0xa91e7ae1d0733ff2, 0x53dd801b968c601c
        .quad   0x71f96fde51425f35, 0x47d37c15c0b528a1
        .quad   0x0aea970ad0454fad, 0xa6fb5e514cd3c62a
        .quad   0x08fc402bd14fe975, 0x601271232cb20650
        .quad   0xa4cd5287f9a8e1f8, 0x3737e17637d354a8
        .quad   0x6a19f907ca16c835, 0x905a3c5751b836ef

// 355 * G

        .quad   0x0980ffd058c20f65, 0x64d9e71cd82460f5
        .quad   0xca2646e595669d1d, 0x25fdf31bbd141b4c
        .quad   0xf1fa98fa822de7a0, 0x7498fedf18832add
        .quad   0x521256e14ad87ec8, 0x91c8a7d4aa95ee39
        .quad   0xbe835e1eefaf7756, 0x01fd79a531f33046
        .quad   0xe7b7536a2c59e492, 0x0e891130831c0c02

// 357 * G

        .quad   0x866a513a67b6d8e1, 0x86c56063e2931f78
        .quad   0xef6e2d982ca34dbb, 0x2b20d997d627d494
        .quad   0xd0d6209c0b9cf047, 0xa7ea595a593d9d64
        .quad   0xe68a6cbbc5758019, 0x3c8736caa6cbd6bb
        .quad   0x0cb2a90ccc562f7b, 0x0579286caab68e7d
        .quad   0x2b7159d4717c3ba4, 0x079cdb8686dd5c59

// 359 * G

        .quad   0x70ece8eb37b2cf8c, 0xf2f26637bcda7cce
        .quad   0x1507b7a0ea6be361, 0x80f6267ceeb971a9
        .quad   0x22232fcfb4fb413d, 0x4045b6a64c8a01b8
        .quad   0x6f41dfd888fb13fc, 0x6157fbdaf9e6cded
        .quad   0x848fb7d36bd622ae, 0xb3a69e833279d320
        .quad   0x7b0ce6cffbf6e048, 0x0dc1ff0ac10e4976

// 361 * G

        .quad   0x712504bb170ce5ab, 0x3c0ffc9a5418451b
        .quad   0x978831e2b5f77042, 0x232d29707292336c
        .quad   0x2d56702564407c32, 0xf712dfddfca26ad0
        .quad   0xd294c7f72bbcffab, 0xfbfc645fcbe57bb2
        .quad   0xf35fcd07ad5c1fc9, 0x0548461e61c7dabe
        .quad   0x285b18ba24730ee9, 0x04437a8c381e1f40

// 363 * G

        .quad   0xac7d325fdf7597b8, 0xbac223e42c901372
        .quad   0x711f11698761e336, 0x2fe1dc65b303a53d
        .quad   0x30729f37c487411d, 0xd43fb0ece77cf6e3
        .quad   0xa5a8a8a3188d03df, 0xf8e65cab5c9b2fc4
        .quad   0x60bfd93c157177e9, 0x288522ac1b12e5ef
        .quad   0x341a7730884b047b, 0x2a660e3620d55b9e

// 365 * G

        .quad   0x9bef7556e7be16dd, 0xf233cc9ebbb4503b
        .quad   0xfb117d7581a9aa4d, 0x4d49b505a6b68b3a
        .quad   0x741b2ae34ef3d4c6, 0x1e243e246647611c
        .quad   0x32c16e31c77b1e28, 0x7030cf03f87b3ca7
        .quad   0xf44895bd6f8411f2, 0x65cbf10d2d8db53d
        .quad   0x151f43932b48605e, 0xe7acc2bcba1971d9

// 367 * G

        .quad   0x4425d05ee28fc427, 0x968421ebd1ba9c31
        .quad   0xdc7301aea5976d30, 0x0050d0d71ce306d2
        .quad   0xcf086e974c43487d, 0x5f8baa93da095421
        .quad   0xdc5e92d69300c415, 0x1e44e28d5b380df9
        .quad   0xf22e75323147e29f, 0x13994eda6cfc9cd8
        .quad   0x2f529d32daa7d27a, 0x883c6eb1c5223849

// 369 * G

        .quad   0xb7d4f0c42962a5e7, 0xa0998d15d56bd963
        .quad   0xbac60aea4a50f816, 0x70497d31c0e17ae2
        .quad   0x5ff89ffa4c7f9475, 0xe27525721efcf4f0
        .quad   0x7e1048e1056c4c40, 0xe717a391de18d266
        .quad   0x455eedfd70b8e722, 0x03875320ab074fc1
        .quad   0x3294e235159bb0e9, 0x4e13c009c45302fb

// 371 * G

        .quad   0x3bd2ad3fc39437ee, 0x41b59d4a2f73ecf1
        .quad   0xd641b2e8dcd5d7c7, 0x4650a5f8e0bd0577
        .quad   0x0e0b018137af6ba2, 0x13967e7ad4b50ec8
        .quad   0x35738f461ca5195e, 0x762190ca74e87bb4
        .quad   0x0d01a9444c22f377, 0xff94fed3a192d6c2
        .quad   0x0348a66b5a173e0a, 0x035df7f6b2d91450

// 373 * G

        .quad   0xac3202c2a5b0d491, 0xeb9b6d74913c40f2
        .quad   0xc623de40a49bafb1, 0x012acbad7c91a272
        .quad   0x812a0ebcf8d07415, 0xa5027006cade28c9
        .quad   0x0cb1b4b35ec53b30, 0x26ee718e5464771c
        .quad   0x39b935f9f9de5b17, 0x0a7df04e60d02f0f
        .quad   0x9b89a0582b2ee329, 0x503f912488e48ab8

// 375 * G

        .quad   0xd36b4b5bcaec8df5, 0x558f1a276910d965
        .quad   0x34f76b67300107a5, 0x636d4eac67e4470a
        .quad   0xdb76cc5580eeba0f, 0xab5c89a1b9ec8665
        .quad   0x4c7e9ec5e59538d5, 0xf513dbc4f70df31d
        .quad   0xf766779a784223a9, 0x367eb9ae0b97667f
        .quad   0xb83f52ff936d8654, 0x8a2cc25738287609

// 377 * G

        .quad   0x569daae1d1f007ed, 0x6a60a7d86bd3d351
        .quad   0x1315218ddcf2a274, 0x11615590e32f8f61
        .quad   0x9556db697ca94bf2, 0x828509651315364c
        .quad   0x3a2997497ac9c55e, 0x541198395ab807b1
        .quad   0x181c86cf7a5f85af, 0x813868a234261700
        .quad   0xcdac219ac97c334d, 0x568cbfe43460e334

// 379 * G

        .quad   0x9987e3f7c75a6b35, 0x8ecf89a07bf1c091
        .quad   0xb340f31c476f539b, 0x6e4cdb697f9a8d87
        .quad   0xd4a108f2b519a068, 0xf7308fe8e0277121
        .quad   0x9443f363b2699479, 0xb9b41e839270ba4f
        .quad   0xe290a5e6f35391c2, 0xc0015cdb78212677
        .quad   0x85e25ff74bc1d544, 0xd0a10840fd95b6a5

// 381 * G

        .quad   0x50eb8fa16cefd2e3, 0x313a002361390c58
        .quad   0xe49992790b375cc1, 0xb8e38aeb1776811c
        .quad   0x2d7ae7f5919c0565, 0x3fb699dd645422e3
        .quad   0x5ea1eaa96d14ae7a, 0xef23f2a6ac1233d0
        .quad   0xc6b494c547c6cac6, 0x57c681571eb9ba48
        .quad   0xe19c9baf07e25a35, 0xaf1bae6c690b138f

// 383 * G

        .quad   0x8aa04fed1664cb0b, 0x25112120694da360
        .quad   0x90797ec60cae7527, 0xe301112e939dc505
        .quad   0x90b32cdc7099eb0e, 0xedae147fe42935db
        .quad   0x6f01a2b9135d6c2f, 0x70470bcf3944d628
        .quad   0x74192dcd7113172f, 0x35f68373171fbac3
        .quad   0x12e132e18d60441b, 0xae8ecd2ce04bcc80

// 385 * G

        .quad   0xd051b1da059d4e62, 0xfc102173a29ed50f
        .quad   0x250dec08c1827134, 0xebe509c62aa053a6
        .quad   0xdd7b8ebe991f7638, 0xd6fe8dbaa5b78abe
        .quad   0x1352853ded2377b4, 0xb04c75280c294463
        .quad   0x51752f0170d18898, 0x7395f3b01b40a9c5
        .quad   0x44e36608545dadfb, 0x76320bca371b82a4

// 387 * G

        .quad   0x14b8a702a1e8e5a0, 0x35ace21a8a00f969
        .quad   0x7fc078490b422fbc, 0xac87854a85a1a5aa
        .quad   0x39d7dc98a304bc07, 0x17362f8f4706540c
        .quad   0xb9e1603ed907ba05, 0x2cc9b233efdc8699
        .quad   0x9e8d710681ce06c8, 0x678aa76f75c2b02e
        .quad   0xc5a25281c9b66755, 0x6b1d7cad5454a384

// 389 * G

        .quad   0x6391a010043e710e, 0x1c8c399b4c5ee7cb
        .quad   0xe08498283307ceda, 0x3021236f5d2e9c84
        .quad   0xdce61c3b7463a4a7, 0x47b37afdb057eb70
        .quad   0xe34c9198ecf991ec, 0x46d82d1c8320a81e
        .quad   0xd453bd9262d3e04c, 0xb71407673870299a
        .quad   0xcf48aa4e9e24d2e9, 0x550e0a11e147643d

// 391 * G

        .quad   0xd0b1110226f0389e, 0xed50ae073b2dee26
        .quad   0x603b7450b11440be, 0x37c01f2805679502
        .quad   0x780dee6b4970d1e4, 0x835559cbd4f25141
        .quad   0xc7fbb492155da16b, 0x1814ad0b0fc32dc3
        .quad   0xed8bb6690c8c5fc9, 0x52f85e4688c7f762
        .quad   0x3e55ac91f92e6a02, 0x8acc42382d8d733e

// 393 * G

        .quad   0x4b85738a2fbadbe3, 0x5774130e210bc819
        .quad   0x2b16e94e811a487c, 0x06529bc5cc876543
        .quad   0x953e53762214dace, 0xe0856a5f2177002b
        .quad   0x3d7af7ec9da55ff3, 0x46e4b518f962bcfb
        .quad   0xaf2a05d5f43ef844, 0x1e59617ac386f832
        .quad   0x6e1e870428be4902, 0x6dee791e8383ef30

// 395 * G

        .quad   0xce8aa1c8fee6d8c0, 0xae6301e8811236d2
        .quad   0xe9cd35065e51be97, 0xf3e412e0e1c3a3b1
        .quad   0xe432368b9a855eb2, 0xa353f53ca935da67
        .quad   0xa833ae2ab6faaf2e, 0xd363f59151c7b57b
        .quad   0xde9bdefc8e8427d8, 0x28245821116d77f4
        .quad   0x2221ada4dd40cc2d, 0x7bc18f107be694dd

// 397 * G

        .quad   0xbbf2204a8f821985, 0x9cc2fbb05bab8748
        .quad   0x70e868da532b4150, 0x6da6e354363cc30a
        .quad   0x3fdfd305dea5d8f3, 0x90f99258057ced51
        .quad   0x53f373e74f5d2ba5, 0x295b934323c4e009
        .quad   0xa99dd7f0210d958f, 0x273a434547d5cc30
        .quad   0x8a8babd16f18e55a, 0x7a64adf04197697e

// 399 * G

        .quad   0x0255c3b068b82328, 0x3a8f30cb11ce3f5e
        .quad   0x469660ae907ec3cd, 0x5f5e79cdf9d0e301
        .quad   0x81b834423240f023, 0x5c46044b891a7590
        .quad   0xad203bfba4c58954, 0x97841301992c9a1c
        .quad   0x501827c9473fcff7, 0xffd09ce8ca8e30fd
        .quad   0xef9bc7a1390fc148, 0x06274dd361044a58

// 401 * G

        .quad   0x404918936efaf949, 0x3971fdff2d2e8e1b
        .quad   0xaf61efd9dfed880f, 0xac2e3b2367a19fb0
        .quad   0xb8aae41dee57e864, 0x2144aacc14e2c7bc
        .quad   0xfbd14aecd96aa8f5, 0x53609c2385e5e896
        .quad   0x1fdaa30a59839329, 0xb6d35c077cd1a50a
        .quad   0xe9637fc89546ece0, 0xbc9821f9eae95698

// 403 * G

        .quad   0xf8e944bccadb4076, 0x3ff39460550240a0
        .quad   0x6e85e4526d95e464, 0x942425e5db85a777
        .quad   0x2c3b7aeef82ce4b2, 0xabd0b2ab18531200
        .quad   0x6faa1d1cc5d5ea04, 0xedfa682f6c49c04e
        .quad   0x68c10f831a1e0c37, 0x3344fe73a7159878
        .quad   0x94cce3369d409d70, 0xb1a75e834dc55dcb

// 405 * G

        .quad   0xab6126add6624259, 0x6694ad540a34652f
        .quad   0xb1789a561a69a1a3, 0xb9c731a8801938da
        .quad   0x9dc8033091ef1ac5, 0x3acc880826283609
        .quad   0x9e3522dc7e92b636, 0x0790e2dc82533dec
        .quad   0x4e787cd76936a390, 0x96c06b2ae7355147
        .quad   0xe7cc4ebac4e81912, 0x1c85c4280e34a1ba

// 407 * G

        .quad   0xab69de08c1664f97, 0xf891cd43a954865b
        .quad   0x66c25378561877f5, 0x3b32c6117e682d34
        .quad   0x1f340f6dd1fd59f6, 0x5df4a19c6b78051b
        .quad   0x98a728ed844a570f, 0xc9f930e67e8edf81
        .quad   0xbb0692174da19e88, 0x220a9817bfb469d5
        .quad   0x9699cb7cc5d3064d, 0x3988d0c93cb69328

// 409 * G

        .quad   0xf782c266842148fc, 0x48187996c0f512df
        .quad   0xbe76bf43687e6141, 0xe53d79ba239543ca
        .quad   0x53a6e892007ac34d, 0x482a433b5bfdb076
        .quad   0x9de0b43f4a87ccb5, 0x1dd49b277271881d
        .quad   0x6a0c6c346c7cfc96, 0x2d11d7bb7d6a99c9
        .quad   0x415f4b47f752c761, 0x97ce9060b57531aa

// 411 * G

        .quad   0xed201d483b0a2096, 0x47e9f498d484f02f
        .quad   0x8e3d66291810dea6, 0x30b17d1ba87f6365
        .quad   0x4bc793022bd4d332, 0x14006f88c400ea6f
        .quad   0x62d336a4c8a910a1, 0x579daf0e5293c473
        .quad   0x1804b54e64f275f6, 0xac15bee2d9ad7c06
        .quad   0xfdb2ca6fd0f4f17e, 0xcb4ad77eef739989

// 413 * G

        .quad   0x83bdbf27b9b5400e, 0xce2cc532c07bd994
        .quad   0xdeb7ed36252b4957, 0x5d0859d9b73e2bec
        .quad   0x9a589d74ad4fc28b, 0x103e86789bd6bd9c
        .quad   0x25e86b054b4d8433, 0x75a62f0b57192df8
        .quad   0xfa6335a95f01f8e9, 0xe13e8a0a355e1e3a
        .quad   0x5974ff3700a46352, 0xbde49f05a4fc513a

// 415 * G

        .quad   0x9e7a00aed739018c, 0x47420bae57f7683f
        .quad   0xf0c711349da8d54b, 0x38845e18f5e59e44
        .quad   0xbc08487f70cdb81a, 0x1c3760965095c482
        .quad   0x4fab7e79a3e9bbc3, 0x8a4c4917dcc06167
        .quad   0x9fde7a70e26dfc93, 0xd0e52dac698d2012
        .quad   0xc15217e854227184, 0x253f71973a1335c7

// 417 * G

        .quad   0x7739ced24c507499, 0x47396b254a6a5396
        .quad   0x1cd8022f7df4f3b5, 0x0f056f0c27a70942
        .quad   0x8d9c87af45cc5785, 0xf4ec97e311a15339
        .quad   0xbd462d2711338072, 0x2987da15b35b641b
        .quad   0x7e4d970c8f07f260, 0x59f727b4d1639597
        .quad   0xc904c1d30ad9edd4, 0x822890e0b975d6dc

// 419 * G

        .quad   0x1c9f3ad4e58faa09, 0x041516cb1735075b
        .quad   0x1570299a7d29ae0c, 0x1a862a3f2419ad1e
        .quad   0x01b7d4ec0b33fe8e, 0xc532ac1364ec38b3
        .quad   0xdea498d40b3dfcf2, 0x3263cef12388fd0a
        .quad   0x2a514103b8497774, 0x181b861179aee2d1
        .quad   0x3aa53f32a91adc96, 0x1aabeb268f594d10

// 421 * G

        .quad   0x8c65d8b04d28ea02, 0x92b26018f6efae35
        .quad   0x29ad92cd80338f71, 0xca6b8deea92b7c96
        .quad   0xd30d23dd6864a5ba, 0x38adcee51c84a0e5
        .quad   0x5b70944d42a06fbd, 0xc98ab5ec02ced891
        .quad   0xfa64c811cbe75c3b, 0x330d15d2795e47be
        .quad   0x04e91fc3f0458b51, 0x27016c807eeac30d

// 423 * G

        .quad   0x2b890e909d65cfe2, 0xbceeb298ba3a8dc6
        .quad   0xf02b0017e5d5e26e, 0xaf7574fb7f2f8eff
        .quad   0x8764f5900baf485b, 0xd2acf56942f44328
        .quad   0x878722b7b83bd586, 0xd9b3fd4ee769e0e1
        .quad   0xfac8d453a37af0d5, 0xae450a4f5763f74c
        .quad   0x6b8ed292d24ff293, 0xb94cbf4fa151ebfb

// 425 * G

        .quad   0xd984c40b344737f5, 0xed2879f3f3087c1d
        .quad   0x1adbaa982c657c60, 0x7c353689775a3f34
        .quad   0xf604b0eaaddf55f3, 0x22efcdba8f19c127
        .quad   0x93b9da75d2e7ecce, 0xfcb3338dfb430799
        .quad   0xf9f47a84b68796df, 0x030a19cb6c6204a2
        .quad   0xde8d0262b5acade1, 0x7042c63c4fdebc85

// 427 * G

        .quad   0xbdc158a3088e081c, 0x2359f2c716bee6cc
        .quad   0x8393b2a6e9e8c73e, 0x470da004df72cff5
        .quad   0x54c8a22663152bb6, 0x1bc98587c831f666
        .quad   0x93015682b4545153, 0xd666ab5ac5c78cba
        .quad   0x0fda71ff04be279a, 0x1c2078b12d32ac71
        .quad   0xbc1003a07d671b8f, 0x857402307a55aa4d

// 429 * G

        .quad   0x9c9ed188c0022701, 0x2cb3747b1cd748d2
        .quad   0xd3b74f78788c0e87, 0xde65746795338d06
        .quad   0x0e333cd96e0c7497, 0x4f232c6aa71856d6
        .quad   0x31fdd241583c8c3c, 0xfc718658df31ad5d
        .quad   0x2a302a4338d684f1, 0x8915d530b26366b3
        .quad   0x91f10a2044de780e, 0xec1fa2029ac0ab02

// 431 * G

        .quad   0x1acea0c5748b7e09, 0x9e710bd389830730
        .quad   0x95fcd9fc16890a48, 0x9026fce8f2124b76
        .quad   0x5555511ceac62184, 0x7f447f5529cb6b2d
        .quad   0x4ed836c4d97005b0, 0x67dd13ed62cddd6d
        .quad   0x3fb82d05d627b77a, 0x4cea0bad74ca7fac
        .quad   0xd47b12c284006042, 0xbe641c13b07eab05

// 433 * G

        .quad   0x163b3e3659eb3b47, 0xc26cc3a38ab2a4e1
        .quad   0x3b1bd43f7ba616ee, 0x3b48e537a24f60ca
        .quad   0xf484328b5e4607f3, 0xd504020549ed484b
        .quad   0x0d9f1523865e2ff4, 0xfd4a22baa30a6eb0
        .quad   0xf0f083966c7d6af4, 0xbd07454bffba75ab
        .quad   0xfaa9963d5aeea778, 0x37edb5cf8c720fe1

// 435 * G

        .quad   0x972e09a22a7d2352, 0x53286c0e556d9220
        .quad   0x00da612c26669ce1, 0x08446791444ba796
        .quad   0x921adef64223bea5, 0xfdb89a4c6eaf9e54
        .quad   0xccbc1fb277d98a5f, 0xb095fb293fa9769b
        .quad   0xbbf4475f450d1186, 0x75b22f6379310a13
        .quad   0x5131b8bd3deb4986, 0xafd20167ed3f015d

// 437 * G

        .quad   0xce648c42c655d93b, 0x6bc21300b4de60a7
        .quad   0xca62499d764c2c3e, 0x459a04eaad278275
        .quad   0x7924d8ff345349f6, 0xad59dc69d2a4d028
        .quad   0x42ea87847703a7b1, 0x4f7c9a66452637a7
        .quad   0x4d314cbf6aa499fb, 0x3cb089e785d5b7a0
        .quad   0x8e3edef1058d39be, 0x804faed0a810aafd

// 439 * G

        .quad   0x80f7a7a5cd66cea6, 0xba4268014bdaaf8d
        .quad   0x185a9333b20791a8, 0xac9cc96bb4258091
        .quad   0x3daaf509581d1946, 0x1b67009499de0e58
        .quad   0x58e5a67574ecb560, 0x56a677bd165b1dcc
        .quad   0x93257c6f399e1d2e, 0xdd585d4260e43ded
        .quad   0x98a63bd07bacbd7a, 0xf5422780caaa5f64

// 441 * G

        .quad   0xfe06fea124f419a8, 0x31813032bab08179
        .quad   0xe274073b618db1c4, 0x48240ed5fb54c62d
        .quad   0x90e291061acd57da, 0xa551b77cab86d1b3
        .quad   0x91e24aa8bdc3a9d4, 0x607ed5b05bf49612
        .quad   0xcee8c8ce0bf46cfd, 0x346d911da0553690
        .quad   0xb101c79c4dad5878, 0xe8010b03ba634656

// 443 * G

        .quad   0x6bd8c291d5dd2de5, 0x5d45ea6005267f23
        .quad   0xf47b30bd9b6fee00, 0xfbf23e0ba93f1faa
        .quad   0x5305fa056e32732c, 0x01f31825c0adde91
        .quad   0x91cc97dc456948e0, 0xede483a33e3b29b2
        .quad   0xbdcb8568f5f7492b, 0x37e2c011a41537c1
        .quad   0x95c394c0f0071701, 0x07dd80b93dd3b377

// 445 * G

        .quad   0x31db2a516032c655, 0xcd9a0f46b586b3d9
        .quad   0xad4b825f2fad4323, 0x4abc20dc3f6a0cfd
        .quad   0x078b01a6c8bd4f81, 0x3570d496333c0ec4
        .quad   0xe7d96cace347ff99, 0x5ad2e4400f42394e
        .quad   0x227e9000fbf82e6a, 0xebbc6a7cd481adac
        .quad   0xa48646eadb0e37a2, 0x3c7843d3221e92cc

// 447 * G

        .quad   0x56c0239d67a82732, 0xb567a5d374ebe664
        .quad   0x770d89d379d0a8a0, 0xcf581c97976815f7
        .quad   0x8d335d4d5853ceb0, 0x6ac91d5413289815
        .quad   0x3cbbc181f43aefde, 0x963a9dc03bd2376b
        .quad   0x5399a88c51312269, 0xc63c7d86096fb933
        .quad   0x9a327fdf1f91e089, 0xea1ce6bcc55b123e

// 449 * G

        .quad   0x72b88f530abab7ff, 0x5b91b38ed1afc906
        .quad   0x9e9500e49d105907, 0xa141e997153faec8
        .quad   0xfa55667691f8ff63, 0xef7b20bd1d7a6169
        .quad   0x1e47c7502b1ef3f3, 0x4a13e5c8b51ca2f1
        .quad   0xef80477d078a45ba, 0x736663ec16fb125d
        .quad   0xd6c076dc5ebe6b52, 0xb5f4ba0df69fe8bf

// 451 * G

        .quad   0x4eb8e9defdf1d1a1, 0x5f37424041e7017b
        .quad   0x8b6412481f5e3267, 0xeae7f60f5e0a7b89
        .quad   0x2fdef753f7d4d64a, 0x64d8c4586903378d
        .quad   0x5a8415e73991f0b0, 0xffd9b790d2ed472d
        .quad   0xe7097825fef5c412, 0x20e082e29bd50f74
        .quad   0x858383869af1729b, 0x079b58464767381c

// 453 * G

        .quad   0x994f84df1eb76819, 0xa59662a2f8781a4b
        .quad   0x7863af8d8ee466a3, 0x73a3a6562b234446
        .quad   0xf87012ad85fa0a7b, 0x02bc424df2ce566f
        .quad   0x6a89c2b5a40be452, 0x240dc1484eb7f417
        .quad   0xd5c4c2c0f31f97e1, 0x98bf46275e206ef0
        .quad   0xc13269d6b6bdfbb9, 0xb2fb80d14041e89f

// 455 * G

        .quad   0x1d0415b97053194e, 0xeb6f522198aec4a5
        .quad   0x099f0c19bfdd59e9, 0x9fdc5aefa34a0ddb
        .quad   0x259be2dc6c0a7d55, 0xdcd088ccebe80bed
        .quad   0xaa997ea898f01375, 0x90ad2475a5a10858
        .quad   0xc68154fce017b8a7, 0xa5a6982fca41cbf4
        .quad   0x97df7f3b7416c3d1, 0xe8f4f76df63df71d

// 457 * G

        .quad   0xc65cc893c7b89cff, 0x322d4ffec1e37b02
        .quad   0xfbe7512696dbc795, 0xd329ceb817a8a999
        .quad   0x7150df13c7d3d4a3, 0x0e58865b0ca1aacf
        .quad   0xf4a539def003109e, 0xf53452548e51318b
        .quad   0x6db1ddc3f6b2b7e9, 0x24e93a8b92489f36
        .quad   0x5c222584b30c9ba9, 0xf4fd72a934269658

// 459 * G

        .quad   0x37254a2e76a73d2d, 0xa4227e1357033d2e
        .quad   0xc62b5f28533ce462, 0x90a78947d4dda2a8
        .quad   0xe5c8d122b085c832, 0xc221f9ef2bd442b6
        .quad   0x9704c77708bfe6ef, 0xecceb9781af69f32
        .quad   0x03201833701df808, 0x06d81c9f182759ea
        .quad   0x5dc483c186cf32e1, 0x4fce152af4b26570

// 461 * G

        .quad   0xe13860258dc8758f, 0xb9b936e55225c8fa
        .quad   0x33812767437ca3eb, 0xccabf1f8c7d998ab
        .quad   0x93091b9890615e8a, 0x659030a6778aab20
        .quad   0x8d51957b23197575, 0x7194c078ef60765b
        .quad   0x3669b3fe2d62e180, 0x5778dadbc1ade628
        .quad   0x6bfdfa09e6ab456a, 0x8b026f1d2588879f

// 463 * G

        .quad   0x59575741bfdd9393, 0x75c7afe47a8a15f8
        .quad   0x696c228bf647eff4, 0x776f325f0b5a29a7
        .quad   0xd6e644173b3efdc5, 0x005ae4661c891e69
        .quad   0xcf137c9daaf278eb, 0xfa0c83179ccdf17c
        .quad   0x9a4f0d37a48fc348, 0xfa4f22237f71fdb2
        .quad   0x5bf7b03ad3832ae3, 0x0d7c0abb8646a3bf

// 465 * G

        .quad   0x50c4d77d44de5033, 0x7b8c295f83678489
        .quad   0xbfd81af25b2e89a5, 0x6cb58bfc2dfaa231
        .quad   0xacdf65cbd0a18ad5, 0x475dc1943445e879
        .quad   0xc07e9f245c54a8b1, 0xb20635d55b771cbb
        .quad   0xc5e457ca8c97c2d3, 0xa8b5a04fb3aacc16
        .quad   0x06fdf427a28e0f40, 0xa6b5e880061dd165

// 467 * G

        .quad   0x802e907b53734c13, 0x827a6bc80c09a8f1
        .quad   0x97ae0a0356f387ea, 0x9af53d3facaff383
        .quad   0x190acdb6bf4021fd, 0x686ae6111f280a52
        .quad   0x98bd7c567524a26a, 0x141158e567b2640b
        .quad   0xae2dea2b3c875a58, 0x4b362472ed278d5a
        .quad   0x77d13bc245ca4849, 0x3eed7150ed50e3d0

// 469 * G

        .quad   0xfa6f28c3e802369c, 0x875915af00b891d5
        .quad   0xaaf76248d393d1aa, 0xe6adb68ce87f5979
        .quad   0x5cf24fac02eba49d, 0x6ac895deb79bfe1a
        .quad   0x3a17482c6a7696c8, 0x4dcaa2f04bb1045f
        .quad   0x512275e8ac18bffd, 0xa440087d240a25e8
        .quad   0xa20d257e34f9fbf4, 0x0e9088e61a2fc3b5

// 471 * G

        .quad   0x525d7ee3a529f7b1, 0x902452ad34d4aabd
        .quad   0xd46495a5ce54203f, 0xa62a3d827add63a7
        .quad   0xc2bf8a6dc8182fe9, 0x8bfe5440290d980b
        .quad   0x7808df6c66791c4d, 0x8b949c7599f4529e
        .quad   0x815077a2712a6aa2, 0xe010c86e9f6484b6
        .quad   0x10983c7c94e3ba4a, 0xa5a173f321c60bcc

// 473 * G

        .quad   0x16f83fbd6591f127, 0x6e44cabaf1b783f0
        .quad   0x9e9f46029b6bb57e, 0x4a71d4af710342fa
        .quad   0xa8c314f0b35655a3, 0x077a57781a4be0c1
        .quad   0xed22f4fe3d95d2da, 0xc6893cc6c03a11b5
        .quad   0x906788cb0a3d4bcb, 0x3d65889c6eeb7cae
        .quad   0x47e8211ad940bb1e, 0xd4ca17eab3b67aae

// 475 * G

        .quad   0x664be2655f88cfdf, 0x9fafae0dc0b5fb0b
        .quad   0xdb4e5dc873a2a4fd, 0x9e5ded9b8da851ba
        .quad   0x3a22190e9f61f27f, 0x7191247dcf121c61
        .quad   0x791d913f0bfe856d, 0x0f5b5364501b39ec
        .quad   0xa817b7e62d170b97, 0x865d54fe22d7392b
        .quad   0xddb737d476302983, 0xe5568e2dd85ffc5f

// 477 * G

        .quad   0x4e8675ac5aee5f33, 0xb95c79320cd26317
        .quad   0x98aadf1ee207e9d4, 0x7a307640004baee1
        .quad   0x6a3314baf407d02c, 0x77512195c44db625
        .quad   0x154ec52a2812abc5, 0xe73a35f74d71ba85
        .quad   0x24495a1fcd9d1ed5, 0x4130230caf50a965
        .quad   0xeb7c8e8fd0ca2ccd, 0xcc1d2f8851225ebc

// 479 * G

        .quad   0xc2bbf728f53f5f13, 0xd646a2200c09e82a
        .quad   0x9bc1892cc3c4a011, 0x18a518474025523b
        .quad   0x10d5ee9bd8d39814, 0x09c301740ccace10
        .quad   0x6cc4839ed775e19b, 0x999342d4270ad907
        .quad   0x979d048f6d87f3e2, 0x0936342d1cfecf19
        .quad   0xe4255995d06cdc56, 0x9b1d1e90e2eea364

// 481 * G

        .quad   0x054a8556cac566da, 0xa7145045b0005db3
        .quad   0x47cad6d5be4ff210, 0x140dac13e719af9d
        .quad   0x1fe80b27b142a137, 0xc5ef006103d6da4b
        .quad   0xbd3cf077c4d9774c, 0x1779de4f34c71c54
        .quad   0xafcba342db361ae5, 0xc784a18b13e89725
        .quad   0xbffc69358a2afd97, 0x53f7c5ee52fbcb09

// 483 * G

        .quad   0xf1185ee75cc22ccf, 0x041b60416e065627
        .quad   0xf5dab701a187c666, 0x33200d11e16752e4
        .quad   0xce2070ce0937d347, 0x844cf74b4ee6d4bf
        .quad   0x4f85bb585e0b1880, 0xd61f930289b29c03
        .quad   0xe94b1ffea55ba873, 0xb086f55e556c217f
        .quad   0xb2e112bcf144eecc, 0x3bfb5c94e8bfa906

// 485 * G

        .quad   0x7fdfb0dc6ba2d680, 0x50a4ac42e6e52b43
        .quad   0x4d5fee5f71424c77, 0xda733202bfb1ceb3
        .quad   0x0a5050f277adc38f, 0x838e60f078d6b2d8
        .quad   0xc67724425de6b0a9, 0x4a62fd188e08274b
        .quad   0x296049f24613442d, 0xb8fa3801b0387421
        .quad   0x0f6785b5390c94c3, 0x853fa0a1a4da73b2

// 487 * G

        .quad   0x912914356047f526, 0x6d66213a6780619c
        .quad   0xaaf3a7a0a3bd5008, 0xdd9bb886b5fabdca
        .quad   0x4151ef3a9f59968b, 0x36d269dd78295c95
        .quad   0x2a94b432c5f110a4, 0x7605e9f23b835573
        .quad   0x48ebd0befdf9b43f, 0x554691915e30c53a
        .quad   0x81a6186a10a1e6df, 0xd5114eec3ad7ff6a

// 489 * G

        .quad   0xcfcf69a5340c9f25, 0xe24738ec60e7030f
        .quad   0xd285f7ff9350435e, 0xad0faadf3e0de27f
        .quad   0x69cf2f705eb54753, 0x0e82374863b35ad0
        .quad   0x43d579f698493e14, 0xe9abac4b7c3a49f4
        .quad   0x8534783bec10d00c, 0x77bbda76fc41169d
        .quad   0xd6bcde6fd226e5b9, 0xe62386ae2b6f6c08

// 491 * G

        .quad   0x34092f2d2beabac5, 0xa7542ccf4e2f8d87
        .quad   0xabd1ffb1a6dafb07, 0x41c984df82e7d694
        .quad   0xb71165b398a862f0, 0x481184d564d7262c
        .quad   0x57fae054387aaf8f, 0x9eefd9231b9f823f
        .quad   0x997bb23dc1793022, 0x000776e961019a1b
        .quad   0x158d2f5519e62806, 0xe98ad5255ef471bd

// 493 * G

        .quad   0xb4619360e0d458e8, 0xa5e06ab779ba5b68
        .quad   0x398c4ab0b64d22d9, 0x664d299a08d00163
        .quad   0xf452e776d90480f2, 0x7cffa6bcae40822a
        .quad   0x0d592821a6e5a37a, 0x6a5b0e057be67a8d
        .quad   0xc39569b1af30b378, 0x5cfa810bf5ce1d25
        .quad   0xa41e35919f875190, 0x40e56cfb4b3e29bd

// 495 * G

        .quad   0xf42efe2d88c75bbd, 0xee7e6e451c00c7f2
        .quad   0x623b559b5c527ef1, 0x304d0128f06b93bc
        .quad   0x785781d334d6d909, 0xeeff5cff9c3747b8
        .quad   0x3fd7b691de1d31fc, 0x9538eaa05b984842
        .quad   0x0ad400310738d448, 0x8ff69b6ee01341de
        .quad   0x62d7d5aa9b7046cb, 0xe037508bf62dff8f

// 497 * G

        .quad   0x66811b2d3f37af08, 0x2eadab056d46efc4
        .quad   0xfd333a2c58465af2, 0x588652bbf7d895d1
        .quad   0x0c36533aad7a957d, 0xb74334f2129e38cd
        .quad   0xe34b22c497cf301f, 0xafcd95d8f802d3bc
        .quad   0x213277d936354260, 0xc928c4ea8c4993fe
        .quad   0x9cbd4506b7244c17, 0xf0e76045c231d916

// 499 * G

        .quad   0x876d1c06135ef592, 0xdb140568bacb4ebd
        .quad   0x307205bd6152557f, 0x8be76e04ffbe5254
        .quad   0xb655e2245e0b09a3, 0x66998df97509fed2
        .quad   0x13d8c271cfab8d46, 0xaef1b489e6f1472d
        .quad   0xe2881be25b5acbf7, 0xb0bc69c1f524d827
        .quad   0x59f60ddb5afe3082, 0x6a09bdc9b401d48b

// 501 * G

        .quad   0xb1c384b2600778ae, 0x3216688e46278330
        .quad   0xeabf36eb12f13ac0, 0x5d995ebf6eefa4e0
        .quad   0x8f47618b9b7c690b, 0x975d5c338fc550be
        .quad   0xee4120a71947e019, 0xe4b5abac87c8bded
        .quad   0x2c8656ca736df13e, 0xfed9523e0e504602
        .quad   0x2d26f68c14b0f9e9, 0x8ce2cc3da7697c30

// 503 * G

        .quad   0xa8c2e8ac3af3bacc, 0x8749d5bfb77f5b82
        .quad   0xa57a7f3703ec333c, 0x167be3d8a3adb87a
        .quad   0x3588f829cb2e120a, 0x72c7f3c80266468c
        .quad   0xd29fffbb1d592968, 0x41c26e1692a9c305
        .quad   0x3f2c013ebe96e586, 0x4e9212de47462301
        .quad   0x62b5a513a5a32f1a, 0x29ab7393bf6c7d34

// 505 * G

        .quad   0x1a3bc0e20e0911ea, 0x79604470d137cff6
        .quad   0x50377e3ee4488525, 0x6b679bd704052540
        .quad   0x7961eaa2c82178a8, 0x4c3e97b77dcc754e
        .quad   0xb10ca632d3dec4ab, 0x76b369798e6a6fc5
        .quad   0xacf35ccc66a52eb7, 0x46dd88e3f03e1f4b
        .quad   0xf893cd93561f1347, 0x523b7a8ca084a4b4

// 507 * G

        .quad   0x3cd9539f0a0b5501, 0x0e08486468974c6e
        .quad   0xc6f3cea4c332fc9b, 0x952f2bb443876d16
        .quad   0x56677e74294743ea, 0xeb168a03ad93e779
        .quad   0xeff5bbd1682f21ff, 0x7a1ac90e8f74042d
        .quad   0x80c3890a5c7ed4d8, 0x13f0d684b6aff187
        .quad   0x7ab74dd25f34fb6f, 0xfd030fc4aae447d0

// 509 * G

        .quad   0x64b719bd9108f00f, 0x3b07ea2417f672fc
        .quad   0x49ce7fb051a8b60d, 0x424560eaf7250bc7
        .quad   0x3df6585635953913, 0x14906269d4c2cb44
        .quad   0xc654e772e1b3c9ce, 0x8563256abda4d504
        .quad   0xdb08350c5dadb806, 0x57122bdd4a87de5b
        .quad   0x9bf84d6deec88656, 0x4b95c5b2f843dfaf

// 511 * G

        .quad   0xca328ab02adc6965, 0x4880c742cf593f78
        .quad   0x30244f6bca2e2c44, 0xf183e5baf989538c
        .quad   0x8e228e86b9795dc1, 0xc6c1a4d9a80691ad
        .quad   0xdaf956cc8e87b4b0, 0x4f957297600c7c73
        .quad   0x09d0b8ac8ceb79b0, 0x9724130d178ef93c
        .quad   0x053f05f8518b21ef, 0x189726ee24329acf
