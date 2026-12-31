// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Double scalar multiplication for P-256, variable time, scalar * point +
// bscalar * G for the standard generator G
// Inputs scalar[4], point[12], bscalar[4]; output res[12]
//
// extern void p256_montjscalarmuldouble_VARIABLE_TIME
//   (uint64_t res[static 12],
//    const uint64_t scalar[static 4],
//    const uint64_t point[static 12],
//    const uint64_t bscalar[static 4]);
//
// Input and output points are assumed to be in Jacobian form with
// their coordinates in the Montgomery domain, as for p256_montjscalarmul.
// Thus, if priming indicates Montgomery form, x' = (2^256 * x) mod p_256
// etc., each point argument is a triple (x',y',z') representing the affine
// point (x/z^2,y/z^3) when z' is nonzero or the point at infinity (group
// identity) if z' = 0.
//
// Given scalar = n, point = P and bscalar = m, with P assumed to be on the
// NIST elliptic curve P-256, returns a representation of n * P + m * G,
// where G is the standard generator. The scalars can be any 256-bit numbers
// (they are not reduced modulo n_256). If the result is the point at
// infinity, the output is guaranteed to represent it, i.e. to have its z
// coordinate zero.
//
// The method is one doubling chain shared by the two scalars, in the
// tangent coordinates of p256_montjscalarmul, whose local routines it calls
// (from a byte-identical copy of them). All field values are in the
// Montgomery domain:
//
//  - Both scalars are recoded in wNAF form, n with width 7 and m with
//    width 10: 257 signed digits each, zero or odd with |d| < 64 and
//    |d| < 512 respectively, stored as 16-bit words.
//
//  - The table of the 32 odd multiples P, 3P, ..., 63P at one common
//    scale F (each entry (X,2Y) with X = x * F^2 and 2Y = 2 * y * F^3 for
//    the affine (x,y) of the point) is computed by the table routine of
//    p256_montjscalarmul. The multiples G, 3G, ..., 511G are a static table
//    of affine points (16384 bytes, its first 64 entries the table of the
//    previous version of this function), and an entry (x,y) is used at the
//    scale F as (x * F^2,+/-2 * y * F^3), by two multiplications.
//
//  - From the top position with a nonzero digit down to position 0, the
//    accumulator (in tangent coordinates (X,N,Z,L,G) as in
//    p256_montjscalarmul) is doubled, with the tangent only when both
//    digits at the position are zero, and then each nonzero digit adds its
//    table entry by a mixed addition. Each doubling and each addition
//    negates the point, which the signs of the entries absorb; the end
//    corrects the sign.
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
// ADCX and ADOX), like bignum_montmul_p256. The copied routines of
// p256_montjscalarmul include its AVX2 table lookups, which this function
// does not use.
//
// Standard x86-64 ABI: RDI = res, RSI = scalar, RDX = point, RCX = bscalar
// Microsoft x64 ABI:   RCX = res, RDX = scalar, R8 = point, R9 = bscalar
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86_att.h"



        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p256_montjscalarmuldouble_VARIABLE_TIME)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p256_montjscalarmuldouble_VARIABLE_TIME)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p256_montjscalarmuldouble_VARIABLE_TIME)
        .text
        .balign 64

// The stack frame of the main code: the four argument pointers, F^2,
// 2 * F^3 and -2 * F^3 (mod p_256), the scale F of the table of P, the
// accumulator state (X, N, Z, L, G), the table of P (entry i at TABA +
// 64 * i: X, then 2Y at + 32) and its temporaries, which then hold the
// digits of the two scalars (DIGP and DIGG, 16-bit words), the scalars
// zero-extended to 5 words (SCQ and SCG) and an entry for an addition
// (ENT: x, then 2y at + 32; F^3 before the chain). FSCALE, TABA and
// TABB are as in the frame of p256_montjscalarmul, whose table routine
// takes the frame base. The offsets are written as numerals since the
// AWS-LC FIPS delocator rejects nested expressions.

#define RESP 0
#define SCALARP 8
#define POINTP 16
#define BSCALARP 24
#define F2 32
#define F3X2 64
#define NF3X2 96
#define FSCALE 128
#define STATE 160
#define TABA 320
#define TABB 2368
#define DIGP 2368
#define DIGG 2888
#define SCQ 3408
#define SCG 3448
#define ENT 3520

#define NSPACE 4424

S2N_BN_SYMBOL(p256_montjscalarmuldouble_VARIABLE_TIME):
        CFI_START
        _CET_ENDBR

// The Windows version literally calls the standard ABI version.
// This simplifies the proofs since subroutine offsets are fixed.
// None of the code executed uses the SIMD registers.

#if WINDOWS_ABI
        CFI_PUSH(%rdi)
        CFI_PUSH(%rsi)
        movq    %rcx, %rdi
        movq    %rdx, %rsi
        movq    %r8, %rdx
        movq    %r9, %rcx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_standard)
        CFI_POP(%rsi)
        CFI_POP(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(p256_montjscalarmuldouble_VARIABLE_TIME)

// The standard ABI code at the same offset mod 64 as in the standard
// object (after its 4-byte ENDBR64), so that the code and the local
// routines have the same layout in both objects.

        .balign 64
        nop
        nop
        nop
        nop

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_standard)

Lp256_montjscalarmuldouble_VARIABLE_TIME_standard:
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
        leaq    S2N_BN_SYMBOL(p256_montjscalarmuldouble_VARIABLE_TIME_table)(%rip), %r15

// If the point is the point at infinity (z = 0), use the fallback

        movq    64(%rdx), %rax
        orq     72(%rdx), %rax
        orq     80(%rdx), %rax
        orq     88(%rdx), %rax
        jz      Lp256_montjscalarmuldouble_VARIABLE_TIME_fallback

// The table of P, 3 * P, ..., 63 * P at the scale F, by the table
// program of p256_montjscalarmul (after the G multiples in the table)

        movq    %rsp, %rdi
        movq    %rdx, %rsi
        leaq    16384(%r15), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table)

// F^2, F^3, 2 * F^3 and -2 * F^3

        leaq    F2(%rsp), %rdi
        leaq    FSCALE(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sqr)
        leaq    ENT(%rsp), %rdi
        leaq    F2(%rsp), %rsi
        leaq    FSCALE(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_mul)
        leaq    F3X2(%rsp), %rdi
        leaq    ENT(%rsp), %rsi
        leaq    ENT(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_add)
        leaq    NF3X2(%rsp), %rdi
        leaq    F3X2(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_neg)

// Copy the scalars, zero-extended to 5 words, and recode them in wNAF
// form, width 7 for scalar and 10 for bscalar

        movq    SCALARP(%rsp), %rsi
        movq    BSCALARP(%rsp), %rcx
        movq    (%rsi), %rax
        movq    %rax, 3408(%rsp)
        movq    8(%rsi), %rax
        movq    %rax, 3416(%rsp)
        movq    16(%rsi), %rax
        movq    %rax, 3424(%rsp)
        movq    24(%rsi), %rax
        movq    %rax, 3432(%rsp)
        movq    (%rcx), %rax
        movq    %rax, 3448(%rsp)
        movq    8(%rcx), %rax
        movq    %rax, 3456(%rsp)
        movq    16(%rcx), %rax
        movq    %rax, 3464(%rsp)
        movq    24(%rcx), %rax
        movq    %rax, 3472(%rsp)
        xorl    %eax, %eax
        movq    %rax, 3440(%rsp)
        movq    %rax, 3480(%rsp)

        leaq    DIGP(%rsp), %rdi
        leaq    SCQ(%rsp), %rsi
        movl    $7, %edx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_recode16)

        leaq    DIGG(%rsp), %rdi
        leaq    SCG(%rsp), %rsi
        movl    $10, %edx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_recode16)

// Find the top position with a nonzero digit (if there is none, both
// scalars are zero and the fallback is used)

        movl    $256, %r12d
Lp256_montjscalarmuldouble_VARIABLE_TIME_top:
        movzwl DIGP(%rsp,%r12,2), %eax
        movzwl DIGG(%rsp,%r12,2), %ecx
        orl     %ecx, %eax
        jnz     Lp256_montjscalarmuldouble_VARIABLE_TIME_found
        subq    $1, %r12
        jnc     Lp256_montjscalarmuldouble_VARIABLE_TIME_top
        jmp     Lp256_montjscalarmuldouble_VARIABLE_TIME_fallback

// The start, with the parity %r13 of the number of doublings and
// additions so far zero: the state of the entry of the top digit of the
// scalar if that is nonzero (it is positive), then the addition of the
// entry of the top digit of bscalar at the same position if any;
// otherwise the state of the scaled entry of the top digit of bscalar
// (positive)

Lp256_montjscalarmuldouble_VARIABLE_TIME_found:
        xorl    %r13d, %r13d
        movswl DIGP(%rsp,%r12,2), %r14d
        testl   %r14d, %r14d
        jz      Lp256_montjscalarmuldouble_VARIABLE_TIME_startg
        leal    -1(%r14), %eax
        shll    $5, %eax
        leaq    TABA(%rsp,%rax,1), %rsi
        leaq    STATE(%rsp), %rdi
        leaq    FSCALE(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_start)
        jmp     Lp256_montjscalarmuldouble_VARIABLE_TIME_gdigit

Lp256_montjscalarmuldouble_VARIABLE_TIME_startg:
        movswl DIGG(%rsp,%r12,2), %r14d
        leal    -1(%r14), %eax
        shll    $5, %eax
        leaq    (%r15,%rax), %rbx
        leaq    ENT(%rsp), %rdi
        movq    %rbx, %rsi
        leaq    F2(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_mul)
        leaq    3552(%rsp), %rdi
        leaq    32(%rbx), %rsi
        leaq    F3X2(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_mul)
        leaq    STATE(%rsp), %rdi
        leaq    ENT(%rsp), %rsi
        leaq    FSCALE(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_start)

// The main loop over the positions below the top, from the top down:
// %r12 is the position just done. With both digits zero, a doubling
// with the tangent; otherwise a doubling without it, then the addition
// for each nonzero digit. Each operation negates the point, so the
// entry for a digit d is negated iff (d < 0) XOR %r13 (%r13 = the parity
// of the number of operations so far). An addition whose result has
// z = 0 is exceptional and sends the computation to the fallback.

Lp256_montjscalarmuldouble_VARIABLE_TIME_loop:
        subq    $1, %r12
        jc      Lp256_montjscalarmuldouble_VARIABLE_TIME_done
        movzwl DIGP(%rsp,%r12,2), %eax
        movzwl DIGG(%rsp,%r12,2), %ecx
        orl     %ecx, %eax
        jnz     Lp256_montjscalarmuldouble_VARIABLE_TIME_some
        leaq    STATE(%rsp), %rdi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_dbltan)
        xorl    $1, %r13d
        jmp     Lp256_montjscalarmuldouble_VARIABLE_TIME_loop

Lp256_montjscalarmuldouble_VARIABLE_TIME_some:
        leaq    STATE(%rsp), %rdi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_dbl)
        xorl    $1, %r13d

// The digit of the scalar: the table entry of |d|, with its 2Y negated
// (into the entry area) iff (d < 0) XOR %r13

        movswl DIGP(%rsp,%r12,2), %r14d
        testl   %r14d, %r14d
        jz      Lp256_montjscalarmuldouble_VARIABLE_TIME_gdigit
        movl    %r14d, %eax
        negl    %eax
        cmovs   %r14d, %eax
        subl    $1, %eax
        shll    $5, %eax
        leaq    TABA(%rsp,%rax,1), %rbx
        movl    %r14d, %esi
        shrl    $31, %esi
        xorl    %r13d, %esi
        negq    %rsi
        leaq    3552(%rsp), %rdi
        leaq    32(%rbx), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_optneg)
        leaq    STATE(%rsp), %rdi
        movq    %rbx, %rsi
        leaq    3552(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_madd)
        xorl    $1, %r13d
        movq    224(%rsp), %rax
        orq     232(%rsp), %rax
        orq     240(%rsp), %rax
        orq     248(%rsp), %rax
        jz      Lp256_montjscalarmuldouble_VARIABLE_TIME_fallback

// The digit of bscalar: the scaled entry of |d|, (x * F^2, 2y * F^3),
// with 2y negated iff (d < 0) XOR %r13 (using -2 * F^3)

Lp256_montjscalarmuldouble_VARIABLE_TIME_gdigit:
        movswl DIGG(%rsp,%r12,2), %r14d
        testl   %r14d, %r14d
        jz      Lp256_montjscalarmuldouble_VARIABLE_TIME_loop
        movl    %r14d, %eax
        negl    %eax
        cmovs   %r14d, %eax
        subl    $1, %eax
        shll    $5, %eax
        leaq    (%r15,%rax), %rbx
        movl    %r14d, %ebp
        shrl    $31, %ebp
        xorl    %r13d, %ebp
        leaq    ENT(%rsp), %rdi
        movq    %rbx, %rsi
        leaq    F2(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_mul)
        leaq    F3X2(%rsp), %rdx
        leaq    NF3X2(%rsp), %rax
        testl   %ebp, %ebp
        cmovnzq %rax, %rdx
        leaq    3552(%rsp), %rdi
        leaq    32(%rbx), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_mul)
        leaq    STATE(%rsp), %rdi
        leaq    ENT(%rsp), %rsi
        leaq    3552(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_madd)
        xorl    $1, %r13d
        movq    224(%rsp), %rax
        orq     232(%rsp), %rax
        orq     240(%rsp), %rax
        orq     248(%rsp), %rax
        jz      Lp256_montjscalarmuldouble_VARIABLE_TIME_fallback
        jmp     Lp256_montjscalarmuldouble_VARIABLE_TIME_loop

// The end: the result (X, N / 2, Z * F), its y negated iff %r13 is odd

Lp256_montjscalarmuldouble_VARIABLE_TIME_done:
        movq    RESP(%rsp), %rdi
        leaq    STATE(%rsp), %rsi
        leaq    FSCALE(%rsp), %rdx
        movq    %r13, %rcx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_end)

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

Lp256_montjscalarmuldouble_VARIABLE_TIME_fallback:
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
        jmp     Lp256_montjscalarmuldouble_VARIABLE_TIME_fb

#if WINDOWS_ABI
S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_standard)
#else
S2N_BN_SIZE_DIRECTIVE(p256_montjscalarmuldouble_VARIABLE_TIME)
#endif

#undef RESP
#undef SCALARP
#undef POINTP
#undef BSCALARP
#undef F2
#undef F3X2
#undef NF3X2
#undef FSCALE
#undef STATE
#undef TABA
#undef TABB
#undef DIGP
#undef DIGG
#undef SCQ
#undef SCG
#undef ENT
#undef NSPACE


        .balign 64

// ----------------------------------------------------------------------------
// Local subroutine: wNAF recoding of a scalar k < 2^256. RDI points at the
// output, 257 signed 16-bit words d_0, ..., d_256; RSI at k as 5 words, the
// top one zero; RDX is the width w (2 <= w <= 15). This is the recoding of
// the previous version of this function with 16-bit digit stores (that one
// is in the copy below, with byte stores). The digits are each zero or odd
// with |d_i| < 2^(w-1), and k = sum_i d_i * 2^i. A window "win" of bits of
// the remaining number (between 0 and 2^w) is kept: if it is odd the digit
// is its signed residue mod 2^w and the window becomes 0 or 2^w, otherwise
// the digit is 0; then it is halved and the next bit of k added at the top.
// Registers: %r8 = w, %r9 = 0, %r10 = 2^(w-1), %r11 = i, %rax = win.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_recode16)

Lp256_montjscalarmuldouble_VARIABLE_TIME_recode16:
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
Lp256_montjscalarmuldouble_VARIABLE_TIME_recode16_loop:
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
        cmpq    $257, %r11
        jnz     Lp256_montjscalarmuldouble_VARIABLE_TIME_recode16_loop
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_recode16)

// ----------------------------------------------------------------------------
// A byte-identical copy of the local routines of p256_montjscalarmul (its
// code after the main code, from the digits routine on, which starts at
// 0 mod 64 there): the table, start, dbltan, dbl, madd and end routines and
// the field routines are called above, the others are not used.
// ----------------------------------------------------------------------------

        .balign 64

// ****************************************************************************
// Local routine: the 43 digit bytes. Arguments: %rdi = output (43 bytes),
// %rsi = u (5 words). Byte i, for h = (u >> 6 i) AND 63, is the table index
// (h AND 31) XOR (h < 32 ? 31 : 0) plus 128 if (h < 32) XOR (i even): the
// digit 2 h - 63 is negative iff h < 32, and the accumulator before window
// i is negated iff i is even, so the entry of window i is negated iff bit
// 7 of its byte is set. The loop keeps u >> 6 i in %r8, %r9, %r10, %r11, %rbx
// and 128 * (i even) in %r12.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_digits)

Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_digits:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%r12)
        movq    (%rsi), %r8
        movq    8(%rsi), %r9
        movq    16(%rsi), %r10
        movq    24(%rsi), %r11
        movq    32(%rsi), %rbx
        movl    $128, %r12d
        xorl    %esi, %esi
Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_digits_loop:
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
        xorl    %r12d, %ecx
        orl     %ecx, %eax
        movb     %al, (%rdi,%rsi)
        shrdq   $6, %r9, %r8
        shrdq   $6, %r10, %r9
        shrdq   $6, %r11, %r10
        shrdq   $6, %rbx, %r11
        shrq    $6, %rbx
        xorl    $128, %r12d
        addq    $1, %rsi
        cmpq    $43, %rsi
        jne     Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_digits_loop
        CFI_POP(%r12)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_digits)

// ****************************************************************************
// Local routine: the table, by the table program. Arguments: %rdi = the
// main frame base (the table at TABA, entry i = (2i+1)P at TABA + 64 i: X
// at + 0, 2Y at + 32; temporaries at TABB; the scale F at FSCALE), %rsi =
// the input point (x, y, z), %rdx = the table program: 188 records, each
// a 16-bit operation number and the 16-bit frame offsets of its operands
// (the output first). The point is copied to the temporaries 0, 1, 2. With
// the input read as the affine point (x, y) of the curve with a = -3 z^4,
// the entries are the odd multiples of P at one common scale F: the
// doubling chain P, 2P, 3P (co-Z), 6P, 12P, 24P, 48P, then 5P..15P from
// 6P, 12P +- P, 3P, and 17P..63P from 24P, 48P +- 1P..15P, each level over
// the common denominator of its additions (a product of the differences
// of x coordinates, by prefix and suffix products), F the product of all
// the denominators and z.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table)

Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        movq    %rdi, %rbp
        movq    %rdx, %rbx
// Copy the input point to the temporaries 0, 1, 2
        movq    (%rsi), %rax
        movq    %rax, 2368(%rbp)
        movq    8(%rsi), %rax
        movq    %rax, 2376(%rbp)
        movq    16(%rsi), %rax
        movq    %rax, 2384(%rbp)
        movq    24(%rsi), %rax
        movq    %rax, 2392(%rbp)
        movq    32(%rsi), %rax
        movq    %rax, 2400(%rbp)
        movq    40(%rsi), %rax
        movq    %rax, 2408(%rbp)
        movq    48(%rsi), %rax
        movq    %rax, 2416(%rbp)
        movq    56(%rsi), %rax
        movq    %rax, 2424(%rbp)
        movq    64(%rsi), %rax
        movq    %rax, 2432(%rbp)
        movq    72(%rsi), %rax
        movq    %rax, 2440(%rbp)
        movq    80(%rsi), %rax
        movq    %rax, 2448(%rbp)
        movq    88(%rsi), %rax
        movq    %rax, 2456(%rbp)
        movl    $188, %r12d
Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_loop:
        movzwl (%rbx), %eax
        testl   %eax, %eax
        jz      Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_mul
        cmpl    $1, %eax
        je      Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_sub
        cmpl    $2, %eax
        je      Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_sqr
        cmpl    $3, %eax
        je      Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_conj
        cmpl    $4, %eax
        je      Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_add
        cmpl    $5, %eax
        je      Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_dotsq
        cmpl    $6, %eax
        je      Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_neg
        cmpl    $7, %eax
        je      Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_sqr2dot
        cmpl    $8, %eax
        je      Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_dot
Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_triple:
        movzwl 2(%rbx), %edi
        addq    %rbp, %rdi
        movzwl 4(%rbx), %esi
        addq    %rbp, %rsi
        addq    $6, %rbx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_triple)
        subl    $1, %r12d
        jnz     Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_loop
        jmp     Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_end
Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_mul:
        movzwl 2(%rbx), %edi
        addq    %rbp, %rdi
        movzwl 4(%rbx), %esi
        addq    %rbp, %rsi
        movzwl 6(%rbx), %edx
        addq    %rbp, %rdx
        addq    $8, %rbx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_mul)
        subl    $1, %r12d
        jnz     Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_loop
        jmp     Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_end
Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_sub:
        movzwl 2(%rbx), %edi
        addq    %rbp, %rdi
        movzwl 4(%rbx), %esi
        addq    %rbp, %rsi
        movzwl 6(%rbx), %edx
        addq    %rbp, %rdx
        addq    $8, %rbx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sub)
        subl    $1, %r12d
        jnz     Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_loop
        jmp     Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_end
Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_sqr:
        movzwl 2(%rbx), %edi
        addq    %rbp, %rdi
        movzwl 4(%rbx), %esi
        addq    %rbp, %rsi
        addq    $6, %rbx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sqr)
        subl    $1, %r12d
        jnz     Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_loop
        jmp     Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_end
Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_conj:
        movzwl 2(%rbx), %edi
        addq    %rbp, %rdi
        movzwl 4(%rbx), %esi
        addq    %rbp, %rsi
        movzwl 6(%rbx), %edx
        addq    %rbp, %rdx
        movzwl 8(%rbx), %ecx
        addq    %rbp, %rcx
        movzwl 10(%rbx), %r8d
        addq    %rbp, %r8
        movzwl 12(%rbx), %r9d
        addq    %rbp, %r9
        movzwl 14(%rbx), %r10d
        addq    %rbp, %r10
        movzwl 16(%rbx), %r11d
        addq    %rbp, %r11
        addq    $18, %rbx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_conj)
        subl    $1, %r12d
        jnz     Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_loop
        jmp     Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_end
Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_add:
        movzwl 2(%rbx), %edi
        addq    %rbp, %rdi
        movzwl 4(%rbx), %esi
        addq    %rbp, %rsi
        movzwl 6(%rbx), %edx
        addq    %rbp, %rdx
        addq    $8, %rbx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_add)
        subl    $1, %r12d
        jnz     Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_loop
        jmp     Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_end
Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_dotsq:
        movzwl 2(%rbx), %edi
        addq    %rbp, %rdi
        movzwl 4(%rbx), %esi
        addq    %rbp, %rsi
        movzwl 6(%rbx), %edx
        addq    %rbp, %rdx
        movzwl 8(%rbx), %ecx
        addq    %rbp, %rcx
        addq    $10, %rbx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_dotsq)
        subl    $1, %r12d
        jnz     Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_loop
        jmp     Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_end
Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_neg:
        movzwl 2(%rbx), %edi
        addq    %rbp, %rdi
        movzwl 4(%rbx), %esi
        addq    %rbp, %rsi
        addq    $6, %rbx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_neg)
        subl    $1, %r12d
        jnz     Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_loop
        jmp     Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_end
Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_sqr2dot:
        movzwl 2(%rbx), %edi
        addq    %rbp, %rdi
        movzwl 4(%rbx), %esi
        addq    %rbp, %rsi
        movzwl 6(%rbx), %edx
        addq    %rbp, %rdx
        movzwl 8(%rbx), %ecx
        addq    %rbp, %rcx
        addq    $10, %rbx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sqr2dot)
        subl    $1, %r12d
        jnz     Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_loop
        jmp     Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_end
Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_dot:
        movzwl 2(%rbx), %edi
        addq    %rbp, %rdi
        movzwl 4(%rbx), %esi
        addq    %rbp, %rsi
        movzwl 6(%rbx), %edx
        addq    %rbp, %rdx
        movzwl 8(%rbx), %ecx
        addq    %rbp, %rcx
        movzwl 10(%rbx), %r8d
        addq    %rbp, %r8
        addq    $12, %rbx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_dot)
        subl    $1, %r12d
        jnz     Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_loop
Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table_end:
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_table)

// ****************************************************************************
// Local routine: a conjugate pair C + Q, C - Q over one denominator.
// Arguments: %rdi = output C + Q (x, then 2y at + 32), %rsi = output C - Q,
// %rdx = u, %rcx = v (2y of C and of Q at the old scale), %r8 = l (the factor
// of the new scale over the old one divided by twice the difference of the
// x coordinates at the old scale), %r9 = xc, %r10 = xq (x of C and of Q at
// the new scale), %r11 = nq (2y of Q at the new scale). With t = xc + xq:
// s = (u -+ v) l, X = s^2 - t, N = 2 s (xq - X) -+ nq.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_conj)

Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_conj:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(152)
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
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_add)
// cs0 = sub(cu, cv)
        leaq    48(%rsp), %rdi
        leaq    (%r12), %rsi
        leaq    (%r13), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sub)
// cs1 = mul(cs0, ck)
        leaq    80(%rsp), %rdi
        leaq    48(%rsp), %rsi
        leaq    (%r14), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_mul)
// cq1 = sqr(cs1)
        leaq    48(%rsp), %rdi
        leaq    80(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sqr)
// cx1 = sub(cq1, ct)
        leaq    (%rbx), %rdi
        leaq    48(%rsp), %rsi
        leaq    16(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sub)
// cd1 = sub(cxq, cx1)
        leaq    48(%rsp), %rdi
        movq    (%rsp), %rsi
        leaq    (%rbx), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sub)
// ce1 = add(cs1, cs1)
        leaq    112(%rsp), %rdi
        leaq    80(%rsp), %rsi
        leaq    80(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_add)
// cm1 = mul(ce1, cd1)
        leaq    80(%rsp), %rdi
        leaq    112(%rsp), %rsi
        leaq    48(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_mul)
// cn1 = sub(cm1, cnq)
        leaq    32(%rbx), %rdi
        leaq    80(%rsp), %rsi
        movq    8(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sub)
// cw0 = add(cu, cv)
        leaq    48(%rsp), %rdi
        leaq    (%r12), %rsi
        leaq    (%r13), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_add)
// cs2 = mul(cw0, ck)
        leaq    80(%rsp), %rdi
        leaq    48(%rsp), %rsi
        leaq    (%r14), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_mul)
// cq2 = sqr(cs2)
        leaq    48(%rsp), %rdi
        leaq    80(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sqr)
// cx2 = sub(cq2, ct)
        leaq    (%rbp), %rdi
        leaq    48(%rsp), %rsi
        leaq    16(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sub)
// cd2 = sub(cxq, cx2)
        leaq    16(%rsp), %rdi
        movq    (%rsp), %rsi
        leaq    (%rbp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sub)
// ce2 = add(cs2, cs2)
        leaq    48(%rsp), %rdi
        leaq    80(%rsp), %rsi
        leaq    80(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_add)
// cm2 = mul(ce2, cd2)
        leaq    80(%rsp), %rdi
        leaq    48(%rsp), %rsi
        leaq    16(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_mul)
// cn2 = add(cm2, cnq)
        leaq    32(%rbp), %rdi
        leaq    80(%rsp), %rsi
        movq    8(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_add)
        CFI_INC_RSP(152)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_conj)

// ****************************************************************************
// Local routine: the byte planes of the table. Arguments: %rdi = output
// (plane b, byte b of the 32 entries, at %rdi + 32 * b, b = 0..63), %rsi =
// the table (32 entries of 64 bytes). Four transpositions of blocks of 16
// bytes of the 32 entries (entries 0..15 in the low halves, 16..31 in the
// high halves).
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_planes)

Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_planes:
        CFI_START
        CFI_DEC_RSP(8)
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_transposeP)
        addq    $16, %rsi
        addq    $512, %rdi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_transposeP)
        addq    $16, %rsi
        addq    $512, %rdi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_transposeP)
        addq    $16, %rsi
        addq    $512, %rdi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_transposeP)
        vzeroupper
        CFI_INC_RSP(8)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_planes)

// ****************************************************************************
// Local routine: byte transposition for the planes. Arguments: %rsi = 16
// rows of two 16-byte halves (row r at %rsi + 64 * r and %rsi + 64 * r +
// 1024), %rdi = output (column w, 32 bytes, at %rdi + 32 * w). In each
// half: 4 x 4 dword transposes of each group of four rows, a fixed byte
// shuffle within each dword quadruple, and 4 x 4 dword transposes again
// (C4A's transposition). Modifies %rax, %ymm0-ymm5, %ymm15 and its frame.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_transposeP)

Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_transposeP:
        CFI_START
        CFI_DEC_RSP(520)
        movq    $0x0d0905010c080400, %rax
        vmovq   %rax, %xmm15
        movq    $0x0f0b07030e0a0602, %rax
        vpinsrq $1, %rax, %xmm15, %xmm15
        vinserti128 $1, %xmm15, %ymm15, %ymm15
        vmovdqu (%rsi), %xmm0
        vinserti128 $1, 1024(%rsi), %ymm0, %ymm0
        vmovdqu 64(%rsi), %xmm1
        vinserti128 $1, 1088(%rsi), %ymm1, %ymm1
        vmovdqu 128(%rsi), %xmm2
        vinserti128 $1, 1152(%rsi), %ymm2, %ymm2
        vmovdqu 192(%rsi), %xmm3
        vinserti128 $1, 1216(%rsi), %ymm3, %ymm3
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
        vmovdqu 256(%rsi), %xmm0
        vinserti128 $1, 1280(%rsi), %ymm0, %ymm0
        vmovdqu 320(%rsi), %xmm1
        vinserti128 $1, 1344(%rsi), %ymm1, %ymm1
        vmovdqu 384(%rsi), %xmm2
        vinserti128 $1, 1408(%rsi), %ymm2, %ymm2
        vmovdqu 448(%rsi), %xmm3
        vinserti128 $1, 1472(%rsi), %ymm3, %ymm3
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
        vmovdqu 512(%rsi), %xmm0
        vinserti128 $1, 1536(%rsi), %ymm0, %ymm0
        vmovdqu 576(%rsi), %xmm1
        vinserti128 $1, 1600(%rsi), %ymm1, %ymm1
        vmovdqu 640(%rsi), %xmm2
        vinserti128 $1, 1664(%rsi), %ymm2, %ymm2
        vmovdqu 704(%rsi), %xmm3
        vinserti128 $1, 1728(%rsi), %ymm3, %ymm3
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
        vmovdqu 768(%rsi), %xmm0
        vinserti128 $1, 1792(%rsi), %ymm0, %ymm0
        vmovdqu 832(%rsi), %xmm1
        vinserti128 $1, 1856(%rsi), %ymm1, %ymm1
        vmovdqu 896(%rsi), %xmm2
        vinserti128 $1, 1920(%rsi), %ymm2, %ymm2
        vmovdqu 960(%rsi), %xmm3
        vinserti128 $1, 1984(%rsi), %ymm3, %ymm3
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

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_transposeP)

// ****************************************************************************
// Local routine: 32 lookups. Arguments: %rdi = output (the entry of digit j
// at %rdi + 64 * j), %rsi = the byte planes, %rdx = the 32 digit bytes (index
// in bits 0..4). Four blocks of 16 planes (unrolled): the selected bytes
// (selrows), then a transposition (transposeS) to bytes 16 k .. 16 k + 15 of
// the entries.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_select)

Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_select:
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
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_selrows)
        movq    %rsp, %rsi
        leaq    (%rbx), %rdi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_transposeS)
// Block 1: planes 16..31, bytes 16..31 of the entries
        movq    %rsp, %rdi
        leaq    512(%rbp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_selrows)
        movq    %rsp, %rsi
        leaq    16(%rbx), %rdi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_transposeS)
// Block 2: planes 32..47, bytes 32..47 of the entries
        movq    %rsp, %rdi
        leaq    1024(%rbp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_selrows)
        movq    %rsp, %rsi
        leaq    32(%rbx), %rdi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_transposeS)
// Block 3: planes 48..63, bytes 48..63 of the entries
        movq    %rsp, %rdi
        leaq    1536(%rbp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_selrows)
        movq    %rsp, %rsi
        leaq    48(%rbx), %rdi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_transposeS)
        vzeroupper
        CFI_INC_RSP(520)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_select)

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

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_selrows)

Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_selrows:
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

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_selrows)

// ****************************************************************************
// Local routine: byte transposition for the lookups. Arguments: %rsi = 16
// rows of 32 bytes (row r at %rsi + 32 * r), %rdi = output: the low half of
// column w at %rdi + 64 * w and the high half at %rdi + 64 * w + 1024. As
// for transposeP. Modifies %rax, %ymm0-ymm5, %ymm15 and its frame.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_transposeS)

Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_transposeS:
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
        vextracti128 $1, %ymm0, 1024(%rdi)
        vmovdqu %xmm1, 64(%rdi)
        vextracti128 $1, %ymm1, 1088(%rdi)
        vmovdqu %xmm2, 128(%rdi)
        vextracti128 $1, %ymm2, 1152(%rdi)
        vmovdqu %xmm3, 192(%rdi)
        vextracti128 $1, %ymm3, 1216(%rdi)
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
        vmovdqu %xmm0, 256(%rdi)
        vextracti128 $1, %ymm0, 1280(%rdi)
        vmovdqu %xmm1, 320(%rdi)
        vextracti128 $1, %ymm1, 1344(%rdi)
        vmovdqu %xmm2, 384(%rdi)
        vextracti128 $1, %ymm2, 1408(%rdi)
        vmovdqu %xmm3, 448(%rdi)
        vextracti128 $1, %ymm3, 1472(%rdi)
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
        vmovdqu %xmm0, 512(%rdi)
        vextracti128 $1, %ymm0, 1536(%rdi)
        vmovdqu %xmm1, 576(%rdi)
        vextracti128 $1, %ymm1, 1600(%rdi)
        vmovdqu %xmm2, 640(%rdi)
        vextracti128 $1, %ymm2, 1664(%rdi)
        vmovdqu %xmm3, 704(%rdi)
        vextracti128 $1, %ymm3, 1728(%rdi)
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
        vmovdqu %xmm0, 768(%rdi)
        vextracti128 $1, %ymm0, 1792(%rdi)
        vmovdqu %xmm1, 832(%rdi)
        vextracti128 $1, %ymm1, 1856(%rdi)
        vmovdqu %xmm2, 896(%rdi)
        vextracti128 $1, %ymm2, 1920(%rdi)
        vmovdqu %xmm3, 960(%rdi)
        vextracti128 $1, %ymm3, 1984(%rdi)
        CFI_INC_RSP(520)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_transposeS)

// ****************************************************************************
// Local routine: the start of the chain. Arguments: %rdi = the state
// (X, N, Z, L, G), %rsi = the entry (X, 2Y), %rdx = the scale F. X, N := the
// entry, Z := 1 (2^256 mod p_256), L := 3 (X - F^2) (X + F^2), G := -N^2.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_start)

Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_start:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_DEC_RSP(128)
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
        movq    $1,  64(%rbx)
        movq    $0xffffffff00000000, %rax
        movq    %rax, 72(%rbx)
        movq    $-1,  80(%rbx)
        movq    $0x00000000fffffffe, %rax
        movq    %rax, 88(%rbx)
// ssf = sqr(Fs)
        leaq    (%rsp), %rdi
        leaq    (%r12), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sqr)
// ssa = sub(xe, ssf)
        leaq    32(%rsp), %rdi
        leaq    (%rbx), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sub)
// ssb = add(xe, ssf)
        leaq    64(%rsp), %rdi
        leaq    (%rbx), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_add)
// sst = mul(ssa, ssb)
        leaq    (%rsp), %rdi
        leaq    32(%rsp), %rsi
        leaq    64(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_mul)
// ssL = triple(sst)
        leaq    96(%rbx), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_triple)
// ssG = negsqr(ne)
        leaq    128(%rbx), %rdi
        leaq    32(%rbx), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_negsqr)
        CFI_INC_RSP(128)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_start)

// ****************************************************************************
// Local routine: the windows of one batch. Arguments: %rdi = the state, %rsi =
// the 32 entries looked up (entry j at %rsi + 64 * j), %rdx = their 32 digit
// bytes, %rcx = the number of windows c (31 or 11). For j = c - 1 down to 0:
// window j, with the entry negated iff its digit byte is >= 128.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_windows)

Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_windows:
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
Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_windows_loop:
        subq    $1, %r13
        movzbl (%r12,%r13), %eax
        shrl    $7, %eax
        movq    %rax, %rdx
        negq    %rdx
        movq    %r13, %rsi
        shlq    $6, %rsi
        addq    %rbp, %rsi
        movq    %rbx, %rdi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_window)
        testq   %r13, %r13
        jnz     Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_windows_loop
        CFI_INC_RSP(8)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_windows)

// ****************************************************************************
// Local routine: one window. Arguments: %rdi = the state, %rsi = the entry
// looked up (X, 2Y), %rdx = 0 or -1 (negate the entry). Five doublings with
// the tangent, a doubling, the entry's 2Y negated mod p_256 (optneg) if
// %rdx = -1, and the mixed addition.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_window)

Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_window:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_DEC_RSP(32)
        movq    %rdi, %rbx
        movq    %rsi, %rbp
        movq    %rdx, %r12
        movq    %rbx, %rdi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_dbltan)
        movq    %rbx, %rdi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_dbltan)
        movq    %rbx, %rdi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_dbltan)
        movq    %rbx, %rdi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_dbltan)
        movq    %rbx, %rdi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_dbltan)
        movq    %rbx, %rdi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_dbl)
// ne = optneg(%rdx, 2Y): the entry's 2Y, negated if %rdx is nonzero
        leaq    (%rsp), %rdi
        movq    %r12, %rsi
        leaq    32(%rbp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_optneg)
        movq    %rbx, %rdi
        movq    %rbp, %rsi
        movq    %rsp, %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_madd)
        CFI_INC_RSP(32)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_window)

// ****************************************************************************
// Local routine: a doubling with the tangent. Argument: %rdi = the state
// (X, N, Z, L, G), updated to the state of -2 times the point: v = X G,
// X := L^2 + 2 v, D = X + v (not reduced), Z := Z N, N := G^2 + 2 L D,
// L := L N + D^2, G := -N^2.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_dbltan)

Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_dbltan:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_DEC_RSP(64)
        movq    %rdi, %rbx
// dv = mul(X, G)
        leaq    (%rsp), %rdi
        leaq    (%rbx), %rsi
        leaq    128(%rbx), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_mul)
// dX = sqrplus(L, dv)
        leaq    (%rbx), %rdi
        leaq    96(%rbx), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sqrplus)
// dD = lazyadd(dX, dv)
        leaq    32(%rsp), %rdi
        leaq    (%rbx), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_lazyadd)
// dZ = mul(Z, N)
        leaq    64(%rbx), %rdi
        leaq    64(%rbx), %rsi
        leaq    32(%rbx), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_mul)
// dN = sqr2dot(G, L, dD)
        leaq    32(%rbx), %rdi
        leaq    128(%rbx), %rsi
        leaq    96(%rbx), %rdx
        leaq    32(%rsp), %rcx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sqr2dot)
// dG = negsqr(dN)
        leaq    128(%rbx), %rdi
        leaq    32(%rbx), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_negsqr)
// dL = dotsq(L, dN, dD)
        leaq    96(%rbx), %rdi
        leaq    96(%rbx), %rsi
        leaq    32(%rbx), %rdx
        leaq    32(%rsp), %rcx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_dotsq)
        CFI_INC_RSP(64)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_dbltan)

// ****************************************************************************
// Local routine: a doubling without the tangent (before an addition).
// Argument: %rdi = the state; X, N, Z updated as in dbltan, L and G not.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_dbl)

Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_dbl:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_DEC_RSP(64)
        movq    %rdi, %rbx
// dv = mul(X, G)
        leaq    (%rsp), %rdi
        leaq    (%rbx), %rsi
        leaq    128(%rbx), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_mul)
// dX = sqrplus(L, dv)
        leaq    (%rbx), %rdi
        leaq    96(%rbx), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sqrplus)
// dD = lazyadd(dX, dv)
        leaq    32(%rsp), %rdi
        leaq    (%rbx), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_lazyadd)
// dZ = mul(Z, N)
        leaq    64(%rbx), %rdi
        leaq    64(%rbx), %rsi
        leaq    32(%rbx), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_mul)
// dN = sqr2dot(G, L, dD)
        leaq    32(%rbx), %rdi
        leaq    128(%rbx), %rsi
        leaq    96(%rbx), %rdx
        leaq    32(%rsp), %rcx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sqr2dot)
        CFI_INC_RSP(64)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_dbl)

// ****************************************************************************
// Local routine: the mixed addition with the tangent. Arguments: %rdi = the
// state (X, N, Z) (L, G are outputs only), %rsi = the X of the entry, %rdx =
// its 2Y. The state becomes that of -(R + T) for R the state point and T
// the entry point, with L and G: zz = Z^2, h = x zz - X, zzz = Z zz, r =
// n zzz - N, R = r / 2, hh = h^2, V = X hh, J = h hh, X := R^2 - 2 V - J,
// w = X - V, vv = w - J, Z := Z h, N := r w + N J, L := w vv + R N,
// G := -N^2.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_madd)

Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_madd:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_DEC_RSP(224)
        movq    %rdi, %rbx
        movq    %rsi, %rbp
        movq    %rdx, %r12
// mzz = sqr(Z)
        leaq    (%rsp), %rdi
        leaq    64(%rbx), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sqr)
// mt1 = mul(xe, mzz)
        leaq    32(%rsp), %rdi
        leaq    (%rbp), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_mul)
// mh = sub(mt1, X)
        leaq    64(%rsp), %rdi
        leaq    32(%rsp), %rsi
        leaq    (%rbx), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sub)
// mzzz = mul(Z, mzz)
        leaq    32(%rsp), %rdi
        leaq    64(%rbx), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_mul)
// mhh = sqr(mh)
        leaq    (%rsp), %rdi
        leaq    64(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sqr)
// mt2 = mul(ne, mzzz)
        leaq    96(%rsp), %rdi
        leaq    (%r12), %rsi
        leaq    32(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_mul)
// mr = sub(mt2, N)
        leaq    32(%rsp), %rdi
        leaq    96(%rsp), %rsi
        leaq    32(%rbx), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sub)
// mR = half(mr)
        leaq    96(%rsp), %rdi
        leaq    32(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_half)
// mV = mul(X, mhh)
        leaq    128(%rsp), %rdi
        leaq    (%rbx), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_mul)
// mJ = mul(mh, mhh)
        leaq    160(%rsp), %rdi
        leaq    64(%rsp), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_mul)
// mt3 = sqr(mR)
        leaq    (%rsp), %rdi
        leaq    96(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sqr)
// mX1 = sub(mt3, mV)
        leaq    192(%rsp), %rdi
        leaq    (%rsp), %rsi
        leaq    128(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sub)
// mX2 = sub(mX1, mV)
        leaq    (%rsp), %rdi
        leaq    192(%rsp), %rsi
        leaq    128(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sub)
// mX = sub(mX2, mJ)
        leaq    (%rbx), %rdi
        leaq    (%rsp), %rsi
        leaq    160(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sub)
// mw = sub(mX, mV)
        leaq    (%rsp), %rdi
        leaq    (%rbx), %rsi
        leaq    128(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sub)
// mvv = sub(mw, mJ)
        leaq    128(%rsp), %rdi
        leaq    (%rsp), %rsi
        leaq    160(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sub)
// mZ = mul(Z, mh)
        leaq    64(%rbx), %rdi
        leaq    64(%rbx), %rsi
        leaq    64(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_mul)
// mN = dot(mr, mw, N, mJ)
        leaq    32(%rbx), %rdi
        leaq    32(%rsp), %rsi
        leaq    (%rsp), %rdx
        leaq    32(%rbx), %rcx
        leaq    160(%rsp), %r8
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_dot)
// mL = dot(mw, mvv, mR, mN)
        leaq    96(%rbx), %rdi
        leaq    (%rsp), %rsi
        leaq    128(%rsp), %rdx
        leaq    96(%rsp), %rcx
        leaq    32(%rbx), %r8
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_dot)
// mG = negsqr(mN)
        leaq    128(%rbx), %rdi
        leaq    32(%rbx), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_negsqr)
        CFI_INC_RSP(224)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_madd)

// ****************************************************************************
// Local routine: the end. Arguments: %rdi = res, %rsi = the state, %rdx = F,
// %rcx = NEGM. res := (X, Y, Z F) with Y = N / 2, negated if NEGM = -1.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_end)

Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_end:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_DEC_RSP(40)
        movq    %rdi, %rbx
        movq    %rsi, %rbp
        movq    %rdx, %r12
        movq    %rcx, %r13
// zo = mul(Z, F): res.z
        leaq    64(%rbx), %rdi
        leaq    64(%rbp), %rsi
        leaq    (%r12), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_mul)
// t = half(N)
        leaq    (%rsp), %rdi
        leaq    32(%rbp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_half)
// yo = optneg(t): res.y = -t if NEGM = -1, else t
        leaq    32(%rbx), %rdi
        movq    %r13, %rsi
        movq    %rsp, %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_optneg)
// res.x = X
        movq    (%rbp), %rax
        movq    %rax, (%rbx)
        movq    8(%rbp), %rax
        movq    %rax, 8(%rbx)
        movq    16(%rbp), %rax
        movq    %rax, 16(%rbx)
        movq    24(%rbp), %rax
        movq    %rax, 24(%rbx)
        CFI_INC_RSP(40)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_end)

// ****************************************************************************
// Local copy of bignum_montmul_p256
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_mul)

Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_mul:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        movq    %rdx, %rcx
        xorl    %r13d, %r13d
        movq    (%rcx), %rdx
        mulxq   (%rsi), %r8, %r9
        mulxq   8(%rsi), %rbx, %r10
        adcq    %rbx, %r9
        mulxq   16(%rsi), %rbx, %r11
        adcq    %rbx, %r10
        mulxq   24(%rsi), %rbx, %r12
        adcq    %rbx, %r11
        adcq    %r13, %r12
        movq    8(%rcx), %rdx
        xorl    %r14d, %r14d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcq    %r14, %r13
        xorl    %r15d, %r15d
        movq    $0x0000000100000000, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        notq    %rdx
        leaq    2(%rdx), %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %r15, %r13
        adoxq   %r15, %r14
        adcq    %r15, %r14
        movq    16(%rcx), %rdx
        xorl    %r8d, %r8d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adoxq   %r8, %r14
        mulxq   24(%rsi), %rax, %rbx
        adcq    %rax, %r13
        adcq    %rbx, %r14
        adcq    %r8, %r15
        movq    24(%rcx), %rdx
        xorl    %r9d, %r9d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        adoxq   %r9, %r15
        mulxq   24(%rsi), %rax, %rbx
        adcq    %rax, %r14
        adcq    %rbx, %r15
        adcq    %r9, %r8
        xorl    %r9d, %r9d
        movq    $0x0000000100000000, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        notq    %rdx
        leaq    2(%rdx), %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcxq   %r9, %r15
        adoxq   %r9, %r8
        adcq    %r9, %r8
        movl    $1, %ecx
        addq    %r12, %rcx
        decq    %rdx
        adcq    %r13, %rdx
        decq    %r9
        movq    %r9, %rax
        adcq    %r14, %r9
        movl    $0x00000000fffffffe, %r11d
        adcq    %r15, %r11
        adcq    %r8, %rax
        cmovcq  %rcx, %r12
        cmovcq  %rdx, %r13
        cmovcq  %r9, %r14
        cmovcq  %r11, %r15
        movq    %r12, (%rdi)
        movq    %r13, 8(%rdi)
        movq    %r14, 16(%rdi)
        movq    %r15, 24(%rdi)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_mul)

// ****************************************************************************
// Local copy of bignum_montsqr_p256
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sqr)

Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sqr:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        movq    (%rsi), %rdx
        mulxq   %rdx, %r8, %r15
        mulxq   8(%rsi), %r9, %r10
        mulxq   24(%rsi), %r11, %r12
        movq    16(%rsi), %rdx
        mulxq   24(%rsi), %r13, %r14
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        movq    24(%rsi), %rdx
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %rbp, %r13
        adoxq   %rbp, %r14
        adcq    %rbp, %r14
        xorl    %ebp, %ebp
        adcxq   %r9, %r9
        adoxq   %r15, %r9
        movq    8(%rsi), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %r10, %r10
        adoxq   %rax, %r10
        adcxq   %r11, %r11
        adoxq   %rdx, %r11
        movq    16(%rsi), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %r12, %r12
        adoxq   %rax, %r12
        adcxq   %r13, %r13
        adoxq   %rdx, %r13
        movq    24(%rsi), %rdx
        mulxq   %rdx, %rax, %r15
        adcxq   %r14, %r14
        adoxq   %rax, %r14
        adcxq   %rbp, %r15
        adoxq   %rbp, %r15
        xorl    %ebp, %ebp
        movq    $0x0000000100000000, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        movq    $0xffffffff00000001, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %rbp, %r13
        movl    %ebp, %r9d
        adoxq   %rbp, %r9
        adcxq   %rbp, %r9
        addq    %r9, %r14
        adcq    %rbp, %r15
        movl    %ebp, %r8d
        adcq    %rbp, %r8
        xorl    %ebp, %ebp
        movq    $0x0000000100000000, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movq    $0xffffffff00000001, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcxq   %rbp, %r15
        adoxq   %rbp, %r8
        adcq    %rbp, %r8
        movl    $1, %ecx
        addq    %r12, %rcx
        leaq    -1(%rdx), %rdx
        adcq    %r13, %rdx
        leaq    -1(%rbp), %rbp
        movq    %rbp, %rax
        adcq    %r14, %rbp
        movl    $0x00000000fffffffe, %r11d
        adcq    %r15, %r11
        adcq    %r8, %rax
        cmovcq  %rcx, %r12
        cmovcq  %rdx, %r13
        cmovcq  %rbp, %r14
        cmovcq  %r11, %r15
        movq    %r12, (%rdi)
        movq    %r13, 8(%rdi)
        movq    %r14, 16(%rdi)
        movq    %r15, 24(%rdi)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sqr)

// ****************************************************************************
// Local copy of bignum_add_p256
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_add)

Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_add:
        CFI_START
        xorq    %r11, %r11
        movq    (%rsi), %rax
        addq    (%rdx), %rax
        movq    8(%rsi), %rcx
        adcq    8(%rdx), %rcx
        movq    16(%rsi), %r8
        adcq    16(%rdx), %r8
        movq    24(%rsi), %r9
        adcq    24(%rdx), %r9
        adcq    %r11, %r11
        subq    $-1, %rax
        movl    $0x00000000ffffffff, %r10d
        sbbq    %r10, %rcx
        sbbq    $0, %r8
        movq    $0xffffffff00000001, %rdx
        sbbq    %rdx, %r9
        sbbq    $0, %r11
        andq    %r11, %r10
        andq    %r11, %rdx
        addq    %r11, %rax
        movq    %rax, (%rdi)
        adcq    %r10, %rcx
        movq    %rcx, 8(%rdi)
        adcq    $0, %r8
        movq    %r8, 16(%rdi)
        adcq    %rdx, %r9
        movq    %r9, 24(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_add)

// ****************************************************************************
// Local copy of bignum_sub_p256
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sub)

Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sub:
        CFI_START
        movq    (%rsi), %rax
        subq    (%rdx), %rax
        movq    8(%rsi), %rcx
        sbbq    8(%rdx), %rcx
        movq    16(%rsi), %r8
        sbbq    16(%rdx), %r8
        movq    24(%rsi), %r9
        sbbq    24(%rdx), %r9
        movl    $0x00000000ffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        addq    %r11, %rax
        movq    %rax, (%rdi)
        adcq    %r10, %rcx
        movq    %rcx, 8(%rdi)
        adcq    $0, %r8
        movq    %r8, 16(%rdi)
        adcq    %rdx, %r9
        movq    %r9, 24(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sub)

// ****************************************************************************
// Local copy of bignum_neg_p256
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_neg)

Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_neg:
        CFI_START
        movq    (%rsi), %rax
        movq    8(%rsi), %rcx
        movq    %rax, %r10
        orq     %rcx, %r10
        movq    16(%rsi), %r8
        movq    24(%rsi), %r9
        movq    %r8, %r11
        orq     %r9, %r11
        orq     %r10, %r11
        negq    %r11
        sbbq    %rdx, %rdx
        movl    $0x00000000ffffffff, %r10d
        movq    $0xffffffff00000001, %r11
        andq    %rdx, %r10
        andq    %rdx, %r11
        subq    %rax, %rdx
        movl    $0, %eax
        sbbq    %rcx, %r10
        sbbq    %r8, %rax
        sbbq    %r9, %r11
        movq    %rdx, (%rdi)
        movq    %r10, 8(%rdi)
        movq    %rax, 16(%rdi)
        movq    %r11, 24(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_neg)

// ****************************************************************************
// Local copy of bignum_half_p256
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_half)

Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_half:
        CFI_START
        movq    (%rsi), %rax
        movl    $1, %ecx
        andq    %rax, %rcx
        negq    %rcx
        movl    $0x00000000ffffffff, %edx
        xorq    %r9, %r9
        andq    %rcx, %rdx
        subq    %rdx, %r9
        xorq    %r8, %r8
        addq    %rax, %rcx
        adcq    8(%rsi), %rdx
        adcq    16(%rsi), %r8
        adcq    24(%rsi), %r9
        sbbq    %rax, %rax
        shrdq   $1, %rdx, %rcx
        movq    %rcx, (%rdi)
        shrdq   $1, %r8, %rdx
        movq    %rdx, 8(%rdi)
        shrdq   $1, %r9, %r8
        movq    %r8, 16(%rdi)
        shrdq   $1, %rax, %r9
        movq    %r9, 24(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_half)

// ****************************************************************************
// Local copy of bignum_triple_p256
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_triple)

Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_triple:
        CFI_START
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
        movl    $1, %edx
        adcxq   %rax, %rdx
        adoxq   %rax, %rdx
        addq    %rdx, %r8
        movq    $0x0000000100000000, %rax
        mulxq   %rax, %rax, %rcx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        subq    %rax, %r9
        sbbq    %rcx, %r10
        movq    $0xffffffff00000001, %rax
        mulxq   %rax, %rax, %rcx
        sbbq    %rax, %r11
        sbbq    %rcx, %rdx
        decq    %rdx
        movl    $0x00000000ffffffff, %eax
        andq    %rdx, %rax
        xorl    %ecx, %ecx
        subq    %rax, %rcx
        addq    %rdx, %r8
        movq    %r8, (%rdi)
        adcq    %rax, %r9
        movq    %r9, 8(%rdi)
        adcq    $0, %r10
        movq    %r10, 16(%rdi)
        adcq    %rcx, %r11
        movq    %r11, 24(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_triple)

// ****************************************************************************
// Local copy of bignum_optneg_p256
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_optneg)

Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_optneg:
        CFI_START
        movq    (%rdx), %rax
        orq     8(%rdx), %rax
        movq    16(%rdx), %rcx
        orq     24(%rdx), %rcx
        orq     %rcx, %rax
        negq    %rax
        sbbq    %rax, %rax
        andq    %rax, %rsi
        negq    %rsi
        sbbq    %rsi, %rsi
        notq    %rsi
        movq    $0xffffffffffffffff, %rax
        movl    $0x00000000ffffffff, %ecx
        orq     %rsi, %rcx
        movq    %rsi, %r8
        movq    $0xffffffff00000001, %r9
        orq     %rsi, %r9
        subq    (%rdx), %rax
        sbbq    8(%rdx), %rcx
        sbbq    16(%rdx), %r8
        sbbq    24(%rdx), %r9
        xorq    %rsi, %rax
        movq    %rax, (%rdi)
        xorq    %rsi, %rcx
        movq    %rcx, 8(%rdi)
        xorq    %rsi, %r8
        movq    %r8, 16(%rdi)
        xorq    %rsi, %r9
        movq    %r9, 24(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_optneg)

// ****************************************************************************
// Local routine dot:
// z = (a * b + c * d) / 2^256 mod p_256 (%rdi = z, %rsi = a, %rdx = b,
// %rcx = c, %r8 = d; inputs < 2^256): the rows of a * b, stored, the rows
// of c * d with it added (9 words), one Montgomery reduction.
// The reduction: two waves of two words (q * p_256 for the low
// words q, by multiplications by 2^32 and 0xffffffff00000001),
// then the top word t times 2^256 - p_256 added (not for negsqr)
// and p_256 subtracted if the result is not below it.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_dot)

Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_dot:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(88)
        movq    %rdi, 64(%rsp)
        movq    %rcx, 72(%rsp)
        movq    %r8, 80(%rsp)
        movq    %rdx, %rcx
        movq    (%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %r8, %r9
        mulxq   8(%rsi), %rbx, %r10
        adcq    %rbx, %r9
        mulxq   16(%rsi), %rbx, %r11
        adcq    %rbx, %r10
        mulxq   24(%rsi), %rbx, %r12
        adcq    %rbx, %r11
        adcq    %rbp, %r12
        movq    8(%rcx), %rdx
        xorl    %r13d, %r13d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcq    %rbp, %r13
        movq    16(%rcx), %rdx
        xorl    %r14d, %r14d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        adcq    %rbp, %r14
        movq    24(%rcx), %rdx
        xorl    %r15d, %r15d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcq    %rbp, %r15
        movq    %r8, (%rsp)
        movq    %r9, 8(%rsp)
        movq    %r10, 16(%rsp)
        movq    %r11, 24(%rsp)
        movq    %r12, 32(%rsp)
        movq    %r13, 40(%rsp)
        movq    %r14, 48(%rsp)
        movq    %r15, 56(%rsp)
        movq    72(%rsp), %rsi
        movq    80(%rsp), %rcx
        movq    (%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %r8, %r9
        mulxq   8(%rsi), %rbx, %r10
        adcq    %rbx, %r9
        mulxq   16(%rsi), %rbx, %r11
        adcq    %rbx, %r10
        mulxq   24(%rsi), %rbx, %r12
        adcq    %rbx, %r11
        adcq    %rbp, %r12
        movq    8(%rcx), %rdx
        xorl    %r13d, %r13d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcq    %rbp, %r13
        movq    16(%rcx), %rdx
        xorl    %r14d, %r14d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        adcq    %rbp, %r14
        movq    24(%rcx), %rdx
        xorl    %r15d, %r15d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcq    %rbp, %r15
        movl    $0, %edi
        addq    (%rsp), %r8
        adcq    8(%rsp), %r9
        adcq    16(%rsp), %r10
        adcq    24(%rsp), %r11
        adcq    32(%rsp), %r12
        adcq    40(%rsp), %r13
        adcq    48(%rsp), %r14
        adcq    56(%rsp), %r15
        adcq    $0, %rdi
        xorl    %ebp, %ebp
        movq    $0x0000000100000000, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        movq    $0xffffffff00000001, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %rbp, %r13
        adoxq   %rbp, %r14
        adcxq   %rbp, %r14
        adoxq   %rbp, %r15
        adcxq   %rbp, %r15
        adoxq   %rbp, %rdi
        adcxq   %rbp, %rdi
        xorl    %ebp, %ebp
        movq    $0x0000000100000000, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movq    $0xffffffff00000001, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcxq   %rbp, %r15
        adoxq   %rbp, %rdi
        adcxq   %rbp, %rdi
        movq    %rdi, %rax
        shlq    $32, %rax
        movq    %rax, %rbx
        negq    %rbx
        movq    %rdi, %rcx
        negq    %rcx
        sbbq    %rcx, %rcx
        subq    %rdi, %rax
        addq    %rcx, %rax
        addq    %rdi, %r12
        adcq    %rbx, %r13
        adcq    %rcx, %r14
        adcq    %rax, %r15
        movl    $0, %edi
        adcq    %rdi, %rdi
        movl    $1, %eax
        addq    %r12, %rax
        movq    $0xffffffff00000000, %rbx
        adcq    %r13, %rbx
        movq    $-1, %rcx
        adcq    %r14, %rcx
        movl    $0xfffffffe, %edx
        adcq    %r15, %rdx
        adcq    $-1, %rdi
        cmovcq  %rax, %r12
        cmovcq  %rbx, %r13
        cmovcq  %rcx, %r14
        cmovcq  %rdx, %r15
        movq    64(%rsp), %rsi
        movq    %r12, (%rsi)
        movq    %r13, 8(%rsi)
        movq    %r14, 16(%rsi)
        movq    %r15, 24(%rsi)
        CFI_INC_RSP(88)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_dot)

// ****************************************************************************
// Local routine dotsq:
// z = (a * b + c^2) / 2^256 mod p_256 (%rdi = z, %rsi = a, %rdx = b,
// %rcx = c; inputs < 2^256): the rows of a * b, stored, the square of c
// with it added (9 words), one Montgomery reduction.
// The reduction: two waves of two words (q * p_256 for the low
// words q, by multiplications by 2^32 and 0xffffffff00000001),
// then the top word t times 2^256 - p_256 added (not for negsqr)
// and p_256 subtracted if the result is not below it.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_dotsq)

Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_dotsq:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(88)
        movq    %rdi, 64(%rsp)
        movq    %rcx, 72(%rsp)
        movq    %rdx, %rcx
        movq    (%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %r8, %r9
        mulxq   8(%rsi), %rbx, %r10
        adcq    %rbx, %r9
        mulxq   16(%rsi), %rbx, %r11
        adcq    %rbx, %r10
        mulxq   24(%rsi), %rbx, %r12
        adcq    %rbx, %r11
        adcq    %rbp, %r12
        movq    8(%rcx), %rdx
        xorl    %r13d, %r13d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcq    %rbp, %r13
        movq    16(%rcx), %rdx
        xorl    %r14d, %r14d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        adcq    %rbp, %r14
        movq    24(%rcx), %rdx
        xorl    %r15d, %r15d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcq    %rbp, %r15
        movq    %r8, (%rsp)
        movq    %r9, 8(%rsp)
        movq    %r10, 16(%rsp)
        movq    %r11, 24(%rsp)
        movq    %r12, 32(%rsp)
        movq    %r13, 40(%rsp)
        movq    %r14, 48(%rsp)
        movq    %r15, 56(%rsp)
        movq    72(%rsp), %rsi
        movq    (%rsi), %rdx
        mulxq   8(%rsi), %r9, %r10
        mulxq   24(%rsi), %r11, %r12
        movq    16(%rsi), %rdx
        mulxq   24(%rsi), %r13, %r14
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        movq    24(%rsi), %rdx
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %rbp, %r13
        adoxq   %rbp, %r14
        adcxq   %rbp, %r14
        xorl    %r15d, %r15d
        movq    (%rsi), %rdx
        mulxq   %rdx, %r8, %rbx
        adcxq   %r9, %r9
        adoxq   %rbx, %r9
        movq    8(%rsi), %rdx
        mulxq   %rdx, %rax, %rbx
        adcxq   %r10, %r10
        adoxq   %rax, %r10
        adcxq   %r11, %r11
        adoxq   %rbx, %r11
        movq    16(%rsi), %rdx
        mulxq   %rdx, %rax, %rbx
        adcxq   %r12, %r12
        adoxq   %rax, %r12
        adcxq   %r13, %r13
        adoxq   %rbx, %r13
        movq    24(%rsi), %rdx
        mulxq   %rdx, %rax, %rbx
        adcxq   %r14, %r14
        adoxq   %rax, %r14
        adcxq   %rbp, %r15
        adoxq   %rbx, %r15
        movl    $0, %edi
        addq    (%rsp), %r8
        adcq    8(%rsp), %r9
        adcq    16(%rsp), %r10
        adcq    24(%rsp), %r11
        adcq    32(%rsp), %r12
        adcq    40(%rsp), %r13
        adcq    48(%rsp), %r14
        adcq    56(%rsp), %r15
        adcq    $0, %rdi
        xorl    %ebp, %ebp
        movq    $0x0000000100000000, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        movq    $0xffffffff00000001, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %rbp, %r13
        adoxq   %rbp, %r14
        adcxq   %rbp, %r14
        adoxq   %rbp, %r15
        adcxq   %rbp, %r15
        adoxq   %rbp, %rdi
        adcxq   %rbp, %rdi
        xorl    %ebp, %ebp
        movq    $0x0000000100000000, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movq    $0xffffffff00000001, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcxq   %rbp, %r15
        adoxq   %rbp, %rdi
        adcxq   %rbp, %rdi
        movq    %rdi, %rax
        shlq    $32, %rax
        movq    %rax, %rbx
        negq    %rbx
        movq    %rdi, %rcx
        negq    %rcx
        sbbq    %rcx, %rcx
        subq    %rdi, %rax
        addq    %rcx, %rax
        addq    %rdi, %r12
        adcq    %rbx, %r13
        adcq    %rcx, %r14
        adcq    %rax, %r15
        movl    $0, %edi
        adcq    %rdi, %rdi
        movl    $1, %eax
        addq    %r12, %rax
        movq    $0xffffffff00000000, %rbx
        adcq    %r13, %rbx
        movq    $-1, %rcx
        adcq    %r14, %rcx
        movl    $0xfffffffe, %edx
        adcq    %r15, %rdx
        adcq    $-1, %rdi
        cmovcq  %rax, %r12
        cmovcq  %rbx, %r13
        cmovcq  %rcx, %r14
        cmovcq  %rdx, %r15
        movq    64(%rsp), %rsi
        movq    %r12, (%rsi)
        movq    %r13, 8(%rsi)
        movq    %r14, 16(%rsi)
        movq    %r15, 24(%rsi)
        CFI_INC_RSP(88)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_dotsq)

// ****************************************************************************
// Local routine sqr2dot:
// z = (a^2 + 2 * b * c) / 2^256 mod p_256 (%rdi = z, %rsi = a, %rdx = b,
// %rcx = c; inputs < 2^256): the square of a, stored, twice the rows of
// b * c with it added (9 words), one Montgomery reduction.
// The reduction: two waves of two words (q * p_256 for the low
// words q, by multiplications by 2^32 and 0xffffffff00000001),
// then the top word t times 2^256 - p_256 added (not for negsqr)
// and p_256 subtracted if the result is not below it.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sqr2dot)

Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sqr2dot:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(72)
        movq    %rdi, 64(%rsp)
        movq    %rdx, %rdi
        movq    (%rsi), %rdx
        mulxq   8(%rsi), %r9, %r10
        mulxq   24(%rsi), %r11, %r12
        movq    16(%rsi), %rdx
        mulxq   24(%rsi), %r13, %r14
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        movq    24(%rsi), %rdx
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %rbp, %r13
        adoxq   %rbp, %r14
        adcxq   %rbp, %r14
        xorl    %r15d, %r15d
        movq    (%rsi), %rdx
        mulxq   %rdx, %r8, %rbx
        adcxq   %r9, %r9
        adoxq   %rbx, %r9
        movq    8(%rsi), %rdx
        mulxq   %rdx, %rax, %rbx
        adcxq   %r10, %r10
        adoxq   %rax, %r10
        adcxq   %r11, %r11
        adoxq   %rbx, %r11
        movq    16(%rsi), %rdx
        mulxq   %rdx, %rax, %rbx
        adcxq   %r12, %r12
        adoxq   %rax, %r12
        adcxq   %r13, %r13
        adoxq   %rbx, %r13
        movq    24(%rsi), %rdx
        mulxq   %rdx, %rax, %rbx
        adcxq   %r14, %r14
        adoxq   %rax, %r14
        adcxq   %rbp, %r15
        adoxq   %rbx, %r15
        movq    %r8, (%rsp)
        movq    %r9, 8(%rsp)
        movq    %r10, 16(%rsp)
        movq    %r11, 24(%rsp)
        movq    %r12, 32(%rsp)
        movq    %r13, 40(%rsp)
        movq    %r14, 48(%rsp)
        movq    %r15, 56(%rsp)
        movq    %rdi, %rsi
        movq    (%rcx), %rdx
        xorl    %ebp, %ebp
        mulxq   (%rsi), %r8, %r9
        mulxq   8(%rsi), %rbx, %r10
        adcq    %rbx, %r9
        mulxq   16(%rsi), %rbx, %r11
        adcq    %rbx, %r10
        mulxq   24(%rsi), %rbx, %r12
        adcq    %rbx, %r11
        adcq    %rbp, %r12
        movq    8(%rcx), %rdx
        xorl    %r13d, %r13d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcq    %rbp, %r13
        movq    16(%rcx), %rdx
        xorl    %r14d, %r14d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        adcq    %rbp, %r14
        movq    24(%rcx), %rdx
        xorl    %r15d, %r15d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   16(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   24(%rsi), %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcq    %rbp, %r15
        xorl    %edi, %edi
        addq    %r8, %r8
        adcq    %r9, %r9
        adcq    %r10, %r10
        adcq    %r11, %r11
        adcq    %r12, %r12
        adcq    %r13, %r13
        adcq    %r14, %r14
        adcq    %r15, %r15
        adcq    %rdi, %rdi
        addq    (%rsp), %r8
        adcq    8(%rsp), %r9
        adcq    16(%rsp), %r10
        adcq    24(%rsp), %r11
        adcq    32(%rsp), %r12
        adcq    40(%rsp), %r13
        adcq    48(%rsp), %r14
        adcq    56(%rsp), %r15
        adcq    $0, %rdi
        xorl    %ebp, %ebp
        movq    $0x0000000100000000, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        movq    $0xffffffff00000001, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %rbp, %r13
        adoxq   %rbp, %r14
        adcxq   %rbp, %r14
        adoxq   %rbp, %r15
        adcxq   %rbp, %r15
        adoxq   %rbp, %rdi
        adcxq   %rbp, %rdi
        xorl    %ebp, %ebp
        movq    $0x0000000100000000, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movq    $0xffffffff00000001, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcxq   %rbp, %r15
        adoxq   %rbp, %rdi
        adcxq   %rbp, %rdi
        movq    %rdi, %rax
        shlq    $32, %rax
        movq    %rax, %rbx
        negq    %rbx
        movq    %rdi, %rcx
        negq    %rcx
        sbbq    %rcx, %rcx
        subq    %rdi, %rax
        addq    %rcx, %rax
        addq    %rdi, %r12
        adcq    %rbx, %r13
        adcq    %rcx, %r14
        adcq    %rax, %r15
        movl    $0, %edi
        adcq    %rdi, %rdi
        movl    $1, %eax
        addq    %r12, %rax
        movq    $0xffffffff00000000, %rbx
        adcq    %r13, %rbx
        movq    $-1, %rcx
        adcq    %r14, %rcx
        movl    $0xfffffffe, %edx
        adcq    %r15, %rdx
        adcq    $-1, %rdi
        cmovcq  %rax, %r12
        cmovcq  %rbx, %r13
        cmovcq  %rcx, %r14
        cmovcq  %rdx, %r15
        movq    64(%rsp), %rsi
        movq    %r12, (%rsi)
        movq    %r13, 8(%rsi)
        movq    %r14, 16(%rsi)
        movq    %r15, 24(%rsi)
        CFI_INC_RSP(72)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sqr2dot)

// ****************************************************************************
// Local routine sqrplus:
// z = (a^2 / 2^256 + 2 * s) mod p_256 (%rdi = z, %rsi = a, %rdx = s;
// inputs < 2^256): the square of a with 2 * s added to its upper four
// words (9 words), one Montgomery reduction.
// The reduction: two waves of two words (q * p_256 for the low
// words q, by multiplications by 2^32 and 0xffffffff00000001),
// then the top word t times 2^256 - p_256 added (not for negsqr)
// and p_256 subtracted if the result is not below it.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sqrplus)

Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sqrplus:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        movq    %rdx, %rcx
        movq    (%rsi), %rdx
        mulxq   8(%rsi), %r9, %r10
        mulxq   24(%rsi), %r11, %r12
        movq    16(%rsi), %rdx
        mulxq   24(%rsi), %r13, %r14
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        movq    24(%rsi), %rdx
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %rbp, %r13
        adoxq   %rbp, %r14
        adcxq   %rbp, %r14
        xorl    %r15d, %r15d
        movq    (%rsi), %rdx
        mulxq   %rdx, %r8, %rbx
        adcxq   %r9, %r9
        adoxq   %rbx, %r9
        movq    8(%rsi), %rdx
        mulxq   %rdx, %rax, %rbx
        adcxq   %r10, %r10
        adoxq   %rax, %r10
        adcxq   %r11, %r11
        adoxq   %rbx, %r11
        movq    16(%rsi), %rdx
        mulxq   %rdx, %rax, %rbx
        adcxq   %r12, %r12
        adoxq   %rax, %r12
        adcxq   %r13, %r13
        adoxq   %rbx, %r13
        movq    24(%rsi), %rdx
        mulxq   %rdx, %rax, %rbx
        adcxq   %r14, %r14
        adoxq   %rax, %r14
        adcxq   %rbp, %r15
        adoxq   %rbx, %r15
        xorl    %esi, %esi
        addq    (%rcx), %r12
        adcq    8(%rcx), %r13
        adcq    16(%rcx), %r14
        adcq    24(%rcx), %r15
        adcq    $0, %rsi
        addq    (%rcx), %r12
        adcq    8(%rcx), %r13
        adcq    16(%rcx), %r14
        adcq    24(%rcx), %r15
        adcq    $0, %rsi
        xorl    %ebp, %ebp
        movq    $0x0000000100000000, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        movq    $0xffffffff00000001, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %rbp, %r13
        adoxq   %rbp, %r14
        adcxq   %rbp, %r14
        adoxq   %rbp, %r15
        adcxq   %rbp, %r15
        adoxq   %rbp, %rsi
        adcxq   %rbp, %rsi
        xorl    %ebp, %ebp
        movq    $0x0000000100000000, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movq    $0xffffffff00000001, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcxq   %rbp, %r15
        adoxq   %rbp, %rsi
        adcxq   %rbp, %rsi
        movq    %rsi, %rax
        shlq    $32, %rax
        movq    %rax, %rbx
        negq    %rbx
        movq    %rsi, %rcx
        negq    %rcx
        sbbq    %rcx, %rcx
        subq    %rsi, %rax
        addq    %rcx, %rax
        addq    %rsi, %r12
        adcq    %rbx, %r13
        adcq    %rcx, %r14
        adcq    %rax, %r15
        movl    $0, %esi
        adcq    %rsi, %rsi
        movl    $1, %eax
        addq    %r12, %rax
        movq    $0xffffffff00000000, %rbx
        adcq    %r13, %rbx
        movq    $-1, %rcx
        adcq    %r14, %rcx
        movl    $0xfffffffe, %edx
        adcq    %r15, %rdx
        adcq    $-1, %rsi
        cmovcq  %rax, %r12
        cmovcq  %rbx, %r13
        cmovcq  %rcx, %r14
        cmovcq  %rdx, %r15
        movq    %r12, (%rdi)
        movq    %r13, 8(%rdi)
        movq    %r14, 16(%rdi)
        movq    %r15, 24(%rdi)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_sqrplus)

// ****************************************************************************
// Local routine negsqr:
// z = p_256 - (a^2 / 2^256 mod p_256), in (0, p_256] (%rdi = z,
// %rsi = a; a < p_256): the square of a and the Montgomery reduction,
// then the negation.
// The reduction: two waves of two words (q * p_256 for the low
// words q, by multiplications by 2^32 and 0xffffffff00000001),
// then the top word t times 2^256 - p_256 added (not for negsqr)
// and p_256 subtracted if the result is not below it.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_negsqr)

Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_negsqr:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        movq    (%rsi), %rdx
        mulxq   8(%rsi), %r9, %r10
        mulxq   24(%rsi), %r11, %r12
        movq    16(%rsi), %rdx
        mulxq   24(%rsi), %r13, %r14
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        movq    24(%rsi), %rdx
        mulxq   8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %rbp, %r13
        adoxq   %rbp, %r14
        adcxq   %rbp, %r14
        xorl    %r15d, %r15d
        movq    (%rsi), %rdx
        mulxq   %rdx, %r8, %rbx
        adcxq   %r9, %r9
        adoxq   %rbx, %r9
        movq    8(%rsi), %rdx
        mulxq   %rdx, %rax, %rbx
        adcxq   %r10, %r10
        adoxq   %rax, %r10
        adcxq   %r11, %r11
        adoxq   %rbx, %r11
        movq    16(%rsi), %rdx
        mulxq   %rdx, %rax, %rbx
        adcxq   %r12, %r12
        adoxq   %rax, %r12
        adcxq   %r13, %r13
        adoxq   %rbx, %r13
        movq    24(%rsi), %rdx
        mulxq   %rdx, %rax, %rbx
        adcxq   %r14, %r14
        adoxq   %rax, %r14
        adcxq   %rbp, %r15
        adoxq   %rbx, %r15
        xorl    %esi, %esi
        xorl    %ebp, %ebp
        movq    $0x0000000100000000, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        movq    $0xffffffff00000001, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %rbp, %r13
        adoxq   %rbp, %r14
        adcxq   %rbp, %r14
        adoxq   %rbp, %r15
        adcxq   %rbp, %r15
        adoxq   %rbp, %rsi
        adcxq   %rbp, %rsi
        xorl    %ebp, %ebp
        movq    $0x0000000100000000, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movq    $0xffffffff00000001, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcxq   %rbp, %r15
        adoxq   %rbp, %rsi
        adcxq   %rbp, %rsi
        movl    $1, %eax
        addq    %r12, %rax
        movq    $0xffffffff00000000, %rbx
        adcq    %r13, %rbx
        movq    $-1, %rcx
        adcq    %r14, %rcx
        movl    $0xfffffffe, %edx
        adcq    %r15, %rdx
        adcq    $-1, %rsi
        cmovcq  %rax, %r12
        cmovcq  %rbx, %r13
        cmovcq  %rcx, %r14
        cmovcq  %rdx, %r15
        movq    $-1, %rax
        movl    $0xffffffff, %ebx
        xorl    %ecx, %ecx
        movq    $0xffffffff00000001, %rdx
        subq    %r12, %rax
        sbbq    %r13, %rbx
        sbbq    %r14, %rcx
        sbbq    %r15, %rdx
        movq    %rax, (%rdi)
        movq    %rbx, 8(%rdi)
        movq    %rcx, 16(%rdi)
        movq    %rdx, 24(%rdi)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_negsqr)

// ****************************************************************************
// Local routine lazyadd:
// z = a + b if that is below 2^256, else a + b - p_256 (%rdi = z,
// %rsi = a, %rdx = b; a <= p_256 and b < 2^256), so z < 2^256 and
// z == a + b.
// ****************************************************************************

        .balign 64

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_lazyadd)

Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_lazyadd:
        CFI_START
        movq    (%rsi), %rax
        movq    8(%rsi), %rcx
        movq    16(%rsi), %r8
        movq    24(%rsi), %r9
        addq    (%rdx), %rax
        adcq    8(%rdx), %rcx
        adcq    16(%rdx), %r8
        adcq    24(%rdx), %r9
        sbbq    %rdx, %rdx
        movq    %rdx, %r10
        andl    $1, %r10d
        movq    $0xffffffff00000000, %r11
        andq    %rdx, %r11
        movl    $0xfffffffe, %esi
        andq    %rdx, %rsi
        addq    %r10, %rax
        adcq    %r11, %rcx
        adcq    %rdx, %r8
        adcq    %rsi, %r9
        movq    %rax, (%rdi)
        movq    %rcx, 8(%rdi)
        movq    %r8, 16(%rdi)
        movq    %r9, 24(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_jsm_lazyadd)

// ----------------------------------------------------------------------------
// The fallback: a byte-identical copy of the standard ABI code of the previous
// version of this function, up to the address of its table, which is the
// first 4096 bytes (G, 3G, ..., 127G) of the table of this function. It is
// entered by a jump with the original arguments and returns to the caller.
// It starts at 4 mod 64, the alignment of the previous code after its
// ENDBR64.
// ----------------------------------------------------------------------------

        .balign 64, 0x90
        .skip   4, 0x90

// Size of individual field elements and points

#define NUMSIZE 32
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
#define TMP 96
#define TABENT 192
#define ZZ2 256
#define ZZ3 288

#define ACC_C (8+ACC)
#define TMP_C (8+TMP)
#define TABENT_C (8+TABENT)
#define ZZ2_C (8+ZZ2)
#define ZZ3_C (8+ZZ3)

// The Jacobian table of P, 3 * P, ..., 15 * P, the same points in affine form,
// and the temporaries used for the conversion to affine form: the prefix
// products of the z coordinates, the running inverse and the inverse of the
// current z coordinate together with its square and cube.

#define JTAB 320
#define ATAB 1088
#define PRODZ 1600
#define INVP 1824
#define INVZ 1856
#define INVZ2 1888
#define INVZ3 1920

// Copies of the scalars, zero-extended to 5 words, and their wNAF digits
// (one signed byte per digit, 257 digits each)

#define SCALARQ 1952
#define SCALARG 1992
#define DIGQ 2032
#define DIGG 2289

#define NSPACE 2560

Lp256_montjscalarmuldouble_VARIABLE_TIME_fb:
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
        leaq    S2N_BN_SYMBOL(p256_montjscalarmuldouble_VARIABLE_TIME_table)(%rip), gtab

// Copy bscalar to "scalarg", zero-extended to 5 words, and zero the top
// word of "scalarq"

        movq    (%rcx), %rax
        movq    %rax, SCALARG(%rsp)
        movq    8(%rcx), %rax
        movq    %rax, SCALARG+8(%rsp)
        movq    16(%rcx), %rax
        movq    %rax, SCALARG+16(%rsp)
        movq    24(%rcx), %rax
        movq    %rax, SCALARG+24(%rsp)
        xorl    %eax, %eax
        movq    %rax, SCALARG+32(%rsp)
        movq    %rax, SCALARQ+32(%rsp)

// Test whether the input point is the point at infinity (z = 0). In that
// case replace the point by G and the scalar by 0: this gives the same
// result, and the point used for the table then always has order n_256.
// In the following, ZF is set iff the point is at infinity, and then %rax
// is zero.

        movq    64(%rdx), %rax
        orq     72(%rdx), %rax
        orq     80(%rdx), %rax
        orq     88(%rdx), %rax

// Copy the scalar, or 0, to the low 4 words of "scalarq"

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

// Set the first Jacobian table entry to the point, or to G with z = 1 in
// Montgomery form (2^256 mod p_256)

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
        movq    $0x0000000000000001, %r9
        cmovzq  %r9, %r8
        movq    %r8, JTAB+64(%rsp)
        movq    72(%rdx), %r8
        movq    $0xffffffff00000000, %r9
        cmovzq  %r9, %r8
        movq    %r8, JTAB+72(%rsp)
        movq    80(%rdx), %r8
        movq    $0xffffffffffffffff, %r9
        cmovzq  %r9, %r8
        movq    %r8, JTAB+80(%rsp)
        movq    88(%rdx), %r8
        movq    $0x00000000fffffffe, %r9
        cmovzq  %r9, %r8
        movq    %r8, JTAB+88(%rsp)

// Recode the scalars in wNAF form, width 5 for scalar and 8 for bscalar

        leaq    DIGQ(%rsp), %rdi
        leaq    SCALARQ(%rsp), %rsi
        movl    $5, %edx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_recode)

        leaq    DIGG(%rsp), %rdi
        leaq    SCALARG(%rsp), %rsi
        movl    $8, %edx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_recode)

// Compute the odd multiples P, 3 * P, ..., 15 * P in Jacobian form as
// successive sums with 2 * P, which is put in "tmp". Since P has order
// n_256, none of these additions is exceptional.

        leaq    TMP(%rsp), %rdi
        leaq    JTAB(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_p256_montjdouble)

        leaq    JTAB+JACSIZE*1(%rsp), %rdi
        leaq    JTAB(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_p256_montjadd)

        leaq    JTAB+JACSIZE*2(%rsp), %rdi
        leaq    JTAB+JACSIZE*1(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_p256_montjadd)

        leaq    JTAB+JACSIZE*3(%rsp), %rdi
        leaq    JTAB+JACSIZE*2(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_p256_montjadd)

        leaq    JTAB+JACSIZE*4(%rsp), %rdi
        leaq    JTAB+JACSIZE*3(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_p256_montjadd)

        leaq    JTAB+JACSIZE*5(%rsp), %rdi
        leaq    JTAB+JACSIZE*4(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_p256_montjadd)

        leaq    JTAB+JACSIZE*6(%rsp), %rdi
        leaq    JTAB+JACSIZE*5(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_p256_montjadd)

        leaq    JTAB+JACSIZE*7(%rsp), %rdi
        leaq    JTAB+JACSIZE*6(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_p256_montjadd)

// Convert the table entries to affine form in "atab" with a single modular
// inversion (Montgomery's simultaneous inversion trick). All of them are
// finite, so all their z coordinates are nonzero. First compute the prefix
// products z_0 * ... * z_k for k = 1, ..., 7 (Montgomery multiplications).

        leaq    PRODZ(%rsp), %rdi
        leaq    JTAB+2*NUMSIZE(%rsp), %rsi
        leaq    JTAB+JACSIZE*1+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    PRODZ+NUMSIZE*1(%rsp), %rdi
        leaq    PRODZ(%rsp), %rsi
        leaq    JTAB+JACSIZE*2+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    PRODZ+NUMSIZE*2(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*1(%rsp), %rsi
        leaq    JTAB+JACSIZE*3+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    PRODZ+NUMSIZE*3(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*2(%rsp), %rsi
        leaq    JTAB+JACSIZE*4+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    PRODZ+NUMSIZE*4(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*3(%rsp), %rsi
        leaq    JTAB+JACSIZE*5+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    PRODZ+NUMSIZE*5(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*4(%rsp), %rsi
        leaq    JTAB+JACSIZE*6+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    PRODZ+NUMSIZE*6(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*5(%rsp), %rsi
        leaq    JTAB+JACSIZE*7+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

// Invert the full product

        leaq    INVP(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*6(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montinv_p256)

// Now for k = 7, ..., 1 get the inverse of z_k as invp * (z_0 * ... * z_{k-1})
// and update invp := invp * z_k, the inverse of z_0 * ... * z_{k-1}. Use the
// inverse of z_k to convert entry k, x := x / z_k^2 and y := y / z_k^3,
// and finally convert entry 0 the same way using invp = 1 / z_0.

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*5(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*7+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

// Convert entry 7

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    ATAB+AFFSIZE*7(%rsp), %rdi
        leaq    JTAB+JACSIZE*7(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    ATAB+AFFSIZE*7+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*7+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*4(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*6+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

// Convert entry 6

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    ATAB+AFFSIZE*6(%rsp), %rdi
        leaq    JTAB+JACSIZE*6(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    ATAB+AFFSIZE*6+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*6+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*3(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*5+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

// Convert entry 5

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    ATAB+AFFSIZE*5(%rsp), %rdi
        leaq    JTAB+JACSIZE*5(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    ATAB+AFFSIZE*5+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*5+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*2(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*4+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

// Convert entry 4

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    ATAB+AFFSIZE*4(%rsp), %rdi
        leaq    JTAB+JACSIZE*4(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    ATAB+AFFSIZE*4+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*4+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*1(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*3+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

// Convert entry 3

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    ATAB+AFFSIZE*3(%rsp), %rdi
        leaq    JTAB+JACSIZE*3(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    ATAB+AFFSIZE*3+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*3+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*2+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

// Convert entry 2

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    ATAB+AFFSIZE*2(%rsp), %rdi
        leaq    JTAB+JACSIZE*2(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    ATAB+AFFSIZE*2+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*2+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*1+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

// Convert entry 1

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    ATAB+AFFSIZE*1(%rsp), %rdi
        leaq    JTAB+JACSIZE*1(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    ATAB+AFFSIZE*1+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*1+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

// Convert entry 0

        leaq    INVZ2(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    INVP(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVP(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    ATAB(%rsp), %rdi
        leaq    JTAB(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    ATAB+NUMSIZE(%rsp), %rdi
        leaq    JTAB+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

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

// Main loop over the digit positions from the top, j = 256, ..., 0: double
// the accumulator, then add the signed table entries for the two digits
// at position j (if they are nonzero) with checked mixed additions. The
// digit bytes are loaded zero-extended and then sign-extended arithmetically.

        leaq    DIGQ(%rsp), digq
        leaq    DIGG(%rsp), digg
        movl    $256, %ebp

Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_mainloop:
        leaq    ACC(%rsp), %rdi
        leaq    ACC(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_p256_montjdouble)

        movzbl (digq,j), %esi
        testl   %esi, %esi
        jz      Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_skipq
        xorl    $0x80, %esi
        subq    $0x80, %rsi
        leaq    ATAB(%rsp), %rdi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_addchk)
Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_skipq:

        movzbl (digg,j), %esi
        testl   %esi, %esi
        jz      Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_skipg
        xorl    $0x80, %esi
        subq    $0x80, %rsi
        movq    gtab, %rdi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_addchk)
Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_skipg:

        subq    $1, j
        jnc     Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_mainloop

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
// Local subroutine: wNAF recoding of a scalar k < 2^256. RDI points at the
// output, 257 signed bytes d_0, ..., d_256; RSI at k as 5 words, the top one
// zero; RDX is the width w (2 <= w <= 8). The digits are each zero or odd
// with |d_i| < 2^(w-1), and k = sum_i d_i * 2^i. A window "win" of bits of
// the remaining number (between 0 and 2^w) is kept: if it is odd the digit
// is its signed residue mod 2^w and the window becomes 0 or 2^w, otherwise
// the digit is 0; then it is halved and the next bit of k added at the top.
// Registers: %r8 = w, %r9 = 0, %r10 = 2^(w-1), %r11 = i, %rax = win.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_recode)

Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_recode:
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
Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_recode_loop:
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
        cmpq    $257, %r11
        jnz     Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_recode_loop
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_recode)

// ----------------------------------------------------------------------------
// Local subroutine: checked mixed addition acc := acc + T or acc - T, where
// RDI points at an affine table whose entry i (at RDI + 64 * i) is (2 * i + 1)
// times some point, RSI is a nonzero odd digit d, and T is the entry
// (|d| - 1) / 2, subtracted if d < 0. All cases are handled (in variable
// time): the mixed addition gives z = 0 exactly when acc = T or acc = -T,
// and those two cases are distinguished by comparing the y coordinates.
// Only %rax, %rcx, %rdx, %rsi, %rdi and %r8 are modified here; the local
// subroutines called preserve %rbx, %rbp and %r12-r15.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_addchk)

Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_addchk:
        CFI_START

// Point at the table entry, RDI + 64 * (|d| >> 1)

        movq    %rsi, %rax
        negq    %rax
        cmovs   %rsi, %rax
        shrq    $1, %rax
        shlq    $6, %rax
        addq    %rax, %rdi

// Copy it to "tabent", with y replaced by p_256 - y if d < 0

        movq    (%rdi), %rax
        movq    %rax, TABENT_C(%rsp)
        movq    8(%rdi), %rax
        movq    %rax, TABENT_C+8(%rsp)
        movq    16(%rdi), %rax
        movq    %rax, TABENT_C+16(%rsp)
        movq    24(%rdi), %rax
        movq    %rax, TABENT_C+24(%rsp)
        movq    $0xffffffffffffffff, %rax
        subq    32(%rdi), %rax
        movq    $0x00000000ffffffff, %rcx
        sbbq    40(%rdi), %rcx
        movq    $0x0000000000000000, %rdx
        sbbq    48(%rdi), %rdx
        movq    $0xffffffff00000001, %r8
        sbbq    56(%rdi), %r8
        testq   %rsi, %rsi
        cmovns  32(%rdi), %rax
        cmovns  40(%rdi), %rcx
        cmovns  48(%rdi), %rdx
        cmovns  56(%rdi), %r8
        movq    %rax, TABENT_C+32(%rsp)
        movq    %rcx, TABENT_C+40(%rsp)
        movq    %rdx, TABENT_C+48(%rsp)
        movq    %r8, TABENT_C+56(%rsp)

// Mixed addition tmp := acc + tabent

        leaq    TMP_C(%rsp), %rdi
        leaq    ACC_C(%rsp), %rsi
        leaq    TABENT_C(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_p256_montjmixadd)

// If its z coordinate is nonzero, it is the sum: copy it to acc

        movq    TMP_C+64(%rsp), %rax
        orq     TMP_C+72(%rsp), %rax
        orq     TMP_C+80(%rsp), %rax
        orq     TMP_C+88(%rsp), %rax
        jnz     Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_addchk_copy

// Otherwise acc = T or acc = -T. If y(acc) = y(T) * z(acc)^3 then acc = T
// and the sum is 2 * acc, computed in place. Otherwise acc = -T and the sum
// is the point at infinity, which "tmp" already represents (z = 0).

        leaq    ZZ2_C(%rsp), %rdi
        leaq    ACC_C+64(%rsp), %rsi
        leaq    ACC_C+64(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    ZZ3_C(%rsp), %rdi
        leaq    ZZ2_C(%rsp), %rsi
        leaq    ACC_C+64(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        leaq    ZZ2_C(%rsp), %rdi
        leaq    TABENT_C+32(%rsp), %rsi
        leaq    ZZ3_C(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

        movq    ZZ2_C(%rsp), %rax
        xorq    ACC_C+32(%rsp), %rax
        movq    ZZ2_C+8(%rsp), %rcx
        xorq    ACC_C+40(%rsp), %rcx
        movq    ZZ2_C+16(%rsp), %rdx
        xorq    ACC_C+48(%rsp), %rdx
        movq    ZZ2_C+24(%rsp), %r8
        xorq    ACC_C+56(%rsp), %r8
        orq     %rcx, %rax
        orq     %r8, %rdx
        orq     %rdx, %rax
        jnz     Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_addchk_copy

        leaq    ACC_C(%rsp), %rdi
        leaq    ACC_C(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_p256_montjdouble)
        jmp     Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_addchk_end

Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_addchk_copy:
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

Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_addchk_end:
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_addchk)

// Local copies of subroutines. The point operations p256_montjadd and
// p256_montjmixadd are the library code with each field multiplication and
// squaring (also the almost-Montgomery squarings) done by a call of the local
// copy of bignum_montmul_p256 or bignum_montsqr_p256, followed by a reload of
// the pointers that the call overwrites; p256_montjdouble and the other
// subroutines are complete clones.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_p256_montjadd)

Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_p256_montjadd:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(240)
        movq    %rdi, 0xe0(%rsp)
        movq    %rsi, 0xe8(%rsp)
        movq    %rdx, %rbp
        leaq    (%rsp), %rdi
        leaq    0x40(%rsi), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montsqr_p256)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        leaq    0xa0(%rsp), %rdi
        leaq    0x40(%rbp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montsqr_p256)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        leaq    0x20(%rsi), %rdx
        leaq    0xc0(%rsp), %rdi
        leaq    0x40(%rbp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        leaq    0x20(%rbp), %rdx
        leaq    0x20(%rsp), %rdi
        leaq    0x40(%rsi), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        leaq    (%rbp), %rdx
        leaq    0x40(%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        leaq    (%rsi), %rdx
        leaq    0x80(%rsp), %rdi
        leaq    0xa0(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        leaq    0x20(%rsp), %rdx
        leaq    0x20(%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        leaq    0xc0(%rsp), %rdx
        leaq    0xc0(%rsp), %rdi
        leaq    0xa0(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        movq    0x40(%rsp), %rax
        subq    0x80(%rsp), %rax
        movq    0x48(%rsp), %rcx
        sbbq    0x88(%rsp), %rcx
        movq    0x50(%rsp), %r8
        sbbq    0x90(%rsp), %r8
        movq    0x58(%rsp), %r9
        sbbq    0x98(%rsp), %r9
        movl    $0xffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        addq    %r11, %rax
        movq    %rax, 0xa0(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0xa8(%rsp)
        adcq    $0x0, %r8
        movq    %r8, 0xb0(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0xb8(%rsp)
        movq    0x20(%rsp), %rax
        subq    0xc0(%rsp), %rax
        movq    0x28(%rsp), %rcx
        sbbq    0xc8(%rsp), %rcx
        movq    0x30(%rsp), %r8
        sbbq    0xd0(%rsp), %r8
        movq    0x38(%rsp), %r9
        sbbq    0xd8(%rsp), %r9
        movl    $0xffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        addq    %r11, %rax
        movq    %rax, 0x20(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x28(%rsp)
        adcq    $0x0, %r8
        movq    %r8, 0x30(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x38(%rsp)
        leaq    0x60(%rsp), %rdi
        leaq    0xa0(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montsqr_p256)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        leaq    (%rsp), %rdi
        leaq    0x20(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montsqr_p256)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        leaq    0x80(%rsp), %rdx
        leaq    0x80(%rsp), %rdi
        leaq    0x60(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        leaq    0x40(%rsp), %rdx
        leaq    0x40(%rsp), %rdi
        leaq    0x60(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        movq    (%rsp), %rax
        subq    0x80(%rsp), %rax
        movq    0x8(%rsp), %rcx
        sbbq    0x88(%rsp), %rcx
        movq    0x10(%rsp), %r8
        sbbq    0x90(%rsp), %r8
        movq    0x18(%rsp), %r9
        sbbq    0x98(%rsp), %r9
        movl    $0xffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        addq    %r11, %rax
        movq    %rax, (%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x8(%rsp)
        adcq    $0x0, %r8
        movq    %r8, 0x10(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x18(%rsp)
        movq    0x40(%rsp), %rax
        subq    0x80(%rsp), %rax
        movq    0x48(%rsp), %rcx
        sbbq    0x88(%rsp), %rcx
        movq    0x50(%rsp), %r8
        sbbq    0x90(%rsp), %r8
        movq    0x58(%rsp), %r9
        sbbq    0x98(%rsp), %r9
        movl    $0xffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        addq    %r11, %rax
        movq    %rax, 0x60(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x68(%rsp)
        adcq    $0x0, %r8
        movq    %r8, 0x70(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x78(%rsp)
        leaq    0x40(%rsi), %rdx
        leaq    0xa0(%rsp), %rdi
        leaq    0xa0(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        movq    (%rsp), %rax
        subq    0x40(%rsp), %rax
        movq    0x8(%rsp), %rcx
        sbbq    0x48(%rsp), %rcx
        movq    0x10(%rsp), %r8
        sbbq    0x50(%rsp), %r8
        movq    0x18(%rsp), %r9
        sbbq    0x58(%rsp), %r9
        movl    $0xffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        addq    %r11, %rax
        movq    %rax, (%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x8(%rsp)
        adcq    $0x0, %r8
        movq    %r8, 0x10(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x18(%rsp)
        movq    0x80(%rsp), %rax
        subq    (%rsp), %rax
        movq    0x88(%rsp), %rcx
        sbbq    0x8(%rsp), %rcx
        movq    0x90(%rsp), %r8
        sbbq    0x10(%rsp), %r8
        movq    0x98(%rsp), %r9
        sbbq    0x18(%rsp), %r9
        movl    $0xffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        addq    %r11, %rax
        movq    %rax, 0x80(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x88(%rsp)
        adcq    $0x0, %r8
        movq    %r8, 0x90(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x98(%rsp)
        leaq    0xc0(%rsp), %rdx
        leaq    0x60(%rsp), %rdi
        leaq    0x60(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        leaq    0x40(%rbp), %rdx
        leaq    0xa0(%rsp), %rdi
        leaq    0xa0(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        leaq    0x80(%rsp), %rdx
        leaq    0x80(%rsp), %rdi
        leaq    0x20(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        movq    0x80(%rsp), %rax
        subq    0x60(%rsp), %rax
        movq    0x88(%rsp), %rcx
        sbbq    0x68(%rsp), %rcx
        movq    0x90(%rsp), %r8
        sbbq    0x70(%rsp), %r8
        movq    0x98(%rsp), %r9
        sbbq    0x78(%rsp), %r9
        movl    $0xffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        addq    %r11, %rax
        movq    %rax, 0x80(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x88(%rsp)
        adcq    $0x0, %r8
        movq    %r8, 0x90(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x98(%rsp)
        movq    0x40(%rsi), %r8
        movq    0x48(%rsi), %r9
        movq    0x50(%rsi), %r10
        movq    0x58(%rsi), %r11
        movq    %r8, %rax
        movq    %r9, %rdx
        orq     %r10, %rax
        orq     %r11, %rdx
        orq     %rdx, %rax
        negq    %rax
        sbbq    %rax, %rax
        movq    0x40(%rbp), %r12
        movq    0x48(%rbp), %r13
        movq    0x50(%rbp), %r14
        movq    0x58(%rbp), %r15
        movq    %r12, %rbx
        movq    %r13, %rdx
        orq     %r14, %rbx
        orq     %r15, %rdx
        orq     %rdx, %rbx
        negq    %rbx
        sbbq    %rbx, %rbx
        cmpq    %rax, %rbx
        cmovbq  %r8, %r12
        cmovbq  %r9, %r13
        cmovbq  %r10, %r14
        cmovbq  %r11, %r15
        cmovzq  0xa0(%rsp), %r12
        cmovzq  0xa8(%rsp), %r13
        cmovzq  0xb0(%rsp), %r14
        cmovzq  0xb8(%rsp), %r15
        movq    (%rsp), %rax
        cmovbq  (%rsi), %rax
        cmovnbe (%rbp), %rax
        movq    0x8(%rsp), %rbx
        cmovbq  0x8(%rsi), %rbx
        cmovnbe 0x8(%rbp), %rbx
        movq    0x10(%rsp), %rcx
        cmovbq  0x10(%rsi), %rcx
        cmovnbe 0x10(%rbp), %rcx
        movq    0x18(%rsp), %rdx
        cmovbq  0x18(%rsi), %rdx
        cmovnbe 0x18(%rbp), %rdx
        movq    0x80(%rsp), %r8
        cmovbq  0x20(%rsi), %r8
        cmovnbe 0x20(%rbp), %r8
        movq    0x88(%rsp), %r9
        cmovbq  0x28(%rsi), %r9
        cmovnbe 0x28(%rbp), %r9
        movq    0x90(%rsp), %r10
        cmovbq  0x30(%rsi), %r10
        cmovnbe 0x30(%rbp), %r10
        movq    0x98(%rsp), %r11
        cmovbq  0x38(%rsi), %r11
        cmovnbe 0x38(%rbp), %r11
        movq    %rax, (%rdi)
        movq    %rbx, 0x8(%rdi)
        movq    %rcx, 0x10(%rdi)
        movq    %rdx, 0x18(%rdi)
        movq    %r8, 0x20(%rdi)
        movq    %r9, 0x28(%rdi)
        movq    %r10, 0x30(%rdi)
        movq    %r11, 0x38(%rdi)
        movq    %r12, 0x40(%rdi)
        movq    %r13, 0x48(%rdi)
        movq    %r14, 0x50(%rdi)
        movq    %r15, 0x58(%rdi)
        CFI_INC_RSP(240)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_p256_montjadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_p256_montjdouble)

Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_p256_montjdouble:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(192)
        movq    0x40(%rsi), %rdx
        mulxq   %rdx, %r8, %r15
        mulxq   0x48(%rsi), %r9, %r10
        mulxq   0x58(%rsi), %r11, %r12
        movq    0x50(%rsi), %rdx
        mulxq   0x58(%rsi), %r13, %r14
        xorl    %ebp, %ebp
        mulxq   0x40(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0x48(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        movq    0x58(%rsi), %rdx
        mulxq   0x48(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %rbp, %r13
        adoxq   %rbp, %r14
        adcq    %rbp, %r14
        xorl    %ebp, %ebp
        adcxq   %r9, %r9
        adoxq   %r15, %r9
        movq    0x48(%rsi), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %r10, %r10
        adoxq   %rax, %r10
        adcxq   %r11, %r11
        adoxq   %rdx, %r11
        movq    0x50(%rsi), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %r12, %r12
        adoxq   %rax, %r12
        adcxq   %r13, %r13
        adoxq   %rdx, %r13
        movq    0x58(%rsi), %rdx
        mulxq   %rdx, %rax, %r15
        adcxq   %r14, %r14
        adoxq   %rax, %r14
        adcxq   %rbp, %r15
        adoxq   %rbp, %r15
        xorl    %ebp, %ebp
        movabsq $0x100000000, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        movabsq $0xffffffff00000001, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %rbp, %r13
        movl    %ebp, %r9d
        adoxq   %rbp, %r9
        adcxq   %rbp, %r9
        addq    %r9, %r14
        adcq    %rbp, %r15
        movl    %ebp, %r8d
        adcq    %rbp, %r8
        xorl    %ebp, %ebp
        movabsq $0x100000000, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movabsq $0xffffffff00000001, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcxq   %rbp, %r15
        adoxq   %rbp, %r8
        adcq    %rbp, %r8
        movl    $0x1, %ecx
        addq    %r12, %rcx
        leaq    -0x1(%rdx), %rdx
        adcq    %r13, %rdx
        leaq    -0x1(%rbp), %rbp
        movq    %rbp, %rax
        adcq    %r14, %rbp
        movl    $0xfffffffe, %r11d
        adcq    %r15, %r11
        adcq    %r8, %rax
        cmovbq  %rcx, %r12
        cmovbq  %rdx, %r13
        cmovbq  %rbp, %r14
        cmovbq  %r11, %r15
        movq    %r12, (%rsp)
        movq    %r13, 0x8(%rsp)
        movq    %r14, 0x10(%rsp)
        movq    %r15, 0x18(%rsp)
        movq    0x20(%rsi), %rdx
        mulxq   %rdx, %r8, %r15
        mulxq   0x28(%rsi), %r9, %r10
        mulxq   0x38(%rsi), %r11, %r12
        movq    0x30(%rsi), %rdx
        mulxq   0x38(%rsi), %r13, %r14
        xorl    %ebp, %ebp
        mulxq   0x20(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0x28(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        movq    0x38(%rsi), %rdx
        mulxq   0x28(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %rbp, %r13
        adoxq   %rbp, %r14
        adcq    %rbp, %r14
        xorl    %ebp, %ebp
        adcxq   %r9, %r9
        adoxq   %r15, %r9
        movq    0x28(%rsi), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %r10, %r10
        adoxq   %rax, %r10
        adcxq   %r11, %r11
        adoxq   %rdx, %r11
        movq    0x30(%rsi), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %r12, %r12
        adoxq   %rax, %r12
        adcxq   %r13, %r13
        adoxq   %rdx, %r13
        movq    0x38(%rsi), %rdx
        mulxq   %rdx, %rax, %r15
        adcxq   %r14, %r14
        adoxq   %rax, %r14
        adcxq   %rbp, %r15
        adoxq   %rbp, %r15
        xorl    %ebp, %ebp
        movabsq $0x100000000, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        movabsq $0xffffffff00000001, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %rbp, %r13
        movl    %ebp, %r9d
        adoxq   %rbp, %r9
        adcxq   %rbp, %r9
        addq    %r9, %r14
        adcq    %rbp, %r15
        movl    %ebp, %r8d
        adcq    %rbp, %r8
        xorl    %ebp, %ebp
        movabsq $0x100000000, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movabsq $0xffffffff00000001, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcxq   %rbp, %r15
        adoxq   %rbp, %r8
        adcq    %rbp, %r8
        movl    $0x1, %ecx
        addq    %r12, %rcx
        leaq    -0x1(%rdx), %rdx
        adcq    %r13, %rdx
        leaq    -0x1(%rbp), %rbp
        movq    %rbp, %rax
        adcq    %r14, %rbp
        movl    $0xfffffffe, %r11d
        adcq    %r15, %r11
        adcq    %r8, %rax
        cmovbq  %rcx, %r12
        cmovbq  %rdx, %r13
        cmovbq  %rbp, %r14
        cmovbq  %r11, %r15
        movq    %r12, 0x20(%rsp)
        movq    %r13, 0x28(%rsp)
        movq    %r14, 0x30(%rsp)
        movq    %r15, 0x38(%rsp)
        movq    (%rsi), %rax
        subq    (%rsp), %rax
        movq    0x8(%rsi), %rcx
        sbbq    0x8(%rsp), %rcx
        movq    0x10(%rsi), %r8
        sbbq    0x10(%rsp), %r8
        movq    0x18(%rsi), %r9
        sbbq    0x18(%rsp), %r9
        movl    $0xffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        addq    %r11, %rax
        movq    %rax, 0x60(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x68(%rsp)
        adcq    $0x0, %r8
        movq    %r8, 0x70(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x78(%rsp)
        movq    (%rsi), %rax
        addq    (%rsp), %rax
        movq    0x8(%rsi), %rcx
        adcq    0x8(%rsp), %rcx
        movq    0x10(%rsi), %r8
        adcq    0x10(%rsp), %r8
        movq    0x18(%rsi), %r9
        adcq    0x18(%rsp), %r9
        movl    $0xffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        subq    %r11, %rax
        movq    %rax, 0x40(%rsp)
        sbbq    %r10, %rcx
        movq    %rcx, 0x48(%rsp)
        sbbq    $0x0, %r8
        movq    %r8, 0x50(%rsp)
        sbbq    %rdx, %r9
        movq    %r9, 0x58(%rsp)
        xorl    %r13d, %r13d
        movq    0x60(%rsp), %rdx
        mulxq   0x40(%rsp), %r8, %r9
        mulxq   0x48(%rsp), %rbx, %r10
        adcq    %rbx, %r9
        mulxq   0x50(%rsp), %rbx, %r11
        adcq    %rbx, %r10
        mulxq   0x58(%rsp), %rbx, %r12
        adcq    %rbx, %r11
        adcq    %r13, %r12
        movq    0x68(%rsp), %rdx
        xorl    %r14d, %r14d
        mulxq   0x40(%rsp), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   0x48(%rsp), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0x50(%rsp), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0x58(%rsp), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcq    %r14, %r13
        xorl    %r15d, %r15d
        movabsq $0x100000000, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        notq    %rdx
        leaq    0x2(%rdx), %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %r15, %r13
        adoxq   %r15, %r14
        adcq    %r15, %r14
        movq    0x70(%rsp), %rdx
        xorl    %r8d, %r8d
        mulxq   0x40(%rsp), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0x48(%rsp), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0x50(%rsp), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adoxq   %r8, %r14
        mulxq   0x58(%rsp), %rax, %rbx
        adcq    %rax, %r13
        adcq    %rbx, %r14
        adcq    %r8, %r15
        movq    0x78(%rsp), %rdx
        xorl    %r9d, %r9d
        mulxq   0x40(%rsp), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0x48(%rsp), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0x50(%rsp), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        adoxq   %r9, %r15
        mulxq   0x58(%rsp), %rax, %rbx
        adcq    %rax, %r14
        adcq    %rbx, %r15
        adcq    %r9, %r8
        xorl    %r9d, %r9d
        movabsq $0x100000000, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        notq    %rdx
        leaq    0x2(%rdx), %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcxq   %r9, %r15
        adoxq   %r9, %r8
        adcq    %r9, %r8
        movl    $0x1, %ecx
        addq    %r12, %rcx
        decq    %rdx
        adcq    %r13, %rdx
        decq    %r9
        movq    %r9, %rax
        adcq    %r14, %r9
        movl    $0xfffffffe, %r11d
        adcq    %r15, %r11
        adcq    %r8, %rax
        cmovbq  %rcx, %r12
        cmovbq  %rdx, %r13
        cmovbq  %r9, %r14
        cmovbq  %r11, %r15
        movq    %r12, 0x60(%rsp)
        movq    %r13, 0x68(%rsp)
        movq    %r14, 0x70(%rsp)
        movq    %r15, 0x78(%rsp)
        xorq    %r11, %r11
        movq    0x20(%rsi), %rax
        addq    0x40(%rsi), %rax
        movq    0x28(%rsi), %rcx
        adcq    0x48(%rsi), %rcx
        movq    0x30(%rsi), %r8
        adcq    0x50(%rsi), %r8
        movq    0x38(%rsi), %r9
        adcq    0x58(%rsi), %r9
        adcq    %r11, %r11
        subq    $0xffffffffffffffff, %rax
        movl    $0xffffffff, %r10d
        sbbq    %r10, %rcx
        sbbq    $0x0, %r8
        movabsq $0xffffffff00000001, %rdx
        sbbq    %rdx, %r9
        sbbq    $0x0, %r11
        andq    %r11, %r10
        andq    %r11, %rdx
        addq    %r11, %rax
        movq    %rax, 0x40(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x48(%rsp)
        adcq    $0x0, %r8
        movq    %r8, 0x50(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x58(%rsp)
        xorl    %r13d, %r13d
        movq    0x20(%rsp), %rdx
        mulxq   (%rsi), %r8, %r9
        mulxq   0x8(%rsi), %rbx, %r10
        adcq    %rbx, %r9
        mulxq   0x10(%rsi), %rbx, %r11
        adcq    %rbx, %r10
        mulxq   0x18(%rsi), %rbx, %r12
        adcq    %rbx, %r11
        adcq    %r13, %r12
        movq    0x28(%rsp), %rdx
        xorl    %r14d, %r14d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   0x8(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0x10(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0x18(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcq    %r14, %r13
        xorl    %r15d, %r15d
        movabsq $0x100000000, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        notq    %rdx
        leaq    0x2(%rdx), %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %r15, %r13
        adoxq   %r15, %r14
        adcq    %r15, %r14
        movq    0x30(%rsp), %rdx
        xorl    %r8d, %r8d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0x8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0x10(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adoxq   %r8, %r14
        mulxq   0x18(%rsi), %rax, %rbx
        adcq    %rax, %r13
        adcq    %rbx, %r14
        adcq    %r8, %r15
        movq    0x38(%rsp), %rdx
        xorl    %r9d, %r9d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0x8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0x10(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        adoxq   %r9, %r15
        mulxq   0x18(%rsi), %rax, %rbx
        adcq    %rax, %r14
        adcq    %rbx, %r15
        adcq    %r9, %r8
        xorl    %r9d, %r9d
        movabsq $0x100000000, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        notq    %rdx
        leaq    0x2(%rdx), %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcxq   %r9, %r15
        adoxq   %r9, %r8
        adcq    %r9, %r8
        movl    $0x1, %ecx
        addq    %r12, %rcx
        decq    %rdx
        adcq    %r13, %rdx
        decq    %r9
        movq    %r9, %rax
        adcq    %r14, %r9
        movl    $0xfffffffe, %r11d
        adcq    %r15, %r11
        adcq    %r8, %rax
        cmovbq  %rcx, %r12
        cmovbq  %rdx, %r13
        cmovbq  %r9, %r14
        cmovbq  %r11, %r15
        movq    %r12, 0x80(%rsp)
        movq    %r13, 0x88(%rsp)
        movq    %r14, 0x90(%rsp)
        movq    %r15, 0x98(%rsp)
        movq    0x60(%rsp), %rdx
        mulxq   %rdx, %r8, %r15
        mulxq   0x68(%rsp), %r9, %r10
        mulxq   0x78(%rsp), %r11, %r12
        movq    0x70(%rsp), %rdx
        mulxq   0x78(%rsp), %r13, %r14
        xorl    %ebp, %ebp
        mulxq   0x60(%rsp), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0x68(%rsp), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        movq    0x78(%rsp), %rdx
        mulxq   0x68(%rsp), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %rbp, %r13
        adoxq   %rbp, %r14
        adcq    %rbp, %r14
        xorl    %ebp, %ebp
        adcxq   %r9, %r9
        adoxq   %r15, %r9
        movq    0x68(%rsp), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %r10, %r10
        adoxq   %rax, %r10
        adcxq   %r11, %r11
        adoxq   %rdx, %r11
        movq    0x70(%rsp), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %r12, %r12
        adoxq   %rax, %r12
        adcxq   %r13, %r13
        adoxq   %rdx, %r13
        movq    0x78(%rsp), %rdx
        mulxq   %rdx, %rax, %r15
        adcxq   %r14, %r14
        adoxq   %rax, %r14
        adcxq   %rbp, %r15
        adoxq   %rbp, %r15
        xorl    %ebp, %ebp
        movabsq $0x100000000, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        movabsq $0xffffffff00000001, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %rbp, %r13
        movl    %ebp, %r9d
        adoxq   %rbp, %r9
        adcxq   %rbp, %r9
        addq    %r9, %r14
        adcq    %rbp, %r15
        movl    %ebp, %r8d
        adcq    %rbp, %r8
        xorl    %ebp, %ebp
        movabsq $0x100000000, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movabsq $0xffffffff00000001, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcxq   %rbp, %r15
        adoxq   %rbp, %r8
        adcq    %rbp, %r8
        movl    $0x1, %ecx
        addq    %r12, %rcx
        leaq    -0x1(%rdx), %rdx
        adcq    %r13, %rdx
        leaq    -0x1(%rbp), %rbp
        movq    %rbp, %rax
        adcq    %r14, %rbp
        movl    $0xfffffffe, %r11d
        adcq    %r15, %r11
        adcq    %r8, %rax
        cmovbq  %rcx, %r12
        cmovbq  %rdx, %r13
        cmovbq  %rbp, %r14
        cmovbq  %r11, %r15
        movq    %r12, 0xa0(%rsp)
        movq    %r13, 0xa8(%rsp)
        movq    %r14, 0xb0(%rsp)
        movq    %r15, 0xb8(%rsp)
        movq    0x40(%rsp), %rdx
        mulxq   %rdx, %r8, %r15
        mulxq   0x48(%rsp), %r9, %r10
        mulxq   0x58(%rsp), %r11, %r12
        movq    0x50(%rsp), %rdx
        mulxq   0x58(%rsp), %r13, %r14
        xorl    %ebp, %ebp
        mulxq   0x40(%rsp), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0x48(%rsp), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        movq    0x58(%rsp), %rdx
        mulxq   0x48(%rsp), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %rbp, %r13
        adoxq   %rbp, %r14
        adcq    %rbp, %r14
        xorl    %ebp, %ebp
        adcxq   %r9, %r9
        adoxq   %r15, %r9
        movq    0x48(%rsp), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %r10, %r10
        adoxq   %rax, %r10
        adcxq   %r11, %r11
        adoxq   %rdx, %r11
        movq    0x50(%rsp), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %r12, %r12
        adoxq   %rax, %r12
        adcxq   %r13, %r13
        adoxq   %rdx, %r13
        movq    0x58(%rsp), %rdx
        mulxq   %rdx, %rax, %r15
        adcxq   %r14, %r14
        adoxq   %rax, %r14
        adcxq   %rbp, %r15
        adoxq   %rbp, %r15
        xorl    %ebp, %ebp
        movabsq $0x100000000, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        movabsq $0xffffffff00000001, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %rbp, %r13
        movl    %ebp, %r9d
        adoxq   %rbp, %r9
        adcxq   %rbp, %r9
        addq    %r9, %r14
        adcq    %rbp, %r15
        movl    %ebp, %r8d
        adcq    %rbp, %r8
        xorl    %ebp, %ebp
        movabsq $0x100000000, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movabsq $0xffffffff00000001, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcxq   %rbp, %r15
        adoxq   %rbp, %r8
        adcq    %rbp, %r8
        movl    $0x1, %ecx
        addq    %r12, %rcx
        leaq    -0x1(%rdx), %rdx
        adcq    %r13, %rdx
        leaq    -0x1(%rbp), %rbp
        movq    %rbp, %rax
        adcq    %r14, %rbp
        movl    $0xfffffffe, %r11d
        adcq    %r15, %r11
        adcq    %r8, %rax
        cmovbq  %rcx, %r12
        cmovbq  %rdx, %r13
        cmovbq  %rbp, %r14
        cmovbq  %r11, %r15
        movq    %r12, 0x40(%rsp)
        movq    %r13, 0x48(%rsp)
        movq    %r14, 0x50(%rsp)
        movq    %r15, 0x58(%rsp)
        movq    $0xffffffffffffffff, %r8
        xorl    %r10d, %r10d
        subq    0xa0(%rsp), %r8
        movabsq $0xffffffff, %r9
        sbbq    0xa8(%rsp), %r9
        sbbq    0xb0(%rsp), %r10
        movabsq $0xffffffff00000001, %r11
        sbbq    0xb8(%rsp), %r11
        xorl    %r12d, %r12d
        movq    $0x9, %rdx
        mulxq   %r8, %r8, %rax
        mulxq   %r9, %r9, %rcx
        addq    %rax, %r9
        mulxq   %r10, %r10, %rax
        adcq    %rcx, %r10
        mulxq   %r11, %r11, %rcx
        adcq    %rax, %r11
        adcq    %rcx, %r12
        movq    $0xc, %rdx
        xorl    %eax, %eax
        mulxq   0x80(%rsp), %rax, %rcx
        adcxq   %rax, %r8
        adoxq   %rcx, %r9
        mulxq   0x88(%rsp), %rax, %rcx
        adcxq   %rax, %r9
        adoxq   %rcx, %r10
        mulxq   0x90(%rsp), %rax, %rcx
        adcxq   %rax, %r10
        adoxq   %rcx, %r11
        mulxq   0x98(%rsp), %rax, %rdx
        adcxq   %rax, %r11
        adoxq   %r12, %rdx
        adcq    $0x1, %rdx
        addq    %rdx, %r8
        movabsq $0x100000000, %rax
        mulxq   %rax, %rax, %rcx
        sbbq    $0x0, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r9
        sbbq    %rcx, %r10
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %rax, %rcx
        sbbq    %rax, %r11
        sbbq    %rcx, %rdx
        decq    %rdx
        movl    $0xffffffff, %eax
        andq    %rdx, %rax
        xorl    %ecx, %ecx
        subq    %rax, %rcx
        addq    %rdx, %r8
        movq    %r8, 0xa0(%rsp)
        adcq    %rax, %r9
        movq    %r9, 0xa8(%rsp)
        adcq    $0x0, %r10
        movq    %r10, 0xb0(%rsp)
        adcq    %rcx, %r11
        movq    %r11, 0xb8(%rsp)
        movq    0x40(%rsp), %rax
        subq    (%rsp), %rax
        movq    0x48(%rsp), %rcx
        sbbq    0x8(%rsp), %rcx
        movq    0x50(%rsp), %r8
        sbbq    0x10(%rsp), %r8
        movq    0x58(%rsp), %r9
        sbbq    0x18(%rsp), %r9
        movl    $0xffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        addq    %r11, %rax
        movq    %rax, 0x40(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x48(%rsp)
        adcq    $0x0, %r8
        movq    %r8, 0x50(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x58(%rsp)
        movq    0x20(%rsp), %rdx
        mulxq   %rdx, %r8, %r15
        mulxq   0x28(%rsp), %r9, %r10
        mulxq   0x38(%rsp), %r11, %r12
        movq    0x30(%rsp), %rdx
        mulxq   0x38(%rsp), %r13, %r14
        xorl    %ebp, %ebp
        mulxq   0x20(%rsp), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0x28(%rsp), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        movq    0x38(%rsp), %rdx
        mulxq   0x28(%rsp), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %rbp, %r13
        adoxq   %rbp, %r14
        adcq    %rbp, %r14
        xorl    %ebp, %ebp
        adcxq   %r9, %r9
        adoxq   %r15, %r9
        movq    0x28(%rsp), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %r10, %r10
        adoxq   %rax, %r10
        adcxq   %r11, %r11
        adoxq   %rdx, %r11
        movq    0x30(%rsp), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %r12, %r12
        adoxq   %rax, %r12
        adcxq   %r13, %r13
        adoxq   %rdx, %r13
        movq    0x38(%rsp), %rdx
        mulxq   %rdx, %rax, %r15
        adcxq   %r14, %r14
        adoxq   %rax, %r14
        adcxq   %rbp, %r15
        adoxq   %rbp, %r15
        xorl    %ebp, %ebp
        movabsq $0x100000000, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        movabsq $0xffffffff00000001, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %rbp, %r13
        movl    %ebp, %r9d
        adoxq   %rbp, %r9
        adcxq   %rbp, %r9
        addq    %r9, %r14
        adcq    %rbp, %r15
        movl    %ebp, %r8d
        adcq    %rbp, %r8
        xorl    %ebp, %ebp
        movabsq $0x100000000, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movabsq $0xffffffff00000001, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcxq   %rbp, %r15
        adoxq   %rbp, %r8
        adcq    %rbp, %r8
        movl    $0x1, %ecx
        addq    %r12, %rcx
        leaq    -0x1(%rdx), %rdx
        adcq    %r13, %rdx
        leaq    -0x1(%rbp), %rbp
        movq    %rbp, %rax
        adcq    %r14, %rbp
        movl    $0xfffffffe, %r11d
        adcq    %r15, %r11
        adcq    %r8, %rax
        cmovbq  %rcx, %r12
        cmovbq  %rdx, %r13
        cmovbq  %rbp, %r14
        cmovbq  %r11, %r15
        movq    %r12, (%rsp)
        movq    %r13, 0x8(%rsp)
        movq    %r14, 0x10(%rsp)
        movq    %r15, 0x18(%rsp)
        xorl    %r13d, %r13d
        movq    0x60(%rsp), %rdx
        mulxq   0xa0(%rsp), %r8, %r9
        mulxq   0xa8(%rsp), %rbx, %r10
        adcq    %rbx, %r9
        mulxq   0xb0(%rsp), %rbx, %r11
        adcq    %rbx, %r10
        mulxq   0xb8(%rsp), %rbx, %r12
        adcq    %rbx, %r11
        adcq    %r13, %r12
        movq    0x68(%rsp), %rdx
        xorl    %r14d, %r14d
        mulxq   0xa0(%rsp), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   0xa8(%rsp), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0xb0(%rsp), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0xb8(%rsp), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcq    %r14, %r13
        xorl    %r15d, %r15d
        movabsq $0x100000000, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        notq    %rdx
        leaq    0x2(%rdx), %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %r15, %r13
        adoxq   %r15, %r14
        adcq    %r15, %r14
        movq    0x70(%rsp), %rdx
        xorl    %r8d, %r8d
        mulxq   0xa0(%rsp), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0xa8(%rsp), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0xb0(%rsp), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adoxq   %r8, %r14
        mulxq   0xb8(%rsp), %rax, %rbx
        adcq    %rax, %r13
        adcq    %rbx, %r14
        adcq    %r8, %r15
        movq    0x78(%rsp), %rdx
        xorl    %r9d, %r9d
        mulxq   0xa0(%rsp), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0xa8(%rsp), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0xb0(%rsp), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        adoxq   %r9, %r15
        mulxq   0xb8(%rsp), %rax, %rbx
        adcq    %rax, %r14
        adcq    %rbx, %r15
        adcq    %r9, %r8
        xorl    %r9d, %r9d
        movabsq $0x100000000, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        notq    %rdx
        leaq    0x2(%rdx), %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcxq   %r9, %r15
        adoxq   %r9, %r8
        adcq    %r9, %r8
        movl    $0x1, %ecx
        addq    %r12, %rcx
        decq    %rdx
        adcq    %r13, %rdx
        decq    %r9
        movq    %r9, %rax
        adcq    %r14, %r9
        movl    $0xfffffffe, %r11d
        adcq    %r15, %r11
        adcq    %r8, %rax
        cmovbq  %rcx, %r12
        cmovbq  %rdx, %r13
        cmovbq  %r9, %r14
        cmovbq  %r11, %r15
        movq    %r12, 0x60(%rsp)
        movq    %r13, 0x68(%rsp)
        movq    %r14, 0x70(%rsp)
        movq    %r15, 0x78(%rsp)
        movq    0x40(%rsp), %rax
        subq    0x20(%rsp), %rax
        movq    0x48(%rsp), %rcx
        sbbq    0x28(%rsp), %rcx
        movq    0x50(%rsp), %r8
        sbbq    0x30(%rsp), %r8
        movq    0x58(%rsp), %r9
        sbbq    0x38(%rsp), %r9
        movl    $0xffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        addq    %r11, %rax
        movq    %rax, 0x40(%rdi)
        adcq    %r10, %rcx
        movq    %rcx, 0x48(%rdi)
        adcq    $0x0, %r8
        movq    %r8, 0x50(%rdi)
        adcq    %rdx, %r9
        movq    %r9, 0x58(%rdi)
        movq    0x98(%rsp), %r11
        movq    %r11, %rdx
        movq    0x90(%rsp), %r10
        shldq   $0x2, %r10, %r11
        movq    0x88(%rsp), %r9
        shldq   $0x2, %r9, %r10
        movq    0x80(%rsp), %r8
        shldq   $0x2, %r8, %r9
        shlq    $0x2, %r8
        shrq    $0x3e, %rdx
        addq    $0x1, %rdx
        subq    0xa0(%rsp), %r8
        sbbq    0xa8(%rsp), %r9
        sbbq    0xb0(%rsp), %r10
        sbbq    0xb8(%rsp), %r11
        sbbq    $0x0, %rdx
        addq    %rdx, %r8
        movabsq $0x100000000, %rax
        mulxq   %rax, %rax, %rcx
        sbbq    $0x0, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r9
        sbbq    %rcx, %r10
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %rax, %rcx
        sbbq    %rax, %r11
        sbbq    %rcx, %rdx
        decq    %rdx
        movl    $0xffffffff, %eax
        andq    %rdx, %rax
        xorl    %ecx, %ecx
        subq    %rax, %rcx
        addq    %rdx, %r8
        movq    %r8, (%rdi)
        adcq    %rax, %r9
        movq    %r9, 0x8(%rdi)
        adcq    $0x0, %r10
        movq    %r10, 0x10(%rdi)
        adcq    %rcx, %r11
        movq    %r11, 0x18(%rdi)
        movq    $0xffffffffffffffff, %r8
        xorl    %r10d, %r10d
        subq    (%rsp), %r8
        movabsq $0xffffffff, %r9
        sbbq    0x8(%rsp), %r9
        sbbq    0x10(%rsp), %r10
        movabsq $0xffffffff00000001, %r11
        sbbq    0x18(%rsp), %r11
        movq    %r11, %r12
        shldq   $0x3, %r10, %r11
        shldq   $0x3, %r9, %r10
        shldq   $0x3, %r8, %r9
        shlq    $0x3, %r8
        shrq    $0x3d, %r12
        movq    $0x3, %rdx
        xorl    %eax, %eax
        mulxq   0x60(%rsp), %rax, %rcx
        adcxq   %rax, %r8
        adoxq   %rcx, %r9
        mulxq   0x68(%rsp), %rax, %rcx
        adcxq   %rax, %r9
        adoxq   %rcx, %r10
        mulxq   0x70(%rsp), %rax, %rcx
        adcxq   %rax, %r10
        adoxq   %rcx, %r11
        mulxq   0x78(%rsp), %rax, %rdx
        adcxq   %rax, %r11
        adoxq   %r12, %rdx
        adcq    $0x1, %rdx
        addq    %rdx, %r8
        movabsq $0x100000000, %rax
        mulxq   %rax, %rax, %rcx
        sbbq    $0x0, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r9
        sbbq    %rcx, %r10
        movabsq $0xffffffff00000001, %rax
        mulxq   %rax, %rax, %rcx
        sbbq    %rax, %r11
        sbbq    %rcx, %rdx
        decq    %rdx
        movl    $0xffffffff, %eax
        andq    %rdx, %rax
        xorl    %ecx, %ecx
        subq    %rax, %rcx
        addq    %rdx, %r8
        movq    %r8, 0x20(%rdi)
        adcq    %rax, %r9
        movq    %r9, 0x28(%rdi)
        adcq    $0x0, %r10
        movq    %r10, 0x30(%rdi)
        adcq    %rcx, %r11
        movq    %r11, 0x38(%rdi)
        CFI_INC_RSP(192)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_p256_montjdouble)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_p256_montjmixadd)

Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_p256_montjmixadd:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(208)
        movq    %rdi, 0xc0(%rsp)
        movq    %rsi, 0xc8(%rsp)
        movq    %rdx, %rbp
        leaq    (%rsp), %rdi
        leaq    0x40(%rsi), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montsqr_p256)
        movq    0xc0(%rsp), %rdi
        movq    0xc8(%rsp), %rsi
        leaq    0x20(%rbp), %rdx
        leaq    0x20(%rsp), %rdi
        leaq    0x40(%rsi), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)
        movq    0xc0(%rsp), %rdi
        movq    0xc8(%rsp), %rsi
        leaq    (%rbp), %rdx
        leaq    0x40(%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)
        movq    0xc0(%rsp), %rdi
        movq    0xc8(%rsp), %rsi
        leaq    0x20(%rsp), %rdx
        leaq    0x20(%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)
        movq    0xc0(%rsp), %rdi
        movq    0xc8(%rsp), %rsi
        movq    0x40(%rsp), %rax
        subq    (%rsi), %rax
        movq    0x48(%rsp), %rcx
        sbbq    0x8(%rsi), %rcx
        movq    0x50(%rsp), %r8
        sbbq    0x10(%rsi), %r8
        movq    0x58(%rsp), %r9
        sbbq    0x18(%rsi), %r9
        movl    $0xffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        addq    %r11, %rax
        movq    %rax, 0xa0(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0xa8(%rsp)
        adcq    $0x0, %r8
        movq    %r8, 0xb0(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0xb8(%rsp)
        movq    0x20(%rsp), %rax
        subq    0x20(%rsi), %rax
        movq    0x28(%rsp), %rcx
        sbbq    0x28(%rsi), %rcx
        movq    0x30(%rsp), %r8
        sbbq    0x30(%rsi), %r8
        movq    0x38(%rsp), %r9
        sbbq    0x38(%rsi), %r9
        movl    $0xffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        addq    %r11, %rax
        movq    %rax, 0x20(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x28(%rsp)
        adcq    $0x0, %r8
        movq    %r8, 0x30(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x38(%rsp)
        leaq    0x60(%rsp), %rdi
        leaq    0xa0(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montsqr_p256)
        movq    0xc0(%rsp), %rdi
        movq    0xc8(%rsp), %rsi
        leaq    (%rsp), %rdi
        leaq    0x20(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montsqr_p256)
        movq    0xc0(%rsp), %rdi
        movq    0xc8(%rsp), %rsi
        leaq    (%rsi), %rdx
        leaq    0x80(%rsp), %rdi
        leaq    0x60(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)
        movq    0xc0(%rsp), %rdi
        movq    0xc8(%rsp), %rsi
        leaq    0x40(%rsp), %rdx
        leaq    0x40(%rsp), %rdi
        leaq    0x60(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)
        movq    0xc0(%rsp), %rdi
        movq    0xc8(%rsp), %rsi
        movq    (%rsp), %rax
        subq    0x80(%rsp), %rax
        movq    0x8(%rsp), %rcx
        sbbq    0x88(%rsp), %rcx
        movq    0x10(%rsp), %r8
        sbbq    0x90(%rsp), %r8
        movq    0x18(%rsp), %r9
        sbbq    0x98(%rsp), %r9
        movl    $0xffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        addq    %r11, %rax
        movq    %rax, (%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x8(%rsp)
        adcq    $0x0, %r8
        movq    %r8, 0x10(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x18(%rsp)
        movq    0x40(%rsp), %rax
        subq    0x80(%rsp), %rax
        movq    0x48(%rsp), %rcx
        sbbq    0x88(%rsp), %rcx
        movq    0x50(%rsp), %r8
        sbbq    0x90(%rsp), %r8
        movq    0x58(%rsp), %r9
        sbbq    0x98(%rsp), %r9
        movl    $0xffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        addq    %r11, %rax
        movq    %rax, 0x60(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x68(%rsp)
        adcq    $0x0, %r8
        movq    %r8, 0x70(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x78(%rsp)
        leaq    0x40(%rsi), %rdx
        leaq    0xa0(%rsp), %rdi
        leaq    0xa0(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)
        movq    0xc0(%rsp), %rdi
        movq    0xc8(%rsp), %rsi
        movq    (%rsp), %rax
        subq    0x40(%rsp), %rax
        movq    0x8(%rsp), %rcx
        sbbq    0x48(%rsp), %rcx
        movq    0x10(%rsp), %r8
        sbbq    0x50(%rsp), %r8
        movq    0x18(%rsp), %r9
        sbbq    0x58(%rsp), %r9
        movl    $0xffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        addq    %r11, %rax
        movq    %rax, (%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x8(%rsp)
        adcq    $0x0, %r8
        movq    %r8, 0x10(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x18(%rsp)
        movq    0x80(%rsp), %rax
        subq    (%rsp), %rax
        movq    0x88(%rsp), %rcx
        sbbq    0x8(%rsp), %rcx
        movq    0x90(%rsp), %r8
        sbbq    0x10(%rsp), %r8
        movq    0x98(%rsp), %r9
        sbbq    0x18(%rsp), %r9
        movl    $0xffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        addq    %r11, %rax
        movq    %rax, 0x80(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x88(%rsp)
        adcq    $0x0, %r8
        movq    %r8, 0x90(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x98(%rsp)
        leaq    0x20(%rsi), %rdx
        leaq    0x60(%rsp), %rdi
        leaq    0x60(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)
        movq    0xc0(%rsp), %rdi
        movq    0xc8(%rsp), %rsi
        leaq    0x80(%rsp), %rdx
        leaq    0x80(%rsp), %rdi
        leaq    0x20(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)
        movq    0xc0(%rsp), %rdi
        movq    0xc8(%rsp), %rsi
        movq    0x80(%rsp), %rax
        subq    0x60(%rsp), %rax
        movq    0x88(%rsp), %rcx
        sbbq    0x68(%rsp), %rcx
        movq    0x90(%rsp), %r8
        sbbq    0x70(%rsp), %r8
        movq    0x98(%rsp), %r9
        sbbq    0x78(%rsp), %r9
        movl    $0xffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        addq    %r11, %rax
        movq    %rax, 0x80(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x88(%rsp)
        adcq    $0x0, %r8
        movq    %r8, 0x90(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x98(%rsp)
        movq    0x40(%rsi), %rax
        movq    0x48(%rsi), %rdx
        orq     0x50(%rsi), %rax
        orq     0x58(%rsi), %rdx
        orq     %rdx, %rax
        movq    (%rsp), %r8
        movq    (%rbp), %rax
        cmovzq  %rax, %r8
        movq    0x8(%rsp), %r9
        movq    0x8(%rbp), %rax
        cmovzq  %rax, %r9
        movq    0x10(%rsp), %r10
        movq    0x10(%rbp), %rax
        cmovzq  %rax, %r10
        movq    0x18(%rsp), %r11
        movq    0x18(%rbp), %rax
        cmovzq  %rax, %r11
        movq    0x80(%rsp), %r12
        movq    0x20(%rbp), %rax
        cmovzq  %rax, %r12
        movq    0x88(%rsp), %r13
        movq    0x28(%rbp), %rax
        cmovzq  %rax, %r13
        movq    0x90(%rsp), %r14
        movq    0x30(%rbp), %rax
        cmovzq  %rax, %r14
        movq    0x98(%rsp), %r15
        movq    0x38(%rbp), %rax
        cmovzq  %rax, %r15
        movq    %r8, (%rdi)
        movq    %r9, 0x8(%rdi)
        movq    %r10, 0x10(%rdi)
        movq    %r11, 0x18(%rdi)
        movq    %r12, 0x20(%rdi)
        movq    %r13, 0x28(%rdi)
        movq    %r14, 0x30(%rdi)
        movq    %r15, 0x38(%rdi)
        movq    0xa0(%rsp), %r8
        movq    0xa8(%rsp), %r9
        movq    0xb0(%rsp), %r10
        movq    0xb8(%rsp), %r11
        movl    $1, %eax
        cmovzq  %rax, %r8
        movq    $0xffffffff00000000, %rax
        cmovzq  %rax, %r9
        movq    $0xffffffffffffffff, %rax
        cmovzq  %rax, %r10
        movl    $0x00000000fffffffe, %eax
        cmovzq  %rax, %r11
        movq    %r8, 0x40(%rdi)
        movq    %r9, 0x48(%rdi)
        movq    %r10, 0x50(%rdi)
        movq    %r11, 0x58(%rdi)
        CFI_INC_RSP(208)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_p256_montjmixadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montinv_p256)

Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montinv_p256:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(240)
        movq    %rdi, 0xe0(%rsp)
        xorl    %ecx, %ecx
        movl    $0xffffffff, %edx
        movq    %rdx, %rbx
        leaq    -0x1(%rcx), %rax
        negq    %rdx
        movq    %rax, (%rsp)
        movq    %rbx, 0x8(%rsp)
        movq    %rcx, 0x10(%rsp)
        movq    %rdx, 0x18(%rsp)
        movq    %rcx, 0x20(%rsp)
        movq    (%rsi), %r8
        movq    0x8(%rsi), %r9
        movq    0x10(%rsi), %r10
        movq    0x18(%rsi), %r11
        leaq    0x1(%rcx), %rax
        addq    %r8, %rax
        leaq    -0x1(%rdx), %rbx
        adcq    %r9, %rbx
        notq    %rcx
        adcq    %r10, %rcx
        notq    %rdx
        adcq    %r11, %rdx
        cmovaeq %r8, %rax
        cmovaeq %r9, %rbx
        cmovaeq %r10, %rcx
        cmovaeq %r11, %rdx
        movq    %rax, 0x28(%rsp)
        movq    %rbx, 0x30(%rsp)
        movq    %rcx, 0x38(%rsp)
        movq    %rdx, 0x40(%rsp)
        xorl    %eax, %eax
        movq    %rax, 0x48(%rsp)
        xorl    %eax, %eax
        movq    %rax, 0x50(%rsp)
        movq    %rax, 0x58(%rsp)
        movq    %rax, 0x60(%rsp)
        movq    %rax, 0x68(%rsp)
        movabsq $0xc000000140000, %rax
        movq    %rax, 0x78(%rsp)
        movabsq $0xffe8000000000000, %rax
        movq    %rax, 0x80(%rsp)
        movabsq $0xfffbffffffefffff, %rax
        movq    %rax, 0x88(%rsp)
        movabsq $0xbffffffebffff, %rax
        movq    %rax, 0x90(%rsp)
        movq    $0xa,  0xb0(%rsp)
        movq    $0x1,  0xb8(%rsp)
        jmp     Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_inv_midloop
Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_inv_loop:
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
        movq    %rdi, 0xa0(%rsp)
        movq    %r12, %rax
        andq    %r13, %rax
        movq    %r14, %rsi
        andq    %r15, %rsi
        addq    %rax, %rsi
        movq    %rsi, 0xa8(%rsp)
        xorl    %ebx, %ebx
        movq    (%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        movq    0x28(%rsp), %rax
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
        movq    0x28(%rsp), %rax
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
        movq    0x30(%rsp), %rax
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
        movq    0x30(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rdx, %rdi
        shrdq   $0x3b, %rbp, %rsi
        movq    %rsi, 0x28(%rsp)
        xorl    %esi, %esi
        movq    0x10(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rsi
        movq    0x38(%rsp), %rax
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
        movq    0x38(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        shrdq   $0x3b, %rdi, %rbp
        movq    %rbp, 0x30(%rsp)
        movq    0x18(%rsp), %rax
        xorq    %r9, %rax
        movq    0x20(%rsp), %rbp
        xorq    %r9, %rbp
        andq    %r8, %rbp
        negq    %rbp
        mulq    %r8
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    0x40(%rsp), %rax
        xorq    %r11, %rax
        movq    0x48(%rsp), %rdx
        xorq    %r11, %rdx
        andq    %r10, %rdx
        subq    %rdx, %rbp
        mulq    %r10
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        shrdq   $0x3b, %rsi, %rcx
        movq    %rcx, 0x10(%rsp)
        shrdq   $0x3b, %rbp, %rsi
        sarq    $0x3b, %rbp
        movq    0x18(%rsp), %rax
        movq    %rsi, 0x18(%rsp)
        movq    0x20(%rsp), %rsi
        movq    %rbp, 0x20(%rsp)
        xorq    %r13, %rax
        xorq    %r13, %rsi
        andq    %r12, %rsi
        negq    %rsi
        mulq    %r12
        addq    %rax, %rbx
        adcq    %rdx, %rsi
        movq    0x40(%rsp), %rax
        xorq    %r15, %rax
        movq    0x48(%rsp), %rdx
        xorq    %r15, %rdx
        andq    %r14, %rdx
        subq    %rdx, %rsi
        mulq    %r14
        addq    %rax, %rbx
        adcq    %rdx, %rsi
        shrdq   $0x3b, %rbx, %rdi
        movq    %rdi, 0x38(%rsp)
        shrdq   $0x3b, %rsi, %rbx
        movq    %rbx, 0x40(%rsp)
        sarq    $0x3b, %rsi
        movq    %rsi, 0x48(%rsp)
        movq    0xa0(%rsp), %rbx
        movq    0xa8(%rsp), %rbp
        xorl    %ecx, %ecx
        movq    0x50(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0x78(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        xorl    %esi, %esi
        movq    0x50(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rbx, 0x50(%rsp)
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    0x78(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    %rbp, 0x78(%rsp)
        xorl    %ebx, %ebx
        movq    0x58(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        movq    0x80(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        xorl    %ebp, %ebp
        movq    0x58(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rcx, 0x58(%rsp)
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    0x80(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    %rsi, 0x80(%rsp)
        xorl    %ecx, %ecx
        movq    0x60(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0x88(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        xorl    %esi, %esi
        movq    0x60(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rbx, 0x60(%rsp)
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    0x88(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    %rbp, 0x88(%rsp)
        movq    0x68(%rsp), %rax
        xorq    %r9, %rax
        movq    %r9, %rbx
        andq    %r8, %rbx
        negq    %rbx
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        movq    0x90(%rsp), %rax
        xorq    %r11, %rax
        movq    %r11, %rdx
        andq    %r10, %rdx
        subq    %rdx, %rbx
        mulq    %r10
        addq    %rax, %rcx
        adcq    %rbx, %rdx
        movq    0x68(%rsp), %rax
        movq    %rcx, 0x68(%rsp)
        movq    %rdx, 0x70(%rsp)
        xorq    %r13, %rax
        movq    %r13, %rcx
        andq    %r12, %rcx
        negq    %rcx
        mulq    %r12
        addq    %rax, %rsi
        adcq    %rdx, %rcx
        movq    0x90(%rsp), %rax
        xorq    %r15, %rax
        movq    %r15, %rdx
        andq    %r14, %rdx
        subq    %rdx, %rcx
        mulq    %r14
        addq    %rax, %rsi
        adcq    %rcx, %rdx
        movq    %rsi, 0x90(%rsp)
        movq    %rdx, 0x98(%rsp)
        movabsq $0xe000000000000000, %r8
        addq    0x50(%rsp), %r8
        movq    $0xffffffffffffffff, %r9
        adcq    0x58(%rsp), %r9
        movq    $0x1fffffff, %r10
        adcq    0x60(%rsp), %r10
        movabsq $0x2000000000000000, %r11
        adcq    0x68(%rsp), %r11
        movabsq $0x1fffffffe0000000, %r12
        adcq    0x70(%rsp), %r12
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %r8
        shrq    $0x20, %r8
        addq    %rbx, %r9
        adcq    %r8, %r10
        adcq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rax, %rax
        movl    $0xffffffff, %ebx
        andq    %rax, %rbx
        movabsq $0xffffffff00000001, %rdx
        andq    %rax, %rdx
        subq    %rax, %r9
        movq    %r9, 0x50(%rsp)
        sbbq    %rbx, %r10
        movq    %r10, 0x58(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x60(%rsp)
        sbbq    %rdx, %r12
        movq    %r12, 0x68(%rsp)
        movabsq $0xe000000000000000, %r8
        addq    0x78(%rsp), %r8
        movq    $0xffffffffffffffff, %r9
        adcq    0x80(%rsp), %r9
        movq    $0x1fffffff, %r10
        adcq    0x88(%rsp), %r10
        movabsq $0x2000000000000000, %r11
        adcq    0x90(%rsp), %r11
        movabsq $0x1fffffffe0000000, %r12
        adcq    0x98(%rsp), %r12
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %r8
        shrq    $0x20, %r8
        addq    %rbx, %r9
        adcq    %r8, %r10
        adcq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rax, %rax
        movl    $0xffffffff, %ebx
        andq    %rax, %rbx
        movabsq $0xffffffff00000001, %rdx
        andq    %rax, %rdx
        subq    %rax, %r9
        movq    %r9, 0x78(%rsp)
        sbbq    %rbx, %r10
        movq    %r10, 0x80(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x88(%rsp)
        sbbq    %rdx, %r12
        movq    %r12, 0x90(%rsp)
Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_inv_midloop:
        movq    0xb8(%rsp), %rsi
        movq    (%rsp), %r12
        movq    0x28(%rsp), %r13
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
        movq    %rax, 0xc0(%rsp)
        movq    %rbx, 0xc8(%rsp)
        movq    %rbp, 0xd0(%rsp)
        movq    %r9, 0xd8(%rsp)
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
        movq    0xc0(%rsp), %rcx
        imulq   %rax, %rcx
        movq    0xd0(%rsp), %rdx
        imulq   %rbx, %rdx
        addq    %rdx, %rcx
        imulq   0xc8(%rsp), %rax
        imulq   0xd8(%rsp), %rbx
        addq    %rbx, %rax
        movq    0xc0(%rsp), %rbx
        imulq   %rbp, %rbx
        movq    0xd0(%rsp), %rdx
        imulq   %r10, %rdx
        addq    %rdx, %rbx
        imulq   0xc8(%rsp), %rbp
        imulq   0xd8(%rsp), %r10
        addq    %r10, %rbp
        movq    %rcx, 0xc0(%rsp)
        movq    %rax, 0xc8(%rsp)
        movq    %rbx, 0xd0(%rsp)
        movq    %rbp, 0xd8(%rsp)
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
        movq    0xc0(%rsp), %rcx
        imulq   %rax, %rcx
        movq    0xd0(%rsp), %rdx
        imulq   %rbx, %rdx
        addq    %rdx, %rcx
        imulq   0xc8(%rsp), %rax
        imulq   0xd8(%rsp), %rbx
        addq    %rbx, %rax
        movq    0xc0(%rsp), %rbx
        imulq   %rbp, %rbx
        movq    0xd0(%rsp), %rdx
        imulq   %r9, %rdx
        addq    %rdx, %rbx
        imulq   0xc8(%rsp), %rbp
        imulq   0xd8(%rsp), %r9
        addq    %r9, %rbp
        movq    %rcx, 0xc0(%rsp)
        movq    %rax, 0xc8(%rsp)
        movq    %rbx, 0xd0(%rsp)
        movq    %rbp, 0xd8(%rsp)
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
        movq    0xc0(%rsp), %rcx
        imulq   %rax, %rcx
        movq    0xd0(%rsp), %rdx
        imulq   %rbx, %rdx
        addq    %rdx, %rcx
        imulq   0xc8(%rsp), %rax
        imulq   0xd8(%rsp), %rbx
        addq    %rbx, %rax
        movq    0xc0(%rsp), %rbx
        imulq   %rbp, %rbx
        movq    0xd0(%rsp), %rdx
        imulq   %r9, %rdx
        addq    %rdx, %rbx
        imulq   0xc8(%rsp), %rbp
        imulq   0xd8(%rsp), %r9
        addq    %r9, %rbp
        leaq    1(%r11,%r11,1), %rsi
        movq    %rcx, %r8
        movq    %rax, %r10
        movq    %rbx, %r12
        movq    %rbp, %r14
        movq    %rsi, 0xb8(%rsp)
        decq     0xb0(%rsp)
        jne     Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_inv_loop
        movq    (%rsp), %rax
        movq    0x28(%rsp), %rcx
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
        movq    0x50(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %r12
        adcq    %rdx, %r13
        movq    0x78(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %r12
        adcq    %rdx, %r13
        xorl    %r14d, %r14d
        movq    0x58(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %r13
        adcq    %rdx, %r14
        movq    0x80(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %r13
        adcq    %rdx, %r14
        xorl    %r15d, %r15d
        movq    0x60(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %r14
        adcq    %rdx, %r15
        movq    0x88(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %r14
        adcq    %rdx, %r15
        movq    0x68(%rsp), %rax
        xorq    %r9, %rax
        andq    %r8, %r9
        negq    %r9
        mulq    %r8
        addq    %rax, %r15
        adcq    %rdx, %r9
        movq    0x90(%rsp), %rax
        xorq    %r11, %rax
        movq    %r11, %rdx
        andq    %r10, %rdx
        subq    %rdx, %r9
        mulq    %r10
        addq    %rax, %r15
        adcq    %rdx, %r9
        movq    %r12, 0x50(%rsp)
        movq    %r13, 0x58(%rsp)
        movq    %r14, 0x60(%rsp)
        movq    %r15, 0x68(%rsp)
        movq    %r9, 0x70(%rsp)
        movabsq $0xe000000000000000, %r8
        addq    0x50(%rsp), %r8
        movq    $0xffffffffffffffff, %r9
        adcq    0x58(%rsp), %r9
        movq    $0x1fffffff, %r10
        adcq    0x60(%rsp), %r10
        movabsq $0x2000000000000000, %r11
        adcq    0x68(%rsp), %r11
        movabsq $0x1fffffffe0000000, %r12
        adcq    0x70(%rsp), %r12
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %r8
        shrq    $0x20, %r8
        addq    %rbx, %r9
        adcq    %r8, %r10
        adcq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rax, %rax
        movl    $0xffffffff, %ebx
        andq    %rax, %rbx
        movabsq $0xffffffff00000001, %rdx
        andq    %rax, %rdx
        subq    %rax, %r9
        movq    %r9, 0x50(%rsp)
        sbbq    %rbx, %r10
        movq    %r10, 0x58(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x60(%rsp)
        sbbq    %rdx, %r12
        movq    %r12, 0x68(%rsp)
        movq    0x50(%rsp), %r8
        movq    0x58(%rsp), %r9
        movq    0x60(%rsp), %r10
        movq    0x68(%rsp), %r11
        movl    $0x1, %eax
        movl    $0xffffffff, %ebx
        leaq    -0x2(%rax), %rcx
        leaq    -0x1(%rbx), %rdx
        notq    %rbx
        addq    %r8, %rax
        adcq    %r9, %rbx
        adcq    %r10, %rcx
        adcq    %r11, %rdx
        cmovaeq %r8, %rax
        cmovaeq %r9, %rbx
        cmovaeq %r10, %rcx
        cmovaeq %r11, %rdx
        movq    0xe0(%rsp), %rdi
        movq    %rax, (%rdi)
        movq    %rbx, 0x8(%rdi)
        movq    %rcx, 0x10(%rdi)
        movq    %rdx, 0x18(%rdi)
        CFI_INC_RSP(240)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montinv_p256)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        movq    %rdx, %rcx
        xorl    %r13d, %r13d
        movq    (%rcx), %rdx
        mulxq   (%rsi), %r8, %r9
        mulxq   0x8(%rsi), %rbx, %r10
        adcq    %rbx, %r9
        mulxq   0x10(%rsi), %rbx, %r11
        adcq    %rbx, %r10
        mulxq   0x18(%rsi), %rbx, %r12
        adcq    %rbx, %r11
        adcq    %r13, %r12
        movq    0x8(%rcx), %rdx
        xorl    %r14d, %r14d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   0x8(%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0x10(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0x18(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcq    %r14, %r13
        xorl    %r15d, %r15d
        movabsq $0x100000000, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        notq    %rdx
        leaq    0x2(%rdx), %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %r15, %r13
        adoxq   %r15, %r14
        adcq    %r15, %r14
        movq    0x10(%rcx), %rdx
        xorl    %r8d, %r8d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0x8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0x10(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adoxq   %r8, %r14
        mulxq   0x18(%rsi), %rax, %rbx
        adcq    %rax, %r13
        adcq    %rbx, %r14
        adcq    %r8, %r15
        movq    0x18(%rcx), %rdx
        xorl    %r9d, %r9d
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   0x8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        mulxq   0x10(%rsi), %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        adoxq   %r9, %r15
        mulxq   0x18(%rsi), %rax, %rbx
        adcq    %rax, %r14
        adcq    %rbx, %r15
        adcq    %r9, %r8
        xorl    %r9d, %r9d
        movabsq $0x100000000, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        notq    %rdx
        leaq    0x2(%rdx), %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcxq   %r9, %r15
        adoxq   %r9, %r8
        adcq    %r9, %r8
        movl    $0x1, %ecx
        addq    %r12, %rcx
        decq    %rdx
        adcq    %r13, %rdx
        decq    %r9
        movq    %r9, %rax
        adcq    %r14, %r9
        movl    $0xfffffffe, %r11d
        adcq    %r15, %r11
        adcq    %r8, %rax
        cmovbq  %rcx, %r12
        cmovbq  %rdx, %r13
        cmovbq  %r9, %r14
        cmovbq  %r11, %r15
        movq    %r12, (%rdi)
        movq    %r13, 0x8(%rdi)
        movq    %r14, 0x10(%rdi)
        movq    %r15, 0x18(%rdi)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montmul_p256)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montsqr_p256)

Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montsqr_p256:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        movq    (%rsi), %rdx
        mulxq   %rdx, %r8, %r15
        mulxq   0x8(%rsi), %r9, %r10
        mulxq   0x18(%rsi), %r11, %r12
        movq    0x10(%rsi), %rdx
        mulxq   0x18(%rsi), %r13, %r14
        xorl    %ebp, %ebp
        mulxq   (%rsi), %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        mulxq   0x8(%rsi), %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        movq    0x18(%rsi), %rdx
        mulxq   0x8(%rsi), %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %rbp, %r13
        adoxq   %rbp, %r14
        adcq    %rbp, %r14
        xorl    %ebp, %ebp
        adcxq   %r9, %r9
        adoxq   %r15, %r9
        movq    0x8(%rsi), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %r10, %r10
        adoxq   %rax, %r10
        adcxq   %r11, %r11
        adoxq   %rdx, %r11
        movq    0x10(%rsi), %rdx
        mulxq   %rdx, %rax, %rdx
        adcxq   %r12, %r12
        adoxq   %rax, %r12
        adcxq   %r13, %r13
        adoxq   %rdx, %r13
        movq    0x18(%rsi), %rdx
        mulxq   %rdx, %rax, %r15
        adcxq   %r14, %r14
        adoxq   %rax, %r14
        adcxq   %rbp, %r15
        adoxq   %rbp, %r15
        xorl    %ebp, %ebp
        movabsq $0x100000000, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r9
        adoxq   %rbx, %r10
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r10
        adoxq   %rbx, %r11
        movabsq $0xffffffff00000001, %rdx
        mulxq   %r8, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r9, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        adcxq   %rbp, %r13
        movl    %ebp, %r9d
        adoxq   %rbp, %r9
        adcxq   %rbp, %r9
        addq    %r9, %r14
        adcq    %rbp, %r15
        movl    %ebp, %r8d
        adcq    %rbp, %r8
        xorl    %ebp, %ebp
        movabsq $0x100000000, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r11
        adoxq   %rbx, %r12
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r12
        adoxq   %rbx, %r13
        movabsq $0xffffffff00000001, %rdx
        mulxq   %r10, %rax, %rbx
        adcxq   %rax, %r13
        adoxq   %rbx, %r14
        mulxq   %r11, %rax, %rbx
        adcxq   %rax, %r14
        adoxq   %rbx, %r15
        adcxq   %rbp, %r15
        adoxq   %rbp, %r8
        adcq    %rbp, %r8
        movl    $0x1, %ecx
        addq    %r12, %rcx
        leaq    -0x1(%rdx), %rdx
        adcq    %r13, %rdx
        leaq    -0x1(%rbp), %rbp
        movq    %rbp, %rax
        adcq    %r14, %rbp
        movl    $0xfffffffe, %r11d
        adcq    %r15, %r11
        adcq    %r8, %rax
        cmovbq  %rcx, %r12
        cmovbq  %rdx, %r13
        cmovbq  %rbp, %r14
        cmovbq  %r11, %r15
        movq    %r12, (%rdi)
        movq    %r13, 0x8(%rdi)
        movq    %r14, 0x10(%rdi)
        movq    %r15, 0x18(%rdi)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_fb_bignum_montsqr_p256)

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
// i = 0, ..., 255, each as x then y, both in Montgomery form (4 little-endian
// words each), 16384 bytes; the first 64 entries are the table of the previous
// version, which the fallback uses. Then, at offset 16384, the table program of
// p256_montjscalarmul (1616 bytes), which its table routine runs: per
// operation its number (in the order of the dispatch of that routine: mul
// sub sqr conj add dotsq neg sqr2dot dot triple) and the frame offsets of
// its operands, the output first (conj: the outputs C + Q and C - Q, then
// u, v, l, xc, xq, nq). 18000 bytes in all.
// ****************************************************************************

#if defined(__ELF__)
.section .rodata
.type S2N_BN_SYMBOL(p256_montjscalarmuldouble_VARIABLE_TIME_table), %object
.size S2N_BN_SYMBOL(p256_montjscalarmuldouble_VARIABLE_TIME_table), 18000
#elif defined(__APPLE__)
.const_data
#endif

        .balign 64
S2N_BN_SYMBOL(p256_montjscalarmuldouble_VARIABLE_TIME_table):

// 1 * G

        .quad   0x79e730d418a9143c, 0x75ba95fc5fedb601
        .quad   0x79fb732b77622510, 0x18905f76a53755c6
        .quad   0xddf25357ce95560a, 0x8b4ab8e4ba19e45c
        .quad   0xd2e88688dd21f325, 0x8571ff1825885d85

// 3 * G

        .quad   0xffac3f904eebc127, 0xb027f84a087d81fb
        .quad   0x66ad77dd87cbbc98, 0x26936a3fb6ff747e
        .quad   0xb04c5c1fc983a7eb, 0x583e47ad0861fe1a
        .quad   0x788208311a2ee98e, 0xd5f06a29e587cc07

// 5 * G

        .quad   0xbe1b8aaec45c61f5, 0x90ec649a94b9537d
        .quad   0x941cb5aad076c20c, 0xc9079605890523c8
        .quad   0xeb309b4ae7ba4f10, 0x73c568efe5eb882b
        .quad   0x3540a9877e7a1f68, 0x73a076bb2dd1e916

// 7 * G

        .quad   0x0746354ea0173b4f, 0x2bd20213d23c00f7
        .quad   0xf43eaab50c23bb08, 0x13ba5119c3123e03
        .quad   0x2847d0303f5b9d4d, 0x6742f2f25da67bdd
        .quad   0xef933bdc77c94195, 0xeaedd9156e240867

// 9 * G

        .quad   0x75c96e8f264e20e8, 0xabe6bfed59a7a841
        .quad   0x2cc09c0444c8eb00, 0xe05b3080f0c4e16b
        .quad   0x1eb7777aa45f3314, 0x56af7bedce5d45e3
        .quad   0x2b6e019a88b12f1a, 0x086659cdfd835f9b

// 11 * G

        .quad   0xea7d260a6245e404, 0x9de407956e7fdfe0
        .quad   0x1ff3a4158dac1ab5, 0x3e7090f1649c9073
        .quad   0x1a7685612b944e88, 0x250f939ee57f61c8
        .quad   0x0c0daa891ead643d, 0x68930023e125b88e

// 13 * G

        .quad   0xccc425634b2ed709, 0x0e356769856fd30d
        .quad   0xbcbcd43f559e9811, 0x738477ac5395b759
        .quad   0x35752b90c00ee17f, 0x68748390742ed2e3
        .quad   0x7cd06422bd1f5bc1, 0xfbc08769c9e7b797

// 15 * G

        .quad   0x72bcd8b7bc60055b, 0x03cc23ee56e27e4b
        .quad   0xee337424e4819370, 0xe2aa0e430ad3da09
        .quad   0x40b8524f6383c45d, 0xd766355442a41b25
        .quad   0x64efa6de778a4797, 0x2042170a7079adf4

// 17 * G

        .quad   0x97091dcbd53c5c9d, 0xf17624b6ac0a177b
        .quad   0xb0f139752cfe2dff, 0xc1a35c0a6c7a574e
        .quad   0x227d314693e79987, 0x0575bf30e89cb80e
        .quad   0x2f4e247f0d1883bb, 0xebd512263274c3d0

// 19 * G

        .quad   0xfea912baa5659ae8, 0x68363aba25e1a16e
        .quad   0xb8842277752c41ac, 0xfe545c282897c3fc
        .quad   0x2d36e9e7dc4c696b, 0x5806244afba977c5
        .quad   0x85665e9be39508c1, 0xf720ee256d12597b

// 21 * G

        .quad   0x562e4cecc135b208, 0x74e1b2654783f47d
        .quad   0x6d2a506c5a3f3b30, 0xecead9f4c16762fc
        .quad   0xf29dd4b2e286e5b9, 0x1b0fadc083bb3c61
        .quad   0x7a75023e7fac29a4, 0xc086d5f1c9477fa3

// 23 * G

        .quad   0xf4f876532de45068, 0x37c7a7e89e2e1f6e
        .quad   0xd0825fa2a3584069, 0xaf2cea7c1727bf42
        .quad   0x0360a4fb9e4785a9, 0xe5fda49c27299f4a
        .quad   0x48068e1371ac2f71, 0x83d0687b9077666f

// 25 * G

        .quad   0xa4a319acd837879f, 0x6fc1b49eed6b67b0
        .quad   0xe395993332f1f3af, 0x966742eb65432a2e
        .quad   0x4b8dc9feb4966228, 0x96cc631243f43950
        .quad   0x12068859c9b731ee, 0x7b948dc356f79968

// 27 * G

        .quad   0x042c2af497e2feb4, 0xd36a42d7aebf7313
        .quad   0x49d2c9eb084ffdd7, 0x9f8aa54b2ef7c76a
        .quad   0x9200b7ba09895e70, 0x3bd0c66fddb7fb58
        .quad   0x2d97d10878eb4cbb, 0x2d431068d84bde31

// 29 * G

        .quad   0x5e5db46acb66e132, 0xf1be963a0d925880
        .quad   0x944a70270317b9e2, 0xe266f95948603d48
        .quad   0x98db66735c208899, 0x90472447a2fb18a3
        .quad   0x8a966939777c619f, 0x3798142a2a3be21b

// 31 * G

        .quad   0xe2f73c696755ff89, 0xdd3cf7e7473017e6
        .quad   0x8ef5689d3cf7600d, 0x948dc4f8b1fc87b4
        .quad   0xd9e9fe814ea53299, 0x2d921ca298eb6028
        .quad   0xfaecedfd0c9803fc, 0xf38ae8914d7b4745

// 33 * G

        .quad   0x871514560f664534, 0x85ceae7c4b68f103
        .quad   0xac09c4ae65578ab9, 0x33ec6868f044b10c
        .quad   0x6ac4832b3a8ec1f1, 0x5509d1285847d5ef
        .quad   0xf909604f763f1574, 0xb16c4303c32f63c4

// 35 * G

        .quad   0xfd16847fdec67ef5, 0x742ee464233e76b7
        .quad   0x0b8e4134efc2b4c8, 0xca640b8642a3e521
        .quad   0x653a01908ceb6aa9, 0x313c300c547852d5
        .quad   0x24e4ab126b237af7, 0x2ba901628bb47af8

// 37 * G

        .quad   0x00467bc58cce08b5, 0xb636458c7f178d55
        .quad   0xc5748baea677d806, 0x2763a387dfa394eb
        .quad   0xa12b448a7d3cebb6, 0xe7adda3e6f20d850
        .quad   0xf63ebce51558462c, 0x58b36143620088a8

// 39 * G

        .quad   0xa9d89488a059c142, 0x6f5ae714ff0b9346
        .quad   0x068f237d16fb3664, 0x5853e4c4363186ac
        .quad   0xe2d87d2363c52f98, 0x2ec4a76681828876
        .quad   0x47b864fae14e7b1c, 0x0c0bc0e569192408

// 41 * G

        .quad   0x624d60492ed22e91, 0x6fdfe0b56f072822
        .quad   0xeeca111539ce2271, 0x98100a4fdb01614f
        .quad   0xb6b0daa2a35c628f, 0xb6f94d2ec87e9a47
        .quad   0xc67732591d57d9ce, 0xf70bfeec03884a7b

// 43 * G

        .quad   0x4ff23ffd248a7d06, 0x80c5bfb4878873fa
        .quad   0xb7d9ad9005745981, 0x179c85db3db01994
        .quad   0xba41b06261a6966c, 0x4d82d052eadce5a8
        .quad   0x9e91cd3ba5e6a318, 0x47795f4f95b2dda0

// 45 * G

        .quad   0x1ee426ccd5cd79bf, 0x0032940b946c6e18
        .quad   0x1b1e8ae057477f58, 0xe94f7d346d823278
        .quad   0xc747cb96782ba21a, 0xc5254469f72b33a5
        .quad   0x772ef6dec7f80c81, 0xd73acbfe2cd9e6b5

// 47 * G

        .quad   0x283c7513caa76097, 0x0a624fa936c83906
        .quad   0x6b20afec715af2c7, 0x4b969974eba78bfd
        .quad   0x220755ccd921d60e, 0x9b944e107baeca13
        .quad   0x04819d515ded93d4, 0x9bbff86e6dddfd27

// 49 * G

        .quad   0x21950b421ff6acd3, 0xffe7048453dc6909
        .quad   0xff4cd0b228766127, 0xabdbe6084fb7db2b
        .quad   0x837c92285e1109e8, 0x26147d27f4645b5a
        .quad   0x4d78f592f7818ed8, 0xd394077ef247fa36

// 51 * G

        .quad   0x508cec1c3b3f64c9, 0xe20bc0ba1e5edf3f
        .quad   0xda1deb852f4318d4, 0xd20ebe0d5c3fa443
        .quad   0x370b4ea773241ea3, 0x61f1511c5e1a5f65
        .quad   0x99a5e23d82681c62, 0xd731e383a2f54c2d

// 53 * G

        .quad   0x97359638546c4d8d, 0x5f9c3fc492f24679
        .quad   0x912e8beda8c8acd9, 0xec3a318d306634b0
        .quad   0x80167f41c31cb264, 0x3db82f6f522113f2
        .quad   0xb155bcd2dcafe197, 0xfba1da5943465283

// 55 * G

        .quad   0x258bbbf9e7305683, 0x31eea5bf07ef5be6
        .quad   0x0deb0e4a46c814c1, 0x5cee8449a7b730dd
        .quad   0xeab495c5a0182bde, 0xee759f879e27a6b4
        .quad   0xc2cf6a6880e518ca, 0x25e8013ff14cf3f4

// 57 * G

        .quad   0x3ec832e77acaca28, 0x1bfeea57c7385b29
        .quad   0x068212e3fd1eaf38, 0xc13298306acf8ccc
        .quad   0xb909f2db2aac9e59, 0x5748060db661782a
        .quad   0xc5ab2632c79b7a01, 0xda44c6c600017626

// 59 * G

        .quad   0x69d44ed65c46aa8e, 0x2100d5d3a8d063d1
        .quad   0xcb9727eaa2d17c36, 0x4c2bab1b8add53b7
        .quad   0xa084e90c15426704, 0x778afcd3a837ebea
        .quad   0x6651f7017ce477f8, 0xa062499846fb7a8b

// 61 * G

        .quad   0x3667eb1a7f4c04cc, 0x59556621a9404f84
        .quad   0x71cdf6537eceb50a, 0x994a44a69b8335fa
        .quad   0xd7faf819dbeb9b69, 0x473c5680eed4350d
        .quad   0xb6658466da44bba2, 0x0d1bc780872bdbf3

// 63 * G

        .quad   0xb8d3d9319ff91fe5, 0x039c4800f0518eed
        .quad   0x95c376329182cb26, 0x0763a43482fc568d
        .quad   0x707c04d5383e76ba, 0xac98b930824e8197
        .quad   0x92bf7c8f91230de0, 0x90876a0140959b70

// 65 * G

        .quad   0xdc2306ebfcdbb2b2, 0x79527db7ba66f4b9
        .quad   0xbf639ed67765765e, 0x01628c4706b6090a
        .quad   0x66eb62f1b957b4a1, 0x33cb7691ba659f46
        .quad   0x2c90d98cf3e055d6, 0x7d096ac42f174750

// 67 * G

        .quad   0x86f04d3b51f9c391, 0xc16d0c52a48a4ddd
        .quad   0xfc88362a891ea186, 0xe8218ad07de96a54
        .quad   0x2c735ac12f33af7a, 0x05af456a06620ae8
        .quad   0xde3ec728c30a96a0, 0xfd59d7eb9a8f62d9

// 69 * G

        .quad   0x9e5da11cc5e79347, 0x87986a54361bfe25
        .quad   0xc856868891e9ae09, 0x49d3ad05548efa2a
        .quad   0x987b0687f4eb5cf6, 0x9bea0d0f2655d14f
        .quad   0x2126ac553a8dd126, 0x6d37b1fa546fbecc

// 71 * G

        .quad   0xf19f382e92aa7864, 0x49c7cb94fc05804b
        .quad   0xf94aa89b40750d01, 0xdd421b5d4a210364
        .quad   0x56cd001e39df3672, 0x030a119fdd4af1ec
        .quad   0x11f947e696cd0572, 0x574cc7b293786791

// 73 * G

        .quad   0xae8f8fe1eeb03d1a, 0x2b34a7dc096fb852
        .quad   0x794922ef17e29b1a, 0xb2dacdf66ef82fce
        .quad   0xdb8dcc81f42911ee, 0xb871ba63e405ca09
        .quad   0xa66d92525e82d5b3, 0xc39725521af82878

// 75 * G

        .quad   0x616d2c02fb760095, 0xcfa8ca0e2a7aa6ab
        .quad   0xf123716223af72e0, 0xa22f8fbea42fd1f6
        .quad   0x5072758b78f3d040, 0x7be19f0ded4437a8
        .quad   0xe79807a770456a7e, 0x24a1bde1d0c2302d

// 77 * G

        .quad   0x0a2193bfc266f85c, 0x719a87be5a0ec9ce
        .quad   0x9c30c6422b2f9c49, 0xdb15e4963d5baeb1
        .quad   0x83c3139be0d37321, 0x4788522b2e9fdbb2
        .quad   0x2b4f0c7877eb94ea, 0x854dc9d595105f9e

// 79 * G

        .quad   0xa40206d330ff0e92, 0xdd306e2a05176f8b
        .quad   0x58f6428165f89e14, 0x5ed556aae89327fc
        .quad   0xc2b1870af8321bb8, 0x097a54ff99227b16
        .quad   0xd07370c450128375, 0xb75df5ec191a421f

// 81 * G

        .quad   0xd3a5d81fc63d5e79, 0x8e9d0af402ba3183
        .quad   0xb097c711165c6e4c, 0xe0beeb1aebff18d3
        .quad   0xfe657f130801937b, 0xa02dbc426fe5b29d
        .quad   0xcbdbfdb9cf290d1f, 0x7acf4419e85bc145

// 83 * G

        .quad   0x2c9ee62dc3363a22, 0x125d4714ec67199a
        .quad   0xf87abebf2ab80485, 0xcf3086e87a243ca4
        .quad   0x5c52b051c64e09dd, 0x5e9b16125625aad7
        .quad   0x0536a39db19c6126, 0x97f0013247b64be5

// 85 * G

        .quad   0x3646b0dd7e1ee314, 0xef617e0025af7677
        .quad   0x36bf2f65ea65641a, 0xabfc8457b5e11eff
        .quad   0x998dfac18f1192b6, 0xce91ee270142811b
        .quad   0xbb0066ae1f282369, 0x159751e2e1cbaebe

// 87 * G

        .quad   0x516329ff7b4d8b2c, 0xb856664a2d4b409b
        .quad   0x041252997f6b0670, 0x2bd0204360826caa
        .quad   0x010e522661ddbcb1, 0xcd07bc34c235d56c
        .quad   0xa8f439ab06e58e3e, 0xaf490825d5cff157

// 89 * G

        .quad   0xc1ee6264a7eabe67, 0x62d51e29fd54487d
        .quad   0x3ea123446310eb5a, 0xbd88aca74765b805
        .quad   0xb7b284be14fb691a, 0x640388f83b9fffef
        .quad   0x7ab49dd209f98f9a, 0x7150f87e7211e445

// 91 * G

        .quad   0xd81ad9386982f865, 0x27113bb4ae6a94b8
        .quad   0x4a39f02bbedd4f47, 0x0211de8fd5692705
        .quad   0xd587138c63c92f69, 0x2354719f6237fc68
        .quad   0xfa8a5b9b0b46a59f, 0x4a70abf75c554ed3

// 93 * G

        .quad   0x64cfdc70d9453d29, 0x0aeaca9afd36b1af
        .quad   0x4a278686e1639607, 0x0581b4711fdf2498
        .quad   0x82290e253d61f6d2, 0x20b021c3df219dc5
        .quad   0xff6c1a78f9a2852f, 0x435ac466954ffbb3

// 95 * G

        .quad   0x263e039bb308cc40, 0x6684ad762b346fd2
        .quad   0x9a127f2bcaa12d0d, 0x76a8f9fea974291f
        .quad   0xc802049b68aa19e4, 0x65499c990c5dbba0
        .quad   0xee1b1cb5344455a1, 0x3f293fda2cd6f439

// 97 * G

        .quad   0xdc90323bafceb64d, 0xda8cdb78397e43f4
        .quad   0xee848e1d2566805e, 0xf1ae5380578181c7
        .quad   0x2dc7b8e69c70c77c, 0x85f4d9c45b68b7e7
        .quad   0x84577f1f3260b767, 0x1fbd470f53cf3e69

// 99 * G

        .quad   0x2d037bf83f9432b4, 0xb1f1abb66a7b4371
        .quad   0x650522fd4a9a3b17, 0xbc438ae1a4e65b07
        .quad   0x31b57ea284693c04, 0x7ab58a3f75503e46
        .quad   0x03a3c2c7b98ff4b3, 0x4a673fe054fcd65a

// 101 * G

        .quad   0xb7a96e0a4ea6fdf7, 0xbbe914d3b99cd026
        .quad   0x6a610374c569a602, 0xe9b1c23914da499e
        .quad   0xb5f6f0feadc19a99, 0x731251826f21687c
        .quad   0x5a8a14644be77793, 0x94ce9e0adba8bfc7

// 103 * G

        .quad   0x564bdda6c71f8d02, 0xd0a875e919f7f72c
        .quad   0x57670e41bf619241, 0xf51ec8724c3c386f
        .quad   0x00aec19ee8bf7d17, 0x5df79360286166f3
        .quad   0xa6fae60930a4f924, 0x1429b1f8ae1d3ed8

// 105 * G

        .quad   0xde6ddcb77b371390, 0xcb11125c02a9ba44
        .quad   0xc08ec1602b1d28fd, 0x680d5abf65e03a86
        .quad   0xd5ec7bbbf5327839, 0xc87057ca3bce7fe5
        .quad   0x4e346db071cbfc97, 0xd3d6d111ee9e512f

// 107 * G

        .quad   0x2ca0ba9c3796f4c7, 0x3571e4d1592ce334
        .quad   0x28f9cdebe9f6e877, 0xee206023efce1a70
        .quad   0xb2159e08b76369dc, 0x2754e4260a7f687c
        .quad   0xe008039e02de2ff1, 0xccd7e9418ea700c1

// 109 * G

        .quad   0xaec63acbdd10edd0, 0xfd4f61e491ae8d13
        .quad   0xe7b092174df861f4, 0x3720b2475548de20
        .quad   0xaf419847ebf3df78, 0xe7229d8956cd660d
        .quad   0x0cd622baeb879899, 0x5fdaee391cab12c7

// 111 * G

        .quad   0xd87f4ae086653aa8, 0x327dac318072f08d
        .quad   0x098f37bb0832c416, 0x0cf804d77a9b6a20
        .quad   0x4b9c5438a67e2173, 0x1cc0d4cea23afa67
        .quad   0x270adcc57148b135, 0xf9af0acd904d4731

// 113 * G

        .quad   0xa125e6c1b7ebcb88, 0x3289e86e10ec0d40
        .quad   0xcc3a5ecb98353869, 0x734e0d078a2b0d3a
        .quad   0xe0d92e9a51933360, 0xfa6bcdb1786076b9
        .quad   0xd13cca90747f19ec, 0x61d8209d49f3a53d

// 115 * G

        .quad   0xad19e039119f6cab, 0xf15b920fa8dfce56
        .quad   0x8a2627c4851b5bc7, 0x7c3ff661d8ecca6e
        .quad   0xb9dd2bf2d5f5b5bf, 0x56b76c57baa43b27
        .quad   0xdc8df855fe2f4937, 0xe95dd9d8889821b2

// 117 * G

        .quad   0x08e4c4901b620dc4, 0x55a3bb1ad9699e92
        .quad   0x7890e8d547968833, 0xbbdbec7d79af29b1
        .quad   0x92750de73e51e1bc, 0x50cf6d11ad91a350
        .quad   0x9dc33392fa67285c, 0x2cdf7f854480ffe3

// 119 * G

        .quad   0x87af199e6cc47305, 0x062afb7c1e314dde
        .quad   0x2be22ba0f3a49fb4, 0x6ed0b988157b7f56
        .quad   0x8162cf502d653fd9, 0x17d29c64877b7497
        .quad   0xd7e814380f67b514, 0xfedf1014fe6ee703

// 121 * G

        .quad   0x14d7251a8c03e3f4, 0xd71602d5b0e5fe20
        .quad   0x27d2bf4f683b30d1, 0xe1a8d418f77f10e1
        .quad   0xa4941a1e76a0ead7, 0xff318484da0a4996
        .quad   0xaaf4d4e193394872, 0xae839cd80e99505c

// 123 * G

        .quad   0x62ea859803b58b02, 0x5a71497198a5ea8c
        .quad   0x1783d1b6917e4725, 0x2d7ca4d8f1e35487
        .quad   0x3f69b4d49b4d4324, 0xda04cc898e17ff54
        .quad   0x5870726c16e3e02a, 0xaeb9041c69e788c5

// 125 * G

        .quad   0xaab54cfc93740130, 0xf72dab6d225733fa
        .quad   0x04b76d2d1ed32559, 0xa9fe2396bb85b9cb
        .quad   0x128b0d24bf2219f0, 0x2292393b579f3ce2
        .quad   0x51dc5fac145ff0d5, 0xb16d6af8c3febbc1

// 127 * G

        .quad   0x36e84bb6dee35b41, 0x70e9016cdddfd928
        .quad   0x6072a061ae619f28, 0x15fe6a86904a36cf
        .quad   0x9ab6968bf6005965, 0xfd1c4a970ad602d0
        .quad   0xd0a8879244f403f2, 0x76759223abe3c14b

// 129 * G

        .quad   0x45d8fadf89a6b23c, 0x057dee066fffbbfe
        .quad   0x6dd5757b4774e5e2, 0xb44267fa47607091
        .quad   0xd254ac6fac739807, 0xb29bea93e4097eac
        .quad   0xde07a886ce2b1765, 0xa326800a6561e516

// 131 * G

        .quad   0x44359ac0ee931637, 0xd7af3ac7bef60c41
        .quad   0xd451e48e5c9a5a00, 0x879a858ede205114
        .quad   0xd32345065cfd0b21, 0x4d7bea68794a5062
        .quad   0xa4f7b9d729fc3993, 0xe838260e4e5ea446

// 133 * G

        .quad   0x97484c32e4d4b063, 0xbb397e446873506e
        .quad   0x233f2018e0c682b4, 0xff6bcbc968d12590
        .quad   0x97f470fd2357e496, 0x5c523069bcb4b614
        .quad   0xea33b10eea506661, 0xc1f96ddf04b09a83

// 135 * G

        .quad   0x9e57d734c45e9796, 0x153be80d1ab41bf5
        .quad   0xa3e0c36555031caa, 0x52cf34eba3294d40
        .quad   0x17832c7dff583ebf, 0xaaf7036866e40faa
        .quad   0x19ffe1c87f4b0fa6, 0xacb5d3bd9a663404

// 137 * G

        .quad   0xb7fecb5e72d4ed33, 0x20a22a805165f53a
        .quad   0x2cc11d879e158e90, 0x9e9cba4dba2cce03
        .quad   0x1bbe8b81a018c44b, 0xbc42febd20bd77a8
        .quad   0x952b4d839cea765f, 0x64e5294358c0dbe7

// 139 * G

        .quad   0x123cd8a509b785f9, 0x856402511edd29cd
        .quad   0xb60e95ac66e9882a, 0xf9107ec90f43caaa
        .quad   0x8f48fbb98b6601df, 0x3afdd0f11ceb4b35
        .quad   0x0a804b08f470ceec, 0x04310217b33d1017

// 141 * G

        .quad   0xe7319a1604954b44, 0x039c1b75c154a104
        .quad   0x58a557005a470317, 0xd3608e5e15e86af3
        .quad   0x865b9c5b5925d28d, 0x92f3bdeb2887e5eb
        .quad   0x9ad29e49646bfa23, 0x1abf07cae2c90eac

// 143 * G

        .quad   0x3f21dacbfeee0d22, 0x38cc5a162867812f
        .quad   0xfb482bb8863b12d5, 0x4838f777b417b0f3
        .quad   0xd0a0163f5403b490, 0xfed783986e3636a5
        .quad   0xfed128b6c8164faa, 0xbc0916804ff653a7

// 145 * G

        .quad   0x99af5cfefe873080, 0xbb41a9b517edeaf0
        .quad   0x6448d7bdac761ea1, 0xca5dc1a02219af0a
        .quad   0x7508b4d10ba7df53, 0x4186f17ae51252d8
        .quad   0x009ffd7cae9a0019, 0x52de55f86b32112d

// 147 * G

        .quad   0xcab32d59bb31fe40, 0x875cf0f53893ec5b
        .quad   0x41a4d820a3d14ecc, 0xcc3023737bb6f782
        .quad   0xf40f9faa82e13276, 0x207de89e8a75c2a6
        .quad   0xa3f2483c9d371c05, 0x7d5c6592c8588f2a

// 149 * G

        .quad   0xbfad3818b7c5ae8a, 0xefc278a4db8ad0a0
        .quad   0x43b83bd7159b6e9f, 0x0d6905d56096551d
        .quad   0xf73cab34323069ef, 0x80f4ad4b6eada798
        .quad   0x3893d4a8ef04ad92, 0xa62cfc3fdc7e0d78

// 151 * G

        .quad   0x02b8ab7500d22061, 0x6fc8292b00267f28
        .quad   0x892717d7b43d01f6, 0x0db84b08deab769a
        .quad   0x7bce6e253341e324, 0x8498b3130aed2186
        .quad   0x3c3e759e1e3a8b1e, 0x413ef0e849e8ecd3

// 153 * G

        .quad   0x45922aede1b0d9f5, 0xe3cec6011d52c62f
        .quad   0xd9140c37d2cc8869, 0xdeac1e2583fe435e
        .quad   0xa7f219a5d5065970, 0x14bfd6e7f6eac893
        .quad   0x1c65b6cf87259935, 0xf1f815624409735c

// 155 * G

        .quad   0xa8d342dee31ab219, 0x58e56c31231b83b7
        .quad   0x588a5ac5357f517d, 0x9fe3ed111fa78892
        .quad   0x7ce350b93a299f46, 0xb200d300d96ea7b6
        .quad   0x13535f43a2ed141b, 0x54598b747335dc58

// 157 * G

        .quad   0xa5cf2f53fae06ebc, 0x03e53ec1989e4964
        .quad   0xcf850164cbe3f981, 0x3790d90ab29b5a09
        .quad   0xfbdfba2c032f0751, 0xa7614b52dfab2ec6
        .quad   0x0d6285a1e4812729, 0x77117650aa964c7a

// 159 * G

        .quad   0x7370cdcfeb6f06d6, 0x44aed8c505b860e0
        .quad   0x6fdd5f8a955ce458, 0xc902d5cb6c25882d
        .quad   0xa8a4ec69cfe28f37, 0x5e025cd92b44ff84
        .quad   0xbcfe87d283b3f249, 0xef54e3fcf9e8dce7

// 161 * G

        .quad   0xde2e3b75e4a7de45, 0x43064b46e031ec7d
        .quad   0x1e4d655a15c4e268, 0x45f8a63909cdc5ec
        .quad   0xf66f0c9cc2fa2cb9, 0xf3f67cf95a6a27c2
        .quad   0x79ff7c51c64e6eaf, 0x13a4fb3a128766b5

// 163 * G

        .quad   0x7c112439562ba952, 0xd4a7dad431d0a8ce
        .quad   0x6cbe139277f1b401, 0x8d8a8907d4bd470d
        .quad   0x8224fa8f727866ce, 0x3fb96a11a34a7265
        .quad   0x9f872eadbaf2a7a4, 0x2734a68e3fd22f28

// 165 * G

        .quad   0xe91bab76bcc86ad2, 0xa5403f8b9c9cef95
        .quad   0xb963d4f38f067d12, 0x5efa9e0f0d2793f6
        .quad   0x86b23ba8a76e5e25, 0xb15bd9e03affc453
        .quad   0xf6c0ad805776542f, 0x25d026e4145dc30f

// 167 * G

        .quad   0x25d4d5b50752e7c6, 0xc3c9dfb325ae272b
        .quad   0x480012da1bc27c04, 0xcaefff38abd77d0f
        .quad   0x95294ff5bf975acb, 0xda28f6903bd5f9b9
        .quad   0x13e62404489dca02, 0x9ef2c4917e92271e

// 169 * G

        .quad   0x4c642278cde85d86, 0x29cac5da84af5d69
        .quad   0x2cbf3bea9ff7a057, 0x3ccf314e05a3ed0d
        .quad   0x4a2cdbc7483911e2, 0xd39202155f0a60e7
        .quad   0x4eff5a871a2de65b, 0x9d3a9565e4f3d2a1

// 171 * G

        .quad   0x4a2e77a8f43dddcb, 0xeb62ec3f800a4b6b
        .quad   0xf99c4406fd357099, 0x293394d37948e690
        .quad   0xba27dd7466f61b38, 0xa5b23d71492b02f9
        .quad   0x1c98d5943ed6bbd2, 0xec0d43029e46561c

// 173 * G

        .quad   0xe4e632a472f86362, 0x1b7672690157eb61
        .quad   0x090dc481cc296977, 0x5b5eb3a4878085c8
        .quad   0x4562fda0ea981b91, 0x29c5fb70323a1e1c
        .quad   0x497ce7b79ebdac87, 0xe71b327e45320dd5

// 175 * G

        .quad   0x029fc41ca24b5f7f, 0xe94ec19b0801db99
        .quad   0x56be9e05ee43bdae, 0xe7e3af3f6cad4049
        .quad   0xbb294c1967ad20aa, 0x185ec50795886469
        .quad   0x91bb4adfb4fbd595, 0xe95f8615820b6d8f

// 177 * G

        .quad   0x7f3b4dab9f6527ef, 0xb131b783e02067f8
        .quad   0xe8d5c495bd650082, 0x6782c95213886452
        .quad   0x20645c0bbe9cd781, 0x50f8b8750ed2c23f
        .quad   0x3984d4d2e0115e04, 0x3d9083fb7f4ceb38

// 179 * G

        .quad   0xcda0b99e816307d2, 0x235b7e71554fc52f
        .quad   0x986131c757c17902, 0x6e6471be9e06abab
        .quad   0x54ed8cb5c3a40c18, 0xf98adc48b03cdb83
        .quad   0x3b3e520d4e95a091, 0x04409b44b11f94bb

// 181 * G

        .quad   0x451eb127f00de2e0, 0x3801438c66668d24
        .quad   0x3ac0566f68e8eebf, 0xdf1cc8eb80125e3c
        .quad   0x097156c43df7d040, 0x820b57b8a2de2f0a
        .quad   0x9b06d77b13bf412b, 0x44063f4f8ba783c7

// 183 * G

        .quad   0x1abca512c00a3ec5, 0x2d1ae5bce1ca0151
        .quad   0x1f2283310f9d10a3, 0xab071efb460caed3
        .quad   0x9aa897239c20d689, 0x78b388a665b9fc54
        .quad   0x2bfcbdd786227be6, 0x93eee05e46bc72b7

// 185 * G

        .quad   0x9d5adf6deffd64de, 0x49b94110f55a405a
        .quad   0xb9cf820598c7af30, 0x60ae7db922d4f0a6
        .quad   0x0d0dcb43c7fdece0, 0x92862f92b4d00ae4
        .quad   0x63829e08c1060c6b, 0x02094381461872fc

// 187 * G

        .quad   0xcbd7accf35fab9ee, 0x09529f15eacef129
        .quad   0x3efab6a0eb1108c0, 0x1debe929d4b66f57
        .quad   0xe22771d982228ed7, 0xb5b95f1768f15b7e
        .quad   0x83ef606f45cac02f, 0x8c4b92fbed6afb93

// 189 * G

        .quad   0x451421f22aaf72bf, 0x26761e7c7a9b0027
        .quad   0xeae044e1e2093c60, 0x5c6e7695b0a990e6
        .quad   0xbfd9b953ba0c0a27, 0x37f44fba68fc836a
        .quad   0xe0f25af16c4d82a6, 0x4462aeb6aeaa4adf

// 191 * G

        .quad   0x1db2583523bf16c5, 0xb5a45e0240abfb92
        .quad   0x16bbb23c02196ebd, 0xbca934a223495d10
        .quad   0x94a3973b97a7a75c, 0x143518b32d419bcc
        .quad   0xfc0a6b7162ed0ef6, 0xdf476018e8851937

// 193 * G

        .quad   0x13832c69662e97da, 0xcd8ce2b4aa2cd727
        .quad   0x74f2eb8ccf1a7dc0, 0xf4d7fbbf459a2e53
        .quad   0x22753cbb1381e6a4, 0x4fc9ce29547b8688
        .quad   0x66c734b24cd190e4, 0x4fb516b9734a973f

// 195 * G

        .quad   0xa513cb983b07bd14, 0x76498eff02f03468
        .quad   0x2bb7eb63585137d7, 0x0466ea7325cc7b23
        .quad   0xe01d9523ec7c6299, 0xbc49f32d41571614
        .quad   0x060ac38e3e74a6fc, 0x5ed16392001cbaac

// 197 * G

        .quad   0xe5ca2589f9ff5a7a, 0x240b3b3a785fa633
        .quad   0x088dc130660d979a, 0x4b48fe9f2fd3c9ef
        .quad   0xf0ab66cf0f986225, 0xac9b262a22fa0c9d
        .quad   0x8b6b8bad35b878a2, 0x4c90e8855b895772

// 199 * G

        .quad   0x250f01c420432815, 0x1c3b6728b24f29cc
        .quad   0x41abf76113ffe5ec, 0x84665149fa9d03b8
        .quad   0x7c35fa68fb0cbd9f, 0xacf49f67338a2ffa
        .quad   0xccf2d7dae6f143b3, 0x09282b4909dd9c6e

// 201 * G

        .quad   0x350be567c85ab647, 0x60e10c8687d73937
        .quad   0x79d77d795f87004b, 0xf5cdf52eb3b8b82f
        .quad   0x654ad701064cbbbd, 0x41387d8ff1a840d2
        .quad   0xa6c5054585ca177e, 0x75a4de7bbb4b88b4

// 203 * G

        .quad   0x3a56282911b747eb, 0xbcb17625d2d249f0
        .quad   0x666acb6e14b47dd9, 0xecdf63c461eaea54
        .quad   0x38ab47f80659f519, 0x9de92e9c26f1a072
        .quad   0xd570f6614da11b20, 0x58e417c8ef2d5fcd

// 205 * G

        .quad   0xa479d917eb6f2dba, 0x5d1289b7e40b2b70
        .quad   0x6a7d668925e5cb18, 0x3729037f1bc7d5fb
        .quad   0x5fd8c5d2d8cc97b6, 0x158b57083acaa787
        .quad   0x3e5693ac79c08449, 0xd0ae7aed159916a5

// 207 * G

        .quad   0x7dfbb6c0a6df520e, 0xe39533bb4ddd1e84
        .quad   0xbe25aac1f44653c5, 0x4b65d579209241f9
        .quad   0xedb34f5f8648ad7a, 0x2674b77eabbda12a
        .quad   0x0989b17423ead44d, 0xbd0fa4c5c49a183a

// 209 * G

        .quad   0x716d2c381ac9656d, 0x3861ac24658c8d98
        .quad   0x705c516ee9250d94, 0x948ceda6b1571fae
        .quad   0x4fc7b2b0db5ee109, 0xfbc80efc281089b5
        .quad   0x2ba6730f4cd7f66a, 0x87bcaf9d4d71912b

// 211 * G

        .quad   0xcdd121a7a4da0512, 0x4ef507bbaa5303f6
        .quad   0xb84ecd021bbe5f09, 0xda80bf3c3eda0ed0
        .quad   0xe834cf7977207aef, 0xaca637503f15bf97
        .quad   0x110e4295c3de245a, 0xf7cc3bd56dd117e0

// 213 * G

        .quad   0x687cc90c9ebec0d7, 0xa094af091e29c51b
        .quad   0xb288d3500f5fae25, 0x85ef1ce3404a9373
        .quad   0xa4b6ee055e671536, 0x7886a321066fcbfc
        .quad   0x6ce84b2f9541e5e1, 0xdb6eccaf85419d49

// 215 * G

        .quad   0x928b83f56a7928e3, 0x9a98ad7498be85a6
        .quad   0x6ab45d6008b33f84, 0x4bdfc8c269c75813
        .quad   0xc25dda94fe42b52b, 0x52d96987ab58cf4e
        .quad   0x90cd76f5261f4a14, 0x3958e9f734a8e2d6

// 217 * G

        .quad   0xf87bc5ad5f28c781, 0xf1d84a3ac6fa266a
        .quad   0x16a11da19e8b432d, 0x4882444f6746eb37
        .quad   0x5bf07c383c7010fb, 0xb55d9dbab5a9f97f
        .quad   0x1c0ce37547cd166b, 0xe0796e9576678b23

// 219 * G

        .quad   0xbc572366625fcdcf, 0x99854dccd0125229
        .quad   0x636fed139a845606, 0x31dcc27c1a32ab23
        .quad   0xc1bb6b28d0c74d67, 0x8cf9f549b7f2db89
        .quad   0x53fa58b2c5973373, 0xcb4c852a2e55f478

// 221 * G

        .quad   0xf9f5d6235e0833b4, 0xc645535a3eec934f
        .quad   0x17dfef4891905168, 0x73df276609157684
        .quad   0x17a22c379e58cc1f, 0x52b52cdd5508f08d
        .quad   0xe1c4006a8a37b4f5, 0x693d2fb981e5c936

// 223 * G

        .quad   0x70ad14e478a414b2, 0x52b72e920cbaa1d8
        .quad   0x10edd1eab6bb6fdb, 0x12acba6ffd78c821
        .quad   0x8fdb75e81458fa14, 0xc423d4209dee8c5e
        .quad   0x9a8463f594b6104a, 0x2fde2be6ccee9be8

// 225 * G

        .quad   0xd342772ba208937e, 0x314ab8b270a558cc
        .quad   0xb2b0ecee615717a3, 0x8d0b9db03dd54a93
        .quad   0x15209b1771a6db88, 0x33c8931c58a1afe7
        .quad   0x79e3b6e4ec4ec6d8, 0x67efbe60ef1f485d

// 227 * G

        .quad   0x28f1c5850749f50f, 0x132386a41e5b1f5b
        .quad   0xab78aec2ba5ff74a, 0x711754a9e7586d35
        .quad   0xc2385603c92d5178, 0x5bf37c09f346333d
        .quad   0x4207c33a2d8da734, 0xf1a7ab09f4c09ce8

// 229 * G

        .quad   0xc481bb9a9c7c0b4a, 0x026d81beb30f0a99
        .quad   0x41392ad87a1b381b, 0xd44754a5b15579f6
        .quad   0xb02e68377d8f660a, 0x6add4477dbc8d5b4
        .quad   0x3b4efe824d66bcec, 0x78964c0109d0dca3

// 231 * G

        .quad   0xd14a7d4ed85221e5, 0xe4c19c52bc99037b
        .quad   0x2fc47aa11e9ac3f7, 0x72ffff6cc750eb1c
        .quad   0x85e5c154b5acf60e, 0x70a430a674ce0518
        .quad   0x7675dc40e5be466a, 0x04c20577c4dd37c5

// 233 * G

        .quad   0x1cf4bc889e301ad0, 0xa7944fb957cb0179
        .quad   0xcc61f9607ec4da1c, 0x50285056cf7320cd
        .quad   0x5f28f104d2915739, 0xc5455e159924620b
        .quad   0x8af71a68c220710f, 0xcc37f43f6beeef82

// 235 * G

        .quad   0x2c19d407951c9dae, 0x26f6677560b1f6a6
        .quad   0xe28ff62755e0a043, 0x62a5dd6c6d0a0e81
        .quad   0xa7410810a33f4118, 0xa66dadf9c0eea589
        .quad   0x099acd6994d9dff5, 0xb163484c4b773ed6

// 237 * G

        .quad   0xb3626b376a14abf2, 0xdad486944800400d
        .quad   0xdf0f9eaa420c372c, 0x66e06bc387c49165
        .quad   0xa8ec8d58d43ace09, 0xc70afa05bd88bdc6
        .quad   0x02c3ea7530406b65, 0x34d831e2567af8c0

// 239 * G

        .quad   0xddffb87cd2ea70b4, 0xa8a308276bfb1c75
        .quad   0x3fc8f84507d345f7, 0xa3c8220107c99374
        .quad   0xe3861a478e52c633, 0xa3fa73352f93120d
        .quad   0xb86b05b93165ed5c, 0xc03f5880b306733d

// 241 * G

        .quad   0x57ab12a3984e3fdc, 0x239ac554a6f45aa0
        .quad   0x602ad857b33face5, 0x8b5281c23a403957
        .quad   0x94e5c07608eae36a, 0x6da18f730dc9bc05
        .quad   0x0623fbb15ad7d1cb, 0x4eeec087883d0a20

// 243 * G

        .quad   0x89563b16e5eb7376, 0x66e222f7902e6580
        .quad   0x81b721c8aad80c7f, 0xcbf9a33475dd4fa6
        .quad   0x868c6a6448415259, 0x3d98f8ae3cb46440
        .quad   0xd1fea41d1cdf5428, 0xaf04660861baf8ca

// 245 * G

        .quad   0x8b1ca80abfaaa237, 0xa50cf163c75f7cdf
        .quad   0xe6b2acc791b00b68, 0x7228e388634880b1
        .quad   0x587ab652445c587e, 0x6dd44e83d2f8e1b1
        .quad   0x713b2f6eeddc8968, 0xf726f0528a0a053b

// 247 * G

        .quad   0xb6eec90dd7ac2b21, 0x247cba7a8c6d3b2c
        .quad   0x61ed6b9d1d8e3318, 0x902a5e7d7f736944
        .quad   0x1d880838d4192bf2, 0x23420a8a984ad887
        .quad   0x5c1890f6dc485297, 0x901ec12c8d708602

// 249 * G

        .quad   0x73574daa9aafa426, 0x9947de6d58a4aa0a
        .quad   0x917355bf343f4f94, 0x40ff8852a0794f94
        .quad   0x04a7835ef6b226dc, 0x93b55bbd1bb763fe
        .quad   0xa3578393e08b0053, 0x7181a69f82ef44fd

// 251 * G

        .quad   0x53c55500d5a12003, 0x159930c6c157fc81
        .quad   0x89a73fb5c90926c8, 0x9d7f42388b54e950
        .quad   0x37c3e7616d95d509, 0x323da0a871d5a1a1
        .quad   0xb4ddbc782b9cce10, 0x2b585aed6f4b006a

// 253 * G

        .quad   0x97dc759973ee3a46, 0x37772bd58cb5a5be
        .quad   0x85a3f3a483a17e4a, 0xfb4941415324b823
        .quad   0x672a65542cf3d3d9, 0x7d10aabc28ca9ca5
        .quad   0xf7b308e923c80c39, 0x62667900cb32e3fd

// 255 * G

        .quad   0xe111f348c06526e3, 0x03a1b36d48c557c1
        .quad   0x75100ef697e0fa40, 0x5aab7f880a0da5f9
        .quad   0x08f5bab01dea81eb, 0x8d834fb052309bef
        .quad   0xc0acdfc5134422d5, 0xb7b5e68517df49ae

// 257 * G

        .quad   0x2be805298b669f5c, 0x2413095dc3381e17
        .quad   0x0065bc7dc41d5df3, 0x4956c53981fcf418
        .quad   0x8c0bbb286a8d8ade, 0x45bbb9b7d06205b2
        .quad   0xbceefe86f023fd60, 0x8925131b8a9b9db5

// 259 * G

        .quad   0x6a627dddb07d1121, 0x54b2138485422143
        .quad   0xce0cf46d46fac519, 0xcfd040955b88e720
        .quad   0x057de43c8f5c5358, 0xa840edb55a210d38
        .quad   0x1bd797cef614f744, 0xeca274a8df179dfa

// 261 * G

        .quad   0xbff5fe52f84091ed, 0x90e8cad7d197b71f
        .quad   0xb97b8523564aa4e7, 0x453c79173d3b8d45
        .quad   0xbfd43b90fbfdf621, 0xcfc46a579a597b57
        .quad   0x97458629ca251b9e, 0x2441ee53917ee624

// 263 * G

        .quad   0x667027d0343d4e8f, 0x263f030f1e843bfc
        .quad   0x84c45b9211e6234f, 0xccca0dd327c7ef95
        .quad   0x9ddeead776f09514, 0xbe8b495e1eb2f602
        .quad   0x5b0b101bac8c8c53, 0x87c7f15fe32d1d7f

// 265 * G

        .quad   0xd1c91f1c120dce7d, 0x8d4391b617218941
        .quad   0x74258a8124e35c36, 0x629ed75e5cd9f70a
        .quad   0xf03c6819bf8ca726, 0xaba5edbe18532ea5
        .quad   0xe2f29fc6c18dde73, 0xfa7804a77ee39b11

// 267 * G

        .quad   0x3c51b9caa763b25b, 0x88eb9b02d07d92f4
        .quad   0xa5ddbf091b0ea795, 0x8b3b75f504b324b2
        .quad   0xbd41110447d614cf, 0x28d1c54ce5a9fc16
        .quad   0xb277c8501b8a9c3d, 0x1cb5b8c0ae5431a3

// 269 * G

        .quad   0x1260cb930f070a59, 0xafdbfe9c97723bee
        .quad   0xbfdcd7753902e0fe, 0xa7aecb4e60176fc8
        .quad   0x34b9a600823375e6, 0xbfb0f943fece1c15
        .quad   0x412f85101a5003e2, 0xca27e53742455463

// 271 * G

        .quad   0xb523048577e0d21f, 0x8dd6117b87b9eef5
        .quad   0xac61460041df09d8, 0x2112edff7abbb4b5
        .quad   0x457faa3766dace75, 0x381a0681c3c6c67e
        .quad   0x059e5c3ef6d0c516, 0x322eafd3ab8c1e50

// 273 * G

        .quad   0x64936cef01950ca4, 0xb606b5a30283bb54
        .quad   0x04f371a290cd4da8, 0x17abab5af48dcd72
        .quad   0x23f2f36ba752bcb4, 0x81cefb8d36da7945
        .quad   0x0619ae5ef449bf09, 0xa48a3cc5c6882832

// 275 * G

        .quad   0x3d058ae32625a68e, 0xd7ddc4dc77e99bef
        .quad   0x5db4d57f6e746650, 0xa32987a4d39a5f74
        .quad   0x47fd19d729bc4c40, 0x2645c43512c31d00
        .quad   0x7a9716896e532ef8, 0x4041bd2ec902afe6

// 277 * G

        .quad   0x76991a74be462c16, 0x525482e759e515c0
        .quad   0x6e67df1dab618489, 0xe5cbf3f81b41cbcb
        .quad   0x65999e5a10332942, 0x6b1520021436d1b1
        .quad   0x570dc394aaa681b1, 0x27958efd43180913

// 279 * G

        .quad   0xb69d5f55cf882120, 0x834d36fcac18c090
        .quad   0xd1d84d2fabc18a7b, 0x61c4f772955d0b0b
        .quad   0x7412b01ccf43e231, 0x1a159c3b341ebdc9
        .quad   0x615b07f796cea622, 0x7fda67f39cdf8a8f

// 281 * G

        .quad   0x2df216f3d41e53a9, 0x75be7b7ba97a56bc
        .quad   0x8d51bfbf284a754f, 0xf1b06e389fc1c700
        .quad   0xdd8df02d92087b87, 0x4c02e0854d050290
        .quad   0xea0536fc122e2d30, 0x7a56523e3d65568d

// 283 * G

        .quad   0x31bdebb2c57c402d, 0x1b0e700c3ece3319
        .quad   0x24a27ce7b49ece2a, 0x59fff4fb3198076f
        .quad   0xd55b028978b7dba6, 0x9702990a2b9c4c64
        .quad   0x2b9f62359a9c90d6, 0xa413675e757b9775

// 285 * G

        .quad   0x4e81e867b9af7ffc, 0x7eb81fe35aeb17d6
        .quad   0x6ed6beb6e2d937d3, 0x53cac5ce0c05c726
        .quad   0xcc18782ce53c2bb3, 0x1f9d79c580224531
        .quad   0xe11afabe06dda1ed, 0x3fd686e4a34b1ed6

// 287 * G

        .quad   0x84a6a3d0d6b4fe23, 0xb4835d4672296d3e
        .quad   0x272e470b94bf0e09, 0x8bcbef5f6d80f73c
        .quad   0xd994b92a8296a838, 0xb155a2ba7a75a985
        .quad   0xfc88f792bff4f908, 0x340b4d8ed3028f54

// 289 * G

        .quad   0x41531477b0f9f08a, 0xdb6179d50f92513b
        .quad   0xf7053928e4349b71, 0x790e4e4fa82a5d0f
        .quad   0x30adde2a5de1c9ef, 0xb35f4924fc1c3afb
        .quad   0x3b2b82a4174e01d3, 0x6567036edf0c5767

// 291 * G

        .quad   0xe99b78b7a9e04823, 0xe733db85eb74078d
        .quad   0x8fa1dad937780396, 0x51cf329864935a25
        .quad   0x46988f609e4e6194, 0xd569903de3481168
        .quad   0x71a380d3e0e825cc, 0x6ab53205c21af31b

// 293 * G

        .quad   0x3a7150c44e939a62, 0x698f8bddf1a54ad8
        .quad   0x439931aadbf08abb, 0xfce309b7c24ed6d3
        .quad   0x299ec09791ef6564, 0xc64ff18ccd0b97d8
        .quad   0x08ca3ba644c277b6, 0xe048a7f63125296d

// 295 * G

        .quad   0x2b193ac85d0cd878, 0x9ace118b586ae112
        .quad   0x06fceba2c647cfa8, 0xa87a70ad666b1e78
        .quad   0x77ed69d37f0aeaf5, 0x50f321d966d016b4
        .quad   0x63463fa56afafb96, 0xe04fb28ffe7f3e1a

// 297 * G

        .quad   0x84d753bd9995ffcb, 0xe038f51cd5e43bf3
        .quad   0x33439d4391e6e15b, 0xa722d6de7356b477
        .quad   0x727a4fa8a09e0ca4, 0x593cf9a2c4d74f34
        .quad   0x696a0cc605adafda, 0xcf53b4dbd7fcfd40

// 299 * G

        .quad   0xa521291496bd45b4, 0xcdb96f5078d5f76d
        .quad   0xd7d5a84a4af0e31e, 0x42e70717939a8b75
        .quad   0x69137c7279782ef7, 0x405ebe3bea9a6504
        .quad   0xb50037a07d50e4d4, 0xd7c8d4e3d8197f6d

// 301 * G

        .quad   0x6209475fde097b9f, 0x86ecc1f725fd3cec
        .quad   0x8d7d9084e7f393a9, 0x8ef65fa229411a01
        .quad   0x8f746ab9425fe300, 0x95f02495f5246328
        .quad   0x206f8e0a158d3dc0, 0x0355cff9b9c6df0f

// 303 * G

        .quad   0x0ebee9529d19cbb0, 0x4a7438eeca3ed438
        .quad   0x49b4cdd8de8b4af2, 0xd574e7385da2877b
        .quad   0x3cb838ae74108153, 0xb377f34cbb0a2ac0
        .quad   0x9ac9f24576ffaefd, 0x9ffcbef1de34eb67

// 305 * G

        .quad   0xfaf2c8c8dff4e4dc, 0x785ebb70377e1bc2
        .quad   0xe2984b04b7fe14e0, 0x02f373d93f91d307
        .quad   0x04744cb9f5ca0985, 0xadf364861756bc7e
        .quad   0xeee8a617653a2363, 0x016273c32b347066

// 307 * G

        .quad   0xf047c1cae8d79c5a, 0x75b4110724949495
        .quad   0xfc8832ce8a6317a1, 0x877ecb1f81090924
        .quad   0xdfbbbce5cc0ae8c8, 0x867c4b1e2c77c3ce
        .quad   0xf2dfcc3782757770, 0xb7335d7db35eb5b0

// 309 * G

        .quad   0xd5c4e870d4db628e, 0x2584f7a422f50da5
        .quad   0x1c5b2f9268cc2105, 0x91747e441fe68454
        .quad   0x89cbbe459ebe0fbb, 0xa6567334d1bf4df9
        .quad   0xd9d8a6fa701593d1, 0x34de3445a1cc1350

// 311 * G

        .quad   0x331e9a1399721da1, 0xab48c677f6eb9c2e
        .quad   0xeff9c2e51103c239, 0xd4a29ad1f04497d0
        .quad   0x69058e8cebdb093a, 0xec1243e4d6a81da4
        .quad   0xd9615651b4036e27, 0xb8983a5762bd0368

// 313 * G

        .quad   0x7373d43feea92463, 0x1d190b8d9a574c26
        .quad   0xfff03aca2229d6fb, 0xa356fdaa383d41cd
        .quad   0x1858bcf4e399bbc0, 0x32e67354066211dc
        .quad   0x4a801b4fda580a72, 0xaacd689ecefd4947

// 315 * G

        .quad   0xd4389299f7674569, 0xc939f7769f42ec44
        .quad   0x103c61dad3ed9406, 0xf6e09a0f2dc78cb5
        .quad   0x545ccb80688fdeed, 0x80d33335dad06d5e
        .quad   0xdfa886efb5d78a50, 0xd1d87b1885df4471

// 317 * G

        .quad   0x5b372794f8d97a21, 0xa029d697744cd0bb
        .quad   0xc82062ef7cd5a1a0, 0x6fd388236be64fc2
        .quad   0xe3dc61a57242fe93, 0x5ea182325ea1fb4a
        .quad   0x233d8d7b286d1d45, 0x424cf174c47adb91

// 319 * G

        .quad   0xd333d7bf47cdc6d7, 0xd732134903390176
        .quad   0xed38807d693a5443, 0x760b775d54ee86b7
        .quad   0xeba9ab6fa0fe9684, 0xbdd4b10207bf9741
        .quad   0x2e63f31e4ef8bd76, 0x293c47c5faa0e787

// 321 * G

        .quad   0x34ce32e936836a3d, 0xfc4e6b0648b4a016
        .quad   0xc0a8209ab723a7e4, 0x0b40a6ee9856a28e
        .quad   0xadb8ad9684f2df64, 0x5072cadb9123cfe0
        .quad   0xeccce05dfd220707, 0x5fac790b0a621fef

// 323 * G

        .quad   0x6189867b4dc3dd5e, 0x1bad041aaadf6f49
        .quad   0x17951ac80b015908, 0x2994ec07b5b5f5bf
        .quad   0xf721e522a0c21981, 0xb0c7f4fefc2a62b9
        .quad   0x8ac7eb5b048b9a97, 0x7981c9a08363dc17

// 325 * G

        .quad   0x7a2a0aef8b9ef3b0, 0x5061d6d231efd764
        .quad   0x4afae8330cc708ce, 0xf5480b7abd4c4b3a
        .quad   0xe197b71469a18260, 0x549c30dc0e50ea22
        .quad   0x4faf112857f08041, 0xb28763aedba113d7

// 327 * G

        .quad   0xa94b2a0d1d5c6ebd, 0x6a9273aaf41513b1
        .quad   0x37cf6d7a73053107, 0xdf4c13422cf15c07
        .quad   0x760343e74b51c2fa, 0xfd2e3b923a87e9e9
        .quad   0x1ec58c3333835ca6, 0xe52ebda984ba9aa6

// 329 * G

        .quad   0x67529b36903e6f23, 0x6084d81d9195b6e4
        .quad   0x6e4fc985566c27eb, 0x70548c0b82f5fc59
        .quad   0x70f960f0bd316017, 0x56ef815d725705d9
        .quad   0x2370ea9aac4d06fb, 0xf0c2f61798686c95

// 331 * G

        .quad   0x9c8c77e58e11a6b6, 0x51cf0cbacdfd8063
        .quad   0xeb855f5031329294, 0xef6459f9e1a61e6d
        .quad   0xd7639869b284db18, 0x171741ff91585724
        .quad   0x05232d3de968a40f, 0xa986a39af0cf6aa5

// 333 * G

        .quad   0x0b5d0aa1b0c3a6a4, 0x0c60352a0252bcee
        .quad   0x7d9231927565fae5, 0x46c8a00a452cb814
        .quad   0x1cbc6cd270a7b1df, 0x5aa88ac4737674ed
        .quad   0xa798c61800ff9f71, 0x558ce1449a47aa38

// 335 * G

        .quad   0x71d340fe1ca582c2, 0x8cf428c223b9cb18
        .quad   0xd3df2460e35fdc36, 0x58f6631734ec5e9c
        .quad   0xdbb6141f6494e3ef, 0x499bb8a2de57a1e0
        .quad   0x3080f99e8a905165, 0xa9c943580da87d28

// 337 * G

        .quad   0xd8e49ad381bea931, 0xb65b347270480be7
        .quad   0xed2f4e0d6d66dcd9, 0x342f9a49742aa274
        .quad   0x34404741d65121cc, 0x94a77299a7dc92c6
        .quad   0x1912e4a50eb3aab4, 0xbc1c0d5577a07ad7

// 339 * G

        .quad   0xef3905f97866a372, 0x91f17eb26ce376ee
        .quad   0x2117c47f49efbdba, 0xfd6d30a4fa29da28
        .quad   0x239838e078694bc2, 0x39b6092e34fd110e
        .quad   0x6ccac5f80c0d907c, 0x1c0a811e5f4044e2

// 341 * G

        .quad   0x832b7b3715c8c9c8, 0x095ded1dc9da3ba2
        .quad   0x6878c19a3cd80d08, 0x0bd1c2de94a9374a
        .quad   0x93a31be272c73c52, 0xb93451c3063dae23
        .quad   0xc81ecdae2926c600, 0xade66d104b6461e5

// 343 * G

        .quad   0x19cb790f6e3bd857, 0x47d170d646f43caf
        .quad   0xf45804878274261d, 0xcefae94bf8978033
        .quad   0xf768a0667876179e, 0x42164f68b66e6d9a
        .quad   0xeb396d4ece230e10, 0xa84b62483df8e533

// 345 * G

        .quad   0xb9945d32b84f9ca1, 0x412f72127d8d236d
        .quad   0xeed2119f8ad3f050, 0x94315bb868a20e5d
        .quad   0xcffc4d53e3bfd88d, 0x07f333326acbd39a
        .quad   0xb51fef44f09c9904, 0xa0ea8db462fa18ad

// 347 * G

        .quad   0x7bc47f9983953748, 0xc9339f40af136ed4
        .quad   0x69c366c71d48b6e4, 0x506aa4f8bbb3e5ad
        .quad   0x21da09d92fd6cba9, 0x12ff9d8651e375c8
        .quad   0xa8f4a573d2d76221, 0x6e70cd69f074bcb2

// 349 * G

        .quad   0x8f5fbe31ca70481f, 0xe9a96b088f7a4ff9
        .quad   0xeb07edcf23e8acf1, 0xaf003678d381c0e0
        .quad   0xf3bf1cb8a621dcfa, 0x69681992b87919ea
        .quad   0x151b58b5da00205d, 0xe93824438d63c287

// 351 * G

        .quad   0x77d48b3c9c89f591, 0x81e05ccdf75b86bb
        .quad   0xb3ba55d6bc203656, 0x87a0f8b326ba88d8
        .quad   0x74aa1f46ef8208e6, 0xf1388e656f173628
        .quad   0x51c24bcd6bfe18e5, 0x70dc87025a3d069a

// 353 * G

        .quad   0x2f411fb8397f4686, 0xb58fa5c8d2ae0ca2
        .quad   0x87c463e1adea5e22, 0x95ae4ae2f713b8a9
        .quad   0x91725b2cec99a575, 0xbe2387d8e1e1da74
        .quad   0x044129d9b13894d6, 0xc806d40713d722d6

// 355 * G

        .quad   0x2b8b06ac17b7a5c8, 0xf32d9f5e50c404ea
        .quad   0x8224d81bd7cbc817, 0xd2d608c0a576d9be
        .quad   0x0cf635847202aad1, 0xb88e701d236ca1fc
        .quad   0xc49805db41610201, 0x4e115578bdbc7d7c

// 357 * G

        .quad   0xe5a28270403aa367, 0xe506d28c6df98248
        .quad   0x9f4841d536bd37a6, 0x82d3242a07c0983a
        .quad   0x5380dd8bad660fc0, 0x92d8a38963325645
        .quad   0x6b7df96482ba9586, 0x5d5c333440d05303

// 359 * G

        .quad   0xf3d117f6838a6891, 0x4e05178e19b0e9a4
        .quad   0x3e8b89b57cb31b57, 0xce2f1057f4ae9154
        .quad   0x8f8f8a87f74aba59, 0xa202a56aad09925a
        .quad   0x0a46abd0942d0af6, 0x6604b72e70ffbf94

// 361 * G

        .quad   0x4671c97bd42f88df, 0x5ec6c6eec834eeb2
        .quad   0x52cc2c24923c2675, 0x67424a95824340fa
        .quad   0x76b9fd506ac0ba9a, 0x768323c2d1dbda9f
        .quad   0x45addce9c2ec3802, 0x79a13336c62d65cf

// 363 * G

        .quad   0x0f9e2c1b0e14e5e7, 0x55c66a2b03f93e8c
        .quad   0x082e53f468b56652, 0x635d059ef178f222
        .quad   0x712939718a3b1cac, 0x1d31a4074cf95037
        .quad   0xf979c366f23ee6a8, 0x56d166af77b54e92

// 365 * G

        .quad   0x2ab3a311c61c4775, 0x1ebea7c4d1054deb
        .quad   0x08ae54e4801fd0f5, 0x95a5a87e39fb811a
        .quad   0x46d92f505fa1ada6, 0xcd3001d4efdb815d
        .quad   0x4501d52dad3a9b48, 0xe8903b373e441f1a

// 367 * G

        .quad   0x61a8b2fa1dc5eee4, 0x53dc06fae9acb571
        .quad   0xf03aff5a379bc3e1, 0x2bb0a7623d93b5ba
        .quad   0x938423eb30f6d3c9, 0x56fdb5d7e128fdee
        .quad   0xae51853b41e90625, 0xebfa79c60dd895c1

// 369 * G

        .quad   0x71e457f7e6052c6f, 0x1262616778c1bc2c
        .quad   0x8b4e5988a7ac14b6, 0xebeaf14f4a87c546
        .quad   0x06a5ea7800708f99, 0x89908bc3fe3ccbce
        .quad   0x45b2ccc2c5148753, 0xacb23034303e8818

// 371 * G

        .quad   0x519c0b6c40c26aea, 0xe4ee79184cb26b41
        .quad   0xd89e49031b1ffe85, 0x44fd6d97b2d7a286
        .quad   0x64422b3def50b173, 0xe7955de760184ced
        .quad   0x959a472f13fd171b, 0xf5c7bcedb88c539a

// 373 * G

        .quad   0x0f6883bb44a013cc, 0x2066a416c958ddb5
        .quad   0xaec95e0be3ff9530, 0x8239ad90fe34e326
        .quad   0xe0113315b55d67a6, 0x476f72197137a153
        .quad   0x6e7eee908caf9bcb, 0xc685521ee6384fd5

// 375 * G

        .quad   0xcdfa99cd33139944, 0xd5e15b96df8e9a95
        .quad   0x43139ae9257cb8aa, 0xe8a4a7fdb227d5e5
        .quad   0xa9aafffe3f2396b0, 0x90082981642c43e9
        .quad   0x83cadbc1935fc40c, 0x524e30996622852a

// 377 * G

        .quad   0x7f4079b060f54881, 0xff5e68d99f73ade2
        .quad   0x3c33bd790919bbd3, 0xc36d3c4eb7bdac33
        .quad   0x78351343838242a0, 0x17a235e38aa5775c
        .quad   0xb087afde0cf43cf5, 0x5bc6e3cd9c161293

// 379 * G

        .quad   0x778b3a26e8746691, 0x58825a25152382e4
        .quad   0x0da78dd63bce1f92, 0xbde5163a21ddec51
        .quad   0xf01e7b2107579ba6, 0xa335e00dc276d0dd
        .quad   0xc16d7d5168a200ff, 0x79c52a08e2519839

// 381 * G

        .quad   0x8c27615649700dc5, 0x0e2c985bfe7067fc
        .quad   0xb663d952d1e69151, 0x6c4d1343c9ae77a2
        .quad   0x540c58ac4a878065, 0xb9087f225d6ef738
        .quad   0xbd29b280d42b31c7, 0x03e1e5398dc6de01

// 383 * G

        .quad   0x789e5ab4e182cadb, 0xd988af4e3d5fbf46
        .quad   0xa0682722945177ad, 0x9f89465090a513c0
        .quad   0x472d3f755985d899, 0x5c02e79d217c6528
        .quad   0xb19215c52c06c6e1, 0xb241d05e42a5358f

// 385 * G

        .quad   0x626574049bdc52a4, 0x786ca8651679966d
        .quad   0x760c2aebdfaf0039, 0x87db89b34acb56cd
        .quad   0xf2234413dae404b4, 0x0ea77af6b4efaa74
        .quad   0xa45b7464f704dfaf, 0x2a1dca9be8b9ab5d

// 387 * G

        .quad   0xc86d1f61137ee583, 0x050b1962277b55ba
        .quad   0x159c5c0caaa207bb, 0x965dca7c8cb7629d
        .quad   0xe43b2d3055c80622, 0x0ab4e7708b7003ff
        .quad   0xacee370734d973ca, 0x78432261cee243e7

// 389 * G

        .quad   0xeeb76c1ddabce91d, 0x23d3ef2ba457fbde
        .quad   0x77575db5443ab355, 0x152c80092de0d3b7
        .quad   0x6329b2c1e73820e0, 0xeed70503e754c4ba
        .quad   0x3c4e6fd25b339e55, 0x8d8995d8708213bc

// 391 * G

        .quad   0xb00f74f5e6ceb529, 0xe6eddd6f2c5a9f92
        .quad   0xe0217991fb89b059, 0xae32763262d6e45f
        .quad   0xdb903af12af19a84, 0x646410eaf04d3799
        .quad   0xae0fea6a2d8d51bf, 0xc1ba1350ec5dd640

// 393 * G

        .quad   0xe190c004248d4473, 0x7137fe2c678c7bf7
        .quad   0x971498dc6a36801c, 0x49ba9f0eb6f74c10
        .quad   0x7214dec907af9cf3, 0xb9cd15a6a8d1bce6
        .quad   0x80c2852bae42e4d5, 0xf21ebd93fa36060a

// 395 * G

        .quad   0x921e22a6eb688007, 0x5212729f8c72137d
        .quad   0x4ca8945dbca8d4cb, 0x1ebf3d3dbe55624d
        .quad   0x18e95bbfea4eddd9, 0x460ffa373f7c3b8f
        .quad   0x841d4d0071a00ad9, 0xf215340e38f7a90a

// 397 * G

        .quad   0x08ff5a112250e054, 0xe27df21486264f17
        .quad   0xdb38685d9982c58a, 0xfc6a12a9ddc5b534
        .quad   0x600ac0220b45cecd, 0xa3d24ef0a821deb8
        .quad   0xd065c25f8635f5d7, 0xdf2579c6b3e06d66

// 399 * G

        .quad   0x96ecf3d4371b5afa, 0x76afabb1d8f7a0d0
        .quad   0xda79b21b488a6c93, 0x7bf04448d899155f
        .quad   0x80e8603e7c6a22af, 0x77f78cb567bf4140
        .quad   0x004ae1e2a8e3aacc, 0xb375ecac5fe735f7

// 401 * G

        .quad   0xdd5ccb6a629a40c1, 0xd5821eaef86ef418
        .quad   0x4c609599b40ecf3a, 0x4b50b25f2e147139
        .quad   0x8e321d17144779ba, 0xf679f235ca4c0eb5
        .quad   0x07f1f2cedbf44421, 0x7c791be2bfdcbd46

// 403 * G

        .quad   0x4f89e9cd54adb961, 0xbed09c4bc781edb1
        .quad   0x6af6060a29a479d0, 0xce0daefd7cf7c80f
        .quad   0xb33aa4b1967311ae, 0x1043778adf2e0be1
        .quad   0xf4ca62887fa83392, 0x36bbdfa0e0bf4422

// 405 * G

        .quad   0xec2d16a23ad03c6e, 0x3374d2762bde0ce4
        .quad   0x77c581ec93749106, 0x4ccd267377f83f12
        .quad   0xe603a114c921efda, 0x17448a3d0ea7fdcc
        .quad   0x6c4edad11f095fe6, 0x8c4cfdadf398004c

// 407 * G

        .quad   0xe8bdd72b11a47b23, 0xf8b63e599fd472c2
        .quad   0x7147edc4acf62298, 0x7b3d079002740962
        .quad   0x341a72b962807586, 0xe66a6612fdad6044
        .quad   0xd0362efcc349de51, 0x22d26ea2bf48616a

// 409 * G

        .quad   0x15fec0ae929897be, 0x6fe2c98be2caab2f
        .quad   0x9b4f1341de23410e, 0xeb2af721f2de67ba
        .quad   0xf5622ec455247408, 0x6783eb1dca16289b
        .quad   0xa8d4701c675b99ae, 0xadec5058f145baf9

// 411 * G

        .quad   0x324e849df66ebaa7, 0xe5db269b16332ba4
        .quad   0x17b33294d33e5e70, 0x05cce103792fdcbc
        .quad   0xb303f851a168f7f6, 0x50d866651e6afd1e
        .quad   0x66a1ffef9c92eba1, 0x0f4ae27fffa06474

// 413 * G

        .quad   0xc55352909f86c9ee, 0xd5404644d891c5a4
        .quad   0xadad425e8a336499, 0x8f6a04f9d9dbded3
        .quad   0xd28d3b6f3a4bac89, 0x88f840f4fdd87662
        .quad   0xc36a1a191d6443a6, 0xe48672d516b46523

// 415 * G

        .quad   0x8d11b474c54fae86, 0x4f565d35d6bcf107
        .quad   0x8d3f451f256ff51e, 0xe533ffa55c10b3e2
        .quad   0x94c4dd82cf818791, 0xfe9a4445c74cdc45
        .quad   0x786157d9d78161ac, 0x298932d6d3449684

// 417 * G

        .quad   0xea20ebdcfbd0a481, 0xf2a7d1b42af830a2
        .quad   0x65d0267f1010b2e5, 0x90d0cec61e667780
        .quad   0xf90ed0e2094b2211, 0xedb38d7aaf9c14ec
        .quad   0xcf95061dd813df2e, 0x31b6a72056e75a00

// 419 * G

        .quad   0x2f9032cc0b4634a7, 0xc8c7b9c4888ed5fa
        .quad   0xb60125595d324376, 0x3c1940bf25de0ad6
        .quad   0x92625f90c3d3b572, 0x012e7809926762ca
        .quad   0x3f6834f1fa7db4a5, 0xe0d1af00a74f518d

// 421 * G

        .quad   0x60d3e915608b49b9, 0xc3e4f6cc12447606
        .quad   0xcf5052405ae7c19b, 0xe3e2ea293ac81eed
        .quad   0x93d62f92063e1db2, 0x1992393c31834625
        .quad   0x13eedd9127039556, 0x1807a9450fa4383f

// 423 * G

        .quad   0xbca91e697ad47961, 0xb81412e7a639f646
        .quad   0x8bc6ffe42ebb182e, 0xe4ecc00761343fec
        .quad   0x6dc253884c91d11c, 0xd00dce102b7fb947
        .quad   0x3ac5509437114d4d, 0xb115208b4dfbfaaf

// 425 * G

        .quad   0x53267f1c5186eb08, 0x40570b74a654f282
        .quad   0x4b6ecde9f1d94e36, 0x6b229f3df492457d
        .quad   0x86611f6d15787bfc, 0xc7aa008a6c1dd320
        .quad   0xa30fd55f5a65ec3a, 0x3f5df13ac68d0045

// 427 * G

        .quad   0xa40f43ce68bb0353, 0xd598c61228941e96
        .quad   0xc5eacf5fe0b88d7d, 0x0ef52321dad0bd70
        .quad   0x67120bc4a8ac2fcf, 0x34d70bcc3b528bc5
        .quad   0x4d646cd2d6d0662f, 0x6306572b1f7e7940

// 429 * G

        .quad   0x80f085e5b11c5070, 0xbb877e044c02fe9f
        .quad   0xfb5e508ed15f3ef8, 0x653ada5a37a1e502
        .quad   0xb7a763c1b90b4e4a, 0x55fbbd3c3c488898
        .quad   0xdf62e8482ab18bef, 0x0e816f86ea89d76d

// 431 * G

        .quad   0xc12ae3e45cff326a, 0x8c3219b1353b6299
        .quad   0x1094b9836a236fa1, 0x6085c0c76f4327e3
        .quad   0x92a1aaaeae333037, 0xec10fb1e8c479574
        .quad   0xa7c41e8ad33d4a06, 0x7a6350c1002151a6

// 433 * G

        .quad   0xdce64124afc81178, 0xf5801b67799fbb0f
        .quad   0xe7fd99f84561396e, 0x05a86cc01d413f0f
        .quad   0x7c277496d068a51a, 0x98d50314770bc8da
        .quad   0x744b5f73e1bec038, 0xff9bc2368d94b0d1

// 435 * G

        .quad   0x9e44d9a33bbb47ef, 0x23843111349c57b8
        .quad   0xf04375b215f6c0cc, 0x9e944697dfd9d821
        .quad   0x084ebc938cd26365, 0xce198b1a58278a8e
        .quad   0xea2822ecf675bc4e, 0xbf903a57b6ffa400

// 437 * G

        .quad   0xf3fcf971b882d803, 0x6189b27cbde419d3
        .quad   0xefd1054ac258027a, 0xc931022f83f72fe9
        .quad   0xb4b1d5423496ed69, 0xcc8329b258df378e
        .quad   0xfa3b948f228f9890, 0xfa2f1632ce311b18

// 439 * G

        .quad   0x57608e77a104b310, 0x8d1909122ca5ccc5
        .quad   0x06bae9ec2398facc, 0x388dd67095172f46
        .quad   0x923375d72190661b, 0xa0aa542421bd30b3
        .quad   0x3e243b616b6fba17, 0x4150679d8a5613f3

// 441 * G

        .quad   0x24633565f510111d, 0xed4946e67adf0813
        .quad   0x7d6cd6a325fa179d, 0x6527a08ba4b08235
        .quad   0x6bf6b1a1f8cdc370, 0x9dbfc3cf39cdfa8d
        .quad   0x8c4dfe7019036700, 0x0cf326120e564716

// 443 * G

        .quad   0x9644bcaa9e962437, 0x8aebb7af179906a5
        .quad   0x37038b84306ef338, 0x8245ab3bfcd4e322
        .quad   0x2d8bd2a81e25437e, 0x5b22c8e25d312949
        .quad   0x81e8f0178ce9c747, 0xd13e7b86a6ba8848

// 445 * G

        .quad   0x611d7774a1b71779, 0x5c16ab52c51c883d
        .quad   0x1162713f0132bb8c, 0x7cd8d386732b3aa1
        .quad   0x789bf3be25f1d983, 0x598c3c47b0435f31
        .quad   0x7a815948726a2f75, 0x458f75aeb687bf5b

// 447 * G

        .quad   0xfae6a1a6377b61c6, 0x5fb17c7c08b6f98c
        .quad   0xb75053f1fa95faa6, 0x17ce9c274dc2b666
        .quad   0x89f6f987a7c1c252, 0xc089c33b40bcc54c
        .quad   0x2a05cdb852255c66, 0xf3ba269e59d6c055

// 449 * G

        .quad   0xcfa844c758b14470, 0x4a8d0b95b77aa33a
        .quad   0x5827673166d07922, 0x02eea1cf7e84e1c2
        .quad   0x6e357a3a271adbd1, 0x04205b1e1f8ac57f
        .quad   0x2baf21d633d78dcf, 0x9516b79e640ecb40

// 451 * G

        .quad   0x918cfa7dde015768, 0xbf60e90bc0d97021
        .quad   0x1737f0ee0d04bc7d, 0x877996df288cf250
        .quad   0xbea693ea69846359, 0xf655ec7a78a802ae
        .quad   0x3eb69c7d66a84c01, 0xd0d2e6e6cacb5049

// 453 * G

        .quad   0xf8dd5390a73efe1c, 0x331159ef977b5cb2
        .quad   0x03929b450d0e20fb, 0x8f81a78f2659881c
        .quad   0x69cec5ab4a056ff0, 0xea974c3c4dde7e1c
        .quad   0xff7b8082582b5e41, 0xb3cf3311087e9232

// 455 * G

        .quad   0x4f3e891f3606c012, 0x8594e149f3f13d30
        .quad   0x4659f1df85d3e7e3, 0x0c98b85f862e0643
        .quad   0xcf50f473b6b7938f, 0x3be26265fbfe1eeb
        .quad   0x204cd7df9730cea2, 0xc84c17affa12ac6d

// 457 * G

        .quad   0x818a4286886c8b4b, 0xa77ec0d7bd1aede4
        .quad   0x448bf6c9dc44d784, 0xf114accf75db23f3
        .quad   0x694c0df06388f619, 0x7c976c5590e07748
        .quad   0xd0255f83406ab71d, 0x74037aaca939c871

// 459 * G

        .quad   0x192a558626b6932e, 0x7808fe1ce685f151
        .quad   0x8c5f4535e8d411f5, 0x1a0ead261a05e05b
        .quad   0x614c4b73d3ea760f, 0xce1069c99ff66f8a
        .quad   0xbc081365f8c22528, 0xf1ecf8bd637c10c0

// 461 * G

        .quad   0x97aca360c3831210, 0x29e2bb7e08b8619f
        .quad   0xee84e74a34484af0, 0xb4359f660328b567
        .quad   0xa94c429c24cc606b, 0x0dc1760b786c69c7
        .quad   0x02f96dc1edb4514f, 0x6a449965772acf16

// 463 * G

        .quad   0xb650f02020d6a1ed, 0x8cb20f35cbf21ebf
        .quad   0x029d3d9593a67f1c, 0xced0d0bb5a56f565
        .quad   0x47487b7e7a30f1ed, 0x095130edede950fe
        .quad   0x272489e70d97bfce, 0x37546fc42e9b4360

// 465 * G

        .quad   0x0e712a11d3643d75, 0x11a2a4f6203eedeb
        .quad   0x1cad49babbdbdb7b, 0x420ccc5574589917
        .quad   0xd7fd355a43258c00, 0x8190b7e61a23bac0
        .quad   0x5bff277868ab7686, 0x33001dd2b023d601

// 467 * G

        .quad   0x83f4dfda54a989b0, 0x418ed67fbb3689c9
        .quad   0x317e3af529a7f9f1, 0xe962be569a12de94
        .quad   0x39c1b917f6f81b43, 0x81563a0d9ef16f55
        .quad   0x064020f779110f4b, 0xdedf5435a56e82f4

// 469 * G

        .quad   0x49c0b8cc61104635, 0x17c651cfce593f20
        .quad   0x8aee6e36a4cf66a8, 0x712fd3aa7244511d
        .quad   0x916fa124e94aa537, 0x7aca9051a9953f2f
        .quad   0x0d0b7165f9e78673, 0x5fae87ceaf286b68

// 471 * G

        .quad   0xfab07ec19cfadf73, 0x4dcbe9ac9c797088
        .quad   0x24db6e0560edabd6, 0x72c77135fdf12383
        .quad   0x4fe62798128148d6, 0x0ad8d242da47d49d
        .quad   0x0b80ce8c77f45c2d, 0x4c7ddb28aef6e8f5

// 473 * G

        .quad   0xe9f2f7acf40b225a, 0xd19e48903c7241b5
        .quad   0x7852483bba3f2b62, 0xe1d66f536336bd5e
        .quad   0x223a8ea7ffb99e60, 0x65752d6a5e84e6e9
        .quad   0x9abd8fa0ef92b69c, 0x1e7e074793935daf

// 475 * G

        .quad   0x60af9422859d32fe, 0x7ced61367a208cca
        .quad   0xa6fa0d577a9259ef, 0xb1dba40507c93789
        .quad   0x767c57de829c0ab1, 0xe00de4159b51b2a6
        .quad   0xe5b32682eb9ac1a6, 0x0872ae49affce0ea

// 477 * G

        .quad   0xa2281c9a6b5f53df, 0x5a57ba593d6fd7be
        .quad   0x77eeb9032811b075, 0xf428bb2589dcf565
        .quad   0x078facf61702fb36, 0xf331c8e82a017e08
        .quad   0xdef2db4a8d3f3f3f, 0xe0acf85bc0b227aa

// 479 * G

        .quad   0x01f180363c4894f2, 0xba7442edbfb3ea0b
        .quad   0x02368c49c3e4bd97, 0x60c3678e5ba3f878
        .quad   0x209b564e3654adc0, 0x98fe33b7c2ffa873
        .quad   0xfe29edc43edb36e3, 0x371696db933ca8b3

// 481 * G

        .quad   0xb427a18949aa1845, 0x2520ad38288032a8
        .quad   0x016771efe64e866f, 0xca3712de120a1279
        .quad   0x6e706343fc32e749, 0xe979c42ababbe3f1
        .quad   0xa56ad75f15cbf956, 0x5e89ba2b838e33ff

// 483 * G

        .quad   0xd781b86092a2979e, 0xa6cb3c0a8e20f774
        .quad   0xa120387ad52b9eb6, 0x0fdec7765390233c
        .quad   0x8c4ee76d6f13c04a, 0xe735350b3036a98a
        .quad   0x58a90cc1c635ce59, 0x9e69aa721787e911

// 485 * G

        .quad   0x33e19cd756dd2958, 0xb45c27ebbd019c1e
        .quad   0x55b7c60b1ed3180f, 0x52d28fea96984cd0
        .quad   0xa2cbf95e78fe8824, 0xed7caa934db6bf72
        .quad   0xc50f3903d431ef5e, 0xc78ee06598f8b497

// 487 * G

        .quad   0xd24975f9c544d56f, 0xc35a0d460f851078
        .quad   0x5d8787d16892645c, 0x4781d97924249472
        .quad   0xefb731b1030472fc, 0x42ee651eac23a52f
        .quad   0x2217c46534fb7b2b, 0x20298a5e3551c6a5

// 489 * G

        .quad   0xa1f53e81089c565e, 0x039975f20e90944a
        .quad   0x46dc34bfae6b7723, 0x288ba24c91879996
        .quad   0x1ff9b53d2547a335, 0x1e36fbc27005a4fe
        .quad   0x7ba364fb63699f6f, 0x72ed64e4a7c71394

// 491 * G

        .quad   0x2cb663f06273582e, 0xecf2f56095ee1bd0
        .quad   0x27005daa26956b31, 0x2fed990a58ebf447
        .quad   0xb1b6441a157da6fb, 0x5929a358af17ab3b
        .quad   0x4b40453770ffbe3a, 0xeed4e2ecabc96ee5

// 493 * G

        .quad   0x126c565a776b6af6, 0x24bdbfa46959ec23
        .quad   0x6e563a1c1cd88752, 0x358346b450d70e2d
        .quad   0x9a78a208f36b99f8, 0xd119db2b99ffbf72
        .quad   0xa045bc61ae69ab49, 0x20b587d8d6aa132e

// 495 * G

        .quad   0x0b4f6aee6079c17f, 0xe3cb495b3424ed0f
        .quad   0xdf643c307f9bf895, 0x8c559f88858bc430
        .quad   0xbf52510969520092, 0xb6227e9eff1fa31c
        .quad   0xcb55a151ecfb2410, 0x11e3334e11f2995c

// 497 * G

        .quad   0x705b21c61c1b0ca9, 0x6ec1c64933b3c22d
        .quad   0xa3120eb0aa39976f, 0x6e3c834e23833b31
        .quad   0xbb48a0d1c2369726, 0x13244b9092dae76a
        .quad   0xd1f8f1900ea78e4b, 0xae2ccb31aa988020

// 499 * G

        .quad   0x800c45ac17200cdc, 0x68b0bfaf0bd41508
        .quad   0xd3e2e885d1db6704, 0x89036116bf7b9b3f
        .quad   0x88d6724664afc305, 0x1a231a991ef8fa12
        .quad   0x920e4894fee5e9e5, 0x0bf017dcad544c01

// 501 * G

        .quad   0x0e46511bfdf5f477, 0x490e755ac4bb10d0
        .quad   0xdfef9bfda631d48f, 0x8af3bd22749abda9
        .quad   0x3a36fd84fbc6c42d, 0x6e5ef25dccc286c2
        .quad   0x9aa6521217ee8927, 0x2865e8d10b4b9749

// 503 * G

        .quad   0xb0740c97d452f9d1, 0x12b61bb74f76d734
        .quad   0x86c67352beb49154, 0xd8fed14be83c0055
        .quad   0x79c78592c5a687ad, 0xad2dbab962643cdf
        .quad   0xae82e2103196aac8, 0x21223f5ba52fd5de

// 505 * G

        .quad   0x65d2c8055546b457, 0xbd8edcc440702fed
        .quad   0x5c6c69b158d82f87, 0xc766b99901dd2653
        .quad   0x4081cf7ae3feb8bc, 0x3c189b54c851fc5d
        .quad   0x186fb20c54aa87a8, 0xf9396c538742ff3b

// 507 * G

        .quad   0x17fe16b24fbb4402, 0x704133a01d68b449
        .quad   0x667dc739b56bcb9c, 0x4803161cabf9b950
        .quad   0xd01d68bc9d7ed027, 0x738edebd58f47f69
        .quad   0x539433e568d52ede, 0xd9dc73de13cfa2ae

// 509 * G

        .quad   0x2943db25430227ac, 0xbffee9877c7d31b6
        .quad   0xd53be0574ac28fd6, 0x5606e5ba402cf1fb
        .quad   0x7bbc70765fcc49e7, 0xc7eb8b58a467122b
        .quad   0x42e97f133983fdaf, 0xc90091f91b0978bc

// 511 * G

        .quad   0x96fcd4a28ffb0819, 0x59a8a75454c6cee7
        .quad   0x7f07586fd7eb2084, 0xdfb66be964e553ec
        .quad   0x32944177313cde93, 0x1267107dc34a378b
        .quad   0xb33137d1870d22e7, 0x8f69d5bdb7fa3897

// The table program of p256_montjscalarmul

        .short  2, 2464, 2432
        .short  2, 2496, 2464
        .short  2, 2464, 2368
        .short  4, 2528, 2400, 2400
        .short  2, 2400, 2528
        .short  1, 2560, 2464, 2496
        .short  9, 2464, 2560
        .short  0, 2496, 2400, 2368
        .short  2, 2368, 2464
        .short  1, 2560, 2368, 2496
        .short  1, 2368, 2560, 2496
        .short  1, 2560, 2496, 2368
        .short  1, 2592, 2368, 2496
        .short  0, 2368, 2464, 2560
        .short  2, 2464, 2592
        .short  2, 2560, 2400
        .short  0, 2400, 2496, 2464
        .short  1, 2496, 2368, 2560
        .short  2, 2368, 2496
        .short  0, 2624, 2592, 2464
        .short  1, 2464, 2368, 2400
        .short  1, 2368, 2464, 2400
        .short  1, 2464, 2368, 2624
        .short  4, 2368, 2496, 2496
        .short  1, 2656, 2464, 2400
        .short  0, 2688, 2560, 2624
        .short  0, 2560, 2368, 2656
        .short  4, 2368, 2560, 2688
        .short  1, 2560, 2656, 2624
        .short  8, 2624, 2656, 2560, 2496, 2368
        .short  2, 2496, 2368
        .short  0, 2560, 2464, 2496
        .short  2, 2656, 2624
        .short  1, 2720, 2656, 2560
        .short  1, 2656, 2720, 2560
        .short  1, 2720, 2656, 2560
        .short  7, 2560, 2496, 2624, 2720
        .short  5, 2496, 2624, 2560, 2720
        .short  2, 2624, 2560
        .short  0, 2720, 2656, 2624
        .short  2, 2656, 2496
        .short  1, 2752, 2656, 2720
        .short  1, 2656, 2752, 2720
        .short  4, 2752, 2496, 2496
        .short  1, 2784, 2656, 2720
        .short  0, 2816, 2752, 2784
        .short  2, 2752, 2624
        .short  4, 2624, 2816, 2752
        .short  5, 2816, 2496, 2624, 2784
        .short  2, 2496, 2624
        .short  0, 2784, 2656, 2496
        .short  2, 2848, 2816
        .short  0, 2880, 2368, 2560
        .short  1, 2560, 2848, 2784
        .short  1, 2848, 2560, 2784
        .short  1, 2560, 2848, 2784
        .short  7, 2784, 2496, 2816, 2560
        .short  2, 2496, 2880
        .short  0, 2912, 2400, 2496
        .short  0, 2400, 2464, 2496
        .short  0, 2464, 2624, 2784
        .short  1, 2944, 2720, 2912
        .short  1, 2976, 2656, 2912
        .short  1, 3008, 2656, 2400
        .short  0, 3040, 2944, 3008
        .short  0, 3072, 2976, 2464
        .short  0, 3104, 3040, 3072
        .short  4, 3136, 3104, 3104
        .short  0, 3104, 2880, 2496
        .short  2, 2496, 3136
        .short  0, 3168, 2688, 3104
        .short  0, 2688, 3136, 2496
        .short  0, 3200, 2912, 2496
        .short  0, 2912, 3168, 2688
        .short  0, 3232, 2720, 2496
        .short  0, 2720, 3008, 3072
        .short  3, 3264, 3328, 2752, 3168, 2720, 3232, 3200, 2912
        .short  0, 2720, 2368, 3104
        .short  6, 2368, 2720
        .short  0, 2720, 2400, 2496
        .short  0, 2400, 2368, 2688
        .short  0, 2688, 2656, 2496
        .short  0, 2496, 2464, 3040
        .short  0, 2464, 2944, 3072
        .short  6, 2656, 2624
        .short  3, 3072, 3392, 2656, 3168, 2496, 2688, 3200, 2912
        .short  3, 3456, 3520, 2656, 2368, 2464, 2688, 2720, 2400
        .short  0, 2368, 2976, 3040
        .short  2, 2464, 2784
        .short  4, 2496, 2368, 2368
        .short  0, 2368, 2848, 2464
        .short  2, 2624, 2496
        .short  0, 2656, 2368, 2624
        .short  5, 2688, 2816, 2784, 2560
        .short  1, 2560, 2656, 3200
        .short  1, 2752, 2656, 2720
        .short  0, 2784, 2560, 2752
        .short  2, 2816, 2688
        .short  1, 2848, 2656, 3328
        .short  0, 2944, 2784, 2848
        .short  1, 2976, 2816, 2368
        .short  1, 2816, 2976, 2368
        .short  0, 2976, 2816, 2624
        .short  1, 3008, 2656, 3264
        .short  0, 3040, 2944, 3008
        .short  1, 3168, 2976, 3200
        .short  0, 3232, 3040, 3168
        .short  1, 3584, 2976, 2720
        .short  1, 3616, 2976, 3072
        .short  1, 3648, 2976, 3456
        .short  0, 3680, 3232, 3584
        .short  0, 3712, 3648, 3616
        .short  1, 3744, 2976, 3328
        .short  1, 3776, 2976, 3392
        .short  0, 3808, 3680, 3744
        .short  0, 3840, 3712, 3776
        .short  1, 3872, 2976, 3264
        .short  1, 3904, 2976, 3520
        .short  0, 3936, 3808, 3872
        .short  0, 3968, 3840, 3904
        .short  0, 4000, 3936, 3904
        .short  0, 3904, 3968, 3872
        .short  0, 3872, 4000, 3776
        .short  0, 3776, 3904, 3744
        .short  0, 3744, 3872, 3616
        .short  0, 3616, 3776, 3584
        .short  0, 3584, 3744, 3648
        .short  0, 4032, 3616, 3168
        .short  4, 3168, 3584, 3584
        .short  0, 3584, 4032, 3008
        .short  2, 3008, 3168
        .short  4, 4064, 2688, 2688
        .short  1, 2688, 2816, 2368
        .short  0, 2368, 4064, 2688
        .short  2, 2688, 2464
        .short  0, 2464, 2496, 2624
        .short  0, 2496, 3168, 3008
        .short  0, 2624, 3584, 2848
        .short  4, 2816, 2368, 2688
        .short  0, 2368, 2816, 2464
        .short  0, 2816, 2688, 2464
        .short  0, 2464, 2656, 3008
        .short  0, 2656, 2976, 3008
        .short  0, 320, 3200, 3008
        .short  0, 352, 2912, 2496
        .short  0, 384, 2720, 3008
        .short  0, 416, 2400, 2496
        .short  0, 448, 3328, 3008
        .short  0, 480, 3360, 2496
        .short  0, 512, 3264, 3008
        .short  0, 544, 3296, 2496
        .short  0, 576, 3520, 3008
        .short  0, 608, 3552, 2496
        .short  0, 640, 3392, 3008
        .short  0, 672, 3424, 2496
        .short  0, 704, 3072, 3008
        .short  0, 736, 3104, 2496
        .short  0, 768, 3456, 3008
        .short  0, 800, 3488, 2496
        .short  0, 2496, 3872, 3648
        .short  0, 2688, 4000, 3712
        .short  0, 2720, 3936, 3840
        .short  0, 2848, 3808, 3968
        .short  0, 2976, 3680, 3904
        .short  0, 3008, 3232, 3776
        .short  0, 3072, 3040, 3616
        .short  0, 3040, 2944, 4032
        .short  0, 2944, 2784, 3584
        .short  0, 2784, 2560, 2624
        .short  0, 2560, 2624, 2752
        .short  6, 2624, 2368
        .short  3, 2304, 1344, 2624, 3488, 3744, 2656, 768, 800
        .short  3, 2240, 1408, 2624, 3104, 2496, 2656, 704, 736
        .short  3, 2176, 1472, 2624, 3424, 2688, 2656, 640, 672
        .short  3, 2112, 1536, 2624, 3552, 2720, 2656, 576, 608
        .short  3, 2048, 1600, 2624, 3296, 2848, 2656, 512, 544
        .short  3, 1984, 1664, 2624, 3360, 2976, 2656, 448, 480
        .short  3, 1920, 1728, 2624, 2400, 3008, 2656, 384, 416
        .short  3, 1856, 1792, 2624, 2912, 3072, 2656, 320, 352
        .short  3, 1280, 832, 2816, 3296, 3040, 2464, 512, 544
        .short  3, 1216, 896, 2816, 3360, 2944, 2464, 448, 480
        .short  3, 1152, 960, 2816, 2400, 2784, 2464, 384, 416
        .short  3, 1088, 1024, 2816, 2912, 2560, 2464, 320, 352
        .short  0, 2368, 2528, 2592
        .short  0, 2400, 2368, 2880
        .short  0, 2368, 2400, 3136
        .short  0, 2400, 2368, 3168
        .short  0, 128, 2400, 2432
