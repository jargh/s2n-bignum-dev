// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Double scalar multiplication for edwards448, fresh and base point
// Input scalar[7], point[14], bscalar[7]; output res[14]
//
// extern void edwards448_scalarmuldouble_VARIABLE_TIME_alt
//   (uint64_t res[static 14],const uint64_t scalar[static 7],
//    const uint64_t point[static 14],const uint64_t bscalar[static 7]);
//
// Given scalar = n, point = P and bscalar = m, returns res = n * P + m * B
// where B is the standard basepoint for the edwards448 (Ed448) curve of
// RFC 8032. NOT CONSTANT-TIME (for public inputs only).
//
// The input point P = (x,y) has x at point and y at point+7 (7 words each,
// little-endian); any point on the curve is allowed, also outside the
// prime-order subgroup, and its coordinates need not be reduced modulo
// p_448 = 2^448 - 2^224 - 1. Any 448-bit scalars n and m are allowed. The
// output is in affine form, x and y each reduced modulo p_448.
//
// The method is interleaved wNAF over the 449 digit positions of the two
// scalars, with all doublings shared. P uses width 5 and a table of the
// 8 odd multiples P, 3 * P, ..., 15 * P computed at run time in extended
// coordinates with d * T in place of T; B uses width 8 and a static table
// of the 64 odd multiples B, 3 * B, ..., 127 * B in the affine form
// (x,y,d*x*y). The doublings and additions use the complete formulas on
// edwards448 and give projective results, leaving the two factors of the
// extended coordinate T, which is multiplied out only before an addition.
// The field multiplications, squarings and the final inversion are calls
// of local copies of bignum_mul_p448_alt, bignum_sqr_p448_alt and bignum_inv_p448.
//
// This version does not use the BMI2 and ADX instruction set extensions.
//
// Standard x86-64 ABI: RDI = res, RSI = scalar, RDX = point, RCX = bscalar
// Microsoft x64 ABI:   RCX = res, RDX = scalar, R8 = point, R9 = bscalar
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(edwards448_scalarmuldouble_VARIABLE_TIME_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(edwards448_scalarmuldouble_VARIABLE_TIME_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(edwards448_scalarmuldouble_VARIABLE_TIME_alt)
        .text
        .balign 32

// Layout of the main frame. The offsets are written as numerals in the
// code since the AWS-LC FIPS delocator rejects nested expressions.
//
//      0  acc: the accumulator X, Y, Z (projective), the extended T and
//         the factors E, H of T (7 words each)
//    336  sel: the selected table entry X, Y, Z, K = d * T (from the
//         table of P) or x, y, k = d * x * y (from the table of B)
//    560  tab: the table of P, 3 * P, ..., 15 * P, entries X, Y, Z, K of
//         224 bytes (first the 8-word copies of n and m for the recoding)
//   2352  the 449 digits of the width-5 wNAF of n (bytes)
//   2801  the 449 digits of the width-8 wNAF of m (bytes)

#define NSPACE 3256

// Stable homes across the local routine calls, which preserve %rbx, %rbp
// and %r12-r15: the digit position j, the table of B and the digit arrays,
// the point pointer and the result pointer.

#define j %rbp
#define btab %rbx
#define digq %r12
#define digg %r13
#define point %r14
#define res %r15

S2N_BN_SYMBOL(edwards448_scalarmuldouble_VARIABLE_TIME_alt):
        CFI_START
        _CET_ENDBR

// The Windows version literally calls the standard ABI version.
// This simplifies the proofs since subroutine offsets are fixed.

#if WINDOWS_ABI
        CFI_PUSH(%rdi)
        CFI_PUSH(%rsi)
        movq    %rcx, %rdi
        movq    %rdx, %rsi
        movq    %r8, %rdx
        movq    %r9, %rcx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_standard)
        CFI_POP(%rsi)
        CFI_POP(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(edwards448_scalarmuldouble_VARIABLE_TIME_alt)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_standard)

Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_standard:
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

// Preserve the res and point input arguments

        movq    %rdi, res
        movq    %rdx, point

// Copy the scalars into 8-word buffers with the top word zero, as the
// recoding reads up to bit 456

        movq    (%rsi), %rax
        movq    %rax, 560(%rsp)
        movq    8(%rsi), %rax
        movq    %rax, 568(%rsp)
        movq    16(%rsi), %rax
        movq    %rax, 576(%rsp)
        movq    24(%rsi), %rax
        movq    %rax, 584(%rsp)
        movq    32(%rsi), %rax
        movq    %rax, 592(%rsp)
        movq    40(%rsi), %rax
        movq    %rax, 600(%rsp)
        movq    48(%rsi), %rax
        movq    %rax, 608(%rsp)
        movq    $0,  616(%rsp)
        movq    (%rcx), %rax
        movq    %rax, 624(%rsp)
        movq    8(%rcx), %rax
        movq    %rax, 632(%rsp)
        movq    16(%rcx), %rax
        movq    %rax, 640(%rsp)
        movq    24(%rcx), %rax
        movq    %rax, 648(%rsp)
        movq    32(%rcx), %rax
        movq    %rax, 656(%rsp)
        movq    40(%rcx), %rax
        movq    %rax, 664(%rsp)
        movq    48(%rcx), %rax
        movq    %rax, 672(%rsp)
        movq    $0,  680(%rsp)

// Recode them in wNAF form, width 5 for scalar and 8 for bscalar

        leaq    2352(%rsp), %rdi
        leaq    560(%rsp), %rsi
        movl    $5, %edx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_recode)
        leaq    2801(%rsp), %rdi
        leaq    624(%rsp), %rsi
        movl    $8, %edx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_recode)

// Point at the table of B, followed by d_448

        leaq    S2N_BN_SYMBOL(edwards448_scalarmuldouble_VARIABLE_TIME_alt_table)(%rip), btab

// The table of P: entry 0 is P itself, 2 * P goes into sel and entry i
// for i = 1, ..., 7 is entry i - 1 plus 2 * P (complete formulas)

// Load the point as (X,Y,Z,T) = (x,y,1,x*y), reduced modulo p_448:
// Z := 1, X := x * Z, Y := y * Z and T := X * Y

        movq    $1,  112(%rsp)
        xorl    %eax, %eax
        movq    %rax, 120(%rsp)
        movq    %rax, 128(%rsp)
        movq    %rax, 136(%rsp)
        movq    %rax, 144(%rsp)
        movq    %rax, 152(%rsp)
        movq    %rax, 160(%rsp)
        leaq    (%rsp), %rdi
        movq    point, %rsi
        leaq    112(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)
        leaq    56(%rsp), %rdi
        leaq    56(point), %rsi
        leaq    112(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)
// mul_p448(168,0,56)
        leaq    168(%rsp), %rdi
        leaq    (%rsp), %rsi
        leaq    56(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)

// Entry 0 := (X,Y,Z,d*T)
        leaq    560(%rsp), %rdi
        leaq    10752(btab), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_storent)

// 2 * P into sel

        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_dbl)
// T := E * H
// mul_p448(168,224,280)
        leaq    168(%rsp), %rdi
        leaq    224(%rsp), %rsi
        leaq    280(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)
// sel := (X,Y,Z,d*T)
        leaq    336(%rsp), %rdi
        leaq    10752(btab), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_storent)

// Load the point as (X,Y,Z,T) = (x,y,1,x*y), reduced modulo p_448:
// Z := 1, X := x * Z, Y := y * Z and T := X * Y

        movq    $1,  112(%rsp)
        xorl    %eax, %eax
        movq    %rax, 120(%rsp)
        movq    %rax, 128(%rsp)
        movq    %rax, 136(%rsp)
        movq    %rax, 144(%rsp)
        movq    %rax, 152(%rsp)
        movq    %rax, 160(%rsp)
        leaq    (%rsp), %rdi
        movq    point, %rsi
        leaq    112(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)
        leaq    56(%rsp), %rdi
        leaq    56(point), %rsi
        leaq    112(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)
// mul_p448(168,0,56)
        leaq    168(%rsp), %rdi
        leaq    (%rsp), %rsi
        leaq    56(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)

// Entry 1

        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_add)
// T := E * H
// mul_p448(168,224,280)
        leaq    168(%rsp), %rdi
        leaq    224(%rsp), %rsi
        leaq    280(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)
// Entry 1 := (X,Y,Z,d*T)
        leaq    784(%rsp), %rdi
        leaq    10752(btab), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_storent)

// Entry 2

        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_add)
// T := E * H
// mul_p448(168,224,280)
        leaq    168(%rsp), %rdi
        leaq    224(%rsp), %rsi
        leaq    280(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)
// Entry 2 := (X,Y,Z,d*T)
        leaq    1008(%rsp), %rdi
        leaq    10752(btab), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_storent)

// Entry 3

        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_add)
// T := E * H
// mul_p448(168,224,280)
        leaq    168(%rsp), %rdi
        leaq    224(%rsp), %rsi
        leaq    280(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)
// Entry 3 := (X,Y,Z,d*T)
        leaq    1232(%rsp), %rdi
        leaq    10752(btab), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_storent)

// Entry 4

        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_add)
// T := E * H
// mul_p448(168,224,280)
        leaq    168(%rsp), %rdi
        leaq    224(%rsp), %rsi
        leaq    280(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)
// Entry 4 := (X,Y,Z,d*T)
        leaq    1456(%rsp), %rdi
        leaq    10752(btab), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_storent)

// Entry 5

        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_add)
// T := E * H
// mul_p448(168,224,280)
        leaq    168(%rsp), %rdi
        leaq    224(%rsp), %rsi
        leaq    280(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)
// Entry 5 := (X,Y,Z,d*T)
        leaq    1680(%rsp), %rdi
        leaq    10752(btab), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_storent)

// Entry 6

        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_add)
// T := E * H
// mul_p448(168,224,280)
        leaq    168(%rsp), %rdi
        leaq    224(%rsp), %rsi
        leaq    280(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)
// Entry 6 := (X,Y,Z,d*T)
        leaq    1904(%rsp), %rdi
        leaq    10752(btab), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_storent)

// Entry 7

        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_add)
// T := E * H
// mul_p448(168,224,280)
        leaq    168(%rsp), %rdi
        leaq    224(%rsp), %rsi
        leaq    280(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)
// Entry 7 := (X,Y,Z,d*T)
        leaq    2128(%rsp), %rdi
        leaq    10752(btab), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_storent)

// Initialize the accumulator to the neutral point (0,1,1)

        xorl    %eax, %eax
        movq    %rax, (%rsp)
        movq    %rax, 8(%rsp)
        movq    %rax, 16(%rsp)
        movq    %rax, 24(%rsp)
        movq    %rax, 32(%rsp)
        movq    %rax, 40(%rsp)
        movq    %rax, 48(%rsp)
        movq    $1,  56(%rsp)
        movq    %rax, 64(%rsp)
        movq    %rax, 72(%rsp)
        movq    %rax, 80(%rsp)
        movq    %rax, 88(%rsp)
        movq    %rax, 96(%rsp)
        movq    %rax, 104(%rsp)
        movq    $1,  112(%rsp)
        movq    %rax, 120(%rsp)
        movq    %rax, 128(%rsp)
        movq    %rax, 136(%rsp)
        movq    %rax, 144(%rsp)
        movq    %rax, 152(%rsp)
        movq    %rax, 160(%rsp)

// Main loop over the digit positions from the top, j = 448, ..., 0:
// double the accumulator, then add the signed table entries for the two
// digits at position j if they are nonzero. The digit bytes are loaded
// zero-extended and then sign-extended arithmetically. For a nonzero
// digit d the entry is (|d| - 1) / 2 = |d| >> 1, negated if d < 0.

        leaq    2352(%rsp), digq
        leaq    2801(%rsp), digg
        movl    $448, %ebp

Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_loop:
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_dbl)

        movzbl (digq,j), %esi
        testl   %esi, %esi
        jz      Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_skipp
// T := E * H
// mul_p448(168,224,280)
        leaq    168(%rsp), %rdi
        leaq    224(%rsp), %rsi
        leaq    280(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)
        movzbl (digq,j), %esi
        xorl    $0x80, %esi
        subq    $0x80, %rsi
        movq    %rsi, %r9
        shrq    $63, %r9
        movq    %rsi, %rcx
        negq    %rcx
        cmovs   %rsi, %rcx
        shrq    $1, %rcx
        imulq   $224, %rcx, %rcx
        leaq    560(%rsp,%rcx,1), %rcx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_selp)
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_add)
Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_skipp:

        movzbl (digg,j), %esi
        testl   %esi, %esi
        jz      Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_skipb
// T := E * H
// mul_p448(168,224,280)
        leaq    168(%rsp), %rdi
        leaq    224(%rsp), %rsi
        leaq    280(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)
        movzbl (digg,j), %esi
        xorl    $0x80, %esi
        subq    $0x80, %rsi
        movq    %rsi, %r9
        shrq    $63, %r9
        movq    %rsi, %rcx
        negq    %rcx
        cmovs   %rsi, %rcx
        shrq    $1, %rcx
        imulq   $168, %rcx, %rcx
        addq    btab, %rcx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_selb)
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_madd)
Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_skipb:

        subq    $1, j
        jnc     Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_loop

// Convert the accumulator n * P + m * B to affine form x = X / Z and
// y = Y / Z, writing to the output (the inverse of Z goes in sel)

        leaq    336(%rsp), %rdi
        leaq    112(%rsp), %rsi
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_inv_p448)
        movq    res, %rdi
        leaq    (%rsp), %rsi
        leaq    336(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)
        leaq    56(res), %rdi
        leaq    56(%rsp), %rsi
        leaq    336(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)

// Restore stack and registers and return

        CFI_INC_RSP(NSPACE)
        CFI_POP(%rbx)
        CFI_POP(%rbp)
        CFI_POP(%r12)
        CFI_POP(%r13)
        CFI_POP(%r14)
        CFI_POP(%r15)
        CFI_RET

#if WINDOWS_ABI
S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_standard)
#else
S2N_BN_SIZE_DIRECTIVE(edwards448_scalarmuldouble_VARIABLE_TIME_alt)
#endif

// ****************************************************************************
// Local wNAF recoding of a scalar k < 2^448: %rdi = output (449 signed
// bytes), %rsi = k (8 words, the top one zero), %rdx = the width w. The
// window starts as k mod 2^w; for each position, an odd window v gives the
// digit v, or v - 2^w if v >= 2^(w-1), and leaves the window 2^(w-1) or 0;
// an even window gives the digit 0 and is halved; then the next bit of k
// (bit j + w) is shifted in at the top as 2^(w-1).
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_recode)

Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_recode:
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
Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_recode_loop:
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
        cmpq    $449, %r11
        jnz     Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_recode_loop
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_recode)

// ****************************************************************************
// Local doubling of the accumulator: (X,Y,Z) := 2 * (X,Y,Z) projective,
// with the factors E, H of the new T = E * H (T itself is not changed),
// by edwards_prexprojdouble with a = 1:
//
//   A = X^2, B = Y^2, C = Z^2, G = A + B, H = B - A, E = (X+Y)^2 - G,
//   F = 2 * C - G, X := E * F, Y := G * H, Z := G * F.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_dbl)

Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_dbl:
        CFI_START
        CFI_DEC_RSP(280)
// sqr_p448(0,288)
        leaq    (%rsp), %rdi
        leaq    288(%rsp), %rsi
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p448_alt)
// sqr_p448(56,344)
        leaq    56(%rsp), %rdi
        leaq    344(%rsp), %rsi
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p448_alt)
// sqr_p448(112,400)
        leaq    112(%rsp), %rdi
        leaq    400(%rsp), %rsi
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p448_alt)
// add_p448(168,288,344)
        leaq    168(%rsp), %rdi
        leaq    288(%rsp), %rsi
        leaq    344(%rsp), %rdx
        movq    $0x100000000, %rcx
        movq    0x18(%rsi), %r8
        addq    %rcx, %r8
        movq    0x20(%rsi), %r9
        adcq    $0, %r9
        movq    0x28(%rsi), %r10
        adcq    $0, %r10
        movq    0x30(%rsi), %r11
        adcq    $0, %r11
        movq    (%rsi), %rax
        movq    0x8(%rsi), %rcx
        movq    0x10(%rsi), %rsi
        stc
        adcq    (%rdx), %rax
        adcq    0x8(%rdx), %rcx
        adcq    0x10(%rdx), %rsi
        adcq    0x18(%rdx), %r8
        adcq    0x20(%rdx), %r9
        adcq    0x28(%rdx), %r10
        adcq    0x30(%rdx), %r11
        cmc
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %rsi
        sbbq    %rdx, %r8
        sbbq    $0, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %rsi, 0x10(%rdi)
        movq    %r8, 0x18(%rdi)
        movq    %r9, 0x20(%rdi)
        movq    %r10, 0x28(%rdi)
        movq    %r11, 0x30(%rdi)
// sqr_p448(168,168)
        leaq    168(%rsp), %rdi
        leaq    168(%rsp), %rsi
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p448_alt)
// add_p448(224,0,56)
        leaq    224(%rsp), %rdi
        leaq    (%rsp), %rsi
        leaq    56(%rsp), %rdx
        movq    $0x100000000, %rcx
        movq    0x18(%rsi), %r8
        addq    %rcx, %r8
        movq    0x20(%rsi), %r9
        adcq    $0, %r9
        movq    0x28(%rsi), %r10
        adcq    $0, %r10
        movq    0x30(%rsi), %r11
        adcq    $0, %r11
        movq    (%rsi), %rax
        movq    0x8(%rsi), %rcx
        movq    0x10(%rsi), %rsi
        stc
        adcq    (%rdx), %rax
        adcq    0x8(%rdx), %rcx
        adcq    0x10(%rdx), %rsi
        adcq    0x18(%rdx), %r8
        adcq    0x20(%rdx), %r9
        adcq    0x28(%rdx), %r10
        adcq    0x30(%rdx), %r11
        cmc
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %rsi
        sbbq    %rdx, %r8
        sbbq    $0, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %rsi, 0x10(%rdi)
        movq    %r8, 0x18(%rdi)
        movq    %r9, 0x20(%rdi)
        movq    %r10, 0x28(%rdi)
        movq    %r11, 0x30(%rdi)
// sub_p448(568,56,0)
        leaq    568(%rsp), %rdi
        leaq    56(%rsp), %rsi
        leaq    (%rsp), %rdx
        movq    (%rsi), %rax
        subq    (%rdx), %rax
        movq    0x8(%rsi), %rcx
        sbbq    0x8(%rdx), %rcx
        movq    0x10(%rsi), %r8
        sbbq    0x10(%rdx), %r8
        movq    0x18(%rsi), %r9
        sbbq    0x18(%rdx), %r9
        movq    0x20(%rsi), %r10
        sbbq    0x20(%rdx), %r10
        movq    0x28(%rsi), %r11
        sbbq    0x28(%rdx), %r11
        movq    0x30(%rsi), %rsi
        sbbq    0x30(%rdx), %rsi
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %r8
        sbbq    %rdx, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        sbbq    $0, %rsi
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %r8, 0x10(%rdi)
        movq    %r9, 0x18(%rdi)
        movq    %r10, 0x20(%rdi)
        movq    %r11, 0x28(%rdi)
        movq    %rsi, 0x30(%rdi)
// sub_p448(512,168,224)
        leaq    512(%rsp), %rdi
        leaq    168(%rsp), %rsi
        leaq    224(%rsp), %rdx
        movq    (%rsi), %rax
        subq    (%rdx), %rax
        movq    0x8(%rsi), %rcx
        sbbq    0x8(%rdx), %rcx
        movq    0x10(%rsi), %r8
        sbbq    0x10(%rdx), %r8
        movq    0x18(%rsi), %r9
        sbbq    0x18(%rdx), %r9
        movq    0x20(%rsi), %r10
        sbbq    0x20(%rdx), %r10
        movq    0x28(%rsi), %r11
        sbbq    0x28(%rdx), %r11
        movq    0x30(%rsi), %rsi
        sbbq    0x30(%rdx), %rsi
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %r8
        sbbq    %rdx, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        sbbq    $0, %rsi
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %r8, 0x10(%rdi)
        movq    %r9, 0x18(%rdi)
        movq    %r10, 0x20(%rdi)
        movq    %r11, 0x28(%rdi)
        movq    %rsi, 0x30(%rdi)
// add_p448(112,112,112)
        leaq    112(%rsp), %rdi
        leaq    112(%rsp), %rsi
        leaq    112(%rsp), %rdx
        movq    $0x100000000, %rcx
        movq    0x18(%rsi), %r8
        addq    %rcx, %r8
        movq    0x20(%rsi), %r9
        adcq    $0, %r9
        movq    0x28(%rsi), %r10
        adcq    $0, %r10
        movq    0x30(%rsi), %r11
        adcq    $0, %r11
        movq    (%rsi), %rax
        movq    0x8(%rsi), %rcx
        movq    0x10(%rsi), %rsi
        stc
        adcq    (%rdx), %rax
        adcq    0x8(%rdx), %rcx
        adcq    0x10(%rdx), %rsi
        adcq    0x18(%rdx), %r8
        adcq    0x20(%rdx), %r9
        adcq    0x28(%rdx), %r10
        adcq    0x30(%rdx), %r11
        cmc
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %rsi
        sbbq    %rdx, %r8
        sbbq    $0, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %rsi, 0x10(%rdi)
        movq    %r8, 0x18(%rdi)
        movq    %r9, 0x20(%rdi)
        movq    %r10, 0x28(%rdi)
        movq    %r11, 0x30(%rdi)
// sub_p448(0,112,224)
        leaq    (%rsp), %rdi
        leaq    112(%rsp), %rsi
        leaq    224(%rsp), %rdx
        movq    (%rsi), %rax
        subq    (%rdx), %rax
        movq    0x8(%rsi), %rcx
        sbbq    0x8(%rdx), %rcx
        movq    0x10(%rsi), %r8
        sbbq    0x10(%rdx), %r8
        movq    0x18(%rsi), %r9
        sbbq    0x18(%rdx), %r9
        movq    0x20(%rsi), %r10
        sbbq    0x20(%rdx), %r10
        movq    0x28(%rsi), %r11
        sbbq    0x28(%rdx), %r11
        movq    0x30(%rsi), %rsi
        sbbq    0x30(%rdx), %rsi
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %r8
        sbbq    %rdx, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        sbbq    $0, %rsi
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %r8, 0x10(%rdi)
        movq    %r9, 0x18(%rdi)
        movq    %r10, 0x20(%rdi)
        movq    %r11, 0x28(%rdi)
        movq    %rsi, 0x30(%rdi)
// mul_p448(288,512,0)
        leaq    288(%rsp), %rdi
        leaq    512(%rsp), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)
// mul_p448(344,224,568)
        leaq    344(%rsp), %rdi
        leaq    224(%rsp), %rsi
        leaq    568(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)
// mul_p448(400,224,0)
        leaq    400(%rsp), %rdi
        leaq    224(%rsp), %rsi
        leaq    (%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)
        CFI_INC_RSP(280)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_dbl)

// ****************************************************************************
// Local extended addition of the selected entry (X2,Y2,Z2,K2) of the table
// of P, K2 = d * T2, to the accumulator (X1,Y1,Z1,T1), by the complete
// formulas edwards_exprojadd with a = 1, giving a projective result and
// the factors E, H of the new T = E * H:
//
//   A = X1 * X2, B = Y1 * Y2, C = T1 * K2, D = Z1 * Z2,
//   E = (X1+Y1)*(X2+Y2) - (A+B), F = D - C, G = D + C, H = B - A,
//   X := E * F, Y := G * H, Z := F * G.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_add)

Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_add:
        CFI_START
        CFI_DEC_RSP(336)
// mul_p448(0,344,680)
        leaq    (%rsp), %rdi
        leaq    344(%rsp), %rsi
        leaq    680(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)
// mul_p448(56,400,736)
        leaq    56(%rsp), %rdi
        leaq    400(%rsp), %rsi
        leaq    736(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)
// mul_p448(112,512,848)
        leaq    112(%rsp), %rdi
        leaq    512(%rsp), %rsi
        leaq    848(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)
// mul_p448(168,456,792)
        leaq    168(%rsp), %rdi
        leaq    456(%rsp), %rsi
        leaq    792(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)
// add_p448(224,344,400)
        leaq    224(%rsp), %rdi
        leaq    344(%rsp), %rsi
        leaq    400(%rsp), %rdx
        movq    $0x100000000, %rcx
        movq    0x18(%rsi), %r8
        addq    %rcx, %r8
        movq    0x20(%rsi), %r9
        adcq    $0, %r9
        movq    0x28(%rsi), %r10
        adcq    $0, %r10
        movq    0x30(%rsi), %r11
        adcq    $0, %r11
        movq    (%rsi), %rax
        movq    0x8(%rsi), %rcx
        movq    0x10(%rsi), %rsi
        stc
        adcq    (%rdx), %rax
        adcq    0x8(%rdx), %rcx
        adcq    0x10(%rdx), %rsi
        adcq    0x18(%rdx), %r8
        adcq    0x20(%rdx), %r9
        adcq    0x28(%rdx), %r10
        adcq    0x30(%rdx), %r11
        cmc
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %rsi
        sbbq    %rdx, %r8
        sbbq    $0, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %rsi, 0x10(%rdi)
        movq    %r8, 0x18(%rdi)
        movq    %r9, 0x20(%rdi)
        movq    %r10, 0x28(%rdi)
        movq    %r11, 0x30(%rdi)
// add_p448(280,680,736)
        leaq    280(%rsp), %rdi
        leaq    680(%rsp), %rsi
        leaq    736(%rsp), %rdx
        movq    $0x100000000, %rcx
        movq    0x18(%rsi), %r8
        addq    %rcx, %r8
        movq    0x20(%rsi), %r9
        adcq    $0, %r9
        movq    0x28(%rsi), %r10
        adcq    $0, %r10
        movq    0x30(%rsi), %r11
        adcq    $0, %r11
        movq    (%rsi), %rax
        movq    0x8(%rsi), %rcx
        movq    0x10(%rsi), %rsi
        stc
        adcq    (%rdx), %rax
        adcq    0x8(%rdx), %rcx
        adcq    0x10(%rdx), %rsi
        adcq    0x18(%rdx), %r8
        adcq    0x20(%rdx), %r9
        adcq    0x28(%rdx), %r10
        adcq    0x30(%rdx), %r11
        cmc
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %rsi
        sbbq    %rdx, %r8
        sbbq    $0, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %rsi, 0x10(%rdi)
        movq    %r8, 0x18(%rdi)
        movq    %r9, 0x20(%rdi)
        movq    %r10, 0x28(%rdi)
        movq    %r11, 0x30(%rdi)
// mul_p448(224,224,280)
        leaq    224(%rsp), %rdi
        leaq    224(%rsp), %rsi
        leaq    280(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)
// sub_p448(624,56,0)
        leaq    624(%rsp), %rdi
        leaq    56(%rsp), %rsi
        leaq    (%rsp), %rdx
        movq    (%rsi), %rax
        subq    (%rdx), %rax
        movq    0x8(%rsi), %rcx
        sbbq    0x8(%rdx), %rcx
        movq    0x10(%rsi), %r8
        sbbq    0x10(%rdx), %r8
        movq    0x18(%rsi), %r9
        sbbq    0x18(%rdx), %r9
        movq    0x20(%rsi), %r10
        sbbq    0x20(%rdx), %r10
        movq    0x28(%rsi), %r11
        sbbq    0x28(%rdx), %r11
        movq    0x30(%rsi), %rsi
        sbbq    0x30(%rdx), %rsi
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %r8
        sbbq    %rdx, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        sbbq    $0, %rsi
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %r8, 0x10(%rdi)
        movq    %r9, 0x18(%rdi)
        movq    %r10, 0x20(%rdi)
        movq    %r11, 0x28(%rdi)
        movq    %rsi, 0x30(%rdi)
// add_p448(0,0,56)
        leaq    (%rsp), %rdi
        leaq    (%rsp), %rsi
        leaq    56(%rsp), %rdx
        movq    $0x100000000, %rcx
        movq    0x18(%rsi), %r8
        addq    %rcx, %r8
        movq    0x20(%rsi), %r9
        adcq    $0, %r9
        movq    0x28(%rsi), %r10
        adcq    $0, %r10
        movq    0x30(%rsi), %r11
        adcq    $0, %r11
        movq    (%rsi), %rax
        movq    0x8(%rsi), %rcx
        movq    0x10(%rsi), %rsi
        stc
        adcq    (%rdx), %rax
        adcq    0x8(%rdx), %rcx
        adcq    0x10(%rdx), %rsi
        adcq    0x18(%rdx), %r8
        adcq    0x20(%rdx), %r9
        adcq    0x28(%rdx), %r10
        adcq    0x30(%rdx), %r11
        cmc
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %rsi
        sbbq    %rdx, %r8
        sbbq    $0, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %rsi, 0x10(%rdi)
        movq    %r8, 0x18(%rdi)
        movq    %r9, 0x20(%rdi)
        movq    %r10, 0x28(%rdi)
        movq    %r11, 0x30(%rdi)
// sub_p448(568,224,0)
        leaq    568(%rsp), %rdi
        leaq    224(%rsp), %rsi
        leaq    (%rsp), %rdx
        movq    (%rsi), %rax
        subq    (%rdx), %rax
        movq    0x8(%rsi), %rcx
        sbbq    0x8(%rdx), %rcx
        movq    0x10(%rsi), %r8
        sbbq    0x10(%rdx), %r8
        movq    0x18(%rsi), %r9
        sbbq    0x18(%rdx), %r9
        movq    0x20(%rsi), %r10
        sbbq    0x20(%rdx), %r10
        movq    0x28(%rsi), %r11
        sbbq    0x28(%rdx), %r11
        movq    0x30(%rsi), %rsi
        sbbq    0x30(%rdx), %rsi
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %r8
        sbbq    %rdx, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        sbbq    $0, %rsi
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %r8, 0x10(%rdi)
        movq    %r9, 0x18(%rdi)
        movq    %r10, 0x20(%rdi)
        movq    %r11, 0x28(%rdi)
        movq    %rsi, 0x30(%rdi)
// sub_p448(56,168,112)
        leaq    56(%rsp), %rdi
        leaq    168(%rsp), %rsi
        leaq    112(%rsp), %rdx
        movq    (%rsi), %rax
        subq    (%rdx), %rax
        movq    0x8(%rsi), %rcx
        sbbq    0x8(%rdx), %rcx
        movq    0x10(%rsi), %r8
        sbbq    0x10(%rdx), %r8
        movq    0x18(%rsi), %r9
        sbbq    0x18(%rdx), %r9
        movq    0x20(%rsi), %r10
        sbbq    0x20(%rdx), %r10
        movq    0x28(%rsi), %r11
        sbbq    0x28(%rdx), %r11
        movq    0x30(%rsi), %rsi
        sbbq    0x30(%rdx), %rsi
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %r8
        sbbq    %rdx, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        sbbq    $0, %rsi
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %r8, 0x10(%rdi)
        movq    %r9, 0x18(%rdi)
        movq    %r10, 0x20(%rdi)
        movq    %r11, 0x28(%rdi)
        movq    %rsi, 0x30(%rdi)
// add_p448(112,168,112)
        leaq    112(%rsp), %rdi
        leaq    168(%rsp), %rsi
        leaq    112(%rsp), %rdx
        movq    $0x100000000, %rcx
        movq    0x18(%rsi), %r8
        addq    %rcx, %r8
        movq    0x20(%rsi), %r9
        adcq    $0, %r9
        movq    0x28(%rsi), %r10
        adcq    $0, %r10
        movq    0x30(%rsi), %r11
        adcq    $0, %r11
        movq    (%rsi), %rax
        movq    0x8(%rsi), %rcx
        movq    0x10(%rsi), %rsi
        stc
        adcq    (%rdx), %rax
        adcq    0x8(%rdx), %rcx
        adcq    0x10(%rdx), %rsi
        adcq    0x18(%rdx), %r8
        adcq    0x20(%rdx), %r9
        adcq    0x28(%rdx), %r10
        adcq    0x30(%rdx), %r11
        cmc
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %rsi
        sbbq    %rdx, %r8
        sbbq    $0, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %rsi, 0x10(%rdi)
        movq    %r8, 0x18(%rdi)
        movq    %r9, 0x20(%rdi)
        movq    %r10, 0x28(%rdi)
        movq    %r11, 0x30(%rdi)
// mul_p448(344,568,56)
        leaq    344(%rsp), %rdi
        leaq    568(%rsp), %rsi
        leaq    56(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)
// mul_p448(400,112,624)
        leaq    400(%rsp), %rdi
        leaq    112(%rsp), %rsi
        leaq    624(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)
// mul_p448(456,56,112)
        leaq    456(%rsp), %rdi
        leaq    56(%rsp), %rsi
        leaq    112(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)
        CFI_INC_RSP(336)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_add)

// ****************************************************************************
// Local mixed addition of the selected entry (x2,y2,k2) of the table of B,
// k2 = d * x2 * y2, to the accumulator (X1,Y1,Z1,T1), by the complete
// formulas edwards_exprojadd with a = 1 for (x2,y2,1,x2*y2), giving a
// projective result and the factors E, H of the new T = E * H:
//
//   A = X1 * x2, B = Y1 * y2, C = T1 * k2, E = (X1+Y1)*(x2+y2) - (A+B),
//   F = Z1 - C, G = Z1 + C, H = B - A, X := E * F, Y := G * H, Z := F * G.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_madd)

Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_madd:
        CFI_START
        CFI_DEC_RSP(280)
// mul_p448(0,288,624)
        leaq    (%rsp), %rdi
        leaq    288(%rsp), %rsi
        leaq    624(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)
// mul_p448(56,344,680)
        leaq    56(%rsp), %rdi
        leaq    344(%rsp), %rsi
        leaq    680(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)
// mul_p448(112,456,736)
        leaq    112(%rsp), %rdi
        leaq    456(%rsp), %rsi
        leaq    736(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)
// add_p448(168,288,344)
        leaq    168(%rsp), %rdi
        leaq    288(%rsp), %rsi
        leaq    344(%rsp), %rdx
        movq    $0x100000000, %rcx
        movq    0x18(%rsi), %r8
        addq    %rcx, %r8
        movq    0x20(%rsi), %r9
        adcq    $0, %r9
        movq    0x28(%rsi), %r10
        adcq    $0, %r10
        movq    0x30(%rsi), %r11
        adcq    $0, %r11
        movq    (%rsi), %rax
        movq    0x8(%rsi), %rcx
        movq    0x10(%rsi), %rsi
        stc
        adcq    (%rdx), %rax
        adcq    0x8(%rdx), %rcx
        adcq    0x10(%rdx), %rsi
        adcq    0x18(%rdx), %r8
        adcq    0x20(%rdx), %r9
        adcq    0x28(%rdx), %r10
        adcq    0x30(%rdx), %r11
        cmc
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %rsi
        sbbq    %rdx, %r8
        sbbq    $0, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %rsi, 0x10(%rdi)
        movq    %r8, 0x18(%rdi)
        movq    %r9, 0x20(%rdi)
        movq    %r10, 0x28(%rdi)
        movq    %r11, 0x30(%rdi)
// add_p448(224,624,680)
        leaq    224(%rsp), %rdi
        leaq    624(%rsp), %rsi
        leaq    680(%rsp), %rdx
        movq    $0x100000000, %rcx
        movq    0x18(%rsi), %r8
        addq    %rcx, %r8
        movq    0x20(%rsi), %r9
        adcq    $0, %r9
        movq    0x28(%rsi), %r10
        adcq    $0, %r10
        movq    0x30(%rsi), %r11
        adcq    $0, %r11
        movq    (%rsi), %rax
        movq    0x8(%rsi), %rcx
        movq    0x10(%rsi), %rsi
        stc
        adcq    (%rdx), %rax
        adcq    0x8(%rdx), %rcx
        adcq    0x10(%rdx), %rsi
        adcq    0x18(%rdx), %r8
        adcq    0x20(%rdx), %r9
        adcq    0x28(%rdx), %r10
        adcq    0x30(%rdx), %r11
        cmc
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %rsi
        sbbq    %rdx, %r8
        sbbq    $0, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %rsi, 0x10(%rdi)
        movq    %r8, 0x18(%rdi)
        movq    %r9, 0x20(%rdi)
        movq    %r10, 0x28(%rdi)
        movq    %r11, 0x30(%rdi)
// mul_p448(168,168,224)
        leaq    168(%rsp), %rdi
        leaq    168(%rsp), %rsi
        leaq    224(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)
// sub_p448(568,56,0)
        leaq    568(%rsp), %rdi
        leaq    56(%rsp), %rsi
        leaq    (%rsp), %rdx
        movq    (%rsi), %rax
        subq    (%rdx), %rax
        movq    0x8(%rsi), %rcx
        sbbq    0x8(%rdx), %rcx
        movq    0x10(%rsi), %r8
        sbbq    0x10(%rdx), %r8
        movq    0x18(%rsi), %r9
        sbbq    0x18(%rdx), %r9
        movq    0x20(%rsi), %r10
        sbbq    0x20(%rdx), %r10
        movq    0x28(%rsi), %r11
        sbbq    0x28(%rdx), %r11
        movq    0x30(%rsi), %rsi
        sbbq    0x30(%rdx), %rsi
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %r8
        sbbq    %rdx, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        sbbq    $0, %rsi
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %r8, 0x10(%rdi)
        movq    %r9, 0x18(%rdi)
        movq    %r10, 0x20(%rdi)
        movq    %r11, 0x28(%rdi)
        movq    %rsi, 0x30(%rdi)
// add_p448(0,0,56)
        leaq    (%rsp), %rdi
        leaq    (%rsp), %rsi
        leaq    56(%rsp), %rdx
        movq    $0x100000000, %rcx
        movq    0x18(%rsi), %r8
        addq    %rcx, %r8
        movq    0x20(%rsi), %r9
        adcq    $0, %r9
        movq    0x28(%rsi), %r10
        adcq    $0, %r10
        movq    0x30(%rsi), %r11
        adcq    $0, %r11
        movq    (%rsi), %rax
        movq    0x8(%rsi), %rcx
        movq    0x10(%rsi), %rsi
        stc
        adcq    (%rdx), %rax
        adcq    0x8(%rdx), %rcx
        adcq    0x10(%rdx), %rsi
        adcq    0x18(%rdx), %r8
        adcq    0x20(%rdx), %r9
        adcq    0x28(%rdx), %r10
        adcq    0x30(%rdx), %r11
        cmc
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %rsi
        sbbq    %rdx, %r8
        sbbq    $0, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %rsi, 0x10(%rdi)
        movq    %r8, 0x18(%rdi)
        movq    %r9, 0x20(%rdi)
        movq    %r10, 0x28(%rdi)
        movq    %r11, 0x30(%rdi)
// sub_p448(512,168,0)
        leaq    512(%rsp), %rdi
        leaq    168(%rsp), %rsi
        leaq    (%rsp), %rdx
        movq    (%rsi), %rax
        subq    (%rdx), %rax
        movq    0x8(%rsi), %rcx
        sbbq    0x8(%rdx), %rcx
        movq    0x10(%rsi), %r8
        sbbq    0x10(%rdx), %r8
        movq    0x18(%rsi), %r9
        sbbq    0x18(%rdx), %r9
        movq    0x20(%rsi), %r10
        sbbq    0x20(%rdx), %r10
        movq    0x28(%rsi), %r11
        sbbq    0x28(%rdx), %r11
        movq    0x30(%rsi), %rsi
        sbbq    0x30(%rdx), %rsi
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %r8
        sbbq    %rdx, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        sbbq    $0, %rsi
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %r8, 0x10(%rdi)
        movq    %r9, 0x18(%rdi)
        movq    %r10, 0x20(%rdi)
        movq    %r11, 0x28(%rdi)
        movq    %rsi, 0x30(%rdi)
// sub_p448(56,400,112)
        leaq    56(%rsp), %rdi
        leaq    400(%rsp), %rsi
        leaq    112(%rsp), %rdx
        movq    (%rsi), %rax
        subq    (%rdx), %rax
        movq    0x8(%rsi), %rcx
        sbbq    0x8(%rdx), %rcx
        movq    0x10(%rsi), %r8
        sbbq    0x10(%rdx), %r8
        movq    0x18(%rsi), %r9
        sbbq    0x18(%rdx), %r9
        movq    0x20(%rsi), %r10
        sbbq    0x20(%rdx), %r10
        movq    0x28(%rsi), %r11
        sbbq    0x28(%rdx), %r11
        movq    0x30(%rsi), %rsi
        sbbq    0x30(%rdx), %rsi
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %r8
        sbbq    %rdx, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        sbbq    $0, %rsi
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %r8, 0x10(%rdi)
        movq    %r9, 0x18(%rdi)
        movq    %r10, 0x20(%rdi)
        movq    %r11, 0x28(%rdi)
        movq    %rsi, 0x30(%rdi)
// add_p448(112,400,112)
        leaq    112(%rsp), %rdi
        leaq    400(%rsp), %rsi
        leaq    112(%rsp), %rdx
        movq    $0x100000000, %rcx
        movq    0x18(%rsi), %r8
        addq    %rcx, %r8
        movq    0x20(%rsi), %r9
        adcq    $0, %r9
        movq    0x28(%rsi), %r10
        adcq    $0, %r10
        movq    0x30(%rsi), %r11
        adcq    $0, %r11
        movq    (%rsi), %rax
        movq    0x8(%rsi), %rcx
        movq    0x10(%rsi), %rsi
        stc
        adcq    (%rdx), %rax
        adcq    0x8(%rdx), %rcx
        adcq    0x10(%rdx), %rsi
        adcq    0x18(%rdx), %r8
        adcq    0x20(%rdx), %r9
        adcq    0x28(%rdx), %r10
        adcq    0x30(%rdx), %r11
        cmc
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %rsi
        sbbq    %rdx, %r8
        sbbq    $0, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %rsi, 0x10(%rdi)
        movq    %r8, 0x18(%rdi)
        movq    %r9, 0x20(%rdi)
        movq    %r10, 0x28(%rdi)
        movq    %r11, 0x30(%rdi)
// mul_p448(288,512,56)
        leaq    288(%rsp), %rdi
        leaq    512(%rsp), %rsi
        leaq    56(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)
// mul_p448(344,112,568)
        leaq    344(%rsp), %rdi
        leaq    112(%rsp), %rsi
        leaq    568(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)
// mul_p448(400,56,112)
        leaq    400(%rsp), %rdi
        leaq    56(%rsp), %rsi
        leaq    112(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)
        CFI_INC_RSP(280)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_madd)

// ****************************************************************************
// Local selection of an entry (X,Y,Z,K) of the table of P: %rcx = the entry,
// copied to sel with X and K negated modulo p_448 if %r9 is nonzero.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_selp)

Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_selp:
        CFI_START
        CFI_DEC_RSP(8)
        movq    %r9, (%rsp)
        movq    (%rcx), %rax
        movq    %rax, 352(%rsp)
        movq    8(%rcx), %rax
        movq    %rax, 360(%rsp)
        movq    16(%rcx), %rax
        movq    %rax, 368(%rsp)
        movq    24(%rcx), %rax
        movq    %rax, 376(%rsp)
        movq    32(%rcx), %rax
        movq    %rax, 384(%rsp)
        movq    40(%rcx), %rax
        movq    %rax, 392(%rsp)
        movq    48(%rcx), %rax
        movq    %rax, 400(%rsp)
        movq    56(%rcx), %rax
        movq    %rax, 408(%rsp)
        movq    64(%rcx), %rax
        movq    %rax, 416(%rsp)
        movq    72(%rcx), %rax
        movq    %rax, 424(%rsp)
        movq    80(%rcx), %rax
        movq    %rax, 432(%rsp)
        movq    88(%rcx), %rax
        movq    %rax, 440(%rsp)
        movq    96(%rcx), %rax
        movq    %rax, 448(%rsp)
        movq    104(%rcx), %rax
        movq    %rax, 456(%rsp)
        movq    112(%rcx), %rax
        movq    %rax, 464(%rsp)
        movq    120(%rcx), %rax
        movq    %rax, 472(%rsp)
        movq    128(%rcx), %rax
        movq    %rax, 480(%rsp)
        movq    136(%rcx), %rax
        movq    %rax, 488(%rsp)
        movq    144(%rcx), %rax
        movq    %rax, 496(%rsp)
        movq    152(%rcx), %rax
        movq    %rax, 504(%rsp)
        movq    160(%rcx), %rax
        movq    %rax, 512(%rsp)
        movq    168(%rcx), %rax
        movq    %rax, 520(%rsp)
        movq    176(%rcx), %rax
        movq    %rax, 528(%rsp)
        movq    184(%rcx), %rax
        movq    %rax, 536(%rsp)
        movq    192(%rcx), %rax
        movq    %rax, 544(%rsp)
        movq    200(%rcx), %rax
        movq    %rax, 552(%rsp)
        movq    208(%rcx), %rax
        movq    %rax, 560(%rsp)
        movq    216(%rcx), %rax
        movq    %rax, 568(%rsp)
        leaq    352(%rsp), %rdi
        movq    %r9, %rsi
        movq    %rdi, %rdx
        movq    (%rdx), %rax
        movq    0x8(%rdx), %rcx
        orq     %rcx, %rax
        movq    0x10(%rdx), %r8
        orq     %r8, %rax
        movq    0x18(%rdx), %r9
        orq     %r9, %rax
        movq    0x20(%rdx), %r10
        orq     %r10, %rax
        movq    0x28(%rdx), %r11
        orq     %r11, %rax
        orq     0x30(%rdx), %rax
        testq   %rsi, %rsi
        cmovzq  %rsi, %rax
        negq    %rax
        sbbq    %rax, %rax
        movq    (%rdx), %rsi
        movq    0x30(%rdx), %rdx
        xorq    %rax, %rsi
        movq    %rsi, (%rdi)
        xorq    %rax, %rcx
        movq    %rcx, 0x8(%rdi)
        xorq    %rax, %r8
        movq    %r8, 0x10(%rdi)
        movq    %rax, %rsi
        shlq    $32, %rsi
        xorq    %rax, %r9
        xorq    %rax, %r10
        xorq    %rax, %r11
        xorq    %rax, %rdx
        addq    %rsi, %r9
        movq    %r9, 0x18(%rdi)
        adcq    %rax, %r10
        movq    %r10, 0x20(%rdi)
        adcq    %rax, %r11
        movq    %r11, 0x28(%rdi)
        adcq    %rax, %rdx
        movq    %rdx, 0x30(%rdi)
        leaq    520(%rsp), %rdi
        movq    (%rsp), %rsi
        movq    %rdi, %rdx
        movq    (%rdx), %rax
        movq    0x8(%rdx), %rcx
        orq     %rcx, %rax
        movq    0x10(%rdx), %r8
        orq     %r8, %rax
        movq    0x18(%rdx), %r9
        orq     %r9, %rax
        movq    0x20(%rdx), %r10
        orq     %r10, %rax
        movq    0x28(%rdx), %r11
        orq     %r11, %rax
        orq     0x30(%rdx), %rax
        testq   %rsi, %rsi
        cmovzq  %rsi, %rax
        negq    %rax
        sbbq    %rax, %rax
        movq    (%rdx), %rsi
        movq    0x30(%rdx), %rdx
        xorq    %rax, %rsi
        movq    %rsi, (%rdi)
        xorq    %rax, %rcx
        movq    %rcx, 0x8(%rdi)
        xorq    %rax, %r8
        movq    %r8, 0x10(%rdi)
        movq    %rax, %rsi
        shlq    $32, %rsi
        xorq    %rax, %r9
        xorq    %rax, %r10
        xorq    %rax, %r11
        xorq    %rax, %rdx
        addq    %rsi, %r9
        movq    %r9, 0x18(%rdi)
        adcq    %rax, %r10
        movq    %r10, 0x20(%rdi)
        adcq    %rax, %r11
        movq    %r11, 0x28(%rdi)
        adcq    %rax, %rdx
        movq    %rdx, 0x30(%rdi)
        CFI_INC_RSP(8)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_selp)

// ****************************************************************************
// Local selection of an entry (x,y,k) of the table of B: %rcx = the entry,
// copied to sel with x and k negated modulo p_448 if %r9 is nonzero.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_selb)

Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_selb:
        CFI_START
        CFI_DEC_RSP(8)
        movq    %r9, (%rsp)
        movq    (%rcx), %rax
        movq    %rax, 352(%rsp)
        movq    8(%rcx), %rax
        movq    %rax, 360(%rsp)
        movq    16(%rcx), %rax
        movq    %rax, 368(%rsp)
        movq    24(%rcx), %rax
        movq    %rax, 376(%rsp)
        movq    32(%rcx), %rax
        movq    %rax, 384(%rsp)
        movq    40(%rcx), %rax
        movq    %rax, 392(%rsp)
        movq    48(%rcx), %rax
        movq    %rax, 400(%rsp)
        movq    56(%rcx), %rax
        movq    %rax, 408(%rsp)
        movq    64(%rcx), %rax
        movq    %rax, 416(%rsp)
        movq    72(%rcx), %rax
        movq    %rax, 424(%rsp)
        movq    80(%rcx), %rax
        movq    %rax, 432(%rsp)
        movq    88(%rcx), %rax
        movq    %rax, 440(%rsp)
        movq    96(%rcx), %rax
        movq    %rax, 448(%rsp)
        movq    104(%rcx), %rax
        movq    %rax, 456(%rsp)
        movq    112(%rcx), %rax
        movq    %rax, 464(%rsp)
        movq    120(%rcx), %rax
        movq    %rax, 472(%rsp)
        movq    128(%rcx), %rax
        movq    %rax, 480(%rsp)
        movq    136(%rcx), %rax
        movq    %rax, 488(%rsp)
        movq    144(%rcx), %rax
        movq    %rax, 496(%rsp)
        movq    152(%rcx), %rax
        movq    %rax, 504(%rsp)
        movq    160(%rcx), %rax
        movq    %rax, 512(%rsp)
        leaq    352(%rsp), %rdi
        movq    %r9, %rsi
        movq    %rdi, %rdx
        movq    (%rdx), %rax
        movq    0x8(%rdx), %rcx
        orq     %rcx, %rax
        movq    0x10(%rdx), %r8
        orq     %r8, %rax
        movq    0x18(%rdx), %r9
        orq     %r9, %rax
        movq    0x20(%rdx), %r10
        orq     %r10, %rax
        movq    0x28(%rdx), %r11
        orq     %r11, %rax
        orq     0x30(%rdx), %rax
        testq   %rsi, %rsi
        cmovzq  %rsi, %rax
        negq    %rax
        sbbq    %rax, %rax
        movq    (%rdx), %rsi
        movq    0x30(%rdx), %rdx
        xorq    %rax, %rsi
        movq    %rsi, (%rdi)
        xorq    %rax, %rcx
        movq    %rcx, 0x8(%rdi)
        xorq    %rax, %r8
        movq    %r8, 0x10(%rdi)
        movq    %rax, %rsi
        shlq    $32, %rsi
        xorq    %rax, %r9
        xorq    %rax, %r10
        xorq    %rax, %r11
        xorq    %rax, %rdx
        addq    %rsi, %r9
        movq    %r9, 0x18(%rdi)
        adcq    %rax, %r10
        movq    %r10, 0x20(%rdi)
        adcq    %rax, %r11
        movq    %r11, 0x28(%rdi)
        adcq    %rax, %rdx
        movq    %rdx, 0x30(%rdi)
        leaq    464(%rsp), %rdi
        movq    (%rsp), %rsi
        movq    %rdi, %rdx
        movq    (%rdx), %rax
        movq    0x8(%rdx), %rcx
        orq     %rcx, %rax
        movq    0x10(%rdx), %r8
        orq     %r8, %rax
        movq    0x18(%rdx), %r9
        orq     %r9, %rax
        movq    0x20(%rdx), %r10
        orq     %r10, %rax
        movq    0x28(%rdx), %r11
        orq     %r11, %rax
        orq     0x30(%rdx), %rax
        testq   %rsi, %rsi
        cmovzq  %rsi, %rax
        negq    %rax
        sbbq    %rax, %rax
        movq    (%rdx), %rsi
        movq    0x30(%rdx), %rdx
        xorq    %rax, %rsi
        movq    %rsi, (%rdi)
        xorq    %rax, %rcx
        movq    %rcx, 0x8(%rdi)
        xorq    %rax, %r8
        movq    %r8, 0x10(%rdi)
        movq    %rax, %rsi
        shlq    $32, %rsi
        xorq    %rax, %r9
        xorq    %rax, %r10
        xorq    %rax, %r11
        xorq    %rax, %rdx
        addq    %rsi, %r9
        movq    %r9, 0x18(%rdi)
        adcq    %rax, %r10
        movq    %r10, 0x20(%rdi)
        adcq    %rax, %r11
        movq    %r11, 0x28(%rdi)
        adcq    %rax, %rdx
        movq    %rdx, 0x30(%rdi)
        CFI_INC_RSP(8)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_selb)

// ****************************************************************************
// Local store of the accumulator as a table entry (X,Y,Z,d*T): %rdi = the
// destination, %rdx = d_448.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_storent)

Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_storent:
        CFI_START
        movq    8(%rsp), %rax
        movq    %rax, (%rdi)
        movq    16(%rsp), %rax
        movq    %rax, 8(%rdi)
        movq    24(%rsp), %rax
        movq    %rax, 16(%rdi)
        movq    32(%rsp), %rax
        movq    %rax, 24(%rdi)
        movq    40(%rsp), %rax
        movq    %rax, 32(%rdi)
        movq    48(%rsp), %rax
        movq    %rax, 40(%rdi)
        movq    56(%rsp), %rax
        movq    %rax, 48(%rdi)
        movq    64(%rsp), %rax
        movq    %rax, 56(%rdi)
        movq    72(%rsp), %rax
        movq    %rax, 64(%rdi)
        movq    80(%rsp), %rax
        movq    %rax, 72(%rdi)
        movq    88(%rsp), %rax
        movq    %rax, 80(%rdi)
        movq    96(%rsp), %rax
        movq    %rax, 88(%rdi)
        movq    104(%rsp), %rax
        movq    %rax, 96(%rdi)
        movq    112(%rsp), %rax
        movq    %rax, 104(%rdi)
        movq    120(%rsp), %rax
        movq    %rax, 112(%rdi)
        movq    128(%rsp), %rax
        movq    %rax, 120(%rdi)
        movq    136(%rsp), %rax
        movq    %rax, 128(%rdi)
        movq    144(%rsp), %rax
        movq    %rax, 136(%rdi)
        movq    152(%rsp), %rax
        movq    %rax, 144(%rdi)
        movq    160(%rsp), %rax
        movq    %rax, 152(%rdi)
        movq    168(%rsp), %rax
        movq    %rax, 160(%rdi)
        leaq    168(%rdi), %rdi
        leaq    176(%rsp), %rsi
        CFI_CALL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_storent)

// ****************************************************************************
// Local copies of bignum_mul_p448_alt, bignum_sqr_p448_alt and bignum_inv_p448
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)

Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(64)
        movq    %rdi, 0x38(%rsp)
        movq    %rdx, %rcx
        movq    (%rsi), %rax
        mulq     (%rcx)
        movq    %rax, (%rsp)
        movq    %rdx, %rbp
        xorl    %edi, %edi
        xorl    %r8d, %r8d
        movq    (%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %rbp
        adcq    %rdx, %rdi
        adcq    $0, %r8
        movq    0x8(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %rbp
        adcq    %rdx, %rdi
        adcq    $0, %r8
        movq    %rbp, 0x8(%rsp)
        xorl    %r9d, %r9d
        movq    (%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %rdi
        adcq    %rdx, %r8
        adcq    $0, %r9
        movq    0x8(%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %rdi
        adcq    %rdx, %r8
        adcq    $0, %r9
        movq    0x10(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %rdi
        adcq    %rdx, %r8
        adcq    $0, %r9
        movq    %rdi, 0x10(%rsp)
        xorl    %r10d, %r10d
        movq    (%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0, %r10
        movq    0x8(%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0, %r10
        movq    0x10(%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0, %r10
        movq    0x18(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0, %r10
        movq    %r8, 0x18(%rsp)
        xorl    %r11d, %r11d
        movq    (%rsi), %rax
        mulq     0x20(%rcx)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0, %r11
        movq    0x8(%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0, %r11
        movq    0x10(%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0, %r11
        movq    0x18(%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0, %r11
        movq    0x20(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0, %r11
        movq    %r9, 0x20(%rsp)
        xorl    %r12d, %r12d
        movq    (%rsi), %rax
        mulq     0x28(%rcx)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0, %r12
        movq    0x8(%rsi), %rax
        mulq     0x20(%rcx)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0, %r12
        movq    0x10(%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0, %r12
        movq    0x18(%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0, %r12
        movq    0x20(%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0, %r12
        movq    0x28(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0, %r12
        movq    %r10, 0x28(%rsp)
        xorl    %r13d, %r13d
        movq    (%rsi), %rax
        mulq     0x30(%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0, %r13
        movq    0x8(%rsi), %rax
        mulq     0x28(%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0, %r13
        movq    0x10(%rsi), %rax
        mulq     0x20(%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0, %r13
        movq    0x18(%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0, %r13
        movq    0x20(%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0, %r13
        movq    0x28(%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0, %r13
        movq    0x30(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0, %r13
        movq    %r11, 0x30(%rsp)
        xorl    %r14d, %r14d
        movq    0x8(%rsi), %rax
        mulq     0x30(%rcx)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0, %r14
        movq    0x10(%rsi), %rax
        mulq     0x28(%rcx)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0, %r14
        movq    0x18(%rsi), %rax
        mulq     0x20(%rcx)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0, %r14
        movq    0x20(%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0, %r14
        movq    0x28(%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0, %r14
        movq    0x30(%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0, %r14
        xorl    %r15d, %r15d
        movq    0x10(%rsi), %rax
        mulq     0x30(%rcx)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0, %r15
        movq    0x18(%rsi), %rax
        mulq     0x28(%rcx)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0, %r15
        movq    0x20(%rsi), %rax
        mulq     0x20(%rcx)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0, %r15
        movq    0x28(%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0, %r15
        movq    0x30(%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0, %r15
        xorl    %ebx, %ebx
        movq    0x18(%rsi), %rax
        mulq     0x30(%rcx)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0, %rbx
        movq    0x20(%rsi), %rax
        mulq     0x28(%rcx)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0, %rbx
        movq    0x28(%rsi), %rax
        mulq     0x20(%rcx)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0, %rbx
        movq    0x30(%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0, %rbx
        xorl    %ebp, %ebp
        movq    0x20(%rsi), %rax
        mulq     0x30(%rcx)
        addq    %rax, %r15
        adcq    %rdx, %rbx
        adcq    $0, %rbp
        movq    0x28(%rsi), %rax
        mulq     0x28(%rcx)
        addq    %rax, %r15
        adcq    %rdx, %rbx
        adcq    $0, %rbp
        movq    0x30(%rsi), %rax
        mulq     0x20(%rcx)
        addq    %rax, %r15
        adcq    %rdx, %rbx
        adcq    $0, %rbp
        xorl    %edi, %edi
        movq    0x28(%rsi), %rax
        mulq     0x30(%rcx)
        addq    %rax, %rbx
        adcq    %rdx, %rbp
        adcq    $0, %rdi
        movq    0x30(%rsi), %rax
        mulq     0x28(%rcx)
        addq    %rax, %rbx
        adcq    %rdx, %rbp
        adcq    $0, %rdi
        movq    0x30(%rsi), %rax
        mulq     0x30(%rcx)
        addq    %rax, %rbp
        adcq    %rdx, %rdi
        movq    %r15, %r8
        shrdq   $32, %rbx, %r8
        movq    %rbx, %r9
        shrdq   $32, %rbp, %r9
        movq    %rbp, %r10
        shrdq   $32, %rdi, %r10
        movq    %rdi, %r11
        shrdq   $32, %r12, %r11
        movq    %r12, %rax
        shrdq   $32, %r13, %rax
        movq    %r13, %rdx
        shrdq   $32, %r14, %rdx
        movq    %r14, %rsi
        shrdq   $32, %r15, %rsi
        movq    $0xffffffff00000000, %rcx
        andq    %r15, %rcx
        addq    %rcx, %r15
        movl    $0, %ecx
        adcq    %rbx, %rbx
        adcq    %rbp, %rbp
        adcq    %rdi, %rdi
        adcq    %rcx, %rcx
        addq    (%rsp), %r12
        adcq    0x8(%rsp), %r13
        adcq    0x10(%rsp), %r14
        adcq    0x18(%rsp), %r15
        adcq    0x20(%rsp), %rbx
        adcq    0x28(%rsp), %rbp
        adcq    0x30(%rsp), %rdi
        adcq    $0, %rcx
        addq    %r8, %r12
        adcq    %r9, %r13
        adcq    %r10, %r14
        adcq    %r11, %r15
        adcq    %rax, %rbx
        adcq    %rdx, %rbp
        adcq    %rsi, %rdi
        adcq    $0, %rcx
        leaq    0x1(%rcx), %r8
        movq    %r8, %r9
        shlq    $32, %r9
        addq    %r8, %r12
        adcq    $0, %r13
        adcq    $0, %r14
        adcq    %r9, %r15
        adcq    $0, %rbx
        adcq    $0, %rbp
        adcq    $0, %rdi
        sbbq    %r8, %r8
        addq    $1, %r8
        movq    %r8, %r9
        shlq    $32, %r9
        subq    %r8, %r12
        sbbq    $0, %r13
        sbbq    $0, %r14
        sbbq    %r9, %r15
        sbbq    $0, %rbx
        sbbq    $0, %rbp
        sbbq    $0, %rdi
        movq    0x38(%rsp), %r8
        movq    %r12, (%r8)
        movq    %r13, 0x8(%r8)
        movq    %r14, 0x10(%r8)
        movq    %r15, 0x18(%r8)
        movq    %rbx, 0x20(%r8)
        movq    %rbp, 0x28(%r8)
        movq    %rdi, 0x30(%r8)
        CFI_INC_RSP(64)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p448_alt)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p448_alt)

Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p448_alt:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(168)
        movq    %rdi,  0x38(%rsp)
        movq    (%rsi), %rax
        mulq    %rax
        movq    %rax, (%rsp)
        movq    %rdx,  0x40(%rsp)
        movq    0x8(%rsi), %rax
        mulq    %rax
        movq    %rax,  0x48(%rsp)
        movq    %rdx,  0x50(%rsp)
        movq    0x10(%rsi), %rax
        mulq    %rax
        movq    %rax,  0x58(%rsp)
        movq    %rdx,  0x60(%rsp)
        movq    0x18(%rsi), %rax
        mulq    %rax
        movq    %rax,  0x68(%rsp)
        movq    %rdx,  0x70(%rsp)
        movq    0x20(%rsi), %rax
        mulq    %rax
        movq    %rax,  0x78(%rsp)
        movq    %rdx,  0x80(%rsp)
        movq    0x28(%rsi), %rax
        mulq    %rax
        movq    %rax,  0x88(%rsp)
        movq    %rdx,  0x90(%rsp)
        movq    0x30(%rsi), %rax
        mulq    %rax
        movq    %rax,  0x98(%rsp)
        movq    %rdx,  0xa0(%rsp)
        movq    0x8(%rsi), %rax
        mulq     (%rsi)
        movq    %rax, %rbp
        movq    %rdx, %rbx
        movq    0x10(%rsi), %rax
        mulq     (%rsi)
        addq    %rbx, %rax
        adcq    $0, %rdx
        movq    %rax, %rcx
        movq    %rdx, %rbx
        movq    0x18(%rsi), %rax
        mulq     (%rsi)
        addq    %rbx, %rax
        adcq    $0, %rdx
        movq    %rax, %rdi
        movq    %rdx, %rbx
        movq    0x20(%rsi), %rax
        mulq     (%rsi)
        addq    %rbx, %rax
        adcq    $0, %rdx
        movq    %rax, %r8
        movq    %rdx, %rbx
        movq    0x28(%rsi), %rax
        mulq     (%rsi)
        addq    %rbx, %rax
        adcq    $0, %rdx
        movq    %rax, %r9
        movq    %rdx, %rbx
        movq    0x30(%rsi), %rax
        mulq     (%rsi)
        addq    %rbx, %rax
        adcq    $0, %rdx
        movq    %rax, %r10
        movq    %rdx, %r11
        movq    %rbp, 0x8(%rsp)
        movq    %rcx, 0x10(%rsp)
        movq    0x10(%rsi), %rax
        mulq     0x8(%rsi)
        addq    %rax, %rdi
        adcq    $0, %rdx
        movq    %rdx, %rbx
        movq    0x18(%rsi), %rax
        mulq     0x8(%rsi)
        addq    %rbx, %rax
        adcq    $0, %rdx
        addq    %rax, %r8
        adcq    $0, %rdx
        movq    %rdx, %rbx
        movq    0x20(%rsi), %rax
        mulq     0x8(%rsi)
        addq    %rbx, %rax
        adcq    $0, %rdx
        addq    %rax, %r9
        adcq    $0, %rdx
        movq    %rdx, %rbx
        movq    0x28(%rsi), %rax
        mulq     0x8(%rsi)
        addq    %rbx, %rax
        adcq    $0, %rdx
        addq    %rax, %r10
        adcq    $0, %rdx
        movq    %rdx, %rbx
        movq    0x30(%rsi), %rax
        mulq     0x8(%rsi)
        addq    %rbx, %rax
        adcq    $0, %rdx
        addq    %rax, %r11
        adcq    $0, %rdx
        movq    %rdx, %r12
        movq    %rdi, 0x18(%rsp)
        movq    %r8, 0x20(%rsp)
        movq    0x18(%rsi), %rax
        mulq     0x10(%rsi)
        addq    %rax, %r9
        adcq    $0, %rdx
        movq    %rdx, %rbx
        movq    0x20(%rsi), %rax
        mulq     0x10(%rsi)
        addq    %rbx, %rax
        adcq    $0, %rdx
        addq    %rax, %r10
        adcq    $0, %rdx
        movq    %rdx, %rbx
        movq    0x28(%rsi), %rax
        mulq     0x10(%rsi)
        addq    %rbx, %rax
        adcq    $0, %rdx
        addq    %rax, %r11
        adcq    $0, %rdx
        movq    %rdx, %rbx
        movq    0x30(%rsi), %rax
        mulq     0x10(%rsi)
        addq    %rbx, %rax
        adcq    $0, %rdx
        addq    %rax, %r12
        adcq    $0, %rdx
        movq    %rdx, %r13
        movq    %r9, 0x28(%rsp)
        movq    %r10, 0x30(%rsp)
        movq    0x20(%rsi), %rax
        mulq     0x18(%rsi)
        addq    %rax, %r11
        adcq    $0, %rdx
        movq    %rdx, %rbx
        movq    0x28(%rsi), %rax
        mulq     0x18(%rsi)
        addq    %rbx, %rax
        adcq    $0, %rdx
        addq    %rax, %r12
        adcq    $0, %rdx
        movq    %rdx, %rbx
        movq    0x30(%rsi), %rax
        mulq     0x18(%rsi)
        addq    %rbx, %rax
        adcq    $0, %rdx
        addq    %rax, %r13
        adcq    $0, %rdx
        movq    %rdx, %r14
        movq    0x28(%rsi), %rax
        mulq     0x20(%rsi)
        addq    %rax, %r13
        adcq    $0, %rdx
        movq    %rdx, %rbx
        movq    0x30(%rsi), %rax
        mulq     0x20(%rsi)
        addq    %rbx, %rax
        adcq    $0, %rdx
        addq    %rax, %r14
        adcq    $0, %rdx
        movq    %rdx, %r15
        movq    0x30(%rsi), %rax
        mulq     0x28(%rsi)
        addq    %rax, %r15
        adcq    $0, %rdx
        movq    %rdx, %rbp
        movl    $0, %ecx
        movq    0x8(%rsp), %rax
        addq    %rax, %rax
        movq    %rax, 0x8(%rsp)
        movq    0x10(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, 0x10(%rsp)
        movq    0x18(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, 0x18(%rsp)
        movq    0x20(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, 0x20(%rsp)
        movq    0x28(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, 0x28(%rsp)
        movq    0x30(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, 0x30(%rsp)
        adcq    %r11, %r11
        adcq    %r12, %r12
        adcq    %r13, %r13
        adcq    %r14, %r14
        adcq    %r15, %r15
        adcq    %rbp, %rbp
        adcq    %rcx, %rcx
        movq    0x8(%rsp), %rax
        addq     0x40(%rsp), %rax
        movq    %rax, 0x8(%rsp)
        movq    0x10(%rsp), %rax
        adcq     0x48(%rsp), %rax
        movq    %rax, 0x10(%rsp)
        movq    0x18(%rsp), %rax
        adcq     0x50(%rsp), %rax
        movq    %rax, 0x18(%rsp)
        movq    0x20(%rsp), %rax
        adcq     0x58(%rsp), %rax
        movq    %rax, 0x20(%rsp)
        movq    0x28(%rsp), %rax
        adcq     0x60(%rsp), %rax
        movq    %rax, 0x28(%rsp)
        movq    0x30(%rsp), %rax
        adcq     0x68(%rsp), %rax
        movq    %rax, 0x30(%rsp)
        adcq     0x70(%rsp), %r11
        adcq     0x78(%rsp), %r12
        adcq     0x80(%rsp), %r13
        adcq     0x88(%rsp), %r14
        adcq     0x90(%rsp), %r15
        adcq     0x98(%rsp), %rbp
        adcq     0xa0(%rsp), %rcx
        movq    %r14, %rbx
        shrdq   $32, %r15, %rbx
        movq    %r15, %rdi
        shrdq   $32, %rbp, %rdi
        movq    %rbp, %r8
        shrdq   $32, %rcx, %r8
        movq    %rcx, %r9
        shrdq   $32, %r11, %r9
        movq    %r11, %r10
        shrdq   $32, %r12, %r10
        movq    %r12, %rax
        shrdq   $32, %r13, %rax
        movq    %r13, %rdx
        shrdq   $32, %r14, %rdx
        movq    $0xffffffff00000000, %rsi
        andq    %r14, %rsi
        addq    %rsi, %r14
        movl    $0, %esi
        adcq    %r15, %r15
        adcq    %rbp, %rbp
        adcq    %rcx, %rcx
        adcq    %rsi, %rsi
        addq    (%rsp), %r11
        adcq    0x8(%rsp), %r12
        adcq    0x10(%rsp), %r13
        adcq    0x18(%rsp), %r14
        adcq    0x20(%rsp), %r15
        adcq    0x28(%rsp), %rbp
        adcq    0x30(%rsp), %rcx
        adcq    $0, %rsi
        addq    %rbx, %r11
        adcq    %rdi, %r12
        adcq    %r8, %r13
        adcq    %r9, %r14
        adcq    %r10, %r15
        adcq    %rax, %rbp
        adcq    %rdx, %rcx
        adcq    $0, %rsi
        leaq    0x1(%rsi), %rbx
        movq    %rbx, %rdi
        shlq    $32, %rdi
        addq    %rbx, %r11
        adcq    $0, %r12
        adcq    $0, %r13
        adcq    %rdi, %r14
        adcq    $0, %r15
        adcq    $0, %rbp
        adcq    $0, %rcx
        sbbq    %rbx, %rbx
        addq    $1, %rbx
        movq    %rbx, %rdi
        shlq    $32, %rdi
        subq    %rbx, %r11
        sbbq    $0, %r12
        sbbq    $0, %r13
        sbbq    %rdi, %r14
        sbbq    $0, %r15
        sbbq    $0, %rbp
        sbbq    $0, %rcx
        movq     0x38(%rsp), %rbx
        movq    %r11, (%rbx)
        movq    %r12, 0x8(%rbx)
        movq    %r13, 0x10(%rbx)
        movq    %r14, 0x18(%rbx)
        movq    %r15, 0x20(%rbx)
        movq    %rbp, 0x28(%rbx)
        movq    %rcx, 0x30(%rbx)
        CFI_INC_RSP(168)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p448_alt)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_inv_p448)

Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_inv_p448:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(336)
        movq    %rdi,  0x140(%rsp)
        xorl    %ebp, %ebp
        leaq    -1(%rbp), %rax
        movq    %rax, (%rsp)
        movq    %rax, 0x8(%rsp)
        movq    %rax, 0x10(%rsp)
        movq    $0xfffffffeffffffff, %rbx
        movq    %rbx, 0x18(%rsp)
        movq    %rax, 0x20(%rsp)
        movq    %rax, 0x28(%rsp)
        movq    %rax, 0x30(%rsp)
        movq    %rbp, 0x38(%rsp)
        movq    (%rsi), %r8
        subq    %rax, %r8
        movq    0x8(%rsi), %r9
        sbbq    %rax, %r9
        movq    0x10(%rsi), %r10
        sbbq    %rax, %r10
        movq    0x18(%rsi), %r11
        sbbq    %rbx, %r11
        movq    0x20(%rsi), %r12
        sbbq    %rax, %r12
        movq    0x28(%rsi), %r13
        sbbq    %rax, %r13
        movq    0x30(%rsi), %r14
        sbbq    %rax, %r14
        cmovcq  (%rsi), %r8
        cmovcq  0x8(%rsi), %r9
        cmovcq  0x10(%rsi), %r10
        cmovcq  0x18(%rsi), %r11
        cmovcq  0x20(%rsi), %r12
        cmovcq  0x28(%rsi), %r13
        cmovcq  0x30(%rsi), %r14
        movq    %r8, 0x40(%rsp)
        movq    %r9, 0x48(%rsp)
        movq    %r10, 0x50(%rsp)
        movq    %r11, 0x58(%rsp)
        movq    %r12, 0x60(%rsp)
        movq    %r13, 0x68(%rsp)
        movq    %r14, 0x70(%rsp)
        movq    %rbp, 0x78(%rsp)
        xorl    %eax, %eax
        movq    %rax, 0x80(%rsp)
        movq    %rax, 0x88(%rsp)
        movq    %rax, 0x90(%rsp)
        movq    %rax, 0x98(%rsp)
        movq    %rax, 0xa0(%rsp)
        movq    %rax, 0xa8(%rsp)
        movq    %rax, 0xb0(%rsp)
        movl    $0x4000000, %ecx
        movq    %rax, 0xc0(%rsp)
        movq    %rcx, 0xc8(%rsp)
        movq    %rax, 0xd0(%rsp)
        movq    %rax, 0xd8(%rsp)
        movq    %rax, 0xe0(%rsp)
        movq    %rax, 0xe8(%rsp)
        movq    %rax, 0xf0(%rsp)
        movq    $18,  0x110(%rsp)
        movq    $1,  0x118(%rsp)
        jmp     Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_inv_midloop
        Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_inv_loop:
        movq    %r8, %r9
        sarq    $63, %r9
        xorq    %r9, %r8
        subq    %r9, %r8
        movq    %r10, %r11
        sarq    $63, %r11
        xorq    %r11, %r10
        subq    %r11, %r10
        movq    %r12, %r13
        sarq    $63, %r13
        xorq    %r13, %r12
        subq    %r13, %r12
        movq    %r14, %r15
        sarq    $63, %r15
        xorq    %r15, %r14
        subq    %r15, %r14
        movq    %r8, %rax
        andq    %r9, %rax
        movq    %r10, %rdi
        andq    %r11, %rdi
        addq    %rax, %rdi
        movq    %rdi,  0x100(%rsp)
        movq    %r12, %rax
        andq    %r13, %rax
        movq    %r14, %rsi
        andq    %r15, %rsi
        addq    %rax, %rsi
        movq    %rsi,  0x108(%rsp)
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
        shrdq   $59, %rbx, %rdi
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
        shrdq   $59, %rbp, %rsi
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
        shrdq   $59, %rcx, %rbx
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
        shrdq   $59, %rdi, %rbp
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
        shrdq   $59, %rsi, %rcx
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
        shrdq   $59, %rbx, %rdi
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
        shrdq   $59, %rbp, %rsi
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
        shrdq   $59, %rcx, %rbx
        movq    %rbx, 0x58(%rsp)
        xorl    %ebx, %ebx
        movq    0x28(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        movq    0x68(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        shrdq   $59, %rdi, %rbp
        movq    %rbp, 0x20(%rsp)
        xorl    %ebp, %ebp
        movq    0x28(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    0x68(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        shrdq   $59, %rsi, %rcx
        movq    %rcx, 0x60(%rsp)
        movq    0x30(%rsp), %rax
        xorq    %r9, %rax
        movq    0x38(%rsp), %rcx
        xorq    %r9, %rcx
        andq    %r8, %rcx
        negq    %rcx
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0x70(%rsp), %rax
        xorq    %r11, %rax
        movq    0x78(%rsp), %rdx
        xorq    %r11, %rdx
        andq    %r10, %rdx
        subq    %rdx, %rcx
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        shrdq   $59, %rbx, %rdi
        movq    %rdi, 0x28(%rsp)
        shrdq   $59, %rcx, %rbx
        sarq    $59, %rcx
        movq    0x30(%rsp), %rax
        movq    %rbx, 0x30(%rsp)
        movq    0x38(%rsp), %rbx
        movq    %rcx, 0x38(%rsp)
        xorq    %r13, %rax
        xorq    %r13, %rbx
        andq    %r12, %rbx
        negq    %rbx
        mulq    %r12
        addq    %rax, %rbp
        adcq    %rdx, %rbx
        movq    0x70(%rsp), %rax
        xorq    %r15, %rax
        movq    0x78(%rsp), %rdx
        xorq    %r15, %rdx
        andq    %r14, %rdx
        subq    %rdx, %rbx
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rdx, %rbx
        shrdq   $59, %rbp, %rsi
        movq    %rsi, 0x68(%rsp)
        shrdq   $59, %rbx, %rbp
        movq    %rbp, 0x70(%rsp)
        sarq    $59, %rbx
        movq    %rbx, 0x78(%rsp)
        movq     0x100(%rsp), %rbx
        movq     0x108(%rsp), %rbp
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
        xorl    %ebx, %ebx
        movq    0xa8(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        movq    0xe8(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        xorl    %ebp, %ebp
        movq    0xa8(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rcx, 0xa8(%rsp)
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    0xe8(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    %rsi, 0xe8(%rsp)
        movq    0xb0(%rsp), %rax
        xorq    %r9, %rax
        movq    %r9, %rcx
        andq    %r8, %rcx
        negq    %rcx
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0xf0(%rsp), %rax
        xorq    %r11, %rax
        movq    %r11, %rdx
        andq    %r10, %rdx
        subq    %rdx, %rcx
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rcx, %rdx
        movq    0xb0(%rsp), %rax
        movq    %rbx, 0xb0(%rsp)
        movq    %rdx, 0xb8(%rsp)
        xorq    %r13, %rax
        movq    %r13, %rbx
        andq    %r12, %rbx
        negq    %rbx
        mulq    %r12
        addq    %rax, %rbp
        adcq    %rdx, %rbx
        movq    0xf0(%rsp), %rax
        xorq    %r15, %rax
        movq    %r15, %rdx
        andq    %r14, %rdx
        subq    %rdx, %rbx
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rbx, %rdx
        movq    %rbp, 0xf0(%rsp)
        movq    %rdx, 0xf8(%rsp)
        movq    0x88(%rsp), %r8
        movq    0x90(%rsp), %r9
        movq    0x98(%rsp), %r10
        movq    0xa0(%rsp), %r11
        movq    0xa8(%rsp), %r12
        movq    0xb0(%rsp), %r13
        movq    0xb8(%rsp), %r14
        movq    %r14, %rcx
        sarq    $63, %rcx
        movq    0x80(%rsp), %rbx
        movq    %rbx, %rax
        shlq    $32, %rax
        movq    %rbx, %rdx
        shrq    $32, %rdx
        subq    %rax, %r10
        sbbq    %rdx, %r11
        sbbq    $0, %r12
        sbbq    $0, %r13
        sbbq    $0, %r14
        sbbq    $0, %rcx
        addq    %rbx, %r14
        adcq    $0, %rcx
        movq    %rcx, %rdx
        sarq    $63, %rdx
        movq    %rcx, %rax
        shlq    $32, %rax
        addq    %rdx, %rax
        addq    %rcx, %r8
        movq    %r8, 0x80(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x88(%rsp)
        adcq    %rdx, %r10
        movq    %r10, 0x90(%rsp)
        adcq    %rax, %r11
        movq    %r11, 0x98(%rsp)
        adcq    %rdx, %r12
        movq    %r12, 0xa0(%rsp)
        adcq    %rdx, %r13
        movq    %r13, 0xa8(%rsp)
        adcq    %rdx, %r14
        movq    %r14, 0xb0(%rsp)
        movq    0xc8(%rsp), %r8
        movq    0xd0(%rsp), %r9
        movq    0xd8(%rsp), %r10
        movq    0xe0(%rsp), %r11
        movq    0xe8(%rsp), %r12
        movq    0xf0(%rsp), %r13
        movq    0xf8(%rsp), %r14
        movq    %r14, %rcx
        sarq    $63, %rcx
        movq    0xc0(%rsp), %rbx
        movq    %rbx, %rax
        shlq    $32, %rax
        movq    %rbx, %rdx
        shrq    $32, %rdx
        subq    %rax, %r10
        sbbq    %rdx, %r11
        sbbq    $0, %r12
        sbbq    $0, %r13
        sbbq    $0, %r14
        sbbq    $0, %rcx
        addq    %rbx, %r14
        adcq    $0, %rcx
        movq    %rcx, %rdx
        sarq    $63, %rdx
        movq    %rcx, %rax
        shlq    $32, %rax
        addq    %rdx, %rax
        addq    %rcx, %r8
        movq    %r8, 0xc0(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0xc8(%rsp)
        adcq    %rdx, %r10
        movq    %r10, 0xd0(%rsp)
        adcq    %rax, %r11
        movq    %r11, 0xd8(%rsp)
        adcq    %rdx, %r12
        movq    %r12, 0xe0(%rsp)
        adcq    %rdx, %r13
        movq    %r13, 0xe8(%rsp)
        adcq    %rdx, %r14
        movq    %r14, 0xf0(%rsp)
        Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_inv_midloop:
        movq     0x118(%rsp), %rsi
        movq     (%rsp), %rdx
        movq     0x40(%rsp), %rcx
        movq    %rdx, %rbx
        andq    $0xfffff, %rbx
        movabsq $0xfffffe0000000000, %rax
        orq     %rax, %rbx
        andq    $0xfffff, %rcx
        movabsq $0xc000000000000000, %rax
        orq     %rax, %rcx
        movq    $0xfffffffffffffffe, %rax
        xorl    %ebp, %ebp
        movl    $0x2, %edx
        movq    %rbx, %rdi
        movq    %rax, %r8
        testq   %rsi, %rsi
        cmovs   %rbp, %r8
        testq   $0x1, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        sarq    $1, %rcx
        movl    $0x100000, %eax
        leaq    (%rbx,%rax), %rdx
        leaq    (%rcx,%rax), %rdi
        shlq    $0x16, %rdx
        shlq    $0x16, %rdi
        sarq    $0x2b, %rdx
        sarq    $0x2b, %rdi
        movabsq $0x20000100000, %rax
        leaq    (%rbx,%rax), %rbx
        leaq    (%rcx,%rax), %rcx
        sarq    $0x2a, %rbx
        sarq    $0x2a, %rcx
        movq    %rdx, 0x120(%rsp)
        movq    %rbx, 0x128(%rsp)
        movq    %rdi, 0x130(%rsp)
        movq    %rcx, 0x138(%rsp)
        movq     (%rsp), %r12
        imulq   %r12, %rdi
        imulq   %rdx, %r12
        movq     0x40(%rsp), %r13
        imulq   %r13, %rbx
        imulq   %rcx, %r13
        addq    %rbx, %r12
        addq    %rdi, %r13
        sarq    $0x14, %r12
        sarq    $0x14, %r13
        movq    %r12, %rbx
        andq    $0xfffff, %rbx
        movabsq $0xfffffe0000000000, %rax
        orq     %rax, %rbx
        movq    %r13, %rcx
        andq    $0xfffff, %rcx
        movabsq $0xc000000000000000, %rax
        orq     %rax, %rcx
        movq    $0xfffffffffffffffe, %rax
        movl    $0x2, %edx
        movq    %rbx, %rdi
        movq    %rax, %r8
        testq   %rsi, %rsi
        cmovs   %rbp, %r8
        testq   $0x1, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        sarq    $1, %rcx
        movl    $0x100000, %eax
        leaq    (%rbx,%rax), %r8
        leaq    (%rcx,%rax), %r10
        shlq    $0x16, %r8
        shlq    $0x16, %r10
        sarq    $0x2b, %r8
        sarq    $0x2b, %r10
        movabsq $0x20000100000, %rax
        leaq    (%rbx,%rax), %r15
        leaq    (%rcx,%rax), %r11
        sarq    $0x2a, %r15
        sarq    $0x2a, %r11
        movq    %r13, %rbx
        movq    %r12, %rcx
        imulq   %r8, %r12
        imulq   %r15, %rbx
        addq    %rbx, %r12
        imulq   %r11, %r13
        imulq   %r10, %rcx
        addq    %rcx, %r13
        sarq    $0x14, %r12
        sarq    $0x14, %r13
        movq    %r12, %rbx
        andq    $0xfffff, %rbx
        movabsq $0xfffffe0000000000, %rax
        orq     %rax, %rbx
        movq    %r13, %rcx
        andq    $0xfffff, %rcx
        movabsq $0xc000000000000000, %rax
        orq     %rax, %rcx
        movq    0x120(%rsp), %rax
        imulq   %r8, %rax
        movq    0x130(%rsp), %rdx
        imulq   %r15, %rdx
        imulq   0x128(%rsp), %r8
        imulq   0x138(%rsp), %r15
        addq    %r8, %r15
        leaq    (%rax,%rdx), %r9
        movq    0x120(%rsp), %rax
        imulq   %r10, %rax
        movq    0x130(%rsp), %rdx
        imulq   %r11, %rdx
        imulq   0x128(%rsp), %r10
        imulq   0x138(%rsp), %r11
        addq    %r10, %r11
        leaq    (%rax,%rdx), %r13
        movq    $0xfffffffffffffffe, %rax
        movl    $0x2, %edx
        movq    %rbx, %rdi
        movq    %rax, %r8
        testq   %rsi, %rsi
        cmovs   %rbp, %r8
        testq   $0x1, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        sarq    $1, %rcx
        movl    $0x100000, %eax
        leaq    (%rbx,%rax), %r8
        leaq    (%rcx,%rax), %r12
        shlq    $0x15, %r8
        shlq    $0x15, %r12
        sarq    $0x2b, %r8
        sarq    $0x2b, %r12
        movabsq $0x20000100000, %rax
        leaq    (%rbx,%rax), %r10
        leaq    (%rcx,%rax), %r14
        sarq    $0x2b, %r10
        sarq    $0x2b, %r14
        movq    %r9, %rax
        imulq   %r8, %rax
        movq    %r13, %rdx
        imulq   %r10, %rdx
        imulq   %r15, %r8
        imulq   %r11, %r10
        addq    %r8, %r10
        leaq    (%rax,%rdx), %r8
        movq    %r9, %rax
        imulq   %r12, %rax
        movq    %r13, %rdx
        imulq   %r14, %rdx
        imulq   %r15, %r12
        imulq   %r11, %r14
        addq    %r12, %r14
        leaq    (%rax,%rdx), %r12
        movq    %rsi,  0x118(%rsp)
        decq     0x110(%rsp)
        jnz     Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_inv_loop
        movq    (%rsp), %rax
        movq    0x40(%rsp), %rcx
        imulq   %r8, %rax
        imulq   %r10, %rcx
        addq    %rcx, %rax
        sarq    $63, %rax
        movq    %r8, %r9
        sarq    $63, %r9
        xorq    %r9, %r8
        subq    %r9, %r8
        xorq    %rax, %r9
        movq    %r10, %r11
        sarq    $63, %r11
        xorq    %r11, %r10
        subq    %r11, %r10
        xorq    %rax, %r11
        movq    %r12, %r13
        sarq    $63, %r13
        xorq    %r13, %r12
        subq    %r13, %r12
        xorq    %rax, %r13
        movq    %r14, %r15
        sarq    $63, %r15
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
        xorl    %r14d, %r14d
        movq    0xa8(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %r15
        adcq    %rdx, %r14
        movq    0xe8(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %r15
        movq    %r15, 0xa8(%rsp)
        adcq    %rdx, %r14
        movq    0xb0(%rsp), %rax
        xorq    %r9, %rax
        andq    %r8, %r9
        negq    %r9
        mulq    %r8
        addq    %rax, %r14
        adcq    %rdx, %r9
        movq    0xf0(%rsp), %rax
        xorq    %r11, %rax
        movq    %r11, %rdx
        andq    %r10, %rdx
        subq    %rdx, %r9
        mulq    %r10
        addq    %rax, %r14
        movq    %r14, 0xb0(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0xb8(%rsp)
        movq    0x88(%rsp), %r8
        movq    0x90(%rsp), %r9
        movq    0x98(%rsp), %r10
        movq    0xa0(%rsp), %r11
        movq    0xa8(%rsp), %r12
        movq    0xb0(%rsp), %r13
        movq    0xb8(%rsp), %r14
        movq    %r14, %rcx
        sarq    $63, %rcx
        movq    0x80(%rsp), %rbx
        movq    %rbx, %rax
        shlq    $32, %rax
        movq    %rbx, %rdx
        shrq    $32, %rdx
        subq    %rax, %r10
        sbbq    %rdx, %r11
        sbbq    $0, %r12
        sbbq    $0, %r13
        sbbq    $0, %r14
        sbbq    $0, %rcx
        addq    %rbx, %r14
        adcq    $0, %rcx
        movq    %rcx, %rdx
        sarq    $63, %rdx
        movq    %rcx, %rax
        shlq    $32, %rax
        addq    %rdx, %rax
        addq    %rcx, %r8
        movq    %r8, 0x80(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x88(%rsp)
        adcq    %rdx, %r10
        movq    %r10, 0x90(%rsp)
        adcq    %rax, %r11
        movq    %r11, 0x98(%rsp)
        adcq    %rdx, %r12
        movq    %r12, 0xa0(%rsp)
        adcq    %rdx, %r13
        movq    %r13, 0xa8(%rsp)
        adcq    %rdx, %r14
        movq    %r14, 0xb0(%rsp)
        xorl    %ebp, %ebp
        leaq    -1(%rbp), %rax
        movq    $0xfffffffeffffffff, %rbx
        movq    0x80(%rsp), %r8
        subq    %rax, %r8
        movq    0x88(%rsp), %r9
        sbbq    %rax, %r9
        movq    0x90(%rsp), %r10
        sbbq    %rax, %r10
        movq    0x98(%rsp), %r11
        sbbq    %rbx, %r11
        movq    0xa0(%rsp), %r12
        sbbq    %rax, %r12
        movq    0xa8(%rsp), %r13
        sbbq    %rax, %r13
        movq    0xb0(%rsp), %r14
        sbbq    %rax, %r14
        cmovcq  0x80(%rsp), %r8
        cmovcq  0x88(%rsp), %r9
        cmovcq  0x90(%rsp), %r10
        cmovcq  0x98(%rsp), %r11
        cmovcq  0xa0(%rsp), %r12
        cmovcq  0xa8(%rsp), %r13
        cmovcq  0xb0(%rsp), %r14
        movq     0x140(%rsp), %rdi
        movq    %r8, (%rdi)
        movq    %r9, 0x8(%rdi)
        movq    %r10, 0x10(%rdi)
        movq    %r11, 0x18(%rdi)
        movq    %r12, 0x20(%rdi)
        movq    %r13, 0x28(%rdi)
        movq    %r14, 0x30(%rdi)
        CFI_INC_RSP(336)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_inv_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif

// ****************************************************************************
// The precomputed table of B (read-only), 10808 bytes: 64 entries of 168
// bytes, entry i being the affine point (2 * i + 1) * B as (x,y,k) with
// k = d_448 * x * y mod p_448 (7 little-endian words each), then d_448
// itself (7 words).
// ****************************************************************************

#if defined(__ELF__)
.section .rodata
.type S2N_BN_SYMBOL(edwards448_scalarmuldouble_VARIABLE_TIME_alt_table), %object
.size S2N_BN_SYMBOL(edwards448_scalarmuldouble_VARIABLE_TIME_alt_table), 10808
#elif defined(__APPLE__)
.const_data
#endif

        .balign 64
S2N_BN_SYMBOL(edwards448_scalarmuldouble_VARIABLE_TIME_alt_table):

// 1 * B

        .quad   0x2626a82bc70cc05e, 0x433b80e18b00938e, 0x12ae1af72ab66511, 0xea6de324a3d3a464
        .quad   0x9e146570470f1767, 0x221d15a622bf36da, 0x4f1970c66bed0ded, 0x9808795bf230fa14
        .quad   0xfdbd132c4ed7c8ad, 0x3ad3ff1ce67c39c4, 0x87789c1e05a0c2d7, 0x4bea73736ca39840
        .quad   0x8876203756c9c762, 0x693f46716eb6bc24, 0x0e6a7c93790d43b1, 0x4ae485ee44c273b4
        .quad   0x3a6626961292e516, 0x5cb41037f1ce00e8, 0xb86e90478111129e, 0x5b8a5541c3faf4d1
        .quad   0x26afa9e48a9aa167

// 3 * B

        .quad   0x5728173286ff2f8f, 0xe862b769465da857, 0xdaa9cbf7f6271fd6, 0xe2ba077a4a3fcfe8
        .quad   0x32241b8b8cda82c7, 0x55bd64316cb69433, 0x0865886b9108af64, 0xb822ac13588ed6fc
        .quad   0xbffa9a68fed02daf, 0xbb3a331bdb6767f0, 0xfce43c82ec4e1d58, 0x9a4a8d952356c3b9
        .quad   0x06cbda7ad43aa644, 0xe005a8dbd5125cf7, 0x16cd3a416e267a3a, 0x1129884610e5c7d8
        .quad   0x6492407e3e42f403, 0x8379c2b40d31d305, 0xda309ec353acf419, 0x037a60e8dfc2c41b
        .quad   0x4f44d997609bbb10

// 5 * B

        .quad   0xd0a99d1092030034, 0xf07b2d8cefc6f950, 0x8bc0d57a920c3c96, 0x56d761e895881280
        .quad   0x80cbcf728562ada7, 0x2ba7601eedb50def, 0x7a9f9335a48dcb0e, 0x43b4731472f435eb
        .quad   0x58405512881f2254, 0x27d7a4ee59d2b33c, 0xd86551f7b6980171, 0x260ca1823ab18fce
        .quad   0xb9109ce4fd580ade, 0xadfd751a2517edd3, 0xe06c3e8e1f5bb305, 0xc7057034f02b36b2
        .quad   0xf84b332d67133823, 0x542ca4513ae3e790, 0x1a66a8a9dbe6491f, 0xae0cf80dce8e4b25
        .quad   0x67fe268fc13b327a

// 7 * B

        .quad   0xd7df9567ceb5eaf7, 0x6e0b110a6b478ac7, 0xb5a2092d33501470, 0xd568e6840df9c7b0
        .quad   0xf2d8c3719bba4223, 0x467b9a5291b6d78a, 0x079748e5c89bef77, 0x09e20d3fadac377f
        .quad   0xbbb734e866972b5c, 0x2f84c9d8687a3c40, 0xca78f50e7b3946fd, 0x94417e7179d00e40
        .quad   0x7373bcb23583b875, 0x7ddeda3c90fd699c, 0x84fae64438edf0d0, 0x4de825186aa89f80
        .quad   0xf60ee2b4bbc907a5, 0x2338fdd5e1e5f106, 0x5f4bcf6588dae6ce, 0x6abe2815418a340f
        .quad   0x6b8be3ae56f3ca79

// 9 * B

        .quad   0x793d0def76ab686b, 0x89ed1a467ec49f7c, 0x30a0d93e53f4fc89, 0x18ad44ee101e3444
        .quad   0x6cdae1d134a3ae73, 0x8cd7d824ad4daefa, 0xef1650ced584fcaa, 0x8ba74df674f4754f
        .quad   0x1140f52cea8ef3fb, 0x256fbb47c32d4297, 0xba605671391c15da, 0x8c687993b9c165fa
        .quad   0xaf7acbd5a84df251, 0x1560b6298f12ae2d, 0x60b1f14701b36165, 0x6770221c7d6637dd
        .quad   0xc05d3041228a0d3d, 0x09c3da0ee7afa4b2, 0x4ec8dff1a77a3dac, 0xbc126c03f1fe3817
        .quad   0x25e7aaa8ab328ffe

// 11 * B

        .quad   0xb8ef4da0254dc10a, 0x294863118655940d, 0x581dbae20b14982f, 0x104f502967b93775
        .quad   0x0db5122d34422ee7, 0xe56d71a4c6405d44, 0xbf12abbc2408eeb1, 0xab0cc9f86016af01
        .quad   0xfe1288366abf3d8c, 0xd0067485dda13a2e, 0x06d187f7390df605, 0x00ff0c5d20f18f58
        .quad   0x308123e0173328c9, 0x42d35b554bf2fdad, 0x1b3d0b9089f16d84, 0x566d86a8fcd5d663
        .quad   0xa5e30766d095f43e, 0xe8d4c06d6a227455, 0x0112453f9c5be52d, 0x4b8d0c0726d97fba
        .quad   0xbf233049e130fcd3

// 13 * B

        .quad   0x05009135f2ffb1f1, 0xfa5a099fc7e8f9c6, 0x44552bcc67da626b, 0x01b339e1c186d123
        .quad   0x44fc9708c5b52325, 0xbaaec1e928e770a5, 0x0baedd2ef0f50f06, 0xe9535d6d8bf479e5
        .quad   0x9be2156e536e4ec3, 0x9fd7363165741ddb, 0x82e33ddd988af715, 0x4214e6900213d8a7
        .quad   0xd56e0804a2685460, 0xc59b84f0e52a4c34, 0x3c2589550573fa9f, 0x429f0ca8f32a4e2d
        .quad   0x1285b494668cded1, 0xff2c383064da4a88, 0xaf724a1439472f79, 0x3e221cfde20d9ec7
        .quad   0x5a5aa306a43ff3ab

// 15 * B

        .quad   0x27525d45f24729d9, 0x35db5768aba87123, 0x27ef21a25e43b430, 0x1605611215a1ee89
        .quad   0xfbfd508af9a785d2, 0xf721a37ba96945e2, 0x30d6d8c216d8d3b6, 0x4e3065e0852074c3
        .quad   0xf955fa40b4a2a068, 0xf25900851325a763, 0x9f665756d4ef19c9, 0x2223312990799c86
        .quad   0x86c2b28db8027b05, 0xf48fb8f28ade0ac9, 0xea5f3c04dcf5e88e, 0xef1e914d896e4eb0
        .quad   0xf49da06a53e17ac9, 0xb5b564c6fc9849c2, 0x2705f183f3eafc74, 0xc3619c2a76fb4742
        .quad   0x30ffa3268750bb15

// 17 * B

        .quad   0xdc1e461731649b68, 0x935da96e5d65beb9, 0xf3bf2a765ddff481, 0x97c356586cf132c9
        .quad   0x1394696e609f6c5c, 0xfa9249c0d5e499cd, 0x1acd0638845a9599, 0x7f0b065413636087
        .quad   0x1967ea20e78ea17b, 0xc8102820afc5f616, 0x7e32c8fdfd6c8a2d, 0x00400e4a884ef135
        .quad   0xfcaef48cb82f8aa4, 0x7ba7c6db3cd4fad6, 0x2a22e32644f7ab67, 0xd318d46236a6e789
        .quad   0xb6f9a42317a18055, 0x362f5ad42c7e77de, 0xe681980175670503, 0x311f518227bcb084
        .quad   0x8301487e64f36160

// 19 * B

        .quad   0x4df843473d19c7ab, 0x9c2f968e76dc655c, 0x4aa08252c87d9c4b, 0x733c360365f641ae
        .quad   0xffe5810098491a39, 0x920e68bf8ad4a606, 0x691a0c86db788209, 0xfe5205883a4d3ef5
        .quad   0xca66ee839b7acf2e, 0x9fcb914b78e2ac00, 0x9bf6943abe3f071f, 0xe57061b79d61e66c
        .quad   0x1b01b56c06bde9b4, 0x0dfa315df76ae58d, 0x76859854d74126a2, 0xbf6c6ffaac6e5b91
        .quad   0x230bf3cfd26c8d65, 0x503565ddbda60569, 0xb86412da571bb15f, 0xd8fcd1768b5ad3d9
        .quad   0x2b8a6b978e2866c9

// 21 * B

        .quad   0x7e803df65f1fd093, 0xe2951cd6523489b7, 0xb912d12cd2e15c20, 0xf2e886d2cd490be9
        .quad   0x36dfe9d72add9a2f, 0xad5f2298e0c1a3c8, 0xed126e24bcf067fc, 0x081e339533dc81bc
        .quad   0xb252bea4d76ece6a, 0x6daf971d15de3991, 0xf082649374cc5cfe, 0xa4710640495ad343
        .quad   0xf47b9ffcfa4d2d38, 0xef14490418066cf7, 0xb1224ac48e9604d6, 0x111ffa9cd56fefd1
        .quad   0x0f588705068f5acc, 0x72e8f81a1fcfd0f8, 0xe6092bd63a96253f, 0x0fde6afbd73cc078
        .quad   0x3287d217218a519a

// 23 * B

        .quad   0xa34e7f86b9bb55ab, 0xc42c310d7853f496, 0x11d32abd682fc0de, 0x4c5a5ea2bde047a4
        .quad   0x078ba08fa1ea639b, 0x68b2307729f25052, 0x567b5a623d3e28c9, 0xaa171e825977fbf7
        .quad   0xcd690319c70be990, 0x5015e68f65023e12, 0x03568a7c1fb9b19f, 0x30b1f3c5ac0083f6
        .quad   0xb509d3d7a988ba3d, 0x2318b99cd0f6b6e7, 0xd1bc458864775926, 0x6660b8d5aa373c17
        .quad   0x0e09f9642859a365, 0xb69fac692e39e16f, 0xdcea0da5c78be000, 0xc468f21b6ac00d3b
        .quad   0xb2323ae35fe3b8ce

// 25 * B

        .quad   0x0654d3b8793ab2cf, 0x4977366abead2d83, 0xe0072e66e8eb6d7a, 0x5dbc3315a61888ca
        .quad   0x9db163e7f59eeeef, 0x9095959ade9a93f0, 0xaf7f578ce59be0ee, 0x2324bfd8d5ece59e
        .quad   0x92cf8aa698b36895, 0x6ad300a9a65de2de, 0xa09f88caec11dbca, 0x3e3b4d6af7217f3f
        .quad   0x3bfa21d86d2df6c3, 0x1497f835f13f25cd, 0x174d6d5b5d82a175, 0x77bca3df933803b0
        .quad   0x8f10396a7ea028b6, 0x8653933eb85b7355, 0x8bfd43533f5018b6, 0xef245f92f57c513d
        .quad   0x42a88d0089c768e7

// 27 * B

        .quad   0xf6a579568cd03d1d, 0xa19fd717cdae158a, 0x99e99c59eda97389, 0x1dabb591b32c3700
        .quad   0x7d577c2c97a2dba9, 0x23fc2d43fa6d6d69, 0x56ea8a50b382bf54, 0xa54a987bad80c11a
        .quad   0xe559e4cde217d590, 0x3b593c3dd8860f97, 0x35343cb5ff45e254, 0xb997bbfbdd00eb45
        .quad   0xa36b716aea2406b9, 0x247651757a624e4d, 0x816041be82e08b08, 0x8f1ae615965b2741
        .quad   0x66db359030c446c7, 0x32ab792267e3ae51, 0x00f37f1b00ac4f17, 0x743f9391411d638b
        .quad   0x32301a15159b6f7d

// 29 * B

        .quad   0x7332207d03474e0d, 0xeb393ffbf04b41cc, 0x58b4635c4dc45319, 0x1c30c7a7fee29be7
        .quad   0x4e49fe0e53cc8a38, 0xb2e26e35a2de147f, 0x4362f0292f366605, 0x080476d0c8474b85
        .quad   0x4b6a9d8c65fccaf1, 0x38e4b0f58d4041d5, 0x53b44f543ee6862f, 0xfd80fb0db57c7c9d
        .quad   0xd94ba18a8ac836a3, 0xc1b1d568f35c05fc, 0x94ff2fa41b3c9465, 0xe62cba99725e890c
        .quad   0xd67670cfc83ced0e, 0x9f6d60e61b7cd289, 0x230ff6ce11ffed76, 0xd12d87ae9228b628
        .quad   0x6e38f5c3a64bfcbe

// 31 * B

        .quad   0xfb16539fc1bdd30d, 0xaedb1356e538df4a, 0x89396bc0545d85a1, 0xd5660894eb2037a4
        .quad   0x8a9b7d104a897fcb, 0xfa24cc96b98002a5, 0xf6448e35bd894657, 0xc6ee727418805c83
        .quad   0x6b2110fa274992cf, 0xd0800995141939e6, 0x220da22be0ffa44b, 0xff359e6831174332
        .quad   0x7ed73a7d687b4891, 0x2fb4e0751d99cf40, 0x062c5231921b3943, 0x0119d324d5e5e271
        .quad   0x3725a68675389c37, 0xaeed73d3cb2dc461, 0x66b1a0a6a3f8c7ff, 0xf7efe5e0ff1e75f5
        .quad   0x21b7f2716d60384d

// 33 * B

        .quad   0x8528fe9a19fddd5c, 0x2b3297465a7806e5, 0x95afb87664623b1f, 0x211b3e22d0390425
        .quad   0xc2c408d2a72bb046, 0x4e49517df43a9e85, 0xaf43becc7ff79634, 0x46dc0a8bcd4ebc11
        .quad   0x5f9b4fc7aaf16ed1, 0xf3d6dbe6a0b13ff0, 0xdecbb56243576142, 0x9d40f4b1d8981a64
        .quad   0x70deb638afa8eef2, 0xd24e162932cfa4db, 0xa70e472b2067a2cb, 0x763f5c76c001b1c3
        .quad   0x7b1826891df119b1, 0x60be72a10a2b2e62, 0x073c4585725bcfea, 0xb08b8226a6591457
        .quad   0x0ecf376f68de6a21

// 35 * B

        .quad   0x8d0b042893594dbc, 0xd3f6e77c26ebb274, 0x9ccf6521dfad2eaa, 0x3e0a87e1cfd0d30f
        .quad   0x79c2a1d36ef78880, 0x540021df6dde7711, 0x38b1101fe169d9b2, 0x4c3e35031020e6d5
        .quad   0x76fabe9da3e3ad03, 0xe528fdc1b8381320, 0x3ed08943faa7e368, 0x806f928cf3b0a24e
        .quad   0x2ad94c532216530e, 0xceec2542a16f7d82, 0x0e2d68d3bc707c0c, 0x11afee9d60c7584d
        .quad   0x045d7b6dc970878c, 0x7efe1f61b3b5bf0f, 0xee78d1d08021c32c, 0x120ffae6a0ac681e
        .quad   0x89bb1891d9125cf8

// 37 * B

        .quad   0x76a5f90cb22fe0e3, 0xd3a0d7745d47cbcc, 0x0e4964632c369e3c, 0x878cedf062a3d19b
        .quad   0xc428e89e372be16a, 0xa4386f5ba770fb9f, 0x8e29fa077d892f3e, 0x1173f37081796a3f
        .quad   0x2029bc891f73265b, 0xb5c09995f99c0906, 0xdbf07d3c2f0f8ac2, 0x0dcced00c2d2e662
        .quad   0xc9877329acd1b2fe, 0x25745a1868751e61, 0xa014e6baf1205ede, 0xed1e5f1841eb17c5
        .quad   0x855b86487f0aba3f, 0x2fea923b6f6f722f, 0x83c68f87c631598b, 0x19a4b87ece09db23
        .quad   0xe4a4e1a9712bf87f

// 39 * B

        .quad   0xebdbd3f50e6d5715, 0xaab606f28cefd63b, 0x22396826c18cafea, 0xfcb3db7125095d89
        .quad   0x77bd49b672b0663a, 0x8f32ca7bfbfb5847, 0x345d827608a6f7df, 0x19bc8f551eaa2d6f
        .quad   0xaa4cd87733f9f975, 0x56aed449796e72d5, 0xc58fbc88ca71088b, 0x809d88c39bdb2559
        .quad   0x82238655c42515c2, 0x03a7ddd0efea597d, 0x947ef254047f30b0, 0xc93e43d2dfe3d09a
        .quad   0x767197d451f2bb72, 0x429370a2e960c6d4, 0x98db8ad8e18d2b9e, 0x13aea99b6814566a
        .quad   0xc82559816d8c6aef

// 41 * B

        .quad   0x0fb4b57d8534b2dc, 0x339ce1ed5cda4a10, 0x25cabf31113bb3e5, 0x3d90dd61164cf573
        .quad   0x6e8433c1d9cb03b3, 0xea17315d2171418d, 0xf58639927b199d87, 0x92983df6472fe75f
        .quad   0x1194d74d3b3143c7, 0xe998ab0515ff15ac, 0x0274523ac81fd36b, 0xb56ee878b5394ce3
        .quad   0x95c78c079ba06f2d, 0xf4d9b63d883a8b70, 0x0e08390435511afe, 0x0606e8b09a9d0ee4
        .quad   0xae2c04ad12228996, 0xde8946c9fdaa3473, 0xcae89b2ef8966035, 0x27ecb285fe944ca6
        .quad   0x1e328769fe63bf08

// 43 * B

        .quad   0x062ce1ceec68b381, 0x8e1b2bbc4dd7ed6a, 0xb49dbecb1fa4f509, 0x321635e2e3efa096
        .quad   0xa7f5482b24b26f08, 0x09b7c43d8adf874a, 0x82cec9e535be318e, 0x9f89867c5762ef27
        .quad   0x505745308341da8d, 0xbbfee7c134a3256b, 0x3fb87aede7ffcc79, 0xc810a8670a9ead53
        .quad   0x47c9578c2f92609b, 0x610106c3a23b2f6d, 0x0906afe833f5aad1, 0x3f26f5ca87bbd687
        .quad   0x8e6636450b66dda2, 0x12a37e6e8dc89eb7, 0x96b4ac01b7f2887d, 0x67879395d00dd309
        .quad   0x2160332bc8155427

// 45 * B

        .quad   0xb60fb2915a8f9b51, 0x1ab957246409bbc1, 0x0bb783248692879b, 0xcfc00cf5b6e0e7e1
        .quad   0x16d661df9033d08d, 0xaca489867cddf862, 0x4493669d99130742, 0x17290cee1d3883e5
        .quad   0x97770d10fd9081ba, 0x6177167487304560, 0x6ef0b9eed86e08c4, 0x97e8778124a751fe
        .quad   0x35ac2a5edc1c39f2, 0x3835340df3953ce3, 0x7141e35e1dcae6c5, 0x614a0e3de2055b0c
        .quad   0x7c60ffb52bdb5270, 0x192c8709a21de8b2, 0x680d7641ddad06ae, 0xc4ad3427e3712468
        .quad   0xec9c72f124bc058a

// 47 * B

        .quad   0xd49723e5612fb476, 0x81aaa318339953e8, 0x9f50ea99e1cfba30, 0x5ca03062d73d4255
        .quad   0xa3cf8dd1a52233db, 0xb95897477ab5dd22, 0x8d8ee4d57309399f, 0x1c3bd8cc78e124e7
        .quad   0x89e7c354b8be52e9, 0x3415aee817bde219, 0x01e858ef45ae8752, 0x74d91de47786796c
        .quad   0xfcb34b71ca3bb52b, 0xff919b179ac5af36, 0x79b62fc27a368fd1, 0x4b630a95b8c4af69
        .quad   0xa513538f4dcd6bdf, 0x3bf1e755381305f6, 0xefe7b5450417e1e0, 0x3a0bb7dd7f6c8deb
        .quad   0x4634c16a924b4775

// 49 * B

        .quad   0x60988777c589f23f, 0x1bc37e03ebb38e5f, 0xa5b151a8395343ef, 0x506a8be105927a20
        .quad   0xf830ff621f6674c1, 0xc8c98017ce5c22a0, 0x7e67d43be1f8b8dc, 0xa547f225e6a75022
        .quad   0x8acf0e24bfcdd139, 0x505c525240cc4946, 0xd1f01a3f150e1112, 0x9331c59f67040a3c
        .quad   0xa1f6232c28dc88f9, 0xddd051d9bd21e738, 0x92809ce9974609b2, 0xf3debde30e4c1200
        .quad   0x10b7075c1792921a, 0x9644b2b1a4a1ead8, 0xe010a31205e7bad2, 0xd62ac74bda4434bf
        .quad   0xc6434ea01912a4d5

// 51 * B

        .quad   0x519450cf29ad359b, 0xe17e2ddb90aa9b0d, 0x00a82df02751201a, 0x0acc3ab37193dfeb
        .quad   0x4718e5ecfb17e7bc, 0xc3515b8270d1ee5d, 0x0de63ae99bd14e27, 0xd74a598f28249e44
        .quad   0x296f49d7ebdaf223, 0xad3c1d2ab103069d, 0x9516e3f28320e007, 0x5c3a61ea38718354
        .quad   0x3e1dafd9c25716e5, 0xb2f724bcc555a2c5, 0x33152f0bba6f2261, 0x29a7e93914ffeeac
        .quad   0xdc2ed2e366f2f0d2, 0x7d49489faad26e14, 0x3976cfbfd044309e, 0x7e148ff6ce5a335c
        .quad   0xcc4c5945c05b5bf6

// 53 * B

        .quad   0xe20c71e4c119cafe, 0x64f6e3124c0967c7, 0xeb0a923c3c4ead7a, 0x4dea0340a762eadb
        .quad   0x73053626ec53a7b0, 0x1020263a7599610c, 0x347f4a6f21338d56, 0xa80cde258e05fe41
        .quad   0x37def39fcfe4573f, 0xfabdc78d99e1b21d, 0xe510f5fea5324747, 0xa8d639e2047a86be
        .quad   0x46fa75b59d4f7c69, 0x2d7eca208b38defc, 0xfe2cf1d74e03e300, 0x5ef0ab5bcbc5bf50
        .quad   0x559098da5e86c6d7, 0x4b91fb51a8e63cbe, 0x802f7729e239778e, 0x65dbf0b6198cf0f5
        .quad   0x6f5ed2970dc3dcd0

// 55 * B

        .quad   0xe8f09d3f9778807a, 0xe65e3c6fa9c7dd55, 0xfd032efaf6594671, 0x212bef7c5462bd46
        .quad   0x7305f14acc2ba7d8, 0x7214106d1812c59b, 0xccba96bd1ba70e58, 0x3ca761542aed44ea
        .quad   0x732e39463b24bef7, 0xb19f309991265ea5, 0x68dd0a2d5325946d, 0x19db0c5995b8a361
        .quad   0xdb6e99820e6591f5, 0x2d6c8245ade62153, 0xa01296e126ca13ad, 0x175c0e3bd8214df1
        .quad   0xe990fe4bbb12e863, 0x7e9e4b77006089e7, 0x3d87789c6963c0d2, 0x36a6696991bf83e2
        .quad   0x8d00094ff9d0d432

// 57 * B

        .quad   0x774eb9ed57f228ac, 0xba511b715a16330d, 0x2513d9e65c6d512d, 0xaf19ae56ed2975ca
        .quad   0x22086d15ebaabad5, 0xe60e9e6bd689db99, 0x32c9dc27c15e6dbb, 0x53d9d801a15f74ac
        .quad   0x244f5f5c914a207d, 0x21511dd59fae8a61, 0xba3346d63ac755ff, 0x3941b5590a8c5717
        .quad   0xb836528b5c46f32d, 0xa46ff5121b4be328, 0xa3a0768e9002fe73, 0x63b2eb6d5c6d7ed4
        .quad   0x471a8b2b8599fe53, 0x7a4b02195299a3a3, 0x9e7a3255e83dda2a, 0x2b7cccdcc749c2f6
        .quad   0x603d342bbd6e48e0

// 59 * B

        .quad   0x05d503ec291a6344, 0xd5df1d7a800adc54, 0xba9ed9e76a71296f, 0xad4b236a4125f3fe
        .quad   0x82265857fc445b1e, 0x5f4b0b42e30f52dd, 0x823d8b938cdb1788, 0x75585b31cf15fc92
        .quad   0x643f58c4c3e8e2ff, 0xa83c839513e1952e, 0x501effe1d1c810be, 0xcb1084a2580440d9
        .quad   0xf1171d2db8f0cc0d, 0xe4776d9572e6890a, 0x747bc507cc21cc80, 0x83fa3ba5ca126643
        .quad   0x3fcf7f2e7637246b, 0x08db1a8a26decdf3, 0x633281a99388df20, 0xcae9ab892a0d9fff
        .quad   0x0a0192bb59f0e701

// 61 * B

        .quad   0x123d7c2fa081f089, 0xb3e877f9758e3505, 0x75b61a66f11142f1, 0xa24bf948c522f2eb
        .quad   0xdc193b4483ba4324, 0xcdf0697a95301d7b, 0x53e5b08548db2ddd, 0xcdc4db59da1e20c8
        .quad   0x9c3be5fbf1c92baa, 0x97a2cd087365edf4, 0x8bfeac9463abfb3f, 0xca7325fec753fca7
        .quad   0x4ebc893ba9931e22, 0x9184a24f36231ed4, 0x9305dc9eecc11fa6, 0x8118f2535d107ab9
        .quad   0x07aabc834663b925, 0xd2cf5a8eb3e78b62, 0x10b66696ef252b01, 0x91ebfdac226c74b6
        .quad   0x0c0fc9c70af10b08

// 63 * B

        .quad   0x69f0980efb11b585, 0x5a474ae326bbe3da, 0x805e54ebdf13c138, 0x7a1316d82f0fc0c1
        .quad   0x9268830e5decbb2a, 0xc8c7474190cf7888, 0xed2b6bcd3363d8c5, 0x153d9b2a7a5e38da
        .quad   0x6b5e4ff4c8e952b9, 0xc8cf8e75e15c4561, 0x471d43747fd8157b, 0xa777924db78e560d
        .quad   0x90ab6aff28bc37c2, 0x900bd03032885ed2, 0xd78c4a73eea4d518, 0xffe2295782c2d7dc
        .quad   0x3084220b6f167f2f, 0xafcff0bfc5d56694, 0x5c6aaf44087e88b9, 0x8ca5df2dc5460fdc
        .quad   0x031793cc4da5aaab

// 65 * B

        .quad   0x836681304e0f877c, 0x41638f642a40c5a6, 0xc057a4f84b986217, 0xbf7f0cd2857ce553
        .quad   0x76badfd228486317, 0x3e05550bc5b9064e, 0x070e516db865d5d0, 0xb6ecac9e9dce9430
        .quad   0x03796cac5a65f714, 0x29717a030eeff254, 0x9e50035acd2e9ae7, 0x86e597a5ff057b97
        .quad   0xfb5b8b700e6b80c5, 0x24dea7b750576716, 0x7ea82c8c57f74188, 0x3f5a3ac2309ef562
        .quad   0x3c2d5a3ce6f12301, 0xe4e045c817510f02, 0xcd0934e17392d638, 0xa291af1f525896b6
        .quad   0x4b338092d057d7b2

// 67 * B

        .quad   0x86ce559b74122c0c, 0x4c1db2be61f88191, 0x53327ce430cfcea8, 0x60eb49c1ffcb7927
        .quad   0x481de897eb736ced, 0x6b4cd8269f92b4ce, 0xc191d7b40f967d7f, 0x302fb860672ae047
        .quad   0xe6123381cc08a5ca, 0x8be4b89371a65840, 0x1a89dc96ae62baea, 0xdeb680fd306c641a
        .quad   0x06ddb55c27655406, 0xd2d4fbb0d4fa7002, 0x3f89a0bef5dfb2da, 0xbf01e93fe2c7cf04
        .quad   0x8294713f1a5019f4, 0x555db6bfd903a55b, 0x53c7d53104cf0ef7, 0x42a588e741913605
        .quad   0x3331bfa0510e0266

// 69 * B

        .quad   0x2c9f9516043b4f65, 0x2156656195f6a69f, 0xe128015a4ceb0f15, 0x642c26d5b67d3561
        .quad   0x736bef0188f2f353, 0xcfe16aeec573052c, 0xd23682d87ac140ff, 0x8dc16cf125fda87c
        .quad   0x82a788047f8c0aaa, 0x65fb118a8deb7fe9, 0xc2900c3de474024f, 0xff5990cceb4ced71
        .quad   0x2371390bbad430d7, 0x71e089b07422a845, 0xfb6fe01b53ba4532, 0x79f55fbb7ae3187c
        .quad   0x60cdc505263e7d0d, 0x1a38cdc0be81e0ab, 0xb710f1390678ae93, 0x47752e3fecbf0053
        .quad   0xde38a78e1712969e

// 71 * B

        .quad   0xe5c616c53750299a, 0x02d12073b74574a0, 0xcfcdd9729cf947d6, 0x5989e04502d27b7f
        .quad   0x9e3f29bb6c710b61, 0xb790993555598c83, 0xe63d719af54dc6e0, 0x1364125f7ab21db4
        .quad   0xcc29370f68d7ce1f, 0x83f69d789da5b037, 0x11d1d6812668b25a, 0xe22956d52e4c5e7d
        .quad   0x5b96d7cb2d57c0a4, 0x9a48d8df55990a1b, 0x80c4948d790df465, 0x9a686789abf2700e
        .quad   0x126d5a7f942272c8, 0x03f70a6d5334a9d1, 0xe8fcc9aba5c874e4, 0xa2094723dac14031
        .quad   0x4714a08154d256f4

// 73 * B

        .quad   0xcfd775774657ee3e, 0xbed7232beb255d23, 0x5ca5c2ec092d6cf6, 0xcbad70c1c474effe
        .quad   0x798972e46aace594, 0xc73769ee4928e86d, 0x5c9f800b5247e8fc, 0xf305b015b136c04a
        .quad   0xfd2722f8fb36fa62, 0x96262328b1da1946, 0x6b0ffff393a4b450, 0x5923a9ad9de9b3c7
        .quad   0x384ae10703e88ae5, 0x99794784b5f1b0fb, 0xfd06e716e562f1f3, 0x275e92b1725fa21b
        .quad   0x222fd4f7ff540c97, 0x459284672a37f996, 0x9267cbb5d1331b0b, 0xbf6671a8008d33af
        .quad   0x67d45c6008383b58

// 75 * B

        .quad   0xc6d33463086d0d8b, 0xef23690abf3d6673, 0x669f3c2c4a98de55, 0x3c075a86f844719d
        .quad   0x53c0d9d0124dbd94, 0x74e83ec096545f56, 0x360f60bbd9b497cb, 0x602637565a46fbe3
        .quad   0xf56a2d4bf154d195, 0x3c8a7b923dd38d78, 0x71156e2be2abb58b, 0x223508c70fabea28
        .quad   0x27a4bd59e2b8b8d9, 0x54b377248e82da3c, 0x2308c5d42459b2fb, 0xf3ce5cc40ad9075b
        .quad   0x9cd78584ddea6de6, 0x91b59b5213a1b098, 0x04034f03ac0ea516, 0x2ab12bff7a4560d4
        .quad   0x4eb873762b20d921

// 77 * B

        .quad   0xbc5c5312d19e2875, 0xc51076cb68f366d6, 0x0f54e7b4fc6a6dbe, 0xa4d08b86336ab3c3
        .quad   0xcbb33a62066f01e5, 0x8c1352e51fef1856, 0x79f17490370d8b67, 0x185715eef8028327
        .quad   0x22cf0ea9e5fc5851, 0x267245989d247fb7, 0xd43fa7f523d49627, 0x6ded534651ab33fe
        .quad   0xe0bb5e4cd7e76b1b, 0xaadf4211c633c10b, 0xd21b060d9d46387c, 0xe82577e9c40ac5aa
        .quad   0xc350b1760f30c7f0, 0xe72067dcb9529a2c, 0xcc7e160d351a2432, 0x8e7848a936f0ed00
        .quad   0x0ff40d03800f6b00

// 79 * B

        .quad   0x4d9c2089e2fa59aa, 0xeb89c98dfab39f35, 0x00908a704db3985e, 0xfa3cb2d0eafe2aa9
        .quad   0x7ff223ef16df675b, 0x7e7611120b2fdb19, 0x4326ae2a761611a7, 0x98c124d4b35e1ab4
        .quad   0xb464b1f1161a3ccc, 0xffd801f8cac6f4cb, 0x82e9b1868a96af99, 0xef4928e1ef771dda
        .quad   0xfcf7bfd3d91da97c, 0xa0029c47a770c9d8, 0x46145824d1c71f7a, 0x7c6d168a634958c1
        .quad   0x1ece6d754025bd83, 0x5ca1c4c4f0a0aafa, 0xd0641e8fb708db4a, 0xaff9757840c3d9e6
        .quad   0x299840c2df93d980

// 81 * B

        .quad   0xd72f1e8e94d48693, 0xe831a789adb8d047, 0xab3f3d84c7483b81, 0x8be29485b781f792
        .quad   0x50361b3c6b69e0e6, 0x9ee97056543fc93d, 0xb79fb3c37b78b034, 0x1077d74d5735cdf3
        .quad   0x0bf8c7d993ef2eeb, 0x8ba6c2aa4f98e57c, 0x8bdad3f9625f2c0f, 0x6239d08b4a245898
        .quad   0x098280b0c6c7663c, 0x1866bc1fd42c48e8, 0xe57c0c0c789ae272, 0xe8a3e06fba63577f
        .quad   0xd73b83e31d3c4b97, 0x316a2d4a31b2581a, 0xb6e039bd94d7a37d, 0x81dec1ea5ee1a09f
        .quad   0x506a3596c82bb95c

// 83 * B

        .quad   0xe19bb50e01bd5046, 0x5d2d69d351550375, 0x790deb19893a4d05, 0xf6af792aa22707a0
        .quad   0x6a020e482ef2f16d, 0x6721c4a30d65e449, 0x470259de2232e714, 0xc41dd0417e18fe11
        .quad   0x0a570e5e69e846ad, 0x5ee49d088dff7213, 0x233f19416d54c011, 0xd8c23dc4fea50cd9
        .quad   0xa464ad1ca351d0f1, 0xf3414488cd1d545a, 0x369ec2356dfc1b84, 0xd2f9c71cb58d4f92
        .quad   0x4f0b8b8059a6c62c, 0xcb0a713bb4afc1db, 0x28c5d47118912ff8, 0x356550836c055a3e
        .quad   0x4f9b9afc452ce250

// 85 * B

        .quad   0x69c593429384f445, 0xd89360751f4231d7, 0x40d7d1420c4e4f93, 0xbac75b0dcf002e07
        .quad   0x565cd970dd78a7b6, 0x6bdb13119dbd1a7d, 0x1469cc1b680f48db, 0x58d6374e75570809
        .quad   0xce31a0fdc73a54a8, 0xc0b5a6f05dff8c60, 0xc0e110b3f157b407, 0xa6ca75dacf86fee4
        .quad   0x6a087a6c23a3a181, 0x7510947622d83a0f, 0x8f717d92e40385e3, 0x1bd250198da2e0f7
        .quad   0xfe375e7c3fa1a868, 0x6aa45c8b000f83e4, 0xb7c8187907401221, 0xbe20c0dff8b5516c
        .quad   0xd8d285f4beae60e5

// 87 * B

        .quad   0x58ae1d6244b3a2d5, 0xb076dbe0d1e2c829, 0x268301d7c1d4ca99, 0xa08e766357ecc66c
        .quad   0x669b7aa13e941f0b, 0x8a431612edc51b6c, 0x6db8c77d052c83e3, 0x28e307e80cbc36fe
        .quad   0x150c2180d6489690, 0xe8d96fc3ae7a03e8, 0xbf1535bd3ab22737, 0x758585b00fc33d90
        .quad   0x95ec85ed87e8fbd6, 0xd487aece417c96d0, 0xef050a0cf9f0a162, 0x3a5c15f56c1a3318
        .quad   0x175039f83840a914, 0x48b2d32f6aaf9199, 0x63c341521c1e257b, 0x856bdf6cb7d7c23f
        .quad   0x301bafa0ce412bff

// 89 * B

        .quad   0xda94f7ae8a541597, 0x123ee3aabbcbf48f, 0x2b632e57c89070ec, 0x1d41bc97e4e4ba8c
        .quad   0xb07747425a1d3f7b, 0x4d87b675fe0a6a24, 0x3405f5cfcbf90058, 0xaa36c4adcc5247c8
        .quad   0x0de6224e9393264b, 0xbfd91d23fef83f1c, 0x885a99428bbc0fa2, 0x74c69b259392eac9
        .quad   0x961356d5d6ae96aa, 0xa7457a8a576fa11f, 0x0c065649eac05e78, 0x10db8e83455d80d6
        .quad   0x783d353e5a4d87b5, 0xd6f24399dbc2bf13, 0x4b1e17caeca71d61, 0x54632cadbed280b1
        .quad   0xbdf7b61c4ed6303b

// 91 * B

        .quad   0x4492eb24db4f03e5, 0xd9bb5784e03da73b, 0x935a330330072549, 0x9dd0c38f5cafce61
        .quad   0x08f74ac5a895d2b6, 0x4bee541ef22ee5f1, 0xf5e810a1a56c3387, 0xd5c2a434fe4c6a60
        .quad   0x5bff32617f81715c, 0xe7d2da5e11d8d27d, 0x98e5850f90182e0f, 0x83912768ae0614ff
        .quad   0xd6ec37e74c1abe57, 0x4112395601826cac, 0xce798d0358763a38, 0xa669f109f9de03b6
        .quad   0x0dbd0d988173c776, 0x71c508c89944c7f4, 0xb30a69f1c6384baf, 0x78363fdbd96bb24f
        .quad   0xb0b33d6d637c2857

// 93 * B

        .quad   0x65b9750de06d9aab, 0xf968338510e6033b, 0x12a98d6095748d12, 0x2eac456c9eca01f8
        .quad   0xce49cf8ba85a79cd, 0x67c9414bc6576db5, 0x8f43ef762b88027d, 0x5c4d6c9f1affddbd
        .quad   0xdfc6f440a7ffb7d3, 0x16c4f4ec88309e9d, 0x7037cf6ce7a40fa5, 0x832b1b6dbdb392d4
        .quad   0x1beb50d3f1b71a3b, 0x6eea1bcec35b7aa7, 0x5f17de906e605248, 0xcd848fd935269e18
        .quad   0xe5984d1ce011c7fa, 0x6b317df567c0504f, 0xe16005ffdedfda52, 0xb660f9a57de3c981
        .quad   0xaa78737c6439722c

// 95 * B

        .quad   0x929dd8091bd29ff0, 0xcccf1becaded7ee8, 0x4d9ad70386dd012e, 0xe34364b841c6cba8
        .quad   0x1711df12f905793d, 0x6bd1541dbbfe6547, 0x15e498209401873e, 0x3d9ee465730d439d
        .quad   0xf6e5f969473ac748, 0x83766ca09fdcf813, 0xd8d7be2d820a7447, 0x7ea5e98b50db20c5
        .quad   0x913576ff2451eae8, 0x20e60fc1e52a9107, 0x8fd75def4fd5a4ce, 0x205d707a2ff5ca78
        .quad   0x242de7107ecb4449, 0x64222028ca93df68, 0xe11f7c2ed184e6f1, 0x3c0238a2a67c1d1a
        .quad   0x7d0880c7776375f8

// 97 * B

        .quad   0x8cf308a49e5214ac, 0x241447d038b822f9, 0x8170d99813cd3e8f, 0xa17ab6a3931945d1
        .quad   0xfa4a5d28928173df, 0x927eb37b15b29ae9, 0xc67c92b306e0e56a, 0xa9b7afe65e2e3b73
        .quad   0x7e31e97b08f0d492, 0xafe2d8b27369859d, 0xe723d09fdb8302f5, 0x615d8db9ac1ab6b4
        .quad   0x2f767652641a9d42, 0xd028f8f426a4970c, 0x147a25559edcbe85, 0x57fa8148b4572efa
        .quad   0xe8ce62e2d067aa4b, 0x03ff4741e2c1520f, 0xe87b1f1dbd266168, 0x561f36660e9c4bc6
        .quad   0xd984e51ad392d419

// 99 * B

        .quad   0x0c79cabc1ae6b874, 0xb8388ef558ac975e, 0x7a17c83a8d065eb4, 0x780a95c0fb7217bf
        .quad   0xa96aca2aa954b5db, 0x3d0739e723474eed, 0xb7bcdd9da33588e5, 0x3ce607684cebbfb9
        .quad   0x12335fbc1b2c66e2, 0x62c8c9205e6bcb21, 0x5b8c068ddf4bbce5, 0xa689d9b7a9158e87
        .quad   0xb05267a6c6927db2, 0xdab503ac967fcd89, 0xf50fb7276debe181, 0x572cfab6dee1f732
        .quad   0x7cd62af191c9346d, 0x82c29370700eba98, 0xad5eae81c2856286, 0x9fcff09094a41287
        .quad   0x616685cfd783f0b0

// 101 * B

        .quad   0x59d380f74665fe71, 0xd3a4aff69cc17e33, 0xbd91616120d28e1c, 0xa1024d2180a8e12b
        .quad   0xf12c6368627cfacd, 0x9373ee4e636b1268, 0xa220833de5595ab5, 0x1798a22c55c467fe
        .quad   0xb38c39168578d20a, 0x231119f3664e8d60, 0xca9b8fc1654610fc, 0xe53adb8e87c3eb10
        .quad   0x63a157f7c75e4923, 0x54dd51269ae8214e, 0x7b7570825d3c1811, 0x13f811771e2f7413
        .quad   0x6ec92659b3808180, 0xe0cece0680de37c5, 0x8b309ac950fbb23a, 0x851140bd3b8902c3
        .quad   0xc2e205a00e423973

// 103 * B

        .quad   0x10ba77b5eb515eec, 0x474196f508a100ec, 0x7d00f437c34ea470, 0x453753ad3fc1ff46
        .quad   0x5786dda427d94280, 0x8bb2630eff34ae0d, 0xec47a1c3617e3781, 0x71b55bcda6015aff
        .quad   0x06cb269eb478e905, 0xfeb89e56f8dece67, 0x2f69a30c65e118cf, 0x161723d52597c628
        .quad   0x4bd11d1bbbf02282, 0x7938029001add7b2, 0xd37a7bdf5ffe6b02, 0xe61b0b51092daf2e
        .quad   0x3de67aada4990bbc, 0x7b1c7489425ce295, 0x49e228e06fe19846, 0xf071f4edcf38f5c8
        .quad   0x50070b0e1c99a6d2

// 105 * B

        .quad   0xa0a1aa34e1270bef, 0x6b1b2a7cb1919983, 0xd32d1cd66d985069, 0x49a25d4e6b8e6036
        .quad   0xa41c7c952317cbd0, 0x2265806bf393792b, 0x6eb4968d1d355347, 0x74def2641fa38136
        .quad   0x26c1db9535ab57a3, 0x7f46d2b17323761c, 0x2de3c9c42180e262, 0x3650c814ecba2f9e
        .quad   0x9c4ac295df159285, 0x207d534e09dfdb98, 0x748dc8e4e15f5623, 0xd83a41bf43aa985b
        .quad   0x4317709e60398827, 0x70ba7221cca8bf59, 0x4eaf3b8445176007, 0xecd77b9d383a83e4
        .quad   0xa1781e9fdbd58b02

// 107 * B

        .quad   0x8bd88a25bbde4e50, 0x127e58d423b20974, 0x29f75a7abe394c4d, 0x936020ff2475c44a
        .quad   0x6a2a340fcf453a46, 0x47c4649ce09ab10d, 0xfc783d8d208f8a30, 0x47a0ca9125164b10
        .quad   0xc0035c6809c10e6b, 0x6256b86f48c8db4a, 0xcf5cf2ad46279006, 0x82a1b05a0914c9b9
        .quad   0x000b90bdf59bf0c8, 0x56c6ed659a9c19ef, 0x6574982b1ec9bf83, 0xebed283c1be5a240
        .quad   0x85d10a50526c18ac, 0x2440a3f010a081dd, 0x48fa7b65ba275b8d, 0x8fc300b99dac03bb
        .quad   0x2fc1f932117a50fd

// 109 * B

        .quad   0x1de67263a4765873, 0x0a91172f2b8c35e1, 0xe639b4e61075ef86, 0xcaa41134ecf8ce86
        .quad   0x3137352a84111fbe, 0xd7eee40e182c07f8, 0xf883482ac563ea4e, 0x4a95230e086eb954
        .quad   0xa175915fa10e1d20, 0x85df121a04a4dd9b, 0x89cfad337f954a4a, 0xa57290f3e4c1e2cc
        .quad   0xcf7bc9ef4e50221e, 0xa87d7f4916ab92d8, 0x4a635434a6458975, 0x6d5781bc18c1bd24
        .quad   0x57c8491993d78b7d, 0x394f6c1fb2d4cd4b, 0x2156e58cd71a2574, 0xd5813248f929b446
        .quad   0xc1be70108e060eea

// 111 * B

        .quad   0xe2215a51212406d6, 0x7386a3da2cf1e589, 0x8d4fb86d308a7d3b, 0xf8a95c8e11f96620
        .quad   0x41b1759e997a9519, 0xa9377f616433f9fb, 0x546cff0fe3d4b8e5, 0xbb78ca0b26b07310
        .quad   0x1bd2d977224ebb09, 0x63cabeeaebe5a92a, 0x4d1043977fbcf178, 0x4f711ae70f1b4bd3
        .quad   0xf7198d12aae0253f, 0x3949ddbd6332f123, 0x8980e0785894c821, 0x29032cf3d4748f0f
        .quad   0xf85bae29eca7f0ed, 0x51102bfb82becd70, 0xeeeef02b65e984bb, 0x0a4d2db4e22d2ee1
        .quad   0x716608e8039b4143

// 113 * B

        .quad   0xb56c22103b86fe4f, 0xe6f23fd8652a0330, 0xc8754ff5e6412000, 0x56c88fd479a3865b
        .quad   0xe42df2d70f561bac, 0x12af7d22a7f6968e, 0x19847d2942d721a4, 0x9153a0fc3555e8c4
        .quad   0xa45377a6f7ef3f72, 0xdb6558b9c4e1602d, 0x90e378fef3972501, 0x2b8c72e3f923deff
        .quad   0x2d2cf41e759dffdf, 0x544140a0064ada43, 0xa4ef4d6fd25f19bc, 0x29fa0197992eddfa
        .quad   0xcd9d37c681ce389b, 0xc7e276b9ce5e7e8a, 0x3cf549a9bb2c77ef, 0x0655c71b2781f4a7
        .quad   0x4e9a12a82190a3e8

// 115 * B

        .quad   0x1b230fcc47873f46, 0x2edc1e3c6239a8a3, 0x473c8be993f286d3, 0xaba21993d4f4e8ae
        .quad   0xf43b4ff3707599a7, 0x8fe1e60395ed7d84, 0x2d544e45846238b5, 0x8fc2e64d32d671b2
        .quad   0x0f564f266c032c92, 0x2733ff9958e80569, 0xa2d5ef96e7a379dc, 0xb47415002343c1c9
        .quad   0x05d4ecc3731ff4e2, 0x9b7fabf1d607516d, 0xa847d5b4c2333eb5, 0x422431eb4561f56e
        .quad   0x9fb89d5d93cde2b8, 0xf6ccd8cfdece148f, 0xcd552ff78e3cdaf2, 0xb5773e2113a5195a
        .quad   0x2fd9d47ef75f6180

// 117 * B

        .quad   0x00a660764c696bfb, 0x1fa368a3625617a3, 0x6a43790c9e9ec497, 0xfc7d84d6ce04352d
        .quad   0xed48d770ef79611a, 0x83de3dbb512c7e37, 0xf3fc797e5f0f391d, 0x917b5d7595360f88
        .quad   0x1b54671af314b949, 0xeb8116aa4933cbde, 0xc3bd219c638dfb52, 0xd2f52442608d3e8a
        .quad   0x726a75ae421882cd, 0xea274306424a77ea, 0xdab548c9c04c0fe1, 0x013a8be67ff741d1
        .quad   0x1d1818a363ed3300, 0xc740a941abb21a35, 0x9e8e727db4ef6a79, 0x89f52b87601005fb
        .quad   0x980c004d57c89b06

// 119 * B

        .quad   0x8d5083aa99fd35ce, 0x7ddb42d5adf09730, 0xa32e49dc7e863b90, 0x5684a6c0790457cf
        .quad   0x85c6bdfb94653b3b, 0x3025dcd9c171b02a, 0x3c0ab77e4e17cb92, 0xe49a8a7b1b92364c
        .quad   0xb325f1abd9729636, 0x55bf062cbb0c1097, 0xddba115792e1c3f4, 0xd059471e99ebecc5
        .quad   0x2b6789ca9966a4cc, 0x7fc0545b6d7e2311, 0x61d812547abb8f08, 0x32d00d35cb44e4e7
        .quad   0xed78bce163b5addb, 0xdd0ee4e32d6b7748, 0x0a6df63b9e89eaba, 0x6609eff29ebd41df
        .quad   0x49045de3a396a016

// 121 * B

        .quad   0xc70c436dd281b123, 0x1c11cad8d69b5bc7, 0x1c8664f0cfecee0f, 0x053a8515449240fe
        .quad   0x65058ac79899c87f, 0x9daba0f1e8d16113, 0x5d98cb5d31935ee8, 0xb96ae429177e61b0
        .quad   0x21fede1d55f98c73, 0x61062b5169c158ff, 0xfdebdf0e6b10205e, 0x3369384b6d636d3f
        .quad   0x58215833abfcb5a6, 0x25f2f51e04847a8a, 0xbd2d6a41983e9044, 0xe0cc29c6b907da31
        .quad   0xb00f25a3d880871c, 0xb25aebd32d9d1a33, 0xd98bccb2ddcff877, 0x553e657b6d359407
        .quad   0x937d98f229cfa757

// 123 * B

        .quad   0x8e0be85012718080, 0x30195716df1c22c9, 0x5fd86b1406ed0ff8, 0x52e5ad6249c7e379
        .quad   0x752c0dfcb83f4577, 0x90bc3c5bcde9a50c, 0x4735b81f5bd00f83, 0x21400a26666c8f4c
        .quad   0x5762dd98c7cc9d55, 0x061cb19b6cc73bb3, 0x5b5b0dcfec5eeb21, 0x1a9e683384302a9b
        .quad   0x61833ff054e83e4d, 0x47f489e4a1d24819, 0xf2b35cc831f6225b, 0x4a5b07c5896a12d7
        .quad   0x01c88538ae4663df, 0x9b5abbbb6c7c4bbd, 0x15b2b5170129c6cc, 0x8a0a268ecbf0d88d
        .quad   0x6ae551f3143de0fa

// 125 * B

        .quad   0x66fb7bfa75d0614e, 0x2ba090ae76c91ff8, 0x3f64dcc67345adb1, 0xcfd6e5720d299242
        .quad   0xfe6e0438c5f8f3f4, 0xbcad448d54d6da06, 0x0e56381b5ced2cdf, 0x1b0aac277955cbe0
        .quad   0x0878d8041b5a8f74, 0x5a196760868c688d, 0x46d5d05343aa5558, 0x44114589104c3036
        .quad   0x03a5367c7321077d, 0x134aeb7bd9bd8c54, 0xcb83d836e0d2d15f, 0x178a38c837ec329f
        .quad   0x8c30641db766a34e, 0xc509a8fa3e96be4b, 0x5401ec7db9d8a5c5, 0xd6bff6d4aff16dfe
        .quad   0xdf352f1bb10d2285

// 127 * B

        .quad   0xaa3a07c4ccbe1790, 0x814bbac66d0d22e6, 0x1486f54de6495650, 0xf7a149ab7c674b59
        .quad   0x835e84e943d63911, 0x9f00911c5c6d2039, 0x5af0cd780b251324, 0x51af3bd9708fd15d
        .quad   0x81aa00c2d9bf6106, 0x9144837c8aa42c36, 0xe1bf705bb85e9c05, 0x091f74318a4a176a
        .quad   0x677a9f92042481b7, 0x56dbee222f9efc72, 0x26973d78df3b2ed1, 0xe656ea45193bf793
        .quad   0x6d2dd5d0f58d50e6, 0x5320b136425bec95, 0xcec7b0c733d8609f, 0xf4988cb2cf35b8aa
        .quad   0x349447016fdca1a5

// d_448

        .quad   0xffffffffffff6756, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffeffffffff
        .quad   0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff
