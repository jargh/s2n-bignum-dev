// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Decode compressed 456-bit form of edwards448 point
// Input c[57] (bytes); output function return and z[14]
//
//    extern uint64_t edwards448_decode_alt(uint64_t z[static 14],
//                                   const uint8_t c[static 57]);
//
// This interprets the input byte string as a little-endian number
// representing a point (x,y) on the edwards448 curve, encoded as
// 2^455 * x_0 + y where x_0 is the least significant bit of x. It
// returns the full pair of coordinates x (at z) and y (at z+7). The
// return code is 0 for success and 1 for failure, which means that
// the input does not correspond to the encoding of any edwards448
// point. This can happen for three reasons, where y = the lowest
// 455 bits of the input:
//
//  * y >= p_448
//    Input y coordinate is not reduced
//  * (y^2 - 1) / (d_448 * y^2 - 1) has no modular square root
//    There is no x such that (x,y) is on the curve
//  * y^2 = 1 and top bit of input is set
//    Cannot be the canonical encoding of (0,1) or (0,-1)
//
// See "https://datatracker.ietf.org/doc/html/rfc8032#section-5.2.3"
//
// Standard x86-64 ABI: RDI = z, RSI = c
// Microsoft x64 ABI:   RCX = z, RDX = c
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(edwards448_decode_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(edwards448_decode_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(edwards448_decode_alt)
        .text
        .balign 64

// Stack layout: field elements (7 words each) in slots of 56 bytes:
//
//   %rsp +   0  y    the input y
//   %rsp +  56  u    y^2 - 1
//   %rsp + 112  v    d_448 * y^2 - 1
//   %rsp + 168  t    temporary
//   %rsp + 224  b    w^(2^k - 1) for various k, then the result x
//   %rsp + 280  d    first the constant d_448, then w^(2^24 - 1)
//   %rsp + 336  x3   u^3 * v
//   %rsp + 392  a    w = u^5 * v^3, the base of the power tower
//   %rsp + 448  c    w^(2^6 - 1)
//   %rsp + 504  e    w^(2^k - 1) for k = 48, ..., 222

#define Y 0
#define U 56
#define V 112
#define T 168
#define B 224
#define D 280
#define X3 336
#define A 392
#define C 448
#define E 504

#define NSPACE 560

// Other variables, in registers preserved by the local subroutines

#define res %rbx
#define sgnbit %rbp
#define badun %r12

S2N_BN_SYMBOL(edwards448_decode_alt):
        CFI_START
        _CET_ENDBR

// In this case the Windows form literally makes a subroutine call.
// This avoids hassle arising from subroutine offsets

#if WINDOWS_ABI
        CFI_PUSH(%rdi)
        CFI_PUSH(%rsi)
        movq    %rcx, %rdi
        movq    %rdx, %rsi
        CFI_CALL(Ledwards448_decode_alt_standard)
        CFI_POP(%rsi)
        CFI_POP(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(edwards448_decode_alt)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_decode_alt_standard)

Ledwards448_decode_alt_standard:
        CFI_START
#endif

// Save registers and make room for temporaries

        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)

        CFI_DEC_RSP(NSPACE)

// Save the return pointer for the end so we can overwrite %rdi later

        movq    %rdi, res

// Load the inputs, which can be done word-wise since x86 is little-endian.
// Let y be the lowest 448 bits of the input and sgnbit the top bit.
// If y >= p_448 or any of bits 448..454 of the input is set (so the
// 455-bit y of RFC 8032 is >= p_448), flag the input as invalid
// already (badun = 1).

        movq    (%rsi), %rax
        movq    %rax, Y(%rsp)
        movq    8(%rsi), %rcx
        movq    %rcx, Y+8(%rsp)
        movq    16(%rsi), %rdx
        movq    %rdx, Y+16(%rsp)
        movq    24(%rsi), %r8
        movq    %r8, Y+24(%rsp)
        movq    32(%rsi), %r9
        movq    %r9, Y+32(%rsp)
        movq    40(%rsi), %r10
        movq    %r10, Y+40(%rsp)
        movq    48(%rsi), %r11
        movq    %r11, Y+48(%rsp)
        movzbl 56(%rsi), %esi
        movq    %rsi, sgnbit
        shrq    $7, sgnbit
        andl    $0x7f, %esi

// y >= p_448 <=> y + 2^224 + 1 >= 2^448

        xorl    %r12d, %r12d
        movq    $0x100000000, %rdi
        addq    $1, %rax
        adcq    $0, %rcx
        adcq    $0, %rdx
        adcq    %rdi, %r8
        adcq    $0, %r9
        adcq    $0, %r10
        adcq    $0, %r11
        adcq    $0, badun
        testl   %esi, %esi
        movl    $1, %eax
        cmovnzq %rax, badun

// t = y^2, then v = d_448 * y^2 - 1 and u = y^2 - 1, both reduced
// modulo p_448 (for a < p_448, a - 1 then, if that borrows, subtract
// 2^224 + 1, i.e. add p_448 modulo 2^448)

        leaq    T(%rsp), %rdi
        leaq    Y(%rsp), %rsi
        CFI_CALL(Ledwards448_decode_alt_sqr_p448)

        movq    $-39082, %rax
        movq    %rax, D(%rsp)
        movq    $-1, %rax
        movq    %rax, D+8(%rsp)
        movq    %rax, D+16(%rsp)
        movq    %rax, D+32(%rsp)
        movq    %rax, D+40(%rsp)
        movq    %rax, D+48(%rsp)
        movq    $0xfffffffeffffffff, %rax
        movq    %rax, D+24(%rsp)
        leaq    V(%rsp), %rdi
        leaq    D(%rsp), %rsi
        leaq    T(%rsp), %rdx
        CFI_CALL(Ledwards448_decode_alt_mul_p448)

        movq    V(%rsp), %rax
        movq    V+8(%rsp), %rcx
        movq    V+16(%rsp), %rdx
        movq    V+24(%rsp), %r8
        movq    V+32(%rsp), %r9
        movq    V+40(%rsp), %r10
        movq    V+48(%rsp), %r11
        movq    $0x100000000, %rsi
        subq    $1, %rax
        sbbq    $0, %rcx
        sbbq    $0, %rdx
        sbbq    $0, %r8
        sbbq    $0, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        movl    $0, %edi
        cmovcq  %rsi, %rdi
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %rdx
        sbbq    %rdi, %r8
        sbbq    $0, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        movq    %rax, V(%rsp)
        movq    %rcx, V+8(%rsp)
        movq    %rdx, V+16(%rsp)
        movq    %r8, V+24(%rsp)
        movq    %r9, V+32(%rsp)
        movq    %r10, V+40(%rsp)
        movq    %r11, V+48(%rsp)

        movq    T(%rsp), %rax
        movq    T+8(%rsp), %rcx
        movq    T+16(%rsp), %rdx
        movq    T+24(%rsp), %r8
        movq    T+32(%rsp), %r9
        movq    T+40(%rsp), %r10
        movq    T+48(%rsp), %r11
        movq    $0x100000000, %rsi
        subq    $1, %rax
        sbbq    $0, %rcx
        sbbq    $0, %rdx
        sbbq    $0, %r8
        sbbq    $0, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        movl    $0, %edi
        cmovcq  %rsi, %rdi
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %rdx
        sbbq    %rdi, %r8
        sbbq    $0, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        movq    %rax, U(%rsp)
        movq    %rcx, U+8(%rsp)
        movq    %rdx, U+16(%rsp)
        movq    %r8, U+24(%rsp)
        movq    %r9, U+32(%rsp)
        movq    %r10, U+40(%rsp)
        movq    %r11, U+48(%rsp)

// x3 = u^3 * v and a = w = u^5 * v^3

        leaq    T(%rsp), %rdi
        leaq    U(%rsp), %rsi
        leaq    V(%rsp), %rdx
        CFI_CALL(Ledwards448_decode_alt_mul_p448)
        leaq    B(%rsp), %rdi
        leaq    U(%rsp), %rsi
        CFI_CALL(Ledwards448_decode_alt_sqr_p448)
        leaq    X3(%rsp), %rdi
        leaq    B(%rsp), %rsi
        leaq    T(%rsp), %rdx
        CFI_CALL(Ledwards448_decode_alt_mul_p448)
        leaq    B(%rsp), %rdi
        leaq    T(%rsp), %rsi
        CFI_CALL(Ledwards448_decode_alt_sqr_p448)
        leaq    A(%rsp), %rdi
        leaq    X3(%rsp), %rsi
        leaq    B(%rsp), %rdx
        CFI_CALL(Ledwards448_decode_alt_mul_p448)

// b = w^((p_448 - 3) / 4) = w^(2^446 - 2^222 - 1), via w^(2^k - 1)
// for k = 2, 3, 6, 12, 24, 48, 96, 192, 216, 222, 223 (writing w_k)

// b = w_2

        leaq    T(%rsp), %rdi
        leaq    A(%rsp), %rsi
        CFI_CALL(Ledwards448_decode_alt_sqr_p448)
        leaq    B(%rsp), %rdi
        leaq    T(%rsp), %rsi
        leaq    A(%rsp), %rdx
        CFI_CALL(Ledwards448_decode_alt_mul_p448)

// b = w_3

        leaq    T(%rsp), %rdi
        leaq    B(%rsp), %rsi
        CFI_CALL(Ledwards448_decode_alt_sqr_p448)
        leaq    B(%rsp), %rdi
        leaq    T(%rsp), %rsi
        leaq    A(%rsp), %rdx
        CFI_CALL(Ledwards448_decode_alt_mul_p448)

// c = w_6

        leaq    T(%rsp), %rdi
        movl    $3, %esi
        leaq    B(%rsp), %rdx
        CFI_CALL(Ledwards448_decode_alt_nsqr_p448)
        leaq    C(%rsp), %rdi
        leaq    T(%rsp), %rsi
        leaq    B(%rsp), %rdx
        CFI_CALL(Ledwards448_decode_alt_mul_p448)

// d = w_12

        leaq    T(%rsp), %rdi
        movl    $6, %esi
        leaq    C(%rsp), %rdx
        CFI_CALL(Ledwards448_decode_alt_nsqr_p448)
        leaq    D(%rsp), %rdi
        leaq    T(%rsp), %rsi
        leaq    C(%rsp), %rdx
        CFI_CALL(Ledwards448_decode_alt_mul_p448)

// d = w_24

        leaq    T(%rsp), %rdi
        movl    $12, %esi
        leaq    D(%rsp), %rdx
        CFI_CALL(Ledwards448_decode_alt_nsqr_p448)
        leaq    D(%rsp), %rdi
        leaq    T(%rsp), %rsi
        leaq    D(%rsp), %rdx
        CFI_CALL(Ledwards448_decode_alt_mul_p448)

// e = w_48

        leaq    T(%rsp), %rdi
        movl    $24, %esi
        leaq    D(%rsp), %rdx
        CFI_CALL(Ledwards448_decode_alt_nsqr_p448)
        leaq    E(%rsp), %rdi
        leaq    T(%rsp), %rsi
        leaq    D(%rsp), %rdx
        CFI_CALL(Ledwards448_decode_alt_mul_p448)

// e = w_96

        leaq    T(%rsp), %rdi
        movl    $48, %esi
        leaq    E(%rsp), %rdx
        CFI_CALL(Ledwards448_decode_alt_nsqr_p448)
        leaq    E(%rsp), %rdi
        leaq    T(%rsp), %rsi
        leaq    E(%rsp), %rdx
        CFI_CALL(Ledwards448_decode_alt_mul_p448)

// e = w_192

        leaq    T(%rsp), %rdi
        movl    $96, %esi
        leaq    E(%rsp), %rdx
        CFI_CALL(Ledwards448_decode_alt_nsqr_p448)
        leaq    E(%rsp), %rdi
        leaq    T(%rsp), %rsi
        leaq    E(%rsp), %rdx
        CFI_CALL(Ledwards448_decode_alt_mul_p448)

// e = w_216

        leaq    T(%rsp), %rdi
        movl    $24, %esi
        leaq    E(%rsp), %rdx
        CFI_CALL(Ledwards448_decode_alt_nsqr_p448)
        leaq    E(%rsp), %rdi
        leaq    T(%rsp), %rsi
        leaq    D(%rsp), %rdx
        CFI_CALL(Ledwards448_decode_alt_mul_p448)

// e = w_222

        leaq    T(%rsp), %rdi
        movl    $6, %esi
        leaq    E(%rsp), %rdx
        CFI_CALL(Ledwards448_decode_alt_nsqr_p448)
        leaq    E(%rsp), %rdi
        leaq    T(%rsp), %rsi
        leaq    C(%rsp), %rdx
        CFI_CALL(Ledwards448_decode_alt_mul_p448)

// b = w_223

        leaq    T(%rsp), %rdi
        leaq    E(%rsp), %rsi
        CFI_CALL(Ledwards448_decode_alt_sqr_p448)
        leaq    B(%rsp), %rdi
        leaq    T(%rsp), %rsi
        leaq    A(%rsp), %rdx
        CFI_CALL(Ledwards448_decode_alt_mul_p448)

// b = w_223^(2^223) * w_222

        leaq    T(%rsp), %rdi
        movl    $223, %esi
        leaq    B(%rsp), %rdx
        CFI_CALL(Ledwards448_decode_alt_nsqr_p448)
        leaq    B(%rsp), %rdi
        leaq    T(%rsp), %rsi
        leaq    E(%rsp), %rdx
        CFI_CALL(Ledwards448_decode_alt_mul_p448)

// The candidate square root x = u^3 * v * w^((p_448 - 3) / 4), and
// t = v * x^2, which is u iff (u / v) has a square root

        leaq    B(%rsp), %rdi
        leaq    X3(%rsp), %rsi
        leaq    B(%rsp), %rdx
        CFI_CALL(Ledwards448_decode_alt_mul_p448)
        leaq    T(%rsp), %rdi
        leaq    B(%rsp), %rsi
        CFI_CALL(Ledwards448_decode_alt_sqr_p448)
        leaq    T(%rsp), %rdi
        leaq    V(%rsp), %rsi
        leaq    T(%rsp), %rdx
        CFI_CALL(Ledwards448_decode_alt_mul_p448)

// If t =/= u then flag as invalid

        movq    T(%rsp), %rax
        xorq    U(%rsp), %rax
        movq    T+8(%rsp), %rcx
        xorq    U+8(%rsp), %rcx
        orq     %rcx, %rax
        movq    T+16(%rsp), %rcx
        xorq    U+16(%rsp), %rcx
        orq     %rcx, %rax
        movq    T+24(%rsp), %rcx
        xorq    U+24(%rsp), %rcx
        orq     %rcx, %rax
        movq    T+32(%rsp), %rcx
        xorq    U+32(%rsp), %rcx
        orq     %rcx, %rax
        movq    T+40(%rsp), %rcx
        xorq    U+40(%rsp), %rcx
        orq     %rcx, %rax
        movq    T+48(%rsp), %rcx
        xorq    U+48(%rsp), %rcx
        orq     %rcx, %rax
        movl    $1, %ecx
        cmovnzq %rcx, badun

// If x = 0 and sgnbit = 1 then flag as invalid

        movq    B(%rsp), %rax
        orq     B+8(%rsp), %rax
        orq     B+16(%rsp), %rax
        orq     B+24(%rsp), %rax
        orq     B+32(%rsp), %rax
        orq     B+40(%rsp), %rax
        orq     B+48(%rsp), %rax
        movl    $0, %ecx
        cmovzq  sgnbit, %rcx
        orq     %rcx, badun

// Let [%r11;%r10;%r9;%r8;%rdi;%rsi;%rdx] = p_448 - x (x < p_448 here)

        movq    $-1, %rdx
        subq    B(%rsp), %rdx
        movq    $-1, %rsi
        sbbq    B+8(%rsp), %rsi
        movq    $-1, %rdi
        sbbq    B+16(%rsp), %rdi
        movq    $0xfffffffeffffffff, %r8
        sbbq    B+24(%rsp), %r8
        movq    $-1, %r9
        sbbq    B+32(%rsp), %r9
        movq    $-1, %r10
        sbbq    B+40(%rsp), %r10
        movq    $-1, %r11
        sbbq    B+48(%rsp), %r11

// If the parity of x is sgnbit, keep x, otherwise select p_448 - x

        movl    $1, %eax
        andq    B(%rsp), %rax
        xorq    sgnbit, %rax
        movq    B(%rsp), %rcx
        cmovzq  %rcx, %rdx
        movq    B+8(%rsp), %rcx
        cmovzq  %rcx, %rsi
        movq    B+16(%rsp), %rcx
        cmovzq  %rcx, %rdi
        movq    B+24(%rsp), %rcx
        cmovzq  %rcx, %r8
        movq    B+32(%rsp), %rcx
        cmovzq  %rcx, %r9
        movq    B+40(%rsp), %rcx
        cmovzq  %rcx, %r10
        movq    B+48(%rsp), %rcx
        cmovzq  %rcx, %r11

// Write back the final results and return the validity flag

        movq    %rdx, (res)
        movq    %rsi, 8(res)
        movq    %rdi, 16(res)
        movq    %r8, 24(res)
        movq    %r9, 32(res)
        movq    %r10, 40(res)
        movq    %r11, 48(res)
        movq    Y(%rsp), %rax
        movq    %rax, 56(res)
        movq    Y+8(%rsp), %rax
        movq    %rax, 64(res)
        movq    Y+16(%rsp), %rax
        movq    %rax, 72(res)
        movq    Y+24(%rsp), %rax
        movq    %rax, 80(res)
        movq    Y+32(%rsp), %rax
        movq    %rax, 88(res)
        movq    Y+40(%rsp), %rax
        movq    %rax, 96(res)
        movq    Y+48(%rsp), %rax
        movq    %rax, 104(res)

        movq    badun, %rax

// Restore stack and registers

        CFI_INC_RSP(NSPACE)

        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

#if WINDOWS_ABI
S2N_BN_SIZE_DIRECTIVE(Ledwards448_decode_alt_standard)
#else
S2N_BN_SIZE_DIRECTIVE(edwards448_decode_alt)
#endif

// *************************************************************
// Local z = x * y, a copy of bignum_mul_p448_alt
// *************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_decode_alt_mul_p448)

Ledwards448_decode_alt_mul_p448:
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

S2N_BN_SIZE_DIRECTIVE(Ledwards448_decode_alt_mul_p448)

// *************************************************************
// Local z = x^2, a copy of bignum_sqr_p448_alt
// *************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_decode_alt_sqr_p448)

Ledwards448_decode_alt_sqr_p448:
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

S2N_BN_SIZE_DIRECTIVE(Ledwards448_decode_alt_sqr_p448)

// *************************************************************
// Local z = 2^n-fold square of x (n >= 1)
// *************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_decode_alt_nsqr_p448)

Ledwards448_decode_alt_nsqr_p448:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        movq    %rdi, %rbx
        movq    %rsi, %rbp
        movq    %rdx, %rsi
Ledwards448_decode_alt_nsqr_loop:
        movq    %rbx, %rdi
        CFI_CALL(Ledwards448_decode_alt_sqr_p448)
        movq    %rbx, %rsi
        decq    %rbp
        jnz     Ledwards448_decode_alt_nsqr_loop
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_decode_alt_nsqr_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
