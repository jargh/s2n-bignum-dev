// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Triple modulo p_448, z := (3 * x) mod p_448
// Input x[7]; output z[7]
//
//    extern void bignum_triple_p448(uint64_t z[static 7],
//                                   const uint64_t x[static 7]);
//
// The input x can be any 7-digit bignum, not necessarily reduced modulo
// p_448, and the result is always fully reduced, i.e. z = (3 * x) mod p_448.
//
// Standard x86-64 ABI: RDI = z, RSI = x
// Microsoft x64 ABI:   RCX = z, RDX = x
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_triple_p448)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_triple_p448)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_triple_p448)
        .text
        .balign 64

#define z %rdi
#define x %rsi

// Digits; d6 re-uses the x pointer once safe to do so

#define d0 %r8
#define d1 %r9
#define d2 %r10
#define d3 %r11
#define d4 %rax
#define d5 %rcx
#define d6 %rsi

// Other variables

#define m %rdx
#define mshort %edx
#define n %rbx
#define nshort %ebx

S2N_BN_SYMBOL(bignum_triple_p448):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(%rdi)
        CFI_PUSH(%rsi)
        movq    %rcx, %rdi
        movq    %rdx, %rsi
#endif

// Save one more register to play with

        CFI_PUSH(%rbx)

// Use a double carry chain to compute x + 2 * x = 3 * x, getting the low
// 448 bits as l = [d6;d5;d4;d3;d2;d1;d0] and two carries in CF and OF.
// The initial "xor" clears CF and OF and sets n = 0 for later use.

        xorl    nshort, nshort
        movq    (x), m
        movq    m, d0
        adcxq   m, m
        adoxq   m, d0
        movq    8(x), m
        movq    m, d1
        adcxq   m, m
        adoxq   m, d1
        movq    16(x), m
        movq    m, d2
        adcxq   m, m
        adoxq   m, d2
        movq    24(x), m
        movq    m, d3
        adcxq   m, m
        adoxq   m, d3
        movq    32(x), m
        movq    m, d4
        adcxq   m, m
        adoxq   m, d4
        movq    40(x), m
        movq    m, d5
        adcxq   m, m
        adoxq   m, d5
        movq    48(x), m
        movq    m, d6
        adcxq   m, m
        adoxq   m, d6

// Now 3 * x = 2^448 * h + l where h = CF + OF <= 2, and since
// 2^448 == 2^224 + 1 (mod p_448) we have 3 * x == l + h * (2^224 + 1).
// Let m = h + 1 and n = 2^32 * m, and add (2^224 + 1) * m to l, getting
// s = l + (h + 1) * (2^224 + 1) < 2^449, with CF = [s >= 2^448].

        movl    $1, mshort
        adcxq   n, m
        adoxq   n, m
        movq    m, n
        shlq    $32, n
        addq    m, d0
        adcq    $0, d1
        adcq    $0, d2
        adcq    n, d3
        adcq    $0, d4
        adcq    $0, d5
        adcq    $0, d6

// If s >= 2^448 then s - 2^448 = l + h * (2^224 + 1) - p_448 is the
// answer, which we already have. Otherwise we want l + h * (2^224 + 1)
// = s - (2^224 + 1). So complement the carry, getting CF = [s < 2^448],
// let n = 2^32 * CF (the "cmovnc" does not affect CF) and subtract
// (2^224 + 1) * CF, using CF itself for the lowest digit.

        movq    $0x100000000, n
        movl    $0, mshort
        cmc
        cmovncq m, n

        sbbq    $0, d0
        sbbq    $0, d1
        sbbq    $0, d2
        sbbq    n, d3
        sbbq    $0, d4
        sbbq    $0, d5
        sbbq    $0, d6

// Store the result

        movq    d0, (z)
        movq    d1, 8(z)
        movq    d2, 16(z)
        movq    d3, 24(z)
        movq    d4, 32(z)
        movq    d5, 40(z)
        movq    d6, 48(z)

// Restore register and return

        CFI_POP(%rbx)

#if WINDOWS_ABI
        CFI_POP(%rsi)
        CFI_POP(%rdi)
#endif
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_triple_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
