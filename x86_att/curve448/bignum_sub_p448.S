// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Subtract modulo p_448, z := (x - y) mod p_448
// Inputs x[7], y[7]; output z[7]
//
//    extern void bignum_sub_p448(uint64_t z[static 7], const uint64_t x[static 7],
//                                const uint64_t y[static 7]);
//
// Standard x86-64 ABI: RDI = z, RSI = x, RDX = y
// Microsoft x64 ABI:   RCX = z, RDX = x, R8 = y
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_sub_p448)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_sub_p448)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_sub_p448)
        .text
        .balign 64

#define z %rdi
#define x %rsi
#define y %rdx

// Digits of the difference; d6 re-uses the x pointer once safe to do so

#define d0 %rax
#define d1 %rcx
#define d2 %r8
#define d3 %r9
#define d4 %r10
#define d5 %r11
#define d6 %rsi

// The correction, re-using the y pointer

#define c %rdx

S2N_BN_SYMBOL(bignum_sub_p448):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(%rdi)
        CFI_PUSH(%rsi)
        movq    %rcx, %rdi
        movq    %rdx, %rsi
        movq    %r8, %rdx
#endif

// First just subtract the numbers as [d6;d5;d4;d3;d2;d1;d0] = x - y

        movq    (x), d0
        subq    (y), d0
        movq    8(x), d1
        sbbq    8(y), d1
        movq    16(x), d2
        sbbq    16(y), d2
        movq    24(x), d3
        sbbq    24(y), d3
        movq    32(x), d4
        sbbq    32(y), d4
        movq    40(x), d5
        sbbq    40(y), d5
        movq    48(x), d6
        sbbq    48(y), d6

// Now if x < y we want (x - y) + p_448 == (x - y) - (2^224 + 1)
// (mod 2^448), otherwise just the existing x - y. So make c = 2^32 * CF
// without losing CF (the "neg" sets it again) then subtract
// (2^224 + 1) * CF, using CF itself for the lowest digit.

        sbbq    c, c
        shlq    $32, c
        negq    c

        sbbq    $0, d0
        sbbq    $0, d1
        sbbq    $0, d2
        sbbq    c, d3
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

#if WINDOWS_ABI
        CFI_POP(%rsi)
        CFI_POP(%rdi)
#endif
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_sub_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
