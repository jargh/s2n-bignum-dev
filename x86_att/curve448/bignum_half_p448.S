// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Halve modulo p_448, z := (x / 2) mod p_448, assuming x reduced
// Input x[7]; output z[7]
//
//    extern void bignum_half_p448(uint64_t z[static 7], const uint64_t x[static 7]);
//
// Standard x86-64 ABI: RDI = z, RSI = x
// Microsoft x64 ABI:   RCX = z, RDX = x
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_half_p448)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_half_p448)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_half_p448)
        .text
        .balign 64

#define z %rdi
#define x %rsi

#define d0 %rax
#define d1 %rcx
#define d2 %rdx
#define d3 %r8
#define d4 %r9
#define d5 %r10
#define d6 %r11

// The parity bit, re-using the x pointer once safe to do so

#define m %rsi
#define mshort %esi

S2N_BN_SYMBOL(bignum_half_p448):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(%rdi)
        CFI_PUSH(%rsi)
        movq    %rcx, %rdi
        movq    %rdx, %rsi
#endif

// Load the input

        movq    (x), d0
        movq    8(x), d1
        movq    16(x), d2
        movq    24(x), d3
        movq    32(x), d4
        movq    40(x), d5
        movq    48(x), d6

// Let m = x mod 2. We want (x + m * p_448) / 2, which is
// floor(x / 2) + m * (p_448 + 1) / 2 = floor(x / 2) + m * (2^447 - 2^223)

        movl    $1, mshort
        andq    d0, m

// Shift right one place, shifting m in at the top, to get
// floor(x / 2) + m * 2^447, and write back the low digits

        shrdq   $1, d1, d0
        movq    d0, (z)
        shrdq   $1, d2, d1
        movq    d1, 8(z)
        shrdq   $1, d3, d2
        movq    d2, 16(z)
        shrdq   $1, d4, d3
        shrdq   $1, d5, d4
        shrdq   $1, d6, d5
        shrdq   $1, m, d6

// Now subtract m * 2^223 and write back the top digits. Since x < p_448
// the result is < p_448, and there is no borrow out at the top either.

        shlq    $31, m
        subq    m, d3
        movq    d3, 24(z)
        sbbq    $0, d4
        movq    d4, 32(z)
        sbbq    $0, d5
        movq    d5, 40(z)
        sbbq    $0, d6
        movq    d6, 48(z)

// Return

#if WINDOWS_ABI
        CFI_POP(%rsi)
        CFI_POP(%rdi)
#endif
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_half_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
