// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Add modulo p_448, z := (x + y) mod p_448, assuming x and y reduced
// Inputs x[7], y[7]; output z[7]
//
//    extern void bignum_add_p448(uint64_t z[static 7], const uint64_t x[static 7],
//                                const uint64_t y[static 7]);
//
// Standard x86-64 ABI: RDI = z, RSI = x, RDX = y
// Microsoft x64 ABI:   RCX = z, RDX = x, R8 = y
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_add_p448)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_add_p448)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_add_p448)
        .text
        .balign 64

#define z %rdi
#define x %rsi
#define y %rdx

// Digits of the sum; d2 re-uses the x pointer once safe to do so

#define d0 %rax
#define d1 %rcx
#define d2 %rsi
#define d3 %r8
#define d4 %r9
#define d5 %r10
#define d6 %r11

// The constant 2^32 at the start, in the same register as d1

#define k %rcx

// The correction at the end, re-using the y pointer

#define c %rdx

S2N_BN_SYMBOL(bignum_add_p448):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(%rdi)
        CFI_PUSH(%rsi)
        movq    %rcx, %rdi
        movq    %rdx, %rsi
        movq    %r8, %rdx
#endif

// Load the top four digits of x and add 2^224 to x, getting
// [d6;d5;d4;d3;x2;x1;x0] = x + 2^224. Since x < p_448 this
// is < 2^448, so we can ignore the final carry-out.

        movq    $0x100000000, k
        movq    24(x), d3
        addq    k, d3
        movq    32(x), d4
        adcq    $0, d4
        movq    40(x), d5
        adcq    $0, d5
        movq    48(x), d6
        adcq    $0, d6

// Now add y with a forced carry-in, getting the 448-bit result
// s = (x + y + 2^224 + 1) mod 2^448 = (x + y - p_448) mod 2^448,
// with CF set <=> x + y + 2^224 + 1 >= 2^448 <=> x + y >= p_448.

        movq    (x), d0
        movq    8(x), d1
        movq    16(x), d2
        stc
        adcq    (y), d0
        adcq    8(y), d1
        adcq    16(y), d2
        adcq    24(y), d3
        adcq    32(y), d4
        adcq    40(y), d5
        adcq    48(y), d6

// If x + y >= p_448 then s = x + y - p_448 is the answer. Otherwise
// we want x + y = s - (2^224 + 1). So complement the carry, getting
// CF = [x + y < p_448], and make c = 2^32 * CF without losing CF (the
// "neg" sets it again), then subtract (2^224 + 1) * CF, using CF
// itself for the lowest digit.

        cmc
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

S2N_BN_SIZE_DIRECTIVE(bignum_add_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
