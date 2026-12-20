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
// Standard ARM ABI: X0 = z, X1 = x
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_triple_p448)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_triple_p448)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_triple_p448)
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_triple_p448_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_triple_p448_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_triple_p448_alt)
        .text
        .balign 4

#define z x0
#define x x1

// Digits of the input

#define a0 x2
#define a1 x3
#define a2 x4
#define a3 x5
#define a4 x6
#define a5 x7
#define a6 x8

// Digits of the result

#define d0 x9
#define d1 x10
#define d2 x11
#define d3 x12
#define d4 x13
#define d5 x14
#define d6 x15

// The top part of 3 * x plus 1 (re-using the x pointer), its shift by 32
// and the constant 2^32 (re-using a0 and a1)

#define h x1
#define t x2
#define k x3

S2N_BN_SYMBOL(bignum_triple_p448):

S2N_BN_SYMBOL(bignum_triple_p448_alt):
        CFI_START

// Load the input digits

        ldp     a0, a1, [x]
        ldp     a2, a3, [x, #16]
        ldp     a4, a5, [x, #32]
        ldr     a6, [x, #48]

// Form 3 * x = x + 2 * x as 2^448 * (h - 1) + l with l the 448-bit value
// [d6;d5;d4;d3;d2;d1;d0], where 2 * x is formed by shifting. The top part
// h starts at 1 plus the top bit of x (the top digit of 2 * x), and the
// final carry is added to it. Since x < 2^448, we have h - 1 <= 2.

        lsr     h, a6, #63
        add     h, h, #1
        adds    d0, a0, a0, lsl #1
        extr    d1, a1, a0, #63
        adcs    d1, d1, a1
        extr    d2, a2, a1, #63
        adcs    d2, d2, a2
        extr    d3, a3, a2, #63
        adcs    d3, d3, a3
        extr    d4, a4, a3, #63
        adcs    d4, d4, a4
        extr    d5, a5, a4, #63
        adcs    d5, d5, a5
        extr    d6, a6, a5, #63
        adcs    d6, d6, a6
        adc     h, h, xzr

// Since 2^448 == 2^224 + 1 (mod p_448) we have 3 * x == l + (h - 1) *
// (2^224 + 1). So add (2^224 + 1) * h to l, getting
// s = l + h * (2^224 + 1) < 2^449, with CF = [s >= 2^448].

        lsl     t, h, #32
        mov     k, #0x100000000
        adds    d0, d0, h
        adcs    d1, d1, xzr
        adcs    d2, d2, xzr
        adcs    d3, d3, t
        adcs    d4, d4, xzr
        adcs    d5, d5, xzr
        adcs    d6, d6, xzr

// If s >= 2^448 then s - 2^448 = l + (h - 1) * (2^224 + 1) - p_448 is the
// answer, which we already have. Otherwise we want l + (h - 1) * (2^224 + 1)
// = s - (2^224 + 1). So let t = 2^32 * ~CF and subtract (2^224 + 1) * ~CF,
// the inverted carry itself being the borrow-in at the lowest digit.

        csel    t, k, xzr, cc
        sbcs    d0, d0, xzr
        sbcs    d1, d1, xzr
        sbcs    d2, d2, xzr
        sbcs    d3, d3, t
        sbcs    d4, d4, xzr
        sbcs    d5, d5, xzr
        sbc     d6, d6, xzr

// Store the result

        stp     d0, d1, [z]
        stp     d2, d3, [z, #16]
        stp     d4, d5, [z, #32]
        str     d6, [z, #48]

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_triple_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
