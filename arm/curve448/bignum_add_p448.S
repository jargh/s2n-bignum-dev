// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Add modulo p_448, z := (x + y) mod p_448, assuming x and y reduced
// Inputs x[7], y[7]; output z[7]
//
//    extern void bignum_add_p448(uint64_t z[static 7], const uint64_t x[static 7],
//                                const uint64_t y[static 7]);
//
// Standard ARM ABI: X0 = z, X1 = x, X2 = y
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_add_p448)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_add_p448)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_add_p448)
        .text
        .balign 4

#define z x0
#define x x1
#define y x2

// Digits of the sum

#define d0 x3
#define d1 x4
#define d2 x5
#define d3 x6
#define d4 x7
#define d5 x8
#define d6 x9

// Pairs of digits of y

#define l x10
#define h x11

// The constant 2^32, and later the correction, in the same register

#define c x12

S2N_BN_SYMBOL(bignum_add_p448):
        CFI_START

// Load the top four digits of x and add 2^32 to them as [d6;d5;d4;d3],
// so that together with the lower three digits of x (loaded next) this
// is x + 2^224. Since x < p_448 this is < 2^448, so we can ignore the
// final carry-out.

        ldp     d3, d4, [x, #24]
        ldp     d5, d6, [x, #40]
        mov     c, #0x100000000
        adds    d3, d3, c
        adcs    d4, d4, xzr
        adcs    d5, d5, xzr
        adc     d6, d6, xzr

// Now add y with a forced carry-in, getting the 448-bit result
// s = (x + y + 2^224 + 1) mod 2^448 = (x + y - p_448) mod 2^448,
// with CF set <=> x + y + 2^224 + 1 >= 2^448 <=> x + y >= p_448.

        ldp     d0, d1, [x]
        ldr     d2, [x, #16]
        ldp     l, h, [y]
        subs    xzr, xzr, xzr
        adcs    d0, d0, l
        adcs    d1, d1, h
        ldp     l, h, [y, #16]
        adcs    d2, d2, l
        adcs    d3, d3, h
        ldp     l, h, [y, #32]
        adcs    d4, d4, l
        adcs    d5, d5, h
        ldr     l, [y, #48]
        adcs    d6, d6, l

// If x + y >= p_448 then s = x + y - p_448 is the answer. Otherwise
// we want x + y = s - (2^224 + 1). So let c = 2^32 * ~CF and subtract
// (2^224 + 1) * ~CF, the inverted carry itself being the borrow-in
// at the lowest digit.

        csel    c, c, xzr, cc
        sbcs    d0, d0, xzr
        sbcs    d1, d1, xzr
        sbcs    d2, d2, xzr
        sbcs    d3, d3, c
        sbcs    d4, d4, xzr
        sbcs    d5, d5, xzr
        sbc     d6, d6, xzr

// Store the result

        stp     d0, d1, [z]
        stp     d2, d3, [z, #16]
        stp     d4, d5, [z, #32]
        str     d6, [z, #48]

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_add_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
