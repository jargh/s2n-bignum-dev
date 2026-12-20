// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Multiply by a single word modulo p_448, z := (c * x) mod p_448
// Inputs c, x[7]; output z[7]
//
//    extern void bignum_cmul_p448(uint64_t z[static 7], uint64_t c,
//                                 const uint64_t x[static 7]);
//
// The input x can be any 7-digit bignum, not necessarily reduced modulo
// p_448, and the result is always fully reduced, i.e. z = (c * x) mod p_448.
//
// Standard ARM ABI: X0 = z, X1 = c, X2 = x
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_cmul_p448)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_cmul_p448)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_cmul_p448)
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_cmul_p448_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_cmul_p448_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_cmul_p448_alt)
        .text
        .balign 4

#define z x0
#define c x1
#define x x2

// Digits of the input, later re-used for the high parts of products

#define a0 x3
#define a1 x4
#define a2 x5
#define a3 x6
#define a4 x7
#define a5 x8
#define a6 x9

// Digits of the result; d6 re-uses the x pointer

#define d0 x10
#define d1 x11
#define d2 x12
#define d3 x13
#define d4 x14
#define d5 x15
#define d6 x2

// The top part of the product plus 1 (re-using c), its two shifted
// halves and the constant 2^32 (re-using a0, a1 and a2)

#define h x1
#define t0 x3
#define t1 x4
#define k x5

S2N_BN_SYMBOL(bignum_cmul_p448):

S2N_BN_SYMBOL(bignum_cmul_p448_alt):
        CFI_START

// First do the multiply, straightforwardly, getting c * x = 2^448 * (h - 1)
// + l with l = [d6;d5;d4;d3;d2;d1;d0]. The top part h starts at 1 plus the
// high part of the top product, and the final carry is added to it. Since
// c * x < 2^512 - 2^448 we have h - 1 <= 2^64 - 2, so h does not wrap.

        ldp     a0, a1, [x]
        ldp     a2, a3, [x, #16]
        ldp     a4, a5, [x, #32]
        ldr     a6, [x, #48]
        mul     d0, c, a0
        mul     d1, c, a1
        mul     d2, c, a2
        mul     d3, c, a3
        mul     d4, c, a4
        mul     d5, c, a5
        mul     d6, c, a6
        umulh   a0, c, a0
        umulh   a1, c, a1
        umulh   a2, c, a2
        umulh   a3, c, a3
        umulh   a4, c, a4
        umulh   a5, c, a5
        umulh   h, c, a6
        add     h, h, #1
        adds    d1, d1, a0
        adcs    d2, d2, a1
        adcs    d3, d3, a2
        adcs    d4, d4, a3
        adcs    d5, d5, a4
        adcs    d6, d6, a5
        adc     h, h, xzr

// Since 2^448 == 2^224 + 1 (mod p_448) we have c * x == l + (h - 1) *
// (2^224 + 1). So add (2^224 + 1) * h to l, as h at the bottom and h split
// in two 32-bit halves at bit 224, getting s = l + h * (2^224 + 1) < 2^449,
// with CF = [s >= 2^448].

        lsl     t0, h, #32
        lsr     t1, h, #32
        mov     k, #0x100000000
        adds    d0, d0, h
        adcs    d1, d1, xzr
        adcs    d2, d2, xzr
        adcs    d3, d3, t0
        adcs    d4, d4, t1
        adcs    d5, d5, xzr
        adcs    d6, d6, xzr

// If s >= 2^448 then s - 2^448 = l + (h - 1) * (2^224 + 1) - p_448 is the
// answer, which we already have. Otherwise we want l + (h - 1) * (2^224 + 1)
// = s - (2^224 + 1). So let k = 2^32 * ~CF and subtract (2^224 + 1) * ~CF,
// the inverted carry itself being the borrow-in at the lowest digit.

        csel    k, k, xzr, cc
        sbcs    d0, d0, xzr
        sbcs    d1, d1, xzr
        sbcs    d2, d2, xzr
        sbcs    d3, d3, k
        sbcs    d4, d4, xzr
        sbcs    d5, d5, xzr
        sbc     d6, d6, xzr

// Store the result

        stp     d0, d1, [z]
        stp     d2, d3, [z, #16]
        stp     d4, d5, [z, #32]
        str     d6, [z, #48]

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_cmul_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
