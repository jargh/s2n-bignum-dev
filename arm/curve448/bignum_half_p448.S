// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Halve modulo p_448, z := (x / 2) mod p_448, assuming x reduced
// Input x[7]; output z[7]
//
//    extern void bignum_half_p448(uint64_t z[static 7], const uint64_t x[static 7]);
//
// Standard ARM ABI: X0 = z, X1 = x
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_half_p448)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_half_p448)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_half_p448)
        .text
        .balign 4

#define z x0
#define x x1

#define d0 x2
#define d1 x3
#define d2 x4
#define d3 x5
#define d4 x6
#define d5 x7
#define d6 x8

// The new top digit, and the parity bit shifted to the top

#define h x9
#define m x10

S2N_BN_SYMBOL(bignum_half_p448):
        CFI_START

// Load the input

        ldp     d0, d1, [x]
        ldp     d2, d3, [x, #16]
        ldp     d4, d5, [x, #32]
        ldr     d6, [x, #48]

// Let b = x mod 2. We want (x + b * p_448) / 2, which is
// floor(x / 2) + b * (p_448 + 1) / 2 = floor(x / 2) + b * (2^447 - 2^223).
// Let m = 2^63 * b, so that b * 2^223 = 2^192 * (m >> 32).

        lsl     m, d0, #63

// Shift right one place, shifting b in at the top, to get
// floor(x / 2) + b * 2^447 = [h;d5;d4;d3;d2;d1;d0]

        extr    h, d0, d6, #1
        extr    d0, d1, d0, #1
        extr    d1, d2, d1, #1
        extr    d2, d3, d2, #1
        extr    d3, d4, d3, #1
        extr    d4, d5, d4, #1
        extr    d5, d6, d5, #1

// Now subtract b * 2^223. Since x < p_448 the result is < p_448, and
// there is no borrow out at the top either.

        subs    d3, d3, m, lsr #32
        sbcs    d4, d4, xzr
        sbcs    d5, d5, xzr
        sbc     d6, h, xzr

// Store the result

        stp     d0, d1, [z]
        stp     d2, d3, [z, #16]
        stp     d4, d5, [z, #32]
        str     d6, [z, #48]

// Return

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_half_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
