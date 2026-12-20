// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Optionally negate modulo p_448, z := (-x) mod p_448 (if p nonzero) or
// z := x (if p zero), assuming x reduced
// Inputs p, x[7]; output z[7]
//
//    extern void bignum_optneg_p448(uint64_t z[static 7], uint64_t p,
//                                   const uint64_t x[static 7]);
//
// Standard ARM ABI: X0 = z, X1 = p, X2 = x
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_optneg_p448)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_optneg_p448)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_optneg_p448)
        .text
        .balign 4

#define z x0
#define p x1
#define x x2

#define q x3
#define t x4

#define d0 x5
#define d1 x6
#define d2 x7
#define d3 x8
#define d4 x9
#define d5 x10
#define d6 x11

S2N_BN_SYMBOL(bignum_optneg_p448):
        CFI_START

// Load the 7 digits of x and let q be an OR of all of them

        ldp     d0, d1, [x]
        ldp     d2, d3, [x, #16]
        ldp     d4, d5, [x, #32]
        ldr     d6, [x, #48]
        orr     q, d0, d1
        orr     t, d2, d3
        orr     q, q, t
        orr     t, d4, d5
        orr     t, t, d6
        orr     q, q, t

// Turn q into a bitmask for "input is nonzero and p is nonzero", so that
// we avoid doing -0 = p_448 and hence maintain strict modular reduction.
// The conditional comparison uses immediate 4 which means ZF.

        cmp     p, xzr
        ccmp    q, xzr, #4, ne
        csetm   q, ne

// Since p_448 = (2^448 - 1) - 2^224 we have p_448 - x = (x XOR q) - 2^224
// when q is all 1s, while if q = 0 then x XOR q = x is right. So XOR all
// the digits with q, then subtract 2^224 masked by q from the top four
// digits. There is no borrow out since x < p_448 means x XOR q >= 2^224.

        eor     d0, d0, q
        eor     d1, d1, q
        eor     d2, d2, q
        eor     d3, d3, q
        eor     d4, d4, q
        eor     d5, d5, q
        eor     d6, d6, q
        and     t, q, #0x100000000
        subs    d3, d3, t
        sbcs    d4, d4, xzr
        sbcs    d5, d5, xzr
        sbc     d6, d6, xzr

// Write back the result

        stp     d0, d1, [z]
        stp     d2, d3, [z, #16]
        stp     d4, d5, [z, #32]
        str     d6, [z, #48]

// Return

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_optneg_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
