// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Negate modulo p_448, z := (-x) mod p_448, assuming x reduced
// Input x[7]; output z[7]
//
//    extern void bignum_neg_p448(uint64_t z[static 7], const uint64_t x[static 7]);
//
// Standard ARM ABI: X0 = z, X1 = x
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_neg_p448)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_neg_p448)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_neg_p448)
        .text
        .balign 4

#define z x0
#define x x1

#define p x2
#define t x3

#define d0 x4
#define d1 x5
#define d2 x6
#define d3 x7
#define d4 x8
#define d5 x9
#define d6 x10

S2N_BN_SYMBOL(bignum_neg_p448):
        CFI_START

// Load the 7 digits of x and let p be an OR of all of them

        ldp     d0, d1, [x]
        ldp     d2, d3, [x, #16]
        ldp     d4, d5, [x, #32]
        ldr     d6, [x, #48]
        orr     p, d0, d1
        orr     t, d2, d3
        orr     p, p, t
        orr     t, d4, d5
        orr     t, t, d6
        orr     p, p, t

// Turn p into a bitmask for "input is nonzero", so that we avoid doing
// -0 = p_448 and hence maintain strict modular reduction

        cmp     p, #0
        csetm   p, ne

// Since p_448 = [-1;-1;-1;n3;-1;-1;-1] with n3 = 0xfffffffeffffffff,
// subtract x from p_448 masked by p, using the mask itself for all the
// digits except the middle one. Since x <= p_448 there is no borrow out.

        and     t, p, #0xfffffffeffffffff
        subs    d0, p, d0
        sbcs    d1, p, d1
        sbcs    d2, p, d2
        sbcs    d3, t, d3
        sbcs    d4, p, d4
        sbcs    d5, p, d5
        sbc     d6, p, d6

// Write back the result

        stp     d0, d1, [z]
        stp     d2, d3, [z, #16]
        stp     d4, d5, [z, #32]
        str     d6, [z, #48]

// Return

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_neg_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
