// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Reduce modulo field characteristic, z := x mod p_448
// Input x[7]; output z[7]
//
//    extern void bignum_mod_p448_7(uint64_t z[static 7], const uint64_t x[static 7]);
//
// Standard ARM ABI: X0 = z, X1 = x
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_mod_p448_7)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_mod_p448_7)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_mod_p448_7)
        .text
        .balign 4

#define z x0
#define x x1

// Digits of the input

#define d0 x2
#define d1 x3
#define d2 x4
#define d3 x5
#define d4 x6
#define d5 x7
#define d6 x8

// Digits of the input minus p_448

#define n0 x9
#define n1 x10
#define n2 x11
#define n3 x12
#define n4 x13
#define n5 x14
#define n6 x15

// The constant 2^32, re-using the x pointer

#define k x1

S2N_BN_SYMBOL(bignum_mod_p448_7):
        CFI_START

// Load the input number

        ldp     d0, d1, [x]
        ldp     d2, d3, [x, #16]
        ldp     d4, d5, [x, #32]
        ldr     d6, [x, #48]

// Since x < 2^448 < 2 * p_448, at most one subtraction of p_448 is needed.
// Form s = (x + 2^224 + 1) mod 2^448 = (x - p_448) mod 2^448, with
// CF set <=> x + 2^224 + 1 >= 2^448 <=> x >= p_448.

        mov     k, #0x100000000
        adds    n0, d0, #1
        adcs    n1, d1, xzr
        adcs    n2, d2, xzr
        adcs    n3, d3, k
        adcs    n4, d4, xzr
        adcs    n5, d5, xzr
        adcs    n6, d6, xzr

// If x >= p_448 then s = x - p_448 is the answer, otherwise x itself

        csel    d0, n0, d0, cs
        csel    d1, n1, d1, cs
        csel    d2, n2, d2, cs
        csel    d3, n3, d3, cs
        csel    d4, n4, d4, cs
        csel    d5, n5, d5, cs
        csel    d6, n6, d6, cs

// Store the end result

        stp     d0, d1, [z]
        stp     d2, d3, [z, #16]
        stp     d4, d5, [z, #32]
        str     d6, [z, #48]

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_mod_p448_7)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
