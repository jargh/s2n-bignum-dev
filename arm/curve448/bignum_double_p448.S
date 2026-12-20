// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Double modulo p_448, z := (2 * x) mod p_448, assuming x reduced
// Input x[7]; output z[7]
//
//    extern void bignum_double_p448(uint64_t z[static 7],
//                                   const uint64_t x[static 7]);
//
// Standard ARM ABI: X0 = z, X1 = x
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_double_p448)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_double_p448)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_double_p448)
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

// Digits of 2 * x, with the top bit c

#define d0 x9
#define d1 x10
#define d2 x11
#define d3 x12
#define d4 x13
#define d5 x14
#define d6 x15
#define c x1

// The top four digits of 2 * x + 2^224, re-using those of x, and the
// constant 2^32 for forming them

#define n3 x5
#define n4 x6
#define n5 x7
#define n6 x8
#define k x2

S2N_BN_SYMBOL(bignum_double_p448):
        CFI_START

// Load the input and form 2 * x = 2^448 * c + [d6;d5;d4;d3;d2;d1;d0]
// by shifting. Since x < p_448, 2 * x < 2 * p_448 < 2^449, so c <= 1.

        ldp     a0, a1, [x]
        ldp     a2, a3, [x, #16]
        ldp     a4, a5, [x, #32]
        ldr     a6, [x, #48]
        lsl     d0, a0, #1
        extr    d1, a1, a0, #63
        extr    d2, a2, a1, #63
        extr    d3, a3, a2, #63
        extr    d4, a4, a3, #63
        extr    d5, a5, a4, #63
        extr    d6, a6, a5, #63
        lsr     c, a6, #63

// We have 2 * x >= p_448 <=> 2 * x + 2^224 + 1 >= 2^448. Since d0 is even,
// adding 1 to it never carries, so only the top four digits need a carry
// chain: form [n6;n5;n4;n3] = [d6;d5;d4;d3] + 2^32, then add c to the
// carry-out, setting ZF <=> 2 * x < p_448. (At most one of c and the
// carry-out is set, since when c = 1 the sum is 2 * x - p_448 < 2^448.)

        mov     k, #0x100000000
        adds    n3, d3, k
        adcs    n4, d4, xzr
        adcs    n5, d5, xzr
        adcs    n6, d6, xzr
        adcs    xzr, c, xzr

// If 2 * x >= p_448 then the answer is the low 448 bits of
// 2 * x + 2^224 + 1, which is [n6;n5;n4;n3;d2;d1;d0+1], and otherwise
// it is 2 * x = [d6;d5;d4;d3;d2;d1;d0], so select accordingly.

        cinc    d0, d0, ne
        csel    d3, n3, d3, ne
        csel    d4, n4, d4, ne
        csel    d5, n5, d5, ne
        csel    d6, n6, d6, ne

// Store the result

        stp     d0, d1, [z]
        stp     d2, d3, [z, #16]
        stp     d4, d5, [z, #32]
        str     d6, [z, #48]

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_double_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
