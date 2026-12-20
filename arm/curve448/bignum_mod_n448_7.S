// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Reduce modulo basepoint order, z := x mod n_448
// Input x[7]; output z[7]
//
//    extern void bignum_mod_n448_7(uint64_t z[static 7],
//                                  const uint64_t x[static 7]);
//
// Reduction is modulo the order of the edwards448 basepoint, which is
// n_448 = 2^446 - 13818066809895115352007386748515426880336692474882178609894547503885
//
// Standard ARM ABI: X0 = z, X1 = x
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_mod_n448_7)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_mod_n448_7)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_mod_n448_7)
        .text
        .balign 4

#define z x0
#define x x1

// The input digits, which become the digits of the result

#define d0 x2
#define d1 x3
#define d2 x4
#define d3 x5
#define d4 x6
#define d5 x7
#define d6 x8

// The four digits of c = 2^446 - n_448 < 2^224

#define c0 x9
#define c1 x10
#define c2 x11
#define c3 x12

// The quotient estimate q, then other temporaries

#define q x13
#define h0 x14
#define h1 x15
#define h2 x16
#define h3 x17

// Re-using the input pointer once the input is loaded

#define t x1

// Loading large constants

#define movbig(nn,n3,n2,n1,n0)                                      \
        movz    nn, n0 __LF                                         \
        movk    nn, n1, lsl #16 __LF                                \
        movk    nn, n2, lsl #32 __LF                                \
        movk    nn, n3, lsl #48

S2N_BN_SYMBOL(bignum_mod_n448_7):
        CFI_START

// Load the input digits

        ldp     d0, d1, [x]
        ldp     d2, d3, [x, #16]
        ldp     d4, d5, [x, #32]
        ldr     d6, [x, #48]

// Load the four digits of c = 2^446 - n_448

        movbig( c0, #0xdc87, #0x3d6d, #0x54a7, #0xbb0d)
        movbig( c1, #0xde93, #0x3d8d, #0x723a, #0x70aa)
        movbig( c2, #0x3bb1, #0x24b6, #0x5129, #0xc96f)
        movz    c3, #0xdc16
        movk    c3, #0x8335, lsl #16

// Get the quotient q = floor(x / 2^446) <= 3 from the top digit, and
// reduce the top digit so that [d6;...;d0] = x mod 2^446

        lsr     q, d6, #62
        and     d6, d6, #0x3fffffffffffffff

// Form [h3;h2;h1;h0] = q * c < 2^226

        mul     h0, q, c0
        umulh   h1, q, c0
        mul     t, q, c1
        umulh   h2, q, c1
        adds    h1, h1, t
        mul     t, q, c2
        umulh   h3, q, c2
        adcs    h2, h2, t
        mul     t, q, c3
        adc     h3, h3, t

// Add it to x mod 2^446, giving [d6;...;d0] = v where v = x - q * n_448
// < 2^446 + 3 * c, so x mod n_448 is v or v - n_448.

        adds    d0, d0, h0
        adcs    d1, d1, h1
        adcs    d2, d2, h2
        adcs    d3, d3, h3
        adcs    d4, d4, xzr
        adcs    d5, d5, xzr
        adc     d6, d6, xzr

// Form [h2;h1;h0;c3;c2;c1;c0] = v + (2^448 - n_448) mod 2^448 where
// 2^448 - n_448 = 3 * 2^446 + c, with CF set exactly if v >= n_448, in
// which case it is v - n_448.

        mov     t, #0xc000000000000000
        adds    c0, d0, c0
        adcs    c1, d1, c1
        adcs    c2, d2, c2
        adcs    c3, d3, c3
        adcs    h0, d4, xzr
        adcs    h1, d5, xzr
        adcs    h2, d6, t

// Select the right one and write back

        csel    d0, c0, d0, cs
        csel    d1, c1, d1, cs
        csel    d2, c2, d2, cs
        csel    d3, c3, d3, cs
        csel    d4, h0, d4, cs
        csel    d5, h1, d5, cs
        csel    d6, h2, d6, cs

        stp     d0, d1, [z]
        stp     d2, d3, [z, #16]
        stp     d4, d5, [z, #32]
        str     d6, [z, #48]

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_mod_n448_7)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
