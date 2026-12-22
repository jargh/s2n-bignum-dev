// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Encode edwards448 point into compressed form as 456-bit number
// Input p[14]; output z[57] (bytes)
//
//    extern void edwards448_encode(uint8_t z[static 57],
//                                  const uint64_t p[static 14]);
//
// This assumes that the input buffer p points to a pair of 448-bit
// numbers x (at p) and y (at p+7) representing a point (x,y) on the
// edwards448 curve. It is assumed that both x and y are < p_448
// but there is no checking of this, nor of the fact that (x,y) is
// in fact on the curve.
//
// The output in z is a little-endian array of 57 bytes corresponding
// to the standard compressed encoding of a point as 2^455 * x_0 + y
// where x_0 is the least significant bit of x.
// See "https://datatracker.ietf.org/doc/html/rfc8032#section-5.2.2"
//
// Standard ARM ABI: X0 = z, X1 = p
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(edwards448_encode)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(edwards448_encode)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(edwards448_encode)
        .text
        .balign 4

#define z x0
#define p x1

#define y0 x2
#define y1 x3
#define y2 x4
#define y3 x5
#define y4 x6
#define y5 x7
#define y6 x8
#define y0short w2
#define y1short w3
#define y2short w4
#define y3short w5
#define y4short w6
#define y5short w7
#define y6short w8
#define xb x9
#define xbshort w9

S2N_BN_SYMBOL(edwards448_encode):
        CFI_START

// Load lowest word of x coordinate in xb and full y as [y6;...;y0].

        ldr     xb, [p]
        ldp     y0, y1, [p, #56]
        ldp     y2, y3, [p, #72]
        ldp     y4, y5, [p, #88]
        ldr     y6, [p, #104]

// The top byte of the encoding is just the LSB of x in its top bit

        ubfiz   xb, xb, #7, #1

// Write back in a byte-oriented fashion to be independent of endianness

        strb    y0short, [z]
        lsr     y0, y0, #8
        strb    y0short, [z, #1]
        lsr     y0, y0, #8
        strb    y0short, [z, #2]
        lsr     y0, y0, #8
        strb    y0short, [z, #3]
        lsr     y0, y0, #8
        strb    y0short, [z, #4]
        lsr     y0, y0, #8
        strb    y0short, [z, #5]
        lsr     y0, y0, #8
        strb    y0short, [z, #6]
        lsr     y0, y0, #8
        strb    y0short, [z, #7]

        strb    y1short, [z, #8]
        lsr     y1, y1, #8
        strb    y1short, [z, #9]
        lsr     y1, y1, #8
        strb    y1short, [z, #10]
        lsr     y1, y1, #8
        strb    y1short, [z, #11]
        lsr     y1, y1, #8
        strb    y1short, [z, #12]
        lsr     y1, y1, #8
        strb    y1short, [z, #13]
        lsr     y1, y1, #8
        strb    y1short, [z, #14]
        lsr     y1, y1, #8
        strb    y1short, [z, #15]

        strb    y2short, [z, #16]
        lsr     y2, y2, #8
        strb    y2short, [z, #17]
        lsr     y2, y2, #8
        strb    y2short, [z, #18]
        lsr     y2, y2, #8
        strb    y2short, [z, #19]
        lsr     y2, y2, #8
        strb    y2short, [z, #20]
        lsr     y2, y2, #8
        strb    y2short, [z, #21]
        lsr     y2, y2, #8
        strb    y2short, [z, #22]
        lsr     y2, y2, #8
        strb    y2short, [z, #23]

        strb    y3short, [z, #24]
        lsr     y3, y3, #8
        strb    y3short, [z, #25]
        lsr     y3, y3, #8
        strb    y3short, [z, #26]
        lsr     y3, y3, #8
        strb    y3short, [z, #27]
        lsr     y3, y3, #8
        strb    y3short, [z, #28]
        lsr     y3, y3, #8
        strb    y3short, [z, #29]
        lsr     y3, y3, #8
        strb    y3short, [z, #30]
        lsr     y3, y3, #8
        strb    y3short, [z, #31]

        strb    y4short, [z, #32]
        lsr     y4, y4, #8
        strb    y4short, [z, #33]
        lsr     y4, y4, #8
        strb    y4short, [z, #34]
        lsr     y4, y4, #8
        strb    y4short, [z, #35]
        lsr     y4, y4, #8
        strb    y4short, [z, #36]
        lsr     y4, y4, #8
        strb    y4short, [z, #37]
        lsr     y4, y4, #8
        strb    y4short, [z, #38]
        lsr     y4, y4, #8
        strb    y4short, [z, #39]

        strb    y5short, [z, #40]
        lsr     y5, y5, #8
        strb    y5short, [z, #41]
        lsr     y5, y5, #8
        strb    y5short, [z, #42]
        lsr     y5, y5, #8
        strb    y5short, [z, #43]
        lsr     y5, y5, #8
        strb    y5short, [z, #44]
        lsr     y5, y5, #8
        strb    y5short, [z, #45]
        lsr     y5, y5, #8
        strb    y5short, [z, #46]
        lsr     y5, y5, #8
        strb    y5short, [z, #47]

        strb    y6short, [z, #48]
        lsr     y6, y6, #8
        strb    y6short, [z, #49]
        lsr     y6, y6, #8
        strb    y6short, [z, #50]
        lsr     y6, y6, #8
        strb    y6short, [z, #51]
        lsr     y6, y6, #8
        strb    y6short, [z, #52]
        lsr     y6, y6, #8
        strb    y6short, [z, #53]
        lsr     y6, y6, #8
        strb    y6short, [z, #54]
        lsr     y6, y6, #8
        strb    y6short, [z, #55]

        strb    xbshort, [z, #56]

// Return

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(edwards448_encode)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
