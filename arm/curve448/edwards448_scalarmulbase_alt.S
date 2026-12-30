// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Scalar multiplication for the edwards448 standard basepoint
// Input scalar[7]; output res[14]
//
// extern void edwards448_scalarmulbase_alt
//   (uint64_t res[static 14],const uint64_t scalar[static 7]);
//
// Given a scalar n, returns the point (X,Y) = n * B where B = (...,...) is
// the standard basepoint for the edwards448 (Ed448) curve of RFC 8032. Any
// 448-bit scalar can be used. The output is in affine form, X and Y each
// reduced mod p_448 = 2^448 - 2^224 - 1 (7 little-endian words each).
//
// The method is a signed comb (after Mike Hamburg, "Fast and compact
// elliptic-curve cryptography", Section 3.3) with 5 blocks of 6 teeth of
// spacing 15, computed with the complete extended-coordinate formulas on
// edwards448 itself, so no case is exceptional. With c0 = 2^450 - 1 -
// 16 * n_448 and e = (k + c0) MOD 2, the recoded scalar u = (k + c0 + e *
// n_448) / 2 < 2^450 satisfies sum_{p < 450} (2 * u_p - 1) * 2^p =
// k - (16 - e) * n_448, i.e. k modulo the order n_448 of B. Position
// p = 90 * m + 15 * t + i (t < 6, i < 15) is tooth t of block m in round i,
// and for i = 14 down to 0 the comb doubles the accumulator (except in the
// first round) and adds d(m,i) * B for m = 4, ..., 0, where
// d(m,i) = sum_t (2 * u_{90m+15t+i} - 1) * 2^(90m+15t). Each d(m,i) * B is
// a precomputed affine point (the digit with its top tooth +1, indexed by
// the other teeth) or its negation.
//
// All 75 table lookups are done first, in constant time. The table holds
// byte q of the 32 entries of a block together (a byte plane), so that one
// NEON TBL instruction, with the indices of the 15 rounds, selects byte q
// of the entries of a block for all the rounds. The entries are (x + h,
// y + h, k + h) mod p_448 with h = 2^223 and k = d * x * y, in radix 2^56
// (8 limbs each), and the selection complements the 56-bit limbs of x and
// k for a negation and then adds p_448 - h limb by limb, which gives
// values congruent to x, y and k (or to -x, y and -k) with limbs below
// 2^57, in a buffer of the 75 selected entries. The field arithmetic of
// the point operations is inline, in radix 2^56 (8 limbs per field
// element, not fully reduced). In each half of a point operation, two of
// the four multiplications or squarings are done as a pair by NEON
// instructions in radix 2^28 and the other two by scalar instructions,
// interleaved with them. The final inversion is a call of a local copy of
// bignum_inv_p448.
//
// Standard ARM ABI: X0 = res, X1 = scalar
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(edwards448_scalarmulbase_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(edwards448_scalarmulbase_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(edwards448_scalarmulbase_alt)

        .text
        .balign 4

// Stack layout (offsets from sp in the main code), with field elements in
// radix 2^56 (8 words each):
//
//   sp + 0     scratch of the field operations (128 bytes)
//   sp + 128   temporaries T0, ..., T5
//   sp + 512   (= x0) the accumulator X, Y, Z, T (extended coordinates),
//              and a temporary T6 at sp + 960
//   sp + 1024  the recoded scalar u (8 words)
//   sp + 1096  the result pointer
//   sp + 1104  the pointer to the next selected entry
//   sp + 1112  the round counter
//   sp + 1120  Z in 7 words for the inverse, and its inverse
//   sp + 1184  two 320-byte buffers of the NEON multiplications
//   sp + 1824  the selection records: for block m, at 96 * (4 - m), the
//              index and mask vectors of x, y (mask 0) and k, 32 bytes each
//   sp + 2304  the selected entries x, y, k (192 bytes): for round i and
//              block m at 960 * (14 - i) + 192 * (4 - m)
//
// The local subroutine for the inverse uses 304 bytes below sp.

S2N_BN_SYMBOL(edwards448_scalarmulbase_alt):
        CFI_START

// Save registers and make room for temporaries

        CFI_PUSH2N(x19,x20,160)
        CFI_STACKSAVE2X(x21,x22,16,24)
        CFI_STACKSAVE2X(x23,x24,32,40)
        CFI_STACKSAVE2X(x25,x26,48,56)
        CFI_STACKSAVE2X(x27,x28,64,72)
        CFI_STACKSAVE2X(x29,x30,80,88)
        CFI_STACKSAVE2X(d8,d9,96,104)
        CFI_STACKSAVE2X(d10,d11,112,120)
        CFI_STACKSAVE2X(d12,d13,128,136)
        CFI_STACKSAVE2X(d14,d15,144,152)
        CFI_DEC_SP(16384)
        CFI_DEC_SP(320)

// Save the result pointer and recode the scalar into u (8 words)

        str     x0, [sp, #1096]
        ldp     x4, x5, [x1]
        ldp     x6, x7, [x1, #16]
        ldp     x8, x9, [x1, #32]
        ldr     x10, [x1, #48]
        and     x11, x4, #0x1
        sub     x11, x11, #1
        movz    x12, #0xb0cf, lsl #0
        movk    x12, #0x4a7b, lsl #16
        movk    x12, #0xd6d5, lsl #32
        movk    x12, #0xc873, lsl #48
        movz    x13, #0xaad, lsl #0
        movk    x13, #0x23a7, lsl #16
        movk    x13, #0xd8d7, lsl #32
        movk    x13, #0xe933, lsl #48
        movz    x14, #0x96fd, lsl #0
        movk    x14, #0x129c, lsl #16
        movk    x14, #0x4b65, lsl #32
        movk    x14, #0xbb12, lsl #48
        movz    x15, #0xc163, lsl #0
        movk    x15, #0x335d, lsl #16
        movk    x15, #0x8, lsl #32
        adds    x4, x4, x12
        adcs    x5, x5, x13
        adcs    x6, x6, x14
        adcs    x7, x7, x15
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x10, x10, xzr
        adc     x12, xzr, xzr
        movz    x13, #0x44f3, lsl #0
        movk    x13, #0xab58, lsl #16
        movk    x13, #0xc292, lsl #32
        movk    x13, #0x2378, lsl #48
        and     x13, x13, x11
        movz    x14, #0x8f55, lsl #0
        movk    x14, #0x8dc5, lsl #16
        movk    x14, #0xc272, lsl #32
        movk    x14, #0x216c, lsl #48
        and     x14, x14, x11
        movz    x15, #0x3690, lsl #0
        movk    x15, #0xaed6, lsl #16
        movk    x15, #0xdb49, lsl #32
        movk    x15, #0xc44e, lsl #48
        and     x15, x15, x11
        movz    x16, #0x23e9, lsl #0
        movk    x16, #0x7cca, lsl #16
        movk    x16, #0xffff, lsl #32
        movk    x16, #0xffff, lsl #48
        and     x16, x16, x11
        movz    x17, #0xffff, lsl #0
        movk    x17, #0xffff, lsl #16
        movk    x17, #0xffff, lsl #32
        movk    x17, #0x3fff, lsl #48
        and     x17, x17, x11
        adds    x4, x4, x13
        adcs    x5, x5, x14
        adcs    x6, x6, x15
        adcs    x7, x7, x16
        adcs    x8, x8, x11
        adcs    x9, x9, x11
        adcs    x10, x10, x17
        adc     x11, x12, xzr
        extr    x4, x5, x4, #1
        extr    x5, x6, x5, #1
        extr    x6, x7, x6, #1
        extr    x7, x8, x7, #1
        extr    x8, x9, x8, #1
        extr    x9, x10, x9, #1
        extr    x10, x11, x10, #1
        lsr     x11, x11, #1
        add     x12, sp, #1024
        stp     x4, x5, [x12]
        stp     x6, x7, [x12, #16]
        stp     x8, x9, [x12, #32]
        stp     x10, x11, [x12, #48]

// The selection records. For block m and round i, the 6 teeth bits
// v_t = bit 90 * m + 15 * t + i of u give the index (v_0..v_4 if v_5 = 1,
// else their complement) and the mask (0 if v_5 = 1, else 255) of lane i
// (lane 15 is index 31, mask 255, and is not used), gathered for 8 rounds
// at a time by an 8x8 bit transpose.

        add     x4, sp, #1024
        movz    x5, #0xaa, lsl #0
        movk    x5, #0xaa, lsl #16
        movk    x5, #0xaa, lsl #32
        movk    x5, #0xaa, lsl #48
        movz    x6, #0xcccc, lsl #0
        movk    x6, #0xcccc, lsl #32
        movz    x7, #0xf0f0, lsl #0
        movk    x7, #0xf0f0, lsl #16
        add     x8, sp, #1824
        ldp     x9, x10, [x4, #32]
        ubfx    x11, x10, #40, #8
        ubfx    x12, x10, #55, #8
        orr     x11, x11, x12, lsl #8
        ldp     x12, x13, [x4, #48]
        ubfx    x14, x12, #6, #8
        orr     x11, x11, x14, lsl #16
        ubfx    x14, x12, #21, #8
        orr     x11, x11, x14, lsl #24
        ubfx    x14, x12, #36, #8
        orr     x11, x11, x14, lsl #32
        ubfx    x14, x12, #51, #8
        orr     x11, x11, x14, lsl #40
        eor     x14, x11, x11, lsr #7
        and     x14, x14, x5
        eor     x11, x11, x14
        eor     x11, x11, x14, lsl #7
        eor     x14, x11, x11, lsr #14
        and     x14, x14, x6
        eor     x11, x11, x14
        eor     x11, x11, x14, lsl #14
        eor     x14, x11, x11, lsr #28
        and     x14, x14, x7
        eor     x11, x11, x14
        eor     x11, x11, x14, lsl #28
        and     x14, x11, #0x2020202020202020
        lsl     x15, x14, #3
        sub     x14, x15, x14, lsr #5
        mvn     x15, x14
        eon     x11, x11, x14
        and     x11, x11, #0x1f1f1f1f1f1f1f1f
        ubfx    x14, x10, #48, #7
        extr    x16, x12, x10, #63
        ubfx    x16, x16, #0, #7
        orr     x14, x14, x16, lsl #8
        ubfx    x16, x12, #14, #7
        orr     x14, x14, x16, lsl #16
        ubfx    x16, x12, #29, #7
        orr     x14, x14, x16, lsl #24
        ubfx    x16, x12, #44, #7
        orr     x14, x14, x16, lsl #32
        extr    x12, x13, x12, #59
        ubfx    x12, x12, #0, #7
        orr     x12, x14, x12, lsl #40
        eor     x13, x12, x12, lsr #7
        and     x13, x13, x5
        eor     x12, x12, x13
        eor     x12, x12, x13, lsl #7
        eor     x13, x12, x12, lsr #14
        and     x13, x13, x6
        eor     x12, x12, x13
        eor     x12, x12, x13, lsl #14
        eor     x13, x12, x12, lsr #28
        and     x13, x13, x7
        eor     x12, x12, x13
        eor     x12, x12, x13, lsl #28
        and     x13, x12, #0x2020202020202020
        lsl     x14, x13, #3
        sub     x13, x14, x13, lsr #5
        mvn     x14, x13
        eon     x12, x12, x13
        and     x12, x12, #0x1f1f1f1f1f1f1f1f
        stp     x11, x12, [x8]
        stp     x15, x14, [x8, #16]
        stp     x11, x12, [x8, #32]
        stp     xzr, xzr, [x8, #48]
        stp     x11, x12, [x8, #64]
        stp     x15, x14, [x8, #80]
        ubfx    x11, x9, #14, #8
        ubfx    x12, x9, #29, #8
        orr     x11, x11, x12, lsl #8
        ubfx    x12, x9, #44, #8
        orr     x11, x11, x12, lsl #16
        extr    x12, x10, x9, #59
        ubfx    x12, x12, #0, #8
        orr     x11, x11, x12, lsl #24
        ubfx    x12, x10, #10, #8
        orr     x11, x11, x12, lsl #32
        ubfx    x12, x10, #25, #8
        orr     x11, x11, x12, lsl #40
        eor     x12, x11, x11, lsr #7
        and     x12, x12, x5
        eor     x11, x11, x12
        eor     x11, x11, x12, lsl #7
        eor     x12, x11, x11, lsr #14
        and     x12, x12, x6
        eor     x11, x11, x12
        eor     x11, x11, x12, lsl #14
        eor     x12, x11, x11, lsr #28
        and     x12, x12, x7
        eor     x11, x11, x12
        eor     x11, x11, x12, lsl #28
        and     x12, x11, #0x2020202020202020
        lsl     x13, x12, #3
        sub     x12, x13, x12, lsr #5
        mvn     x13, x12
        eon     x11, x11, x12
        and     x11, x11, #0x1f1f1f1f1f1f1f1f
        ubfx    x12, x9, #22, #7
        ubfx    x14, x9, #37, #7
        orr     x12, x12, x14, lsl #8
        ubfx    x14, x9, #52, #7
        orr     x12, x12, x14, lsl #16
        ubfx    x14, x10, #3, #7
        orr     x12, x12, x14, lsl #24
        ubfx    x14, x10, #18, #7
        orr     x12, x12, x14, lsl #32
        ubfx    x10, x10, #33, #7
        orr     x10, x12, x10, lsl #40
        eor     x12, x10, x10, lsr #7
        and     x12, x12, x5
        eor     x10, x10, x12
        eor     x10, x10, x12, lsl #7
        eor     x12, x10, x10, lsr #14
        and     x12, x12, x6
        eor     x10, x10, x12
        eor     x10, x10, x12, lsl #14
        eor     x12, x10, x10, lsr #28
        and     x12, x12, x7
        eor     x10, x10, x12
        eor     x10, x10, x12, lsl #28
        and     x12, x10, #0x2020202020202020
        lsl     x14, x12, #3
        sub     x12, x14, x12, lsr #5
        mvn     x14, x12
        eon     x10, x10, x12
        and     x10, x10, #0x1f1f1f1f1f1f1f1f
        stp     x11, x10, [x8, #96]
        stp     x13, x14, [x8, #112]
        stp     x11, x10, [x8, #128]
        stp     xzr, xzr, [x8, #144]
        stp     x11, x10, [x8, #160]
        stp     x13, x14, [x8, #176]
        ldp     x10, x11, [x4, #16]
        ubfx    x12, x10, #52, #8
        ubfx    x13, x11, #3, #8
        orr     x12, x12, x13, lsl #8
        ubfx    x13, x11, #18, #8
        orr     x12, x12, x13, lsl #16
        ubfx    x13, x11, #33, #8
        orr     x12, x12, x13, lsl #24
        ubfx    x13, x11, #48, #8
        orr     x12, x12, x13, lsl #32
        extr    x13, x9, x11, #63
        ubfx    x13, x13, #0, #8
        orr     x12, x12, x13, lsl #40
        eor     x13, x12, x12, lsr #7
        and     x13, x13, x5
        eor     x12, x12, x13
        eor     x12, x12, x13, lsl #7
        eor     x13, x12, x12, lsr #14
        and     x13, x13, x6
        eor     x12, x12, x13
        eor     x12, x12, x13, lsl #14
        eor     x13, x12, x12, lsr #28
        and     x13, x13, x7
        eor     x12, x12, x13
        eor     x12, x12, x13, lsl #28
        and     x13, x12, #0x2020202020202020
        lsl     x14, x13, #3
        sub     x13, x14, x13, lsr #5
        mvn     x14, x13
        eon     x12, x12, x13
        and     x12, x12, #0x1f1f1f1f1f1f1f1f
        extr    x13, x11, x10, #60
        ubfx    x13, x13, #0, #7
        ubfx    x15, x11, #11, #7
        orr     x13, x13, x15, lsl #8
        ubfx    x15, x11, #26, #7
        orr     x13, x13, x15, lsl #16
        ubfx    x15, x11, #41, #7
        orr     x13, x13, x15, lsl #24
        ubfx    x11, x11, #56, #7
        orr     x11, x13, x11, lsl #32
        ubfx    x9, x9, #7, #7
        orr     x9, x11, x9, lsl #40
        eor     x11, x9, x9, lsr #7
        and     x11, x11, x5
        eor     x9, x9, x11
        eor     x9, x9, x11, lsl #7
        eor     x11, x9, x9, lsr #14
        and     x11, x11, x6
        eor     x9, x9, x11
        eor     x9, x9, x11, lsl #14
        eor     x11, x9, x9, lsr #28
        and     x11, x11, x7
        eor     x9, x9, x11
        eor     x9, x9, x11, lsl #28
        and     x11, x9, #0x2020202020202020
        lsl     x13, x11, #3
        sub     x11, x13, x11, lsr #5
        mvn     x13, x11
        eon     x9, x9, x11
        and     x9, x9, #0x1f1f1f1f1f1f1f1f
        stp     x12, x9, [x8, #192]
        stp     x14, x13, [x8, #208]
        stp     x12, x9, [x8, #224]
        stp     xzr, xzr, [x8, #240]
        stp     x12, x9, [x8, #256]
        stp     x14, x13, [x8, #272]
        ldp     x4, x9, [x4]
        ubfx    x11, x9, #26, #8
        ubfx    x12, x9, #41, #8
        orr     x11, x11, x12, lsl #8
        ubfx    x12, x9, #56, #8
        orr     x11, x11, x12, lsl #16
        ubfx    x12, x10, #7, #8
        orr     x11, x11, x12, lsl #24
        ubfx    x12, x10, #22, #8
        orr     x11, x11, x12, lsl #32
        ubfx    x12, x10, #37, #8
        orr     x11, x11, x12, lsl #40
        eor     x12, x11, x11, lsr #7
        and     x12, x12, x5
        eor     x11, x11, x12
        eor     x11, x11, x12, lsl #7
        eor     x12, x11, x11, lsr #14
        and     x12, x12, x6
        eor     x11, x11, x12
        eor     x11, x11, x12, lsl #14
        eor     x12, x11, x11, lsr #28
        and     x12, x12, x7
        eor     x11, x11, x12
        eor     x11, x11, x12, lsl #28
        and     x12, x11, #0x2020202020202020
        lsl     x13, x12, #3
        sub     x12, x13, x12, lsr #5
        mvn     x13, x12
        eon     x11, x11, x12
        and     x11, x11, #0x1f1f1f1f1f1f1f1f
        ubfx    x12, x9, #34, #7
        ubfx    x14, x9, #49, #7
        orr     x12, x12, x14, lsl #8
        ubfx    x14, x10, #0, #7
        orr     x12, x12, x14, lsl #16
        ubfx    x14, x10, #15, #7
        orr     x12, x12, x14, lsl #24
        ubfx    x14, x10, #30, #7
        orr     x12, x12, x14, lsl #32
        ubfx    x10, x10, #45, #7
        orr     x10, x12, x10, lsl #40
        eor     x12, x10, x10, lsr #7
        and     x12, x12, x5
        eor     x10, x10, x12
        eor     x10, x10, x12, lsl #7
        eor     x12, x10, x10, lsr #14
        and     x12, x12, x6
        eor     x10, x10, x12
        eor     x10, x10, x12, lsl #14
        eor     x12, x10, x10, lsr #28
        and     x12, x12, x7
        eor     x10, x10, x12
        eor     x10, x10, x12, lsl #28
        and     x12, x10, #0x2020202020202020
        lsl     x14, x12, #3
        sub     x12, x14, x12, lsr #5
        mvn     x14, x12
        eon     x10, x10, x12
        and     x10, x10, #0x1f1f1f1f1f1f1f1f
        stp     x11, x10, [x8, #288]
        stp     x13, x14, [x8, #304]
        stp     x11, x10, [x8, #320]
        stp     xzr, xzr, [x8, #336]
        stp     x11, x10, [x8, #352]
        stp     x13, x14, [x8, #368]
        ubfx    x10, x4, #0, #8
        ubfx    x11, x4, #15, #8
        orr     x10, x10, x11, lsl #8
        ubfx    x11, x4, #30, #8
        orr     x10, x10, x11, lsl #16
        ubfx    x11, x4, #45, #8
        orr     x10, x10, x11, lsl #24
        extr    x11, x9, x4, #60
        ubfx    x11, x11, #0, #8
        orr     x10, x10, x11, lsl #32
        ubfx    x11, x9, #11, #8
        orr     x10, x10, x11, lsl #40
        eor     x11, x10, x10, lsr #7
        and     x11, x11, x5
        eor     x10, x10, x11
        eor     x10, x10, x11, lsl #7
        eor     x11, x10, x10, lsr #14
        and     x11, x11, x6
        eor     x10, x10, x11
        eor     x10, x10, x11, lsl #14
        eor     x11, x10, x10, lsr #28
        and     x11, x11, x7
        eor     x10, x10, x11
        eor     x10, x10, x11, lsl #28
        and     x11, x10, #0x2020202020202020
        lsl     x12, x11, #3
        sub     x11, x12, x11, lsr #5
        mvn     x12, x11
        eon     x10, x10, x11
        and     x10, x10, #0x1f1f1f1f1f1f1f1f
        ubfx    x11, x4, #8, #7
        ubfx    x13, x4, #23, #7
        orr     x11, x11, x13, lsl #8
        ubfx    x13, x4, #38, #7
        orr     x11, x11, x13, lsl #16
        ubfx    x4, x4, #53, #7
        orr     x4, x11, x4, lsl #24
        ubfx    x11, x9, #4, #7
        orr     x4, x4, x11, lsl #32
        ubfx    x9, x9, #19, #7
        orr     x4, x4, x9, lsl #40
        eor     x9, x4, x4, lsr #7
        and     x5, x9, x5
        eor     x4, x4, x5
        eor     x4, x4, x5, lsl #7
        eor     x5, x4, x4, lsr #14
        and     x5, x5, x6
        eor     x4, x4, x5
        eor     x4, x4, x5, lsl #14
        eor     x5, x4, x4, lsr #28
        and     x5, x5, x7
        eor     x4, x4, x5
        eor     x4, x4, x5, lsl #28
        and     x5, x4, #0x2020202020202020
        lsl     x6, x5, #3
        sub     x5, x6, x5, lsr #5
        mvn     x6, x5
        eon     x4, x4, x5
        and     x4, x4, #0x1f1f1f1f1f1f1f1f
        stp     x10, x4, [x8, #384]
        stp     x12, x6, [x8, #400]
        stp     x10, x4, [x8, #416]
        stp     xzr, xzr, [x8, #432]
        stp     x10, x4, [x8, #448]
        stp     x12, x6, [x8, #464]

// The selection: iteration t (block m = 4 - t / 3, part t mod 3 of x, y,
// k) looks up the 64 byte planes of the part with the index vector, XORs
// all but the top byte of each limb with the mask vector, transposes the
// planes 16 at a time into lanes, adds p_448 - h to the limbs and stores
// the part of round i at 960 * (14 - i) + 64 * t in the buffer.

#if defined(__ELF__)
        adrp    x1, S2N_BN_SYMBOL(edwards448_scalarmulbase_alt_table)
        add     x1, x1, :lo12:S2N_BN_SYMBOL(edwards448_scalarmulbase_alt_table)
#else
        adrp    x1, S2N_BN_SYMBOL(edwards448_scalarmulbase_alt_table)@PAGE
        add     x1, x1, S2N_BN_SYMBOL(edwards448_scalarmulbase_alt_table)@PAGEOFF
#endif
        add     x2, sp, #1824
        add     x3, sp, #2304
        mov     x4, #15
        movi    v28.2d, #0x00ffffffffffffff
        movi    v29.2d, #0x00ffffffffffffff
        movi    v30.2d, #0x00ffffffffffffff
        mov     x5, #0x7fffffffffffff
        mov     v29.d[1], x5
        mov     x5, #0xfffffffffffffe
        mov     v30.d[0], x5
Ledwards448_scalarmulbase_alt_tblloop:
        ldp     q26, q27, [x2], #32
        ldp     q16, q17, [x1], #32
        tbl     v0.16b, {v16.16b, v17.16b}, v26.16b
        eor     v0.16b, v0.16b, v27.16b
        ldp     q18, q19, [x1], #32
        tbl     v1.16b, {v18.16b, v19.16b}, v26.16b
        eor     v1.16b, v1.16b, v27.16b
        ldp     q20, q21, [x1], #32
        tbl     v2.16b, {v20.16b, v21.16b}, v26.16b
        eor     v2.16b, v2.16b, v27.16b
        ldp     q22, q23, [x1], #32
        tbl     v3.16b, {v22.16b, v23.16b}, v26.16b
        eor     v3.16b, v3.16b, v27.16b
        ldp     q16, q17, [x1], #32
        tbl     v4.16b, {v16.16b, v17.16b}, v26.16b
        eor     v4.16b, v4.16b, v27.16b
        ldp     q18, q19, [x1], #32
        tbl     v5.16b, {v18.16b, v19.16b}, v26.16b
        eor     v5.16b, v5.16b, v27.16b
        ldp     q20, q21, [x1], #32
        tbl     v6.16b, {v20.16b, v21.16b}, v26.16b
        eor     v6.16b, v6.16b, v27.16b
        ldp     q22, q23, [x1], #32
        tbl     v7.16b, {v22.16b, v23.16b}, v26.16b
        ldp     q16, q17, [x1], #32
        tbl     v8.16b, {v16.16b, v17.16b}, v26.16b
        eor     v8.16b, v8.16b, v27.16b
        ldp     q18, q19, [x1], #32
        tbl     v9.16b, {v18.16b, v19.16b}, v26.16b
        eor     v9.16b, v9.16b, v27.16b
        ldp     q20, q21, [x1], #32
        tbl     v10.16b, {v20.16b, v21.16b}, v26.16b
        eor     v10.16b, v10.16b, v27.16b
        ldp     q22, q23, [x1], #32
        tbl     v11.16b, {v22.16b, v23.16b}, v26.16b
        eor     v11.16b, v11.16b, v27.16b
        ldp     q16, q17, [x1], #32
        tbl     v12.16b, {v16.16b, v17.16b}, v26.16b
        eor     v12.16b, v12.16b, v27.16b
        ldp     q18, q19, [x1], #32
        tbl     v13.16b, {v18.16b, v19.16b}, v26.16b
        eor     v13.16b, v13.16b, v27.16b
        ldp     q20, q21, [x1], #32
        tbl     v14.16b, {v20.16b, v21.16b}, v26.16b
        eor     v14.16b, v14.16b, v27.16b
        ldp     q22, q23, [x1], #32
        tbl     v15.16b, {v22.16b, v23.16b}, v26.16b
        zip1    v24.16b, v0.16b, v8.16b
        zip2    v0.16b, v0.16b, v8.16b
        zip1    v8.16b, v1.16b, v9.16b
        zip2    v1.16b, v1.16b, v9.16b
        zip1    v9.16b, v2.16b, v10.16b
        zip2    v2.16b, v2.16b, v10.16b
        zip1    v10.16b, v3.16b, v11.16b
        zip2    v3.16b, v3.16b, v11.16b
        zip1    v11.16b, v4.16b, v12.16b
        zip2    v4.16b, v4.16b, v12.16b
        zip1    v12.16b, v5.16b, v13.16b
        zip2    v5.16b, v5.16b, v13.16b
        zip1    v13.16b, v6.16b, v14.16b
        zip2    v6.16b, v6.16b, v14.16b
        zip1    v14.16b, v7.16b, v15.16b
        zip2    v7.16b, v7.16b, v15.16b
        zip1    v15.16b, v24.16b, v11.16b
        zip2    v24.16b, v24.16b, v11.16b
        zip1    v11.16b, v0.16b, v4.16b
        zip2    v0.16b, v0.16b, v4.16b
        zip1    v4.16b, v8.16b, v12.16b
        zip2    v8.16b, v8.16b, v12.16b
        zip1    v12.16b, v1.16b, v5.16b
        zip2    v1.16b, v1.16b, v5.16b
        zip1    v5.16b, v9.16b, v13.16b
        zip2    v9.16b, v9.16b, v13.16b
        zip1    v13.16b, v2.16b, v6.16b
        zip2    v2.16b, v2.16b, v6.16b
        zip1    v6.16b, v10.16b, v14.16b
        zip2    v10.16b, v10.16b, v14.16b
        zip1    v14.16b, v3.16b, v7.16b
        zip2    v3.16b, v3.16b, v7.16b
        zip1    v7.16b, v15.16b, v5.16b
        zip2    v15.16b, v15.16b, v5.16b
        zip1    v5.16b, v24.16b, v9.16b
        zip2    v24.16b, v24.16b, v9.16b
        zip1    v9.16b, v11.16b, v13.16b
        zip2    v11.16b, v11.16b, v13.16b
        zip1    v13.16b, v0.16b, v2.16b
        zip2    v0.16b, v0.16b, v2.16b
        zip1    v2.16b, v4.16b, v6.16b
        zip2    v4.16b, v4.16b, v6.16b
        zip1    v6.16b, v8.16b, v10.16b
        zip2    v8.16b, v8.16b, v10.16b
        zip1    v10.16b, v12.16b, v14.16b
        zip2    v12.16b, v12.16b, v14.16b
        zip1    v14.16b, v1.16b, v3.16b
        zip2    v1.16b, v1.16b, v3.16b
        zip1    v3.16b, v7.16b, v2.16b
        zip2    v7.16b, v7.16b, v2.16b
        zip1    v2.16b, v15.16b, v4.16b
        zip2    v15.16b, v15.16b, v4.16b
        zip1    v4.16b, v5.16b, v6.16b
        zip2    v5.16b, v5.16b, v6.16b
        zip1    v6.16b, v24.16b, v8.16b
        zip2    v24.16b, v24.16b, v8.16b
        zip1    v8.16b, v9.16b, v10.16b
        zip2    v9.16b, v9.16b, v10.16b
        zip1    v10.16b, v11.16b, v12.16b
        zip2    v11.16b, v11.16b, v12.16b
        zip1    v12.16b, v13.16b, v14.16b
        zip2    v13.16b, v13.16b, v14.16b
        zip1    v14.16b, v0.16b, v1.16b
        zip2    v0.16b, v0.16b, v1.16b
        add     v3.2d, v3.2d, v28.2d
        str     q3, [x3, #13440]
        add     v7.2d, v7.2d, v28.2d
        str     q7, [x3, #12480]
        add     v2.2d, v2.2d, v28.2d
        str     q2, [x3, #11520]
        add     v15.2d, v15.2d, v28.2d
        str     q15, [x3, #10560]
        add     v4.2d, v4.2d, v28.2d
        str     q4, [x3, #9600]
        add     v5.2d, v5.2d, v28.2d
        str     q5, [x3, #8640]
        add     v6.2d, v6.2d, v28.2d
        str     q6, [x3, #7680]
        add     v24.2d, v24.2d, v28.2d
        str     q24, [x3, #6720]
        add     v8.2d, v8.2d, v28.2d
        str     q8, [x3, #5760]
        add     v9.2d, v9.2d, v28.2d
        str     q9, [x3, #4800]
        add     v10.2d, v10.2d, v28.2d
        str     q10, [x3, #3840]
        add     v11.2d, v11.2d, v28.2d
        str     q11, [x3, #2880]
        add     v12.2d, v12.2d, v28.2d
        str     q12, [x3, #1920]
        add     v13.2d, v13.2d, v28.2d
        str     q13, [x3, #960]
        add     v14.2d, v14.2d, v28.2d
        str     q14, [x3, #0]
        ldp     q16, q17, [x1], #32
        tbl     v0.16b, {v16.16b, v17.16b}, v26.16b
        eor     v0.16b, v0.16b, v27.16b
        ldp     q18, q19, [x1], #32
        tbl     v1.16b, {v18.16b, v19.16b}, v26.16b
        eor     v1.16b, v1.16b, v27.16b
        ldp     q20, q21, [x1], #32
        tbl     v2.16b, {v20.16b, v21.16b}, v26.16b
        eor     v2.16b, v2.16b, v27.16b
        ldp     q22, q23, [x1], #32
        tbl     v3.16b, {v22.16b, v23.16b}, v26.16b
        eor     v3.16b, v3.16b, v27.16b
        ldp     q16, q17, [x1], #32
        tbl     v4.16b, {v16.16b, v17.16b}, v26.16b
        eor     v4.16b, v4.16b, v27.16b
        ldp     q18, q19, [x1], #32
        tbl     v5.16b, {v18.16b, v19.16b}, v26.16b
        eor     v5.16b, v5.16b, v27.16b
        ldp     q20, q21, [x1], #32
        tbl     v6.16b, {v20.16b, v21.16b}, v26.16b
        eor     v6.16b, v6.16b, v27.16b
        ldp     q22, q23, [x1], #32
        tbl     v7.16b, {v22.16b, v23.16b}, v26.16b
        ldp     q16, q17, [x1], #32
        tbl     v8.16b, {v16.16b, v17.16b}, v26.16b
        eor     v8.16b, v8.16b, v27.16b
        ldp     q18, q19, [x1], #32
        tbl     v9.16b, {v18.16b, v19.16b}, v26.16b
        eor     v9.16b, v9.16b, v27.16b
        ldp     q20, q21, [x1], #32
        tbl     v10.16b, {v20.16b, v21.16b}, v26.16b
        eor     v10.16b, v10.16b, v27.16b
        ldp     q22, q23, [x1], #32
        tbl     v11.16b, {v22.16b, v23.16b}, v26.16b
        eor     v11.16b, v11.16b, v27.16b
        ldp     q16, q17, [x1], #32
        tbl     v12.16b, {v16.16b, v17.16b}, v26.16b
        eor     v12.16b, v12.16b, v27.16b
        ldp     q18, q19, [x1], #32
        tbl     v13.16b, {v18.16b, v19.16b}, v26.16b
        eor     v13.16b, v13.16b, v27.16b
        ldp     q20, q21, [x1], #32
        tbl     v14.16b, {v20.16b, v21.16b}, v26.16b
        eor     v14.16b, v14.16b, v27.16b
        ldp     q22, q23, [x1], #32
        tbl     v15.16b, {v22.16b, v23.16b}, v26.16b
        zip1    v24.16b, v0.16b, v8.16b
        zip2    v0.16b, v0.16b, v8.16b
        zip1    v8.16b, v1.16b, v9.16b
        zip2    v1.16b, v1.16b, v9.16b
        zip1    v9.16b, v2.16b, v10.16b
        zip2    v2.16b, v2.16b, v10.16b
        zip1    v10.16b, v3.16b, v11.16b
        zip2    v3.16b, v3.16b, v11.16b
        zip1    v11.16b, v4.16b, v12.16b
        zip2    v4.16b, v4.16b, v12.16b
        zip1    v12.16b, v5.16b, v13.16b
        zip2    v5.16b, v5.16b, v13.16b
        zip1    v13.16b, v6.16b, v14.16b
        zip2    v6.16b, v6.16b, v14.16b
        zip1    v14.16b, v7.16b, v15.16b
        zip2    v7.16b, v7.16b, v15.16b
        zip1    v15.16b, v24.16b, v11.16b
        zip2    v24.16b, v24.16b, v11.16b
        zip1    v11.16b, v0.16b, v4.16b
        zip2    v0.16b, v0.16b, v4.16b
        zip1    v4.16b, v8.16b, v12.16b
        zip2    v8.16b, v8.16b, v12.16b
        zip1    v12.16b, v1.16b, v5.16b
        zip2    v1.16b, v1.16b, v5.16b
        zip1    v5.16b, v9.16b, v13.16b
        zip2    v9.16b, v9.16b, v13.16b
        zip1    v13.16b, v2.16b, v6.16b
        zip2    v2.16b, v2.16b, v6.16b
        zip1    v6.16b, v10.16b, v14.16b
        zip2    v10.16b, v10.16b, v14.16b
        zip1    v14.16b, v3.16b, v7.16b
        zip2    v3.16b, v3.16b, v7.16b
        zip1    v7.16b, v15.16b, v5.16b
        zip2    v15.16b, v15.16b, v5.16b
        zip1    v5.16b, v24.16b, v9.16b
        zip2    v24.16b, v24.16b, v9.16b
        zip1    v9.16b, v11.16b, v13.16b
        zip2    v11.16b, v11.16b, v13.16b
        zip1    v13.16b, v0.16b, v2.16b
        zip2    v0.16b, v0.16b, v2.16b
        zip1    v2.16b, v4.16b, v6.16b
        zip2    v4.16b, v4.16b, v6.16b
        zip1    v6.16b, v8.16b, v10.16b
        zip2    v8.16b, v8.16b, v10.16b
        zip1    v10.16b, v12.16b, v14.16b
        zip2    v12.16b, v12.16b, v14.16b
        zip1    v14.16b, v1.16b, v3.16b
        zip2    v1.16b, v1.16b, v3.16b
        zip1    v3.16b, v7.16b, v2.16b
        zip2    v7.16b, v7.16b, v2.16b
        zip1    v2.16b, v15.16b, v4.16b
        zip2    v15.16b, v15.16b, v4.16b
        zip1    v4.16b, v5.16b, v6.16b
        zip2    v5.16b, v5.16b, v6.16b
        zip1    v6.16b, v24.16b, v8.16b
        zip2    v24.16b, v24.16b, v8.16b
        zip1    v8.16b, v9.16b, v10.16b
        zip2    v9.16b, v9.16b, v10.16b
        zip1    v10.16b, v11.16b, v12.16b
        zip2    v11.16b, v11.16b, v12.16b
        zip1    v12.16b, v13.16b, v14.16b
        zip2    v13.16b, v13.16b, v14.16b
        zip1    v14.16b, v0.16b, v1.16b
        zip2    v0.16b, v0.16b, v1.16b
        add     v3.2d, v3.2d, v29.2d
        str     q3, [x3, #13456]
        add     v7.2d, v7.2d, v29.2d
        str     q7, [x3, #12496]
        add     v2.2d, v2.2d, v29.2d
        str     q2, [x3, #11536]
        add     v15.2d, v15.2d, v29.2d
        str     q15, [x3, #10576]
        add     v4.2d, v4.2d, v29.2d
        str     q4, [x3, #9616]
        add     v5.2d, v5.2d, v29.2d
        str     q5, [x3, #8656]
        add     v6.2d, v6.2d, v29.2d
        str     q6, [x3, #7696]
        add     v24.2d, v24.2d, v29.2d
        str     q24, [x3, #6736]
        add     v8.2d, v8.2d, v29.2d
        str     q8, [x3, #5776]
        add     v9.2d, v9.2d, v29.2d
        str     q9, [x3, #4816]
        add     v10.2d, v10.2d, v29.2d
        str     q10, [x3, #3856]
        add     v11.2d, v11.2d, v29.2d
        str     q11, [x3, #2896]
        add     v12.2d, v12.2d, v29.2d
        str     q12, [x3, #1936]
        add     v13.2d, v13.2d, v29.2d
        str     q13, [x3, #976]
        add     v14.2d, v14.2d, v29.2d
        str     q14, [x3, #16]
        ldp     q16, q17, [x1], #32
        tbl     v0.16b, {v16.16b, v17.16b}, v26.16b
        eor     v0.16b, v0.16b, v27.16b
        ldp     q18, q19, [x1], #32
        tbl     v1.16b, {v18.16b, v19.16b}, v26.16b
        eor     v1.16b, v1.16b, v27.16b
        ldp     q20, q21, [x1], #32
        tbl     v2.16b, {v20.16b, v21.16b}, v26.16b
        eor     v2.16b, v2.16b, v27.16b
        ldp     q22, q23, [x1], #32
        tbl     v3.16b, {v22.16b, v23.16b}, v26.16b
        eor     v3.16b, v3.16b, v27.16b
        ldp     q16, q17, [x1], #32
        tbl     v4.16b, {v16.16b, v17.16b}, v26.16b
        eor     v4.16b, v4.16b, v27.16b
        ldp     q18, q19, [x1], #32
        tbl     v5.16b, {v18.16b, v19.16b}, v26.16b
        eor     v5.16b, v5.16b, v27.16b
        ldp     q20, q21, [x1], #32
        tbl     v6.16b, {v20.16b, v21.16b}, v26.16b
        eor     v6.16b, v6.16b, v27.16b
        ldp     q22, q23, [x1], #32
        tbl     v7.16b, {v22.16b, v23.16b}, v26.16b
        ldp     q16, q17, [x1], #32
        tbl     v8.16b, {v16.16b, v17.16b}, v26.16b
        eor     v8.16b, v8.16b, v27.16b
        ldp     q18, q19, [x1], #32
        tbl     v9.16b, {v18.16b, v19.16b}, v26.16b
        eor     v9.16b, v9.16b, v27.16b
        ldp     q20, q21, [x1], #32
        tbl     v10.16b, {v20.16b, v21.16b}, v26.16b
        eor     v10.16b, v10.16b, v27.16b
        ldp     q22, q23, [x1], #32
        tbl     v11.16b, {v22.16b, v23.16b}, v26.16b
        eor     v11.16b, v11.16b, v27.16b
        ldp     q16, q17, [x1], #32
        tbl     v12.16b, {v16.16b, v17.16b}, v26.16b
        eor     v12.16b, v12.16b, v27.16b
        ldp     q18, q19, [x1], #32
        tbl     v13.16b, {v18.16b, v19.16b}, v26.16b
        eor     v13.16b, v13.16b, v27.16b
        ldp     q20, q21, [x1], #32
        tbl     v14.16b, {v20.16b, v21.16b}, v26.16b
        eor     v14.16b, v14.16b, v27.16b
        ldp     q22, q23, [x1], #32
        tbl     v15.16b, {v22.16b, v23.16b}, v26.16b
        zip1    v24.16b, v0.16b, v8.16b
        zip2    v0.16b, v0.16b, v8.16b
        zip1    v8.16b, v1.16b, v9.16b
        zip2    v1.16b, v1.16b, v9.16b
        zip1    v9.16b, v2.16b, v10.16b
        zip2    v2.16b, v2.16b, v10.16b
        zip1    v10.16b, v3.16b, v11.16b
        zip2    v3.16b, v3.16b, v11.16b
        zip1    v11.16b, v4.16b, v12.16b
        zip2    v4.16b, v4.16b, v12.16b
        zip1    v12.16b, v5.16b, v13.16b
        zip2    v5.16b, v5.16b, v13.16b
        zip1    v13.16b, v6.16b, v14.16b
        zip2    v6.16b, v6.16b, v14.16b
        zip1    v14.16b, v7.16b, v15.16b
        zip2    v7.16b, v7.16b, v15.16b
        zip1    v15.16b, v24.16b, v11.16b
        zip2    v24.16b, v24.16b, v11.16b
        zip1    v11.16b, v0.16b, v4.16b
        zip2    v0.16b, v0.16b, v4.16b
        zip1    v4.16b, v8.16b, v12.16b
        zip2    v8.16b, v8.16b, v12.16b
        zip1    v12.16b, v1.16b, v5.16b
        zip2    v1.16b, v1.16b, v5.16b
        zip1    v5.16b, v9.16b, v13.16b
        zip2    v9.16b, v9.16b, v13.16b
        zip1    v13.16b, v2.16b, v6.16b
        zip2    v2.16b, v2.16b, v6.16b
        zip1    v6.16b, v10.16b, v14.16b
        zip2    v10.16b, v10.16b, v14.16b
        zip1    v14.16b, v3.16b, v7.16b
        zip2    v3.16b, v3.16b, v7.16b
        zip1    v7.16b, v15.16b, v5.16b
        zip2    v15.16b, v15.16b, v5.16b
        zip1    v5.16b, v24.16b, v9.16b
        zip2    v24.16b, v24.16b, v9.16b
        zip1    v9.16b, v11.16b, v13.16b
        zip2    v11.16b, v11.16b, v13.16b
        zip1    v13.16b, v0.16b, v2.16b
        zip2    v0.16b, v0.16b, v2.16b
        zip1    v2.16b, v4.16b, v6.16b
        zip2    v4.16b, v4.16b, v6.16b
        zip1    v6.16b, v8.16b, v10.16b
        zip2    v8.16b, v8.16b, v10.16b
        zip1    v10.16b, v12.16b, v14.16b
        zip2    v12.16b, v12.16b, v14.16b
        zip1    v14.16b, v1.16b, v3.16b
        zip2    v1.16b, v1.16b, v3.16b
        zip1    v3.16b, v7.16b, v2.16b
        zip2    v7.16b, v7.16b, v2.16b
        zip1    v2.16b, v15.16b, v4.16b
        zip2    v15.16b, v15.16b, v4.16b
        zip1    v4.16b, v5.16b, v6.16b
        zip2    v5.16b, v5.16b, v6.16b
        zip1    v6.16b, v24.16b, v8.16b
        zip2    v24.16b, v24.16b, v8.16b
        zip1    v8.16b, v9.16b, v10.16b
        zip2    v9.16b, v9.16b, v10.16b
        zip1    v10.16b, v11.16b, v12.16b
        zip2    v11.16b, v11.16b, v12.16b
        zip1    v12.16b, v13.16b, v14.16b
        zip2    v13.16b, v13.16b, v14.16b
        zip1    v14.16b, v0.16b, v1.16b
        zip2    v0.16b, v0.16b, v1.16b
        add     v3.2d, v3.2d, v30.2d
        str     q3, [x3, #13472]
        add     v7.2d, v7.2d, v30.2d
        str     q7, [x3, #12512]
        add     v2.2d, v2.2d, v30.2d
        str     q2, [x3, #11552]
        add     v15.2d, v15.2d, v30.2d
        str     q15, [x3, #10592]
        add     v4.2d, v4.2d, v30.2d
        str     q4, [x3, #9632]
        add     v5.2d, v5.2d, v30.2d
        str     q5, [x3, #8672]
        add     v6.2d, v6.2d, v30.2d
        str     q6, [x3, #7712]
        add     v24.2d, v24.2d, v30.2d
        str     q24, [x3, #6752]
        add     v8.2d, v8.2d, v30.2d
        str     q8, [x3, #5792]
        add     v9.2d, v9.2d, v30.2d
        str     q9, [x3, #4832]
        add     v10.2d, v10.2d, v30.2d
        str     q10, [x3, #3872]
        add     v11.2d, v11.2d, v30.2d
        str     q11, [x3, #2912]
        add     v12.2d, v12.2d, v30.2d
        str     q12, [x3, #1952]
        add     v13.2d, v13.2d, v30.2d
        str     q13, [x3, #992]
        add     v14.2d, v14.2d, v30.2d
        str     q14, [x3, #32]
        ldp     q16, q17, [x1], #32
        tbl     v0.16b, {v16.16b, v17.16b}, v26.16b
        eor     v0.16b, v0.16b, v27.16b
        ldp     q18, q19, [x1], #32
        tbl     v1.16b, {v18.16b, v19.16b}, v26.16b
        eor     v1.16b, v1.16b, v27.16b
        ldp     q20, q21, [x1], #32
        tbl     v2.16b, {v20.16b, v21.16b}, v26.16b
        eor     v2.16b, v2.16b, v27.16b
        ldp     q22, q23, [x1], #32
        tbl     v3.16b, {v22.16b, v23.16b}, v26.16b
        eor     v3.16b, v3.16b, v27.16b
        ldp     q16, q17, [x1], #32
        tbl     v4.16b, {v16.16b, v17.16b}, v26.16b
        eor     v4.16b, v4.16b, v27.16b
        ldp     q18, q19, [x1], #32
        tbl     v5.16b, {v18.16b, v19.16b}, v26.16b
        eor     v5.16b, v5.16b, v27.16b
        ldp     q20, q21, [x1], #32
        tbl     v6.16b, {v20.16b, v21.16b}, v26.16b
        eor     v6.16b, v6.16b, v27.16b
        ldp     q22, q23, [x1], #32
        tbl     v7.16b, {v22.16b, v23.16b}, v26.16b
        ldp     q16, q17, [x1], #32
        tbl     v8.16b, {v16.16b, v17.16b}, v26.16b
        eor     v8.16b, v8.16b, v27.16b
        ldp     q18, q19, [x1], #32
        tbl     v9.16b, {v18.16b, v19.16b}, v26.16b
        eor     v9.16b, v9.16b, v27.16b
        ldp     q20, q21, [x1], #32
        tbl     v10.16b, {v20.16b, v21.16b}, v26.16b
        eor     v10.16b, v10.16b, v27.16b
        ldp     q22, q23, [x1], #32
        tbl     v11.16b, {v22.16b, v23.16b}, v26.16b
        eor     v11.16b, v11.16b, v27.16b
        ldp     q16, q17, [x1], #32
        tbl     v12.16b, {v16.16b, v17.16b}, v26.16b
        eor     v12.16b, v12.16b, v27.16b
        ldp     q18, q19, [x1], #32
        tbl     v13.16b, {v18.16b, v19.16b}, v26.16b
        eor     v13.16b, v13.16b, v27.16b
        ldp     q20, q21, [x1], #32
        tbl     v14.16b, {v20.16b, v21.16b}, v26.16b
        eor     v14.16b, v14.16b, v27.16b
        ldp     q22, q23, [x1], #32
        tbl     v15.16b, {v22.16b, v23.16b}, v26.16b
        zip1    v24.16b, v0.16b, v8.16b
        zip2    v0.16b, v0.16b, v8.16b
        zip1    v8.16b, v1.16b, v9.16b
        zip2    v1.16b, v1.16b, v9.16b
        zip1    v9.16b, v2.16b, v10.16b
        zip2    v2.16b, v2.16b, v10.16b
        zip1    v10.16b, v3.16b, v11.16b
        zip2    v3.16b, v3.16b, v11.16b
        zip1    v11.16b, v4.16b, v12.16b
        zip2    v4.16b, v4.16b, v12.16b
        zip1    v12.16b, v5.16b, v13.16b
        zip2    v5.16b, v5.16b, v13.16b
        zip1    v13.16b, v6.16b, v14.16b
        zip2    v6.16b, v6.16b, v14.16b
        zip1    v14.16b, v7.16b, v15.16b
        zip2    v7.16b, v7.16b, v15.16b
        zip1    v15.16b, v24.16b, v11.16b
        zip2    v24.16b, v24.16b, v11.16b
        zip1    v11.16b, v0.16b, v4.16b
        zip2    v0.16b, v0.16b, v4.16b
        zip1    v4.16b, v8.16b, v12.16b
        zip2    v8.16b, v8.16b, v12.16b
        zip1    v12.16b, v1.16b, v5.16b
        zip2    v1.16b, v1.16b, v5.16b
        zip1    v5.16b, v9.16b, v13.16b
        zip2    v9.16b, v9.16b, v13.16b
        zip1    v13.16b, v2.16b, v6.16b
        zip2    v2.16b, v2.16b, v6.16b
        zip1    v6.16b, v10.16b, v14.16b
        zip2    v10.16b, v10.16b, v14.16b
        zip1    v14.16b, v3.16b, v7.16b
        zip2    v3.16b, v3.16b, v7.16b
        zip1    v7.16b, v15.16b, v5.16b
        zip2    v15.16b, v15.16b, v5.16b
        zip1    v5.16b, v24.16b, v9.16b
        zip2    v24.16b, v24.16b, v9.16b
        zip1    v9.16b, v11.16b, v13.16b
        zip2    v11.16b, v11.16b, v13.16b
        zip1    v13.16b, v0.16b, v2.16b
        zip2    v0.16b, v0.16b, v2.16b
        zip1    v2.16b, v4.16b, v6.16b
        zip2    v4.16b, v4.16b, v6.16b
        zip1    v6.16b, v8.16b, v10.16b
        zip2    v8.16b, v8.16b, v10.16b
        zip1    v10.16b, v12.16b, v14.16b
        zip2    v12.16b, v12.16b, v14.16b
        zip1    v14.16b, v1.16b, v3.16b
        zip2    v1.16b, v1.16b, v3.16b
        zip1    v3.16b, v7.16b, v2.16b
        zip2    v7.16b, v7.16b, v2.16b
        zip1    v2.16b, v15.16b, v4.16b
        zip2    v15.16b, v15.16b, v4.16b
        zip1    v4.16b, v5.16b, v6.16b
        zip2    v5.16b, v5.16b, v6.16b
        zip1    v6.16b, v24.16b, v8.16b
        zip2    v24.16b, v24.16b, v8.16b
        zip1    v8.16b, v9.16b, v10.16b
        zip2    v9.16b, v9.16b, v10.16b
        zip1    v10.16b, v11.16b, v12.16b
        zip2    v11.16b, v11.16b, v12.16b
        zip1    v12.16b, v13.16b, v14.16b
        zip2    v13.16b, v13.16b, v14.16b
        zip1    v14.16b, v0.16b, v1.16b
        zip2    v0.16b, v0.16b, v1.16b
        add     v3.2d, v3.2d, v28.2d
        str     q3, [x3, #13488]
        add     v7.2d, v7.2d, v28.2d
        str     q7, [x3, #12528]
        add     v2.2d, v2.2d, v28.2d
        str     q2, [x3, #11568]
        add     v15.2d, v15.2d, v28.2d
        str     q15, [x3, #10608]
        add     v4.2d, v4.2d, v28.2d
        str     q4, [x3, #9648]
        add     v5.2d, v5.2d, v28.2d
        str     q5, [x3, #8688]
        add     v6.2d, v6.2d, v28.2d
        str     q6, [x3, #7728]
        add     v24.2d, v24.2d, v28.2d
        str     q24, [x3, #6768]
        add     v8.2d, v8.2d, v28.2d
        str     q8, [x3, #5808]
        add     v9.2d, v9.2d, v28.2d
        str     q9, [x3, #4848]
        add     v10.2d, v10.2d, v28.2d
        str     q10, [x3, #3888]
        add     v11.2d, v11.2d, v28.2d
        str     q11, [x3, #2928]
        add     v12.2d, v12.2d, v28.2d
        str     q12, [x3, #1968]
        add     v13.2d, v13.2d, v28.2d
        str     q13, [x3, #1008]
        add     v14.2d, v14.2d, v28.2d
        str     q14, [x3, #48]
        add     x3, x3, #64
        subs    x4, x4, #1
        bne     Ledwards448_scalarmulbase_alt_tblloop

// The first round (i = 14): the entry of block 4 becomes the accumulator
// (Z = 1), and the entries of blocks 3, ..., 0 are added.

        add     x0, sp, #512
        add     x1, sp, #2304
        ldp     x4, x5, [x1]
        and     x6, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x5, x4
        and     x5, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        ldp     x7, x8, [x1, #16]
        add     x4, x7, x4
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x8, x4
        and     x8, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        stp     x7, x8, [x0, #16]
        ldp     x7, x8, [x1, #32]
        add     x4, x7, x4
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x8, x4
        and     x8, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        ldp     x9, x10, [x1, #48]
        add     x4, x9, x4
        and     x9, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x10, x4
        and     x10, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        stp     x9, x10, [x0, #48]
        add     x6, x6, x4
        stp     x6, x5, [x0]
        add     x4, x7, x4
        stp     x4, x8, [x0, #32]
        ldp     x4, x5, [x1, #64]
        and     x6, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x5, x4
        and     x5, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        ldp     x7, x8, [x1, #80]
        add     x4, x7, x4
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x8, x4
        and     x8, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        stp     x7, x8, [x0, #80]
        ldp     x7, x8, [x1, #96]
        add     x4, x7, x4
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x8, x4
        and     x8, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        ldp     x9, x10, [x1, #112]
        add     x4, x9, x4
        and     x9, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x10, x4
        and     x10, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        stp     x9, x10, [x0, #112]
        add     x6, x6, x4
        stp     x6, x5, [x0, #64]
        add     x4, x7, x4
        stp     x4, x8, [x0, #96]
        mov     x4, #1
        stp     x4, xzr, [x0, #128]
        stp     xzr, xzr, [x0, #144]
        stp     xzr, xzr, [x0, #160]
        stp     xzr, xzr, [x0, #176]
        ldp     x4, x5, [x1]
        ldp     x6, x7, [x1, #16]
        ldp     x8, x9, [x1, #32]
        ldp     x10, x11, [x1, #48]
        ldp     x12, x13, [x1, #64]
        ldp     x14, x15, [x1, #80]
        ldp     x16, x17, [x1, #96]
        ldp     x19, x20, [x1, #112]
        add     x21, x4, x8
        add     x22, x5, x9
        add     x23, x6, x10
        add     x24, x7, x11
        add     x25, x12, x16
        add     x26, x13, x17
        add     x27, x14, x19
        add     x28, x15, x20
        stp     x21, x22, [sp, #0]
        stp     x23, x24, [sp, #16]
        stp     x25, x26, [sp, #32]
        stp     x27, x28, [sp, #48]
        mul     x29, x4, x12
        umulh   x4, x4, x12
        mul     x12, x5, x15
        umulh   x5, x5, x15
        subs    x12, x29, x12
        sbc     x5, x4, x5
        mul     x15, x6, x14
        umulh   x6, x6, x14
        subs    x12, x12, x15
        sbc     x5, x5, x6
        mul     x6, x7, x13
        umulh   x7, x7, x13
        subs    x6, x12, x6
        sbc     x5, x5, x7
        mul     x7, x22, x28
        umulh   x12, x22, x28
        mul     x13, x23, x27
        umulh   x14, x23, x27
        adds    x7, x7, x13
        adc     x12, x12, x14
        mul     x13, x24, x26
        umulh   x14, x24, x26
        adds    x7, x7, x13
        adc     x12, x12, x14
        adds    x6, x6, x7
        adc     x5, x5, x12
        subs    x7, x7, x29
        sbc     x4, x12, x4
        mul     x12, x21, x25
        umulh   x13, x21, x25
        adds    x7, x7, x12
        adc     x4, x4, x13
        mul     x12, x8, x16
        umulh   x8, x8, x16
        adds    x6, x6, x12
        adc     x5, x5, x8
        mul     x8, x9, x20
        umulh   x9, x9, x20
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x10, x19
        umulh   x9, x10, x19
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x11, x17
        umulh   x9, x11, x17
        adds    x7, x7, x8
        adc     x4, x4, x9
        and     x8, x6, #0xffffffffffffff
        extr    x5, x5, x6, #56
        and     x6, x7, #0xffffffffffffff
        extr    x4, x4, x7, #56
        ldp     x7, x9, [x1]
        ldp     x10, x11, [x1, #64]
        mul     x12, x7, x11
        umulh   x7, x7, x11
        mul     x11, x9, x10
        umulh   x9, x9, x10
        adds    x10, x12, x11
        adc     x7, x7, x9
        ldp     x9, x11, [x1, #16]
        ldp     x12, x13, [x1, #80]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        subs    x13, x10, x14
        sbc     x9, x7, x9
        mul     x14, x11, x12
        umulh   x11, x11, x12
        subs    x12, x13, x14
        sbc     x9, x9, x11
        ldp     x11, x13, [sp, #16]
        ldp     x14, x15, [sp, #48]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x16, x15
        adc     x11, x11, x13
        adds    x12, x12, x14
        adc     x9, x9, x11
        subs    x10, x14, x10
        sbc     x7, x11, x7
        ldp     x11, x13, [sp, #0]
        ldp     x14, x15, [sp, #32]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x10, x10, x16
        adc     x7, x7, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x11
        adc     x7, x7, x13
        ldp     x11, x13, [x1, #32]
        ldp     x14, x15, [x1, #96]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x12, x12, x16
        adc     x9, x9, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x11, x12, x11
        adc     x9, x9, x13
        ldp     x12, x13, [x1, #48]
        ldp     x14, x15, [x1, #112]
        mul     x16, x12, x15
        umulh   x12, x12, x15
        adds    x10, x10, x16
        adc     x7, x7, x12
        mul     x12, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x12
        adc     x7, x7, x13
        adds    x5, x11, x5
        adc     x9, x9, xzr
        and     x11, x5, #0xffffffffffffff
        extr    x5, x9, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x9, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x10, [x1]
        ldp     x12, x13, [x1, #80]
        ldp     x14, x15, [x1, #64]
        ldp     x16, x17, [x1, #16]
        mul     x19, x7, x12
        umulh   x7, x7, x12
        mul     x12, x10, x15
        umulh   x10, x10, x15
        adds    x12, x19, x12
        adc     x7, x7, x10
        mul     x10, x16, x14
        umulh   x14, x16, x14
        adds    x10, x12, x10
        adc     x7, x7, x14
        mul     x12, x17, x13
        umulh   x13, x17, x13
        subs    x12, x10, x12
        sbc     x13, x7, x13
        ldp     x14, x15, [sp, #16]
        ldp     x16, x17, [sp, #48]
        mul     x19, x15, x17
        umulh   x15, x15, x17
        adds    x12, x12, x19
        adc     x13, x13, x15
        subs    x10, x19, x10
        sbc     x7, x15, x7
        ldp     x15, x17, [sp, #0]
        ldp     x19, x20, [sp, #32]
        mul     x21, x15, x16
        umulh   x15, x15, x16
        adds    x10, x10, x21
        adc     x7, x7, x15
        mul     x15, x17, x20
        umulh   x16, x17, x20
        adds    x10, x10, x15
        adc     x7, x7, x16
        mul     x15, x14, x19
        umulh   x14, x14, x19
        adds    x10, x10, x15
        adc     x7, x7, x14
        ldp     x14, x15, [x1, #32]
        ldp     x16, x17, [x1, #112]
        ldp     x19, x20, [x1, #96]
        ldp     x21, x22, [x1, #48]
        mul     x23, x14, x16
        umulh   x14, x14, x16
        adds    x12, x12, x23
        adc     x13, x13, x14
        mul     x14, x15, x20
        umulh   x15, x15, x20
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x21, x19
        umulh   x15, x21, x19
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x22, x17
        umulh   x15, x22, x17
        adds    x10, x10, x14
        adc     x7, x7, x15
        adds    x5, x12, x5
        adc     x12, x13, xzr
        and     x13, x5, #0xffffffffffffff
        extr    x5, x12, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x10, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x12, [x1]
        ldp     x14, x15, [x1, #80]
        ldp     x16, x17, [x1, #16]
        ldp     x19, x20, [x1, #64]
        mul     x21, x7, x15
        umulh   x7, x7, x15
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x14, x21, x15
        adc     x7, x7, x12
        mul     x12, x16, x20
        umulh   x15, x16, x20
        adds    x12, x14, x12
        adc     x7, x7, x15
        mul     x14, x17, x19
        umulh   x15, x17, x19
        adds    x12, x12, x14
        adc     x7, x7, x15
        ldp     x14, x15, [sp, #0]
        ldp     x16, x17, [sp, #48]
        ldp     x19, x20, [sp, #16]
        ldp     x21, x22, [sp, #32]
        mul     x23, x14, x17
        umulh   x14, x14, x17
        mul     x17, x15, x16
        umulh   x15, x15, x16
        adds    x16, x23, x17
        adc     x14, x14, x15
        mul     x15, x19, x22
        umulh   x17, x19, x22
        adds    x15, x16, x15
        adc     x14, x14, x17
        mul     x16, x20, x21
        umulh   x17, x20, x21
        adds    x15, x15, x16
        adc     x14, x14, x17
        subs    x15, x15, x12
        sbc     x14, x14, x7
        ldp     x16, x17, [x1, #32]
        ldp     x19, x20, [x1, #112]
        ldp     x21, x22, [x1, #48]
        ldp     x23, x24, [x1, #96]
        mul     x25, x16, x20
        umulh   x16, x16, x20
        adds    x12, x12, x25
        adc     x7, x7, x16
        mul     x16, x17, x19
        umulh   x17, x17, x19
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x21, x24
        umulh   x17, x21, x24
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x22, x23
        umulh   x17, x22, x23
        adds    x12, x12, x16
        adc     x7, x7, x17
        adds    x5, x12, x5
        adc     x7, x7, xzr
        and     x12, x5, #0xffffffffffffff
        extr    x5, x7, x5, #56
        stp     x13, x12, [x0, #208]
        adds    x4, x15, x4
        adc     x7, x14, xzr
        and     x12, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        stp     x10, x12, [x0, #240]
        add     x5, x6, x5
        add     x5, x5, x4
        add     x4, x8, x4
        and     x6, x5, #0xffffffffffffff
        lsr     x5, x5, #56
        add     x5, x9, x5
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x11, x4
        stp     x7, x4, [x0, #192]
        stp     x6, x5, [x0, #224]
        add     x1, sp, #2496
        str     x1, [sp, #1104]
        ldr     x1, [sp, #1104]
        add     x2, x1, #192
        str     x2, [sp, #1104]
        CFI_BL(Ledwards448_scalarmulbase_alt_madd)
        ldr     x1, [sp, #1104]
        add     x2, x1, #192
        str     x2, [sp, #1104]
        CFI_BL(Ledwards448_scalarmulbase_alt_madd)
        ldr     x1, [sp, #1104]
        add     x2, x1, #192
        str     x2, [sp, #1104]
        CFI_BL(Ledwards448_scalarmulbase_alt_madd)
        ldr     x1, [sp, #1104]
        add     x2, x1, #192
        str     x2, [sp, #1104]
        CFI_BL(Ledwards448_scalarmulbase_alt_madd)

// The other 14 rounds (i = 13, ..., 0): a doubling, then the additions of
// the entries of blocks 4, ..., 0.

        mov     x2, #13
        str     x2, [sp, #1112]
Ledwards448_scalarmulbase_alt_loop:
        CFI_BL(Ledwards448_scalarmulbase_alt_dbl)
        ldr     x1, [sp, #1104]
        add     x2, x1, #192
        str     x2, [sp, #1104]
        CFI_BL(Ledwards448_scalarmulbase_alt_madd)
        ldr     x1, [sp, #1104]
        add     x2, x1, #192
        str     x2, [sp, #1104]
        CFI_BL(Ledwards448_scalarmulbase_alt_madd)
        ldr     x1, [sp, #1104]
        add     x2, x1, #192
        str     x2, [sp, #1104]
        CFI_BL(Ledwards448_scalarmulbase_alt_madd)
        ldr     x1, [sp, #1104]
        add     x2, x1, #192
        str     x2, [sp, #1104]
        CFI_BL(Ledwards448_scalarmulbase_alt_madd)
        ldr     x1, [sp, #1104]
        add     x2, x1, #192
        str     x2, [sp, #1104]
        CFI_BL(Ledwards448_scalarmulbase_alt_madd)
        ldr     x2, [sp, #1112]
        subs    x2, x2, #1
        str     x2, [sp, #1112]
        bcs     Ledwards448_scalarmulbase_alt_loop

// Z to 7 words, then its inverse

        ldp     x4, x5, [x0, #128]
        ldp     x6, x7, [x0, #144]
        ldp     x8, x9, [x0, #160]
        ldp     x10, x11, [x0, #176]
        lsr     x12, x11, #56
        mov     x13, #0x100000000
        adds    x4, x4, x5, lsl #56
        lsr     x5, x5, #8
        lsl     x14, x6, #48
        adcs    x5, x5, x14
        lsr     x6, x6, #16
        lsl     x14, x7, #40
        adcs    x6, x6, x14
        lsr     x7, x7, #24
        lsl     x14, x8, #32
        adcs    x7, x7, x14
        lsr     x8, x8, #32
        lsl     x14, x9, #24
        adcs    x8, x8, x14
        lsr     x9, x9, #40
        lsl     x14, x10, #16
        adcs    x9, x9, x14
        lsr     x10, x10, #48
        lsl     x11, x11, #8
        adcs    x10, x10, x11
        adc     x11, x12, xzr
        lsl     x12, x11, #32
        adds    x4, x4, x11
        adcs    x5, x5, xzr
        adcs    x6, x6, xzr
        adcs    x7, x7, x12
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x10, x10, xzr
        csel    x11, x13, xzr, cs
        adcs    x4, x4, xzr
        adcs    x5, x5, xzr
        adcs    x6, x6, xzr
        adc     x7, x7, x11
        add     x11, sp, #1120
        stp     x4, x5, [x11]
        stp     x6, x7, [x11, #16]
        stp     x8, x9, [x11, #32]
        str     x10, [x11, #48]
        add     x0, sp, #1120
        add     x1, sp, #1120
        CFI_BL(Ledwards448_scalarmulbase_alt_bignum_inv_p448)
        add     x0, sp, #512

// The affine result (X / Z, Y / Z), fully reduced, into res

        add     x4, sp, #1120
        ldp     x5, x6, [x4]
        ldp     x7, x8, [x4, #16]
        ldp     x9, x10, [x4, #32]
        ldr     x4, [x4, #48]
        and     x11, x5, #0xffffffffffffff
        extr    x5, x6, x5, #56
        and     x5, x5, #0xffffffffffffff
        extr    x6, x7, x6, #48
        and     x6, x6, #0xffffffffffffff
        extr    x7, x8, x7, #40
        and     x7, x7, #0xffffffffffffff
        extr    x8, x9, x8, #32
        and     x8, x8, #0xffffffffffffff
        extr    x9, x10, x9, #24
        and     x9, x9, #0xffffffffffffff
        extr    x10, x4, x10, #16
        and     x10, x10, #0xffffffffffffff
        lsr     x4, x4, #8
        stp     x11, x5, [sp, #128]
        stp     x6, x7, [sp, #144]
        stp     x8, x9, [sp, #160]
        stp     x10, x4, [sp, #176]
        ldp     x4, x5, [x0]
        ldp     x6, x7, [x0, #16]
        ldp     x8, x9, [x0, #32]
        ldp     x10, x11, [x0, #48]
        ldp     x12, x13, [sp, #128]
        ldp     x14, x15, [sp, #144]
        ldp     x16, x17, [sp, #160]
        ldp     x19, x20, [sp, #176]
        add     x21, x4, x8
        add     x22, x5, x9
        add     x23, x6, x10
        add     x24, x7, x11
        add     x25, x12, x16
        add     x26, x13, x17
        add     x27, x14, x19
        add     x28, x15, x20
        stp     x21, x22, [sp, #0]
        stp     x23, x24, [sp, #16]
        stp     x25, x26, [sp, #32]
        stp     x27, x28, [sp, #48]
        mul     x29, x4, x12
        umulh   x4, x4, x12
        mul     x12, x5, x15
        umulh   x5, x5, x15
        subs    x12, x29, x12
        sbc     x5, x4, x5
        mul     x15, x6, x14
        umulh   x6, x6, x14
        subs    x12, x12, x15
        sbc     x5, x5, x6
        mul     x6, x7, x13
        umulh   x7, x7, x13
        subs    x6, x12, x6
        sbc     x5, x5, x7
        mul     x7, x22, x28
        umulh   x12, x22, x28
        mul     x13, x23, x27
        umulh   x14, x23, x27
        adds    x7, x7, x13
        adc     x12, x12, x14
        mul     x13, x24, x26
        umulh   x14, x24, x26
        adds    x7, x7, x13
        adc     x12, x12, x14
        adds    x6, x6, x7
        adc     x5, x5, x12
        subs    x7, x7, x29
        sbc     x4, x12, x4
        mul     x12, x21, x25
        umulh   x13, x21, x25
        adds    x7, x7, x12
        adc     x4, x4, x13
        mul     x12, x8, x16
        umulh   x8, x8, x16
        adds    x6, x6, x12
        adc     x5, x5, x8
        mul     x8, x9, x20
        umulh   x9, x9, x20
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x10, x19
        umulh   x9, x10, x19
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x11, x17
        umulh   x9, x11, x17
        adds    x7, x7, x8
        adc     x4, x4, x9
        and     x8, x6, #0xffffffffffffff
        extr    x5, x5, x6, #56
        and     x6, x7, #0xffffffffffffff
        extr    x4, x4, x7, #56
        ldp     x7, x9, [x0]
        ldp     x10, x11, [sp, #128]
        mul     x12, x7, x11
        umulh   x7, x7, x11
        mul     x11, x9, x10
        umulh   x9, x9, x10
        adds    x10, x12, x11
        adc     x7, x7, x9
        ldp     x9, x11, [x0, #16]
        ldp     x12, x13, [sp, #144]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        subs    x13, x10, x14
        sbc     x9, x7, x9
        mul     x14, x11, x12
        umulh   x11, x11, x12
        subs    x12, x13, x14
        sbc     x9, x9, x11
        ldp     x11, x13, [sp, #16]
        ldp     x14, x15, [sp, #48]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x16, x15
        adc     x11, x11, x13
        adds    x12, x12, x14
        adc     x9, x9, x11
        subs    x10, x14, x10
        sbc     x7, x11, x7
        ldp     x11, x13, [sp, #0]
        ldp     x14, x15, [sp, #32]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x10, x10, x16
        adc     x7, x7, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x11
        adc     x7, x7, x13
        ldp     x11, x13, [x0, #32]
        ldp     x14, x15, [sp, #160]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x12, x12, x16
        adc     x9, x9, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x11, x12, x11
        adc     x9, x9, x13
        ldp     x12, x13, [x0, #48]
        ldp     x14, x15, [sp, #176]
        mul     x16, x12, x15
        umulh   x12, x12, x15
        adds    x10, x10, x16
        adc     x7, x7, x12
        mul     x12, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x12
        adc     x7, x7, x13
        adds    x5, x11, x5
        adc     x9, x9, xzr
        and     x11, x5, #0xffffffffffffff
        extr    x5, x9, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x9, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x10, [x0]
        ldp     x12, x13, [sp, #144]
        ldp     x14, x15, [sp, #128]
        ldp     x16, x17, [x0, #16]
        mul     x19, x7, x12
        umulh   x7, x7, x12
        mul     x12, x10, x15
        umulh   x10, x10, x15
        adds    x12, x19, x12
        adc     x7, x7, x10
        mul     x10, x16, x14
        umulh   x14, x16, x14
        adds    x10, x12, x10
        adc     x7, x7, x14
        mul     x12, x17, x13
        umulh   x13, x17, x13
        subs    x12, x10, x12
        sbc     x13, x7, x13
        ldp     x14, x15, [sp, #16]
        ldp     x16, x17, [sp, #48]
        mul     x19, x15, x17
        umulh   x15, x15, x17
        adds    x12, x12, x19
        adc     x13, x13, x15
        subs    x10, x19, x10
        sbc     x7, x15, x7
        ldp     x15, x17, [sp, #0]
        ldp     x19, x20, [sp, #32]
        mul     x21, x15, x16
        umulh   x15, x15, x16
        adds    x10, x10, x21
        adc     x7, x7, x15
        mul     x15, x17, x20
        umulh   x16, x17, x20
        adds    x10, x10, x15
        adc     x7, x7, x16
        mul     x15, x14, x19
        umulh   x14, x14, x19
        adds    x10, x10, x15
        adc     x7, x7, x14
        ldp     x14, x15, [x0, #32]
        ldp     x16, x17, [sp, #176]
        ldp     x19, x20, [sp, #160]
        ldp     x21, x22, [x0, #48]
        mul     x23, x14, x16
        umulh   x14, x14, x16
        adds    x12, x12, x23
        adc     x13, x13, x14
        mul     x14, x15, x20
        umulh   x15, x15, x20
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x21, x19
        umulh   x15, x21, x19
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x22, x17
        umulh   x15, x22, x17
        adds    x10, x10, x14
        adc     x7, x7, x15
        adds    x5, x12, x5
        adc     x12, x13, xzr
        and     x13, x5, #0xffffffffffffff
        extr    x5, x12, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x10, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x12, [x0]
        ldp     x14, x15, [sp, #144]
        ldp     x16, x17, [x0, #16]
        ldp     x19, x20, [sp, #128]
        mul     x21, x7, x15
        umulh   x7, x7, x15
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x14, x21, x15
        adc     x7, x7, x12
        mul     x12, x16, x20
        umulh   x15, x16, x20
        adds    x12, x14, x12
        adc     x7, x7, x15
        mul     x14, x17, x19
        umulh   x15, x17, x19
        adds    x12, x12, x14
        adc     x7, x7, x15
        ldp     x14, x15, [sp, #0]
        ldp     x16, x17, [sp, #48]
        ldp     x19, x20, [sp, #16]
        ldp     x21, x22, [sp, #32]
        mul     x23, x14, x17
        umulh   x14, x14, x17
        mul     x17, x15, x16
        umulh   x15, x15, x16
        adds    x16, x23, x17
        adc     x14, x14, x15
        mul     x15, x19, x22
        umulh   x17, x19, x22
        adds    x15, x16, x15
        adc     x14, x14, x17
        mul     x16, x20, x21
        umulh   x17, x20, x21
        adds    x15, x15, x16
        adc     x14, x14, x17
        subs    x15, x15, x12
        sbc     x14, x14, x7
        ldp     x16, x17, [x0, #32]
        ldp     x19, x20, [sp, #176]
        ldp     x21, x22, [x0, #48]
        ldp     x23, x24, [sp, #160]
        mul     x25, x16, x20
        umulh   x16, x16, x20
        adds    x12, x12, x25
        adc     x7, x7, x16
        mul     x16, x17, x19
        umulh   x17, x17, x19
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x21, x24
        umulh   x17, x21, x24
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x22, x23
        umulh   x17, x22, x23
        adds    x12, x12, x16
        adc     x7, x7, x17
        adds    x5, x12, x5
        adc     x7, x7, xzr
        and     x12, x5, #0xffffffffffffff
        extr    x5, x7, x5, #56
        stp     x13, x12, [sp, #208]
        adds    x4, x15, x4
        adc     x7, x14, xzr
        and     x12, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        stp     x10, x12, [sp, #240]
        add     x5, x6, x5
        add     x5, x5, x4
        add     x4, x8, x4
        and     x6, x5, #0xffffffffffffff
        lsr     x5, x5, #56
        add     x5, x9, x5
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x11, x4
        stp     x7, x4, [sp, #192]
        stp     x6, x5, [sp, #224]
        ldp     x4, x5, [x0, #64]
        ldp     x6, x7, [x0, #80]
        ldp     x8, x9, [x0, #96]
        ldp     x10, x11, [x0, #112]
        ldp     x12, x13, [sp, #128]
        ldp     x14, x15, [sp, #144]
        ldp     x16, x17, [sp, #160]
        ldp     x19, x20, [sp, #176]
        add     x21, x4, x8
        add     x22, x5, x9
        add     x23, x6, x10
        add     x24, x7, x11
        add     x25, x12, x16
        add     x26, x13, x17
        add     x27, x14, x19
        add     x28, x15, x20
        stp     x21, x22, [sp, #0]
        stp     x23, x24, [sp, #16]
        stp     x25, x26, [sp, #32]
        stp     x27, x28, [sp, #48]
        mul     x29, x4, x12
        umulh   x4, x4, x12
        mul     x12, x5, x15
        umulh   x5, x5, x15
        subs    x12, x29, x12
        sbc     x5, x4, x5
        mul     x15, x6, x14
        umulh   x6, x6, x14
        subs    x12, x12, x15
        sbc     x5, x5, x6
        mul     x6, x7, x13
        umulh   x7, x7, x13
        subs    x6, x12, x6
        sbc     x5, x5, x7
        mul     x7, x22, x28
        umulh   x12, x22, x28
        mul     x13, x23, x27
        umulh   x14, x23, x27
        adds    x7, x7, x13
        adc     x12, x12, x14
        mul     x13, x24, x26
        umulh   x14, x24, x26
        adds    x7, x7, x13
        adc     x12, x12, x14
        adds    x6, x6, x7
        adc     x5, x5, x12
        subs    x7, x7, x29
        sbc     x4, x12, x4
        mul     x12, x21, x25
        umulh   x13, x21, x25
        adds    x7, x7, x12
        adc     x4, x4, x13
        mul     x12, x8, x16
        umulh   x8, x8, x16
        adds    x6, x6, x12
        adc     x5, x5, x8
        mul     x8, x9, x20
        umulh   x9, x9, x20
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x10, x19
        umulh   x9, x10, x19
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x11, x17
        umulh   x9, x11, x17
        adds    x7, x7, x8
        adc     x4, x4, x9
        and     x8, x6, #0xffffffffffffff
        extr    x5, x5, x6, #56
        and     x6, x7, #0xffffffffffffff
        extr    x4, x4, x7, #56
        ldp     x7, x9, [x0, #64]
        ldp     x10, x11, [sp, #128]
        mul     x12, x7, x11
        umulh   x7, x7, x11
        mul     x11, x9, x10
        umulh   x9, x9, x10
        adds    x10, x12, x11
        adc     x7, x7, x9
        ldp     x9, x11, [x0, #80]
        ldp     x12, x13, [sp, #144]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        subs    x13, x10, x14
        sbc     x9, x7, x9
        mul     x14, x11, x12
        umulh   x11, x11, x12
        subs    x12, x13, x14
        sbc     x9, x9, x11
        ldp     x11, x13, [sp, #16]
        ldp     x14, x15, [sp, #48]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x16, x15
        adc     x11, x11, x13
        adds    x12, x12, x14
        adc     x9, x9, x11
        subs    x10, x14, x10
        sbc     x7, x11, x7
        ldp     x11, x13, [sp, #0]
        ldp     x14, x15, [sp, #32]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x10, x10, x16
        adc     x7, x7, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x11
        adc     x7, x7, x13
        ldp     x11, x13, [x0, #96]
        ldp     x14, x15, [sp, #160]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x12, x12, x16
        adc     x9, x9, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x11, x12, x11
        adc     x9, x9, x13
        ldp     x12, x13, [x0, #112]
        ldp     x14, x15, [sp, #176]
        mul     x16, x12, x15
        umulh   x12, x12, x15
        adds    x10, x10, x16
        adc     x7, x7, x12
        mul     x12, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x12
        adc     x7, x7, x13
        adds    x5, x11, x5
        adc     x9, x9, xzr
        and     x11, x5, #0xffffffffffffff
        extr    x5, x9, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x9, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x10, [x0, #64]
        ldp     x12, x13, [sp, #144]
        ldp     x14, x15, [sp, #128]
        ldp     x16, x17, [x0, #80]
        mul     x19, x7, x12
        umulh   x7, x7, x12
        mul     x12, x10, x15
        umulh   x10, x10, x15
        adds    x12, x19, x12
        adc     x7, x7, x10
        mul     x10, x16, x14
        umulh   x14, x16, x14
        adds    x10, x12, x10
        adc     x7, x7, x14
        mul     x12, x17, x13
        umulh   x13, x17, x13
        subs    x12, x10, x12
        sbc     x13, x7, x13
        ldp     x14, x15, [sp, #16]
        ldp     x16, x17, [sp, #48]
        mul     x19, x15, x17
        umulh   x15, x15, x17
        adds    x12, x12, x19
        adc     x13, x13, x15
        subs    x10, x19, x10
        sbc     x7, x15, x7
        ldp     x15, x17, [sp, #0]
        ldp     x19, x20, [sp, #32]
        mul     x21, x15, x16
        umulh   x15, x15, x16
        adds    x10, x10, x21
        adc     x7, x7, x15
        mul     x15, x17, x20
        umulh   x16, x17, x20
        adds    x10, x10, x15
        adc     x7, x7, x16
        mul     x15, x14, x19
        umulh   x14, x14, x19
        adds    x10, x10, x15
        adc     x7, x7, x14
        ldp     x14, x15, [x0, #96]
        ldp     x16, x17, [sp, #176]
        ldp     x19, x20, [sp, #160]
        ldp     x21, x22, [x0, #112]
        mul     x23, x14, x16
        umulh   x14, x14, x16
        adds    x12, x12, x23
        adc     x13, x13, x14
        mul     x14, x15, x20
        umulh   x15, x15, x20
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x21, x19
        umulh   x15, x21, x19
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x22, x17
        umulh   x15, x22, x17
        adds    x10, x10, x14
        adc     x7, x7, x15
        adds    x5, x12, x5
        adc     x12, x13, xzr
        and     x13, x5, #0xffffffffffffff
        extr    x5, x12, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x10, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x12, [x0, #64]
        ldp     x14, x15, [sp, #144]
        ldp     x16, x17, [x0, #80]
        ldp     x19, x20, [sp, #128]
        mul     x21, x7, x15
        umulh   x7, x7, x15
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x14, x21, x15
        adc     x7, x7, x12
        mul     x12, x16, x20
        umulh   x15, x16, x20
        adds    x12, x14, x12
        adc     x7, x7, x15
        mul     x14, x17, x19
        umulh   x15, x17, x19
        adds    x12, x12, x14
        adc     x7, x7, x15
        ldp     x14, x15, [sp, #0]
        ldp     x16, x17, [sp, #48]
        ldp     x19, x20, [sp, #16]
        ldp     x21, x22, [sp, #32]
        mul     x23, x14, x17
        umulh   x14, x14, x17
        mul     x17, x15, x16
        umulh   x15, x15, x16
        adds    x16, x23, x17
        adc     x14, x14, x15
        mul     x15, x19, x22
        umulh   x17, x19, x22
        adds    x15, x16, x15
        adc     x14, x14, x17
        mul     x16, x20, x21
        umulh   x17, x20, x21
        adds    x15, x15, x16
        adc     x14, x14, x17
        subs    x15, x15, x12
        sbc     x14, x14, x7
        ldp     x16, x17, [x0, #96]
        ldp     x19, x20, [sp, #176]
        ldp     x21, x22, [x0, #112]
        ldp     x23, x24, [sp, #160]
        mul     x25, x16, x20
        umulh   x16, x16, x20
        adds    x12, x12, x25
        adc     x7, x7, x16
        mul     x16, x17, x19
        umulh   x17, x17, x19
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x21, x24
        umulh   x17, x21, x24
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x22, x23
        umulh   x17, x22, x23
        adds    x12, x12, x16
        adc     x7, x7, x17
        adds    x5, x12, x5
        adc     x7, x7, xzr
        and     x12, x5, #0xffffffffffffff
        extr    x5, x7, x5, #56
        stp     x13, x12, [sp, #272]
        adds    x4, x15, x4
        adc     x7, x14, xzr
        and     x12, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        stp     x10, x12, [sp, #304]
        add     x5, x6, x5
        add     x5, x5, x4
        add     x4, x8, x4
        and     x6, x5, #0xffffffffffffff
        lsr     x5, x5, #56
        add     x5, x9, x5
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x11, x4
        stp     x7, x4, [sp, #256]
        stp     x6, x5, [sp, #288]
        ldr     x4, [sp, #1096]
        ldp     x5, x6, [sp, #192]
        ldp     x7, x8, [sp, #208]
        ldp     x9, x10, [sp, #224]
        ldp     x11, x12, [sp, #240]
        lsr     x13, x12, #56
        mov     x14, #0x100000000
        adds    x5, x5, x6, lsl #56
        lsr     x6, x6, #8
        lsl     x15, x7, #48
        adcs    x6, x6, x15
        lsr     x7, x7, #16
        lsl     x15, x8, #40
        adcs    x7, x7, x15
        lsr     x8, x8, #24
        lsl     x15, x9, #32
        adcs    x8, x8, x15
        lsr     x9, x9, #32
        lsl     x15, x10, #24
        adcs    x9, x9, x15
        lsr     x10, x10, #40
        lsl     x15, x11, #16
        adcs    x10, x10, x15
        lsr     x11, x11, #48
        lsl     x12, x12, #8
        adcs    x11, x11, x12
        adc     x12, x13, xzr
        lsl     x13, x12, #32
        adds    x5, x5, x12
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adcs    x8, x8, x13
        adcs    x9, x9, xzr
        adcs    x10, x10, xzr
        adcs    x11, x11, xzr
        csel    x12, x14, xzr, cs
        adcs    x5, x5, xzr
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adc     x8, x8, x12
        mov     x12, #0xffffffffffffffff
        mov     x13, #0xfffffffeffffffff
        subs    x14, x5, x12
        sbcs    x15, x6, x12
        sbcs    x16, x7, x12
        sbcs    x13, x8, x13
        sbcs    x17, x9, x12
        sbcs    x19, x10, x12
        sbcs    x12, x11, x12
        csel    x5, x5, x14, cc
        csel    x6, x6, x15, cc
        csel    x7, x7, x16, cc
        csel    x8, x8, x13, cc
        csel    x9, x9, x17, cc
        csel    x10, x10, x19, cc
        csel    x11, x11, x12, cc
        stp     x5, x6, [x4]
        stp     x7, x8, [x4, #16]
        stp     x9, x10, [x4, #32]
        str     x11, [x4, #48]
        ldp     x5, x6, [sp, #256]
        ldp     x7, x8, [sp, #272]
        ldp     x9, x10, [sp, #288]
        ldp     x11, x12, [sp, #304]
        lsr     x13, x12, #56
        mov     x14, #0x100000000
        adds    x5, x5, x6, lsl #56
        lsr     x6, x6, #8
        lsl     x15, x7, #48
        adcs    x6, x6, x15
        lsr     x7, x7, #16
        lsl     x15, x8, #40
        adcs    x7, x7, x15
        lsr     x8, x8, #24
        lsl     x15, x9, #32
        adcs    x8, x8, x15
        lsr     x9, x9, #32
        lsl     x15, x10, #24
        adcs    x9, x9, x15
        lsr     x10, x10, #40
        lsl     x15, x11, #16
        adcs    x10, x10, x15
        lsr     x11, x11, #48
        lsl     x12, x12, #8
        adcs    x11, x11, x12
        adc     x12, x13, xzr
        lsl     x13, x12, #32
        adds    x5, x5, x12
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adcs    x8, x8, x13
        adcs    x9, x9, xzr
        adcs    x10, x10, xzr
        adcs    x11, x11, xzr
        csel    x12, x14, xzr, cs
        adcs    x5, x5, xzr
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adc     x8, x8, x12
        mov     x12, #0xffffffffffffffff
        mov     x13, #0xfffffffeffffffff
        subs    x14, x5, x12
        sbcs    x15, x6, x12
        sbcs    x16, x7, x12
        sbcs    x13, x8, x13
        sbcs    x17, x9, x12
        sbcs    x19, x10, x12
        sbcs    x12, x11, x12
        csel    x5, x5, x14, cc
        csel    x6, x6, x15, cc
        csel    x7, x7, x16, cc
        csel    x8, x8, x13, cc
        csel    x9, x9, x17, cc
        csel    x10, x10, x19, cc
        csel    x11, x11, x12, cc
        stp     x5, x6, [x4, #56]
        stp     x7, x8, [x4, #72]
        stp     x9, x10, [x4, #88]
        str     x11, [x4, #104]

// Restore registers and return

        CFI_INC_SP(16384)
        CFI_INC_SP(320)
        CFI_STACKLOAD2(d14,d15,144)
        CFI_STACKLOAD2(d12,d13,128)
        CFI_STACKLOAD2(d10,d11,112)
        CFI_STACKLOAD2(d8,d9,96)
        CFI_STACKLOAD2(x29,x30,80)
        CFI_STACKLOAD2(x27,x28,64)
        CFI_STACKLOAD2(x25,x26,48)
        CFI_STACKLOAD2(x23,x24,32)
        CFI_STACKLOAD2(x21,x22,16)
        CFI_POP2N(x19,x20,160)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(edwards448_scalarmulbase_alt)

// Local subroutine: the mixed addition of the selected entry x, y, k at
// x1 to the accumulator X, Y, Z, T at x0.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmulbase_alt_madd)

Ledwards448_scalarmulbase_alt_madd:
        CFI_START
        movi    v0.2d, #0xffffffff
        ushr    v0.2d, v0.2d, #4
        ldr     q1, [x0, #0]
        ldr     q2, [x0, #64]
        trn1    v3.2d, v1.2d, v2.2d
        and     v4.16b, v3.16b, v0.16b
        ushr    v3.2d, v3.2d, #28
        uzp1    v3.4s, v4.4s, v3.4s
        trn2    v1.2d, v1.2d, v2.2d
        and     v2.16b, v1.16b, v0.16b
        ushr    v1.2d, v1.2d, #28
        uzp1    v1.4s, v2.4s, v1.4s
        ldr     q2, [x0, #16]
        ldr     q4, [x0, #80]
        trn1    v5.2d, v2.2d, v4.2d
        and     v6.16b, v5.16b, v0.16b
        ushr    v5.2d, v5.2d, #28
        uzp1    v5.4s, v6.4s, v5.4s
        trn2    v2.2d, v2.2d, v4.2d
        and     v4.16b, v2.16b, v0.16b
        ushr    v2.2d, v2.2d, #28
        uzp1    v2.4s, v4.4s, v2.4s
        ldr     q4, [x0, #32]
        ldr     q6, [x0, #96]
        trn1    v7.2d, v4.2d, v6.2d
        ldp     x2, x3, [x0]
        and     v8.16b, v7.16b, v0.16b
        ldp     x4, x5, [x0, #64]
        add     x2, x2, x4
        ushr    v7.2d, v7.2d, #28
        add     x3, x3, x5
        uzp1    v7.4s, v8.4s, v7.4s
        stp     x2, x3, [sp, #320]
        ldp     x2, x3, [x0, #16]
        trn2    v4.2d, v4.2d, v6.2d
        ldp     x4, x5, [x0, #80]
        add     x2, x2, x4
        and     v6.16b, v4.16b, v0.16b
        add     x3, x3, x5
        ushr    v4.2d, v4.2d, #28
        stp     x2, x3, [sp, #336]
        ldp     x2, x3, [x0, #32]
        uzp1    v4.4s, v6.4s, v4.4s
        ldp     x4, x5, [x0, #96]
        add     x2, x2, x4
        ldr     q6, [x0, #48]
        add     x3, x3, x5
        ldr     q8, [x0, #112]
        stp     x2, x3, [sp, #352]
        ldp     x2, x3, [x0, #48]
        trn1    v9.2d, v6.2d, v8.2d
        ldp     x4, x5, [x0, #112]
        and     v10.16b, v9.16b, v0.16b
        add     x2, x2, x4
        add     x3, x3, x5
        ushr    v9.2d, v9.2d, #28
        stp     x2, x3, [sp, #368]
        ldp     x2, x3, [x1]
        uzp1    v9.4s, v10.4s, v9.4s
        ldp     x4, x5, [x1, #64]
        trn2    v6.2d, v6.2d, v8.2d
        add     x2, x2, x4
        add     x3, x3, x5
        and     v8.16b, v6.16b, v0.16b
        stp     x2, x3, [sp, #384]
        ushr    v6.2d, v6.2d, #28
        ldp     x2, x3, [x1, #16]
        ldp     x4, x5, [x1, #80]
        uzp1    v6.4s, v8.4s, v6.4s
        add     x2, x2, x4
        add     x3, x3, x5
        ldr     q8, [x1, #0]
        stp     x2, x3, [sp, #400]
        ldr     q10, [x1, #64]
        ldp     x2, x3, [x1, #32]
        ldp     x4, x5, [x1, #96]
        trn1    v11.2d, v8.2d, v10.2d
        add     x2, x2, x4
        and     v12.16b, v11.16b, v0.16b
        add     x3, x3, x5
        stp     x2, x3, [sp, #416]
        ushr    v11.2d, v11.2d, #28
        ldp     x2, x3, [x1, #48]
        ldp     x4, x5, [x1, #112]
        uzp1    v11.4s, v12.4s, v11.4s
        add     x2, x2, x4
        trn2    v8.2d, v8.2d, v10.2d
        add     x3, x3, x5
        stp     x2, x3, [sp, #432]
        and     v10.16b, v8.16b, v0.16b
        ldp     x2, x3, [x0, #192]
        ushr    v8.2d, v8.2d, #28
        ldp     x4, x5, [x0, #208]
        ldp     x6, x7, [x0, #224]
        uzp1    v8.4s, v10.4s, v8.4s
        ldp     x8, x9, [x0, #240]
        ldp     x10, x11, [x1, #128]
        ldr     q10, [x1, #16]
        ldp     x12, x13, [x1, #144]
        ldr     q12, [x1, #80]
        ldp     x14, x15, [x1, #160]
        ldp     x16, x17, [x1, #176]
        trn1    v13.2d, v10.2d, v12.2d
        add     x19, x2, x6
        and     v14.16b, v13.16b, v0.16b
        add     x20, x3, x7
        add     x21, x4, x8
        ushr    v13.2d, v13.2d, #28
        add     x22, x5, x9
        add     x23, x10, x14
        uzp1    v13.4s, v14.4s, v13.4s
        add     x24, x11, x15
        trn2    v10.2d, v10.2d, v12.2d
        add     x25, x12, x16
        add     x26, x13, x17
        and     v12.16b, v10.16b, v0.16b
        stp     x19, x20, [sp, #0]
        stp     x21, x22, [sp, #16]
        ushr    v10.2d, v10.2d, #28
        stp     x23, x24, [sp, #32]
        uzp1    v10.4s, v12.4s, v10.4s
        stp     x25, x26, [sp, #48]
        mul     x27, x2, x10
        ldr     q12, [x1, #32]
        umulh   x2, x2, x10
        ldr     q14, [x1, #96]
        mul     x10, x3, x13
        umulh   x3, x3, x13
        trn1    v15.2d, v12.2d, v14.2d
        subs    x10, x27, x10
        sbc     x3, x2, x3
        and     v16.16b, v15.16b, v0.16b
        mul     x13, x4, x12
        ushr    v15.2d, v15.2d, #28
        umulh   x4, x4, x12
        subs    x10, x10, x13
        uzp1    v15.4s, v16.4s, v15.4s
        sbc     x3, x3, x4
        trn2    v12.2d, v12.2d, v14.2d
        mul     x4, x5, x11
        umulh   x5, x5, x11
        and     v14.16b, v12.16b, v0.16b
        subs    x4, x10, x4
        sbc     x3, x3, x5
        ushr    v12.2d, v12.2d, #28
        mul     x5, x20, x26
        uzp1    v12.4s, v14.4s, v12.4s
        umulh   x10, x20, x26
        mul     x11, x21, x25
        ldr     q14, [x1, #48]
        umulh   x12, x21, x25
        ldr     q16, [x1, #112]
        adds    x5, x5, x11
        adc     x10, x10, x12
        trn1    v17.2d, v14.2d, v16.2d
        mul     x11, x22, x24
        umulh   x12, x22, x24
        and     v18.16b, v17.16b, v0.16b
        adds    x5, x5, x11
        ushr    v17.2d, v17.2d, #28
        adc     x10, x10, x12
        adds    x4, x4, x5
        uzp1    v17.4s, v18.4s, v17.4s
        adc     x3, x3, x10
        trn2    v14.2d, v14.2d, v16.2d
        subs    x5, x5, x27
        sbc     x2, x10, x2
        and     v0.16b, v14.16b, v0.16b
        mul     x10, x19, x23
        umulh   x11, x19, x23
        ushr    v14.2d, v14.2d, #28
        adds    x5, x5, x10
        uzp1    v0.4s, v0.4s, v14.4s
        adc     x2, x2, x11
        mul     x10, x6, x14
        add     x11, sp, #1312
        umulh   x6, x6, x14
        adds    x4, x4, x10
        add     v14.4s, v11.4s, v15.4s
        adc     x3, x3, x6
        add     v16.4s, v8.4s, v12.4s
        mul     x6, x7, x17
        umulh   x7, x7, x17
        add     v18.4s, v13.4s, v17.4s
        adds    x5, x5, x6
        add     v19.4s, v10.4s, v0.4s
        adc     x2, x2, x7
        mul     x6, x8, x16
        add     v20.4s, v14.4s, v15.4s
        umulh   x7, x8, x16
        adds    x5, x5, x6
        add     v21.4s, v16.4s, v12.4s
        adc     x2, x2, x7
        add     v22.4s, v18.4s, v17.4s
        mul     x6, x9, x15
        umulh   x7, x9, x15
        add     v23.4s, v19.4s, v0.4s
        adds    x5, x5, x6
        stp     q11, q8, [x11, #-112]
        adc     x2, x2, x7
        and     x6, x4, #0xffffffffffffff
        stp     q13, q10, [x11, #-80]
        extr    x3, x3, x4, #56
        and     x4, x5, #0xffffffffffffff
        stp     q15, q12, [x11, #-48]
        extr    x2, x2, x5, #56
        stp     q17, q0, [x11, #-16]
        ldp     x5, x7, [x0, #192]
        ldp     x8, x9, [x1, #128]
        stp     q14, q16, [x11, #32]
        mul     x10, x5, x9
        stp     q18, q19, [x11, #64]
        umulh   x5, x5, x9
        mul     x9, x7, x8
        stp     q20, q21, [x11, #112]
        umulh   x7, x7, x8
        adds    x8, x10, x9
        stp     q22, q23, [x11, #144]
        adc     x5, x5, x7
        ldur    q0, [x11, #-112]
        ldp     x7, x9, [x0, #208]
        ldp     x10, x12, [x1, #144]
        umull   v8.2d, v3.2s, v0.2s
        mul     x13, x7, x12
        umull2  v10.2d, v3.4s, v0.4s
        umulh   x7, x7, x12
        subs    x12, x8, x13
        umlal   v10.2d, v1.2s, v0.2s
        sbc     x7, x5, x7
        mul     x13, x9, x10
        umull2  v11.2d, v1.4s, v0.4s
        umulh   x9, x9, x10
        umlal   v11.2d, v5.2s, v0.2s
        subs    x10, x12, x13
        sbc     x7, x7, x9
        umull2  v12.2d, v5.4s, v0.4s
        ldp     x9, x12, [sp, #16]
        ldp     x13, x14, [sp, #48]
        umlal   v12.2d, v2.2s, v0.2s
        mul     x15, x9, x14
        ldur    q0, [x11, #-48]
        umulh   x9, x9, x14
        mul     x14, x12, x13
        umull   v13.2d, v7.2s, v0.2s
        umulh   x12, x12, x13
        umlal2  v8.2d, v2.4s, v0.4s
        adds    x13, x15, x14
        adc     x9, x9, x12
        umull2  v14.2d, v7.4s, v0.4s
        adds    x10, x10, x13
        adc     x7, x7, x9
        umlal   v14.2d, v4.2s, v0.2s
        subs    x8, x13, x8
        umull2  v15.2d, v4.4s, v0.4s
        sbc     x5, x9, x5
        ldp     x9, x12, [sp, #0]
        umlal   v15.2d, v9.2s, v0.2s
        ldp     x13, x14, [sp, #32]
        umull2  v16.2d, v9.4s, v0.4s
        mul     x15, x9, x14
        umulh   x9, x9, x14
        umlal   v16.2d, v6.2s, v0.2s
        adds    x8, x8, x15
        adc     x5, x5, x9
        ldr     q0, [x11, #0]
        mul     x9, x12, x13
        umlal2  v8.2d, v3.4s, v0.4s
        umulh   x12, x12, x13
        adds    x8, x8, x9
        umlal   v8.2d, v1.2s, v0.2s
        adc     x5, x5, x12
        umlal2  v10.2d, v1.4s, v0.4s
        ldp     x9, x12, [x0, #224]
        ldp     x13, x14, [x1, #160]
        umlal   v10.2d, v5.2s, v0.2s
        mul     x15, x9, x14
        umulh   x9, x9, x14
        umlal2  v11.2d, v5.4s, v0.4s
        adds    x10, x10, x15
        umlal   v11.2d, v2.2s, v0.2s
        adc     x7, x7, x9
        mul     x9, x12, x13
        umlal   v16.2d, v7.2s, v0.2s
        umulh   x12, x12, x13
        umlal2  v12.2d, v2.4s, v0.4s
        adds    x9, x10, x9
        adc     x7, x7, x12
        ldr     q0, [x11, #80]
        ldp     x10, x12, [x0, #240]
        ldp     x13, x14, [x1, #176]
        umlal2  v13.2d, v7.4s, v0.4s
        mul     x15, x10, x14
        umlal   v13.2d, v4.2s, v0.2s
        umulh   x10, x10, x14
        adds    x8, x8, x15
        umlal2  v14.2d, v4.4s, v0.4s
        adc     x5, x5, x10
        umlal   v14.2d, v9.2s, v0.2s
        mul     x10, x12, x13
        umulh   x12, x12, x13
        umlal2  v15.2d, v9.4s, v0.4s
        adds    x8, x8, x10
        adc     x5, x5, x12
        umlal   v15.2d, v6.2s, v0.2s
        adds    x3, x9, x3
        umlal2  v16.2d, v6.4s, v0.4s
        adc     x7, x7, xzr
        and     x9, x3, #0xffffffffffffff
        ldur    q0, [x11, #-16]
        extr    x3, x7, x3, #56
        adds    x2, x8, x2
        umlal2  v8.2d, v1.4s, v0.4s
        adc     x5, x5, xzr
        umlal   v8.2d, v5.2s, v0.2s
        and     x7, x2, #0xffffffffffffff
        extr    x2, x5, x2, #56
        umlal2  v10.2d, v5.4s, v0.4s
        ldp     x5, x8, [x0, #192]
        umlal   v10.2d, v2.2s, v0.2s
        ldp     x10, x12, [x1, #144]
        ldp     x13, x14, [x1, #128]
        umlal   v15.2d, v7.2s, v0.2s
        ldp     x15, x16, [x0, #208]
        mul     x17, x5, x10
        umlal2  v11.2d, v2.4s, v0.4s
        umulh   x5, x5, x10
        umlal2  v16.2d, v7.4s, v0.4s
        mul     x10, x8, x14
        umulh   x8, x8, x14
        umlal   v16.2d, v4.2s, v0.2s
        adds    x10, x17, x10
        ldr     q0, [x11, #64]
        adc     x5, x5, x8
        mul     x8, x15, x13
        umlal2  v13.2d, v4.4s, v0.4s
        umulh   x13, x15, x13
        adds    x8, x10, x8
        umlal   v13.2d, v9.2s, v0.2s
        adc     x5, x5, x13
        umlal2  v14.2d, v9.4s, v0.4s
        mul     x10, x16, x12
        umulh   x12, x16, x12
        umlal   v14.2d, v6.2s, v0.2s
        subs    x10, x8, x10
        umlal2  v15.2d, v6.4s, v0.4s
        sbc     x12, x5, x12
        ldp     x13, x14, [sp, #16]
        ldur    q0, [x11, #-32]
        ldp     x15, x16, [sp, #48]
        mul     x17, x14, x16
        umlal2  v8.2d, v5.4s, v0.4s
        umulh   x14, x14, x16
        umlal   v8.2d, v2.2s, v0.2s
        adds    x10, x10, x17
        adc     x12, x12, x14
        umlal   v14.2d, v7.2s, v0.2s
        subs    x8, x17, x8
        umlal2  v10.2d, v2.4s, v0.4s
        sbc     x5, x14, x5
        ldp     x14, x16, [sp, #0]
        umlal2  v15.2d, v7.4s, v0.4s
        ldp     x17, x19, [sp, #32]
        mul     x20, x14, x15
        umlal   v15.2d, v4.2s, v0.2s
        umulh   x14, x14, x15
        umlal2  v16.2d, v4.4s, v0.4s
        adds    x8, x8, x20
        adc     x5, x5, x14
        umlal   v16.2d, v9.2s, v0.2s
        mul     x14, x16, x19
        umulh   x15, x16, x19
        ldr     q0, [x11, #48]
        adds    x8, x8, x14
        umlal2  v13.2d, v9.4s, v0.4s
        adc     x5, x5, x15
        mul     x14, x13, x17
        umlal   v13.2d, v6.2s, v0.2s
        umulh   x13, x13, x17
        umlal2  v14.2d, v6.4s, v0.4s
        adds    x8, x8, x14
        adc     x5, x5, x13
        ldr     q0, [x11, #32]
        ldp     x13, x14, [x0, #224]
        ldp     x15, x16, [x1, #176]
        umlal2  v13.2d, v6.4s, v0.4s
        ldp     x17, x19, [x1, #160]
        ldur    q0, [x11, #-96]
        ldp     x20, x21, [x0, #240]
        mul     x22, x13, x15
        umlal   v10.2d, v3.2s, v0.2s
        umulh   x13, x13, x15
        umlal2  v11.2d, v3.4s, v0.4s
        adds    x10, x10, x22
        adc     x12, x12, x13
        umlal   v11.2d, v1.2s, v0.2s
        mul     x13, x14, x19
        umulh   x14, x14, x19
        umlal2  v12.2d, v1.4s, v0.4s
        adds    x10, x10, x13
        umlal   v12.2d, v5.2s, v0.2s
        adc     x12, x12, x14
        mul     x13, x20, x17
        ldur    q0, [x11, #-80]
        umulh   x14, x20, x17
        umlal   v11.2d, v3.2s, v0.2s
        adds    x10, x10, x13
        adc     x12, x12, x14
        umlal2  v12.2d, v3.4s, v0.4s
        mul     x13, x21, x16
        umulh   x14, x21, x16
        umlal   v12.2d, v1.2s, v0.2s
        adds    x8, x8, x13
        ldur    q0, [x11, #-64]
        adc     x5, x5, x14
        adds    x3, x10, x3
        umlal   v12.2d, v3.2s, v0.2s
        adc     x10, x12, xzr
        add     v0.2d, v13.2d, v8.2d
        and     x12, x3, #0xffffffffffffff
        extr    x3, x10, x3, #56
        add     v13.2d, v14.2d, v10.2d
        adds    x2, x8, x2
        adc     x5, x5, xzr
        add     v14.2d, v15.2d, v11.2d
        and     x8, x2, #0xffffffffffffff
        add     v15.2d, v16.2d, v12.2d
        extr    x2, x5, x2, #56
        ldp     x5, x10, [x0, #192]
        ldr     q16, [x11, #32]
        ldp     x13, x14, [x1, #144]
        add     v17.4s, v3.4s, v7.4s
        ldp     x15, x16, [x0, #208]
        ldp     x17, x19, [x1, #128]
        add     v18.4s, v1.4s, v4.4s
        mul     x20, x5, x14
        umulh   x5, x5, x14
        add     v19.4s, v5.4s, v9.4s
        mul     x14, x10, x13
        add     v20.4s, v2.4s, v6.4s
        umulh   x10, x10, x13
        adds    x13, x20, x14
        umull   v21.2d, v17.2s, v16.2s
        adc     x5, x5, x10
        mul     x10, x15, x19
        umull2  v22.2d, v17.4s, v16.4s
        umulh   x14, x15, x19
        umlal   v22.2d, v18.2s, v16.2s
        adds    x10, x13, x10
        adc     x5, x5, x14
        umull2  v23.2d, v18.4s, v16.4s
        mul     x13, x16, x17
        umlal   v23.2d, v19.2s, v16.2s
        umulh   x14, x16, x17
        adds    x10, x10, x13
        umull2  v24.2d, v19.4s, v16.4s
        adc     x5, x5, x14
        ldp     x13, x14, [sp, #0]
        umlal   v24.2d, v20.2s, v16.2s
        ldp     x15, x16, [sp, #48]
        ldr     q16, [x11, #160]
        ldp     x17, x19, [sp, #16]
        ldp     x20, x21, [sp, #32]
        umlal2  v21.2d, v17.4s, v16.4s
        mul     x22, x13, x16
        umlal   v21.2d, v18.2s, v16.2s
        umulh   x13, x13, x16
        mul     x16, x14, x15
        umlal2  v22.2d, v18.4s, v16.4s
        umulh   x14, x14, x15
        adds    x15, x22, x16
        umlal   v22.2d, v19.2s, v16.2s
        adc     x13, x13, x14
        umlal2  v23.2d, v19.4s, v16.4s
        mul     x14, x17, x21
        umulh   x16, x17, x21
        umlal   v23.2d, v20.2s, v16.2s
        adds    x14, x15, x14
        umlal2  v24.2d, v20.4s, v16.4s
        adc     x13, x13, x16
        mul     x15, x19, x20
        ldr     q16, [x11, #144]
        umulh   x16, x19, x20
        adds    x14, x14, x15
        umlal2  v21.2d, v18.4s, v16.4s
        adc     x13, x13, x16
        umlal   v21.2d, v19.2s, v16.2s
        subs    x14, x14, x10
        sbc     x13, x13, x5
        umlal2  v22.2d, v19.4s, v16.4s
        ldp     x15, x16, [x0, #224]
        umlal   v22.2d, v20.2s, v16.2s
        ldp     x17, x19, [x1, #176]
        ldp     x20, x21, [x0, #240]
        umlal2  v23.2d, v20.4s, v16.4s
        ldp     x22, x23, [x1, #160]
        mul     x24, x15, x19
        ldr     q16, [x11, #128]
        umulh   x15, x15, x19
        umlal2  v21.2d, v19.4s, v16.4s
        adds    x10, x10, x24
        adc     x5, x5, x15
        umlal   v21.2d, v20.2s, v16.2s
        mul     x15, x16, x17
        umulh   x16, x16, x17
        umlal2  v22.2d, v20.4s, v16.4s
        adds    x10, x10, x15
        ldr     q16, [x11, #112]
        adc     x5, x5, x16
        mul     x15, x20, x23
        umlal2  v21.2d, v20.4s, v16.4s
        umulh   x16, x20, x23
        ldr     q16, [x11, #48]
        adds    x10, x10, x15
        adc     x5, x5, x16
        umlal   v22.2d, v17.2s, v16.2s
        mul     x15, x21, x22
        umulh   x16, x21, x22
        umlal2  v23.2d, v17.4s, v16.4s
        adds    x10, x10, x15
        umlal   v23.2d, v18.2s, v16.2s
        adc     x5, x5, x16
        adds    x3, x10, x3
        umlal2  v24.2d, v18.4s, v16.4s
        adc     x5, x5, xzr
        umlal   v24.2d, v19.2s, v16.2s
        and     x10, x3, #0xffffffffffffff
        extr    x3, x5, x3, #56
        ldr     q16, [x11, #64]
        stp     x12, x10, [sp, #272]
        adds    x2, x14, x2
        umlal   v23.2d, v17.2s, v16.2s
        adc     x5, x13, xzr
        umlal2  v24.2d, v17.4s, v16.4s
        and     x10, x2, #0xffffffffffffff
        extr    x2, x5, x2, #56
        umlal   v24.2d, v18.2s, v16.2s
        stp     x8, x10, [sp, #304]
        ldr     q16, [x11, #80]
        add     x3, x4, x3
        add     x3, x3, x2
        umlal   v24.2d, v17.2s, v16.2s
        add     x2, x6, x2
        and     x4, x3, #0xffffffffffffff
        sub     v8.2d, v21.2d, v8.2d
        lsr     x3, x3, #56
        sub     v10.2d, v22.2d, v10.2d
        add     x3, x7, x3
        and     x5, x2, #0xffffffffffffff
        sub     v11.2d, v23.2d, v11.2d
        lsr     x2, x2, #56
        sub     v12.2d, v24.2d, v12.2d
        add     x2, x9, x2
        stp     x5, x2, [sp, #256]
        ldur    q16, [x11, #-104]
        stp     x4, x3, [sp, #288]
        ldp     x2, x3, [sp, #320]
        umull   v21.2d, v3.2s, v16.2s
        ldp     x4, x5, [sp, #336]
        umull2  v22.2d, v3.4s, v16.4s
        ldp     x6, x7, [sp, #352]
        ldp     x8, x9, [sp, #368]
        umlal   v22.2d, v1.2s, v16.2s
        ldp     x10, x12, [sp, #384]
        ldp     x13, x14, [sp, #400]
        umull2  v23.2d, v1.4s, v16.4s
        ldp     x15, x16, [sp, #416]
        umlal   v23.2d, v5.2s, v16.2s
        ldp     x17, x19, [sp, #432]
        add     x20, x2, x6
        umull2  v24.2d, v5.4s, v16.4s
        add     x21, x3, x7
        umlal   v24.2d, v2.2s, v16.2s
        add     x22, x4, x8
        add     x23, x5, x9
        ldur    q16, [x11, #-40]
        add     x24, x10, x15
        add     x25, x12, x16
        umull   v25.2d, v7.2s, v16.2s
        add     x26, x13, x17
        umlal2  v21.2d, v2.4s, v16.4s
        add     x27, x14, x19
        stp     x20, x21, [sp, #0]
        umull2  v26.2d, v7.4s, v16.4s
        stp     x22, x23, [sp, #16]
        umlal   v26.2d, v4.2s, v16.2s
        stp     x24, x25, [sp, #32]
        stp     x26, x27, [sp, #48]
        umull2  v27.2d, v4.4s, v16.4s
        mul     x28, x2, x10
        umulh   x2, x2, x10
        umlal   v27.2d, v9.2s, v16.2s
        mul     x10, x3, x14
        umull2  v28.2d, v9.4s, v16.4s
        umulh   x3, x3, x14
        subs    x10, x28, x10
        umlal   v28.2d, v6.2s, v16.2s
        sbc     x3, x2, x3
        ldur    q16, [x11, #-120]
        mul     x14, x4, x13
        umulh   x4, x4, x13
        umlal2  v21.2d, v3.4s, v16.4s
        subs    x10, x10, x14
        sbc     x3, x3, x4
        umlal2  v22.2d, v1.4s, v16.4s
        mul     x4, x5, x12
        umlal2  v23.2d, v5.4s, v16.4s
        umulh   x5, x5, x12
        subs    x4, x10, x4
        umlal2  v24.2d, v2.4s, v16.4s
        sbc     x3, x3, x5
        ldur    q16, [x11, #-56]
        mul     x5, x21, x27
        umulh   x10, x21, x27
        umlal2  v25.2d, v7.4s, v16.4s
        mul     x12, x22, x26
        umulh   x13, x22, x26
        umlal2  v26.2d, v4.4s, v16.4s
        adds    x5, x5, x12
        umlal2  v27.2d, v9.4s, v16.4s
        adc     x10, x10, x13
        mul     x12, x23, x25
        umlal   v24.2d, v3.2s, v16.2s
        umulh   x13, x23, x25
        umlal2  v28.2d, v6.4s, v16.4s
        adds    x5, x5, x12
        adc     x10, x10, x13
        ldur    q16, [x11, #8]
        adds    x4, x4, x5
        adc     x3, x3, x10
        umlal   v21.2d, v1.2s, v16.2s
        subs    x5, x5, x28
        umlal   v22.2d, v5.2s, v16.2s
        sbc     x2, x10, x2
        mul     x10, x20, x24
        umlal   v23.2d, v2.2s, v16.2s
        umulh   x12, x20, x24
        adds    x5, x5, x10
        umlal   v28.2d, v7.2s, v16.2s
        adc     x2, x2, x12
        ldur    q16, [x11, #88]
        mul     x10, x6, x15
        umulh   x6, x6, x15
        umlal   v25.2d, v4.2s, v16.2s
        adds    x4, x4, x10
        umlal   v26.2d, v9.2s, v16.2s
        adc     x3, x3, x6
        mul     x6, x7, x19
        umlal   v27.2d, v6.2s, v16.2s
        umulh   x7, x7, x19
        adds    x5, x5, x6
        ldur    q16, [x11, #-8]
        adc     x2, x2, x7
        umlal2  v21.2d, v1.4s, v16.4s
        mul     x6, x8, x17
        umulh   x7, x8, x17
        umlal   v21.2d, v5.2s, v16.2s
        adds    x5, x5, x6
        umlal2  v22.2d, v5.4s, v16.4s
        adc     x2, x2, x7
        mul     x6, x9, x16
        umlal   v22.2d, v2.2s, v16.2s
        umulh   x7, x9, x16
        adds    x5, x5, x6
        umlal   v27.2d, v7.2s, v16.2s
        adc     x2, x2, x7
        umlal2  v23.2d, v2.4s, v16.4s
        and     x6, x4, #0xffffffffffffff
        extr    x3, x3, x4, #56
        umlal2  v28.2d, v7.4s, v16.4s
        and     x4, x5, #0xffffffffffffff
        umlal   v28.2d, v4.2s, v16.2s
        extr    x2, x2, x5, #56
        ldp     x5, x7, [sp, #320]
        ldur    q16, [x11, #72]
        ldp     x8, x9, [sp, #384]
        mul     x10, x5, x9
        umlal2  v25.2d, v4.4s, v16.4s
        umulh   x5, x5, x9
        umlal   v25.2d, v9.2s, v16.2s
        mul     x9, x7, x8
        umulh   x7, x7, x8
        umlal2  v26.2d, v9.4s, v16.4s
        adds    x8, x10, x9
        umlal   v26.2d, v6.2s, v16.2s
        adc     x5, x5, x7
        ldp     x7, x9, [sp, #336]
        umlal2  v27.2d, v6.4s, v16.4s
        ldp     x10, x12, [sp, #400]
        mul     x13, x7, x12
        ldur    q16, [x11, #-24]
        umulh   x7, x7, x12
        umlal2  v21.2d, v5.4s, v16.4s
        subs    x12, x8, x13
        sbc     x7, x5, x7
        umlal   v21.2d, v2.2s, v16.2s
        mul     x13, x9, x10
        umulh   x9, x9, x10
        umlal   v26.2d, v7.2s, v16.2s
        subs    x10, x12, x13
        umlal2  v22.2d, v2.4s, v16.4s
        sbc     x7, x7, x9
        ldp     x9, x12, [sp, #16]
        umlal2  v27.2d, v7.4s, v16.4s
        ldp     x13, x14, [sp, #48]
        umlal   v27.2d, v4.2s, v16.2s
        mul     x15, x9, x14
        umulh   x9, x9, x14
        umlal2  v28.2d, v4.4s, v16.4s
        mul     x14, x12, x13
        umulh   x12, x12, x13
        umlal   v28.2d, v9.2s, v16.2s
        adds    x13, x15, x14
        ldur    q2, [x11, #56]
        adc     x9, x9, x12
        adds    x10, x10, x13
        umlal2  v25.2d, v9.4s, v2.4s
        adc     x7, x7, x9
        umlal   v25.2d, v6.2s, v2.2s
        subs    x8, x13, x8
        sbc     x5, x9, x5
        umlal2  v26.2d, v6.4s, v2.4s
        ldp     x9, x12, [sp, #0]
        ldp     x13, x14, [sp, #32]
        ldur    q2, [x11, #40]
        mul     x15, x9, x14
        umlal2  v25.2d, v6.4s, v2.4s
        umulh   x9, x9, x14
        adds    x8, x8, x15
        ldur    q2, [x11, #-88]
        adc     x5, x5, x9
        umlal   v22.2d, v3.2s, v2.2s
        mul     x9, x12, x13
        umulh   x12, x12, x13
        umlal2  v23.2d, v3.4s, v2.4s
        adds    x8, x8, x9
        adc     x5, x5, x12
        umlal   v23.2d, v1.2s, v2.2s
        ldp     x9, x12, [sp, #352]
        umlal2  v24.2d, v1.4s, v2.4s
        ldp     x13, x14, [sp, #416]
        mul     x15, x9, x14
        umlal   v24.2d, v5.2s, v2.2s
        umulh   x9, x9, x14
        ldur    q2, [x11, #-72]
        adds    x10, x10, x15
        adc     x7, x7, x9
        umlal   v23.2d, v3.2s, v2.2s
        mul     x9, x12, x13
        umulh   x12, x12, x13
        umlal2  v24.2d, v3.4s, v2.4s
        adds    x9, x10, x9
        umlal   v24.2d, v1.2s, v2.2s
        adc     x7, x7, x12
        ldp     x10, x12, [sp, #368]
        add     v1.2d, v25.2d, v21.2d
        ldp     x13, x14, [sp, #432]
        add     v2.2d, v26.2d, v22.2d
        mul     x15, x10, x14
        umulh   x10, x10, x14
        add     v3.2d, v27.2d, v23.2d
        adds    x8, x8, x15
        adc     x5, x5, x10
        add     v4.2d, v28.2d, v24.2d
        mul     x10, x12, x13
        ldur    q5, [x11, #40]
        umulh   x12, x12, x13
        adds    x8, x8, x10
        umull   v6.2d, v17.2s, v5.2s
        adc     x5, x5, x12
        adds    x3, x9, x3
        umull2  v7.2d, v17.4s, v5.4s
        adc     x7, x7, xzr
        umlal   v7.2d, v18.2s, v5.2s
        and     x9, x3, #0xffffffffffffff
        extr    x3, x7, x3, #56
        umull2  v9.2d, v18.4s, v5.4s
        adds    x2, x8, x2
        umlal   v9.2d, v19.2s, v5.2s
        adc     x5, x5, xzr
        and     x7, x2, #0xffffffffffffff
        umull2  v16.2d, v19.4s, v5.4s
        extr    x2, x5, x2, #56
        ldp     x5, x8, [sp, #320]
        umlal   v16.2d, v20.2s, v5.2s
        ldp     x10, x12, [sp, #400]
        ldur    q5, [x11, #24]
        ldp     x13, x14, [sp, #384]
        ldp     x15, x16, [sp, #336]
        umlal2  v6.2d, v17.4s, v5.4s
        mul     x17, x5, x10
        umlal2  v7.2d, v18.4s, v5.4s
        umulh   x5, x5, x10
        mul     x10, x8, x14
        umlal2  v9.2d, v19.4s, v5.4s
        umulh   x8, x8, x14
        adds    x10, x17, x10
        umlal2  v16.2d, v20.4s, v5.4s
        adc     x5, x5, x8
        ldur    q5, [x11, #168]
        mul     x8, x15, x13
        umulh   x13, x15, x13
        umlal   v6.2d, v18.2s, v5.2s
        adds    x8, x10, x8
        umlal   v7.2d, v19.2s, v5.2s
        adc     x5, x5, x13
        mul     x10, x16, x12
        umlal   v9.2d, v20.2s, v5.2s
        umulh   x12, x16, x12
        subs    x10, x8, x10
        ldur    q5, [x11, #152]
        sbc     x12, x5, x12
        umlal2  v6.2d, v18.4s, v5.4s
        ldp     x13, x14, [sp, #16]
        ldp     x15, x16, [sp, #48]
        umlal   v6.2d, v19.2s, v5.2s
        mul     x17, x14, x16
        umlal2  v7.2d, v19.4s, v5.4s
        umulh   x14, x14, x16
        adds    x10, x10, x17
        umlal   v7.2d, v20.2s, v5.2s
        adc     x12, x12, x14
        subs    x8, x17, x8
        umlal2  v9.2d, v20.4s, v5.4s
        sbc     x5, x14, x5
        ldur    q5, [x11, #136]
        ldp     x14, x16, [sp, #0]
        ldp     x17, x19, [sp, #32]
        umlal2  v6.2d, v19.4s, v5.4s
        mul     x20, x14, x15
        umulh   x14, x14, x15
        umlal   v6.2d, v20.2s, v5.2s
        adds    x8, x8, x20
        umlal2  v7.2d, v20.4s, v5.4s
        adc     x5, x5, x14
        mul     x14, x16, x19
        ldur    q5, [x11, #120]
        umulh   x15, x16, x19
        umlal2  v6.2d, v20.4s, v5.4s
        adds    x8, x8, x14
        adc     x5, x5, x15
        ldur    q5, [x11, #56]
        mul     x14, x13, x17
        umulh   x13, x13, x17
        umlal   v7.2d, v17.2s, v5.2s
        adds    x8, x8, x14
        umlal2  v9.2d, v17.4s, v5.4s
        adc     x5, x5, x13
        ldp     x13, x14, [sp, #352]
        umlal   v9.2d, v18.2s, v5.2s
        ldp     x15, x16, [sp, #432]
        umlal2  v16.2d, v18.4s, v5.4s
        ldp     x17, x19, [sp, #416]
        ldp     x20, x21, [sp, #368]
        umlal   v16.2d, v19.2s, v5.2s
        mul     x22, x13, x15
        umulh   x13, x13, x15
        ldur    q5, [x11, #72]
        adds    x10, x10, x22
        umlal   v9.2d, v17.2s, v5.2s
        adc     x12, x12, x13
        mul     x13, x14, x19
        umlal2  v16.2d, v17.4s, v5.4s
        umulh   x14, x14, x19
        umlal   v16.2d, v18.2s, v5.2s
        adds    x10, x10, x13
        adc     x12, x12, x14
        ldur    q5, [x11, #88]
        mul     x11, x20, x17
        umulh   x13, x20, x17
        umlal   v16.2d, v17.2s, v5.2s
        adds    x10, x10, x11
        sub     v5.2d, v6.2d, v21.2d
        adc     x11, x12, x13
        mul     x12, x21, x16
        sub     v6.2d, v7.2d, v22.2d
        umulh   x13, x21, x16
        sub     v7.2d, v9.2d, v23.2d
        adds    x8, x8, x12
        adc     x5, x5, x13
        sub     v9.2d, v16.2d, v24.2d
        adds    x3, x10, x3
        adc     x10, x11, xzr
        movi    v16.2d, #0xffffffff
        and     x11, x3, #0xffffffffffffff
        ushr    v16.2d, v16.2d, #4
        extr    x3, x10, x3, #56
        adds    x2, x8, x2
        usra    v1.2d, v0.2d, #28
        adc     x5, x5, xzr
        and     x8, x2, #0xffffffffffffff
        and     v0.16b, v0.16b, v16.16b
        extr    x2, x5, x2, #56
        usra    v5.2d, v8.2d, #28
        ldp     x5, x10, [sp, #320]
        ldp     x12, x13, [sp, #400]
        and     v8.16b, v8.16b, v16.16b
        ldp     x14, x15, [sp, #336]
        usra    v13.2d, v1.2d, #28
        ldp     x16, x17, [sp, #384]
        mul     x19, x5, x13
        and     v1.16b, v1.16b, v16.16b
        umulh   x5, x5, x13
        mul     x13, x10, x12
        usra    v10.2d, v5.2d, #28
        umulh   x10, x10, x12
        and     v5.16b, v5.16b, v16.16b
        adds    x12, x19, x13
        adc     x5, x5, x10
        usra    v2.2d, v13.2d, #28
        mul     x10, x14, x17
        and     v13.16b, v13.16b, v16.16b
        umulh   x13, x14, x17
        adds    x10, x12, x10
        usra    v6.2d, v10.2d, #28
        adc     x5, x5, x13
        mul     x12, x15, x16
        and     v10.16b, v10.16b, v16.16b
        umulh   x13, x15, x16
        usra    v14.2d, v2.2d, #28
        adds    x10, x10, x12
        adc     x5, x5, x13
        and     v2.16b, v2.16b, v16.16b
        ldp     x12, x13, [sp, #0]
        usra    v11.2d, v6.2d, #28
        ldp     x14, x15, [sp, #48]
        ldp     x16, x17, [sp, #16]
        and     v6.16b, v6.16b, v16.16b
        ldp     x19, x20, [sp, #32]
        mul     x21, x12, x15
        usra    v3.2d, v14.2d, #28
        umulh   x12, x12, x15
        and     v14.16b, v14.16b, v16.16b
        mul     x15, x13, x14
        umulh   x13, x13, x14
        usra    v7.2d, v11.2d, #28
        adds    x14, x21, x15
        and     v11.16b, v11.16b, v16.16b
        adc     x12, x12, x13
        mul     x13, x16, x20
        usra    v15.2d, v3.2d, #28
        umulh   x15, x16, x20
        adds    x13, x14, x13
        and     v3.16b, v3.16b, v16.16b
        adc     x12, x12, x15
        usra    v12.2d, v7.2d, #28
        mul     x14, x17, x19
        umulh   x15, x17, x19
        and     v7.16b, v7.16b, v16.16b
        adds    x13, x13, x14
        usra    v4.2d, v15.2d, #28
        adc     x12, x12, x15
        subs    x13, x13, x10
        and     v15.16b, v15.16b, v16.16b
        sbc     x12, x12, x5
        ldp     x14, x15, [sp, #352]
        usra    v9.2d, v12.2d, #28
        ldp     x16, x17, [sp, #432]
        and     v12.16b, v12.16b, v16.16b
        ldp     x19, x20, [sp, #368]
        ldp     x21, x22, [sp, #416]
        usra    v8.2d, v4.2d, #28
        mul     x23, x14, x17
        umulh   x14, x14, x17
        usra    v8.2d, v9.2d, #28
        adds    x10, x10, x23
        usra    v0.2d, v9.2d, #28
        adc     x5, x5, x14
        mul     x14, x15, x16
        and     v4.16b, v4.16b, v16.16b
        umulh   x15, x15, x16
        and     v9.16b, v9.16b, v16.16b
        adds    x10, x10, x14
        adc     x5, x5, x15
        usra    v1.2d, v0.2d, #28
        mul     x14, x19, x22
        umulh   x15, x19, x22
        and     v0.16b, v0.16b, v16.16b
        adds    x10, x10, x14
        usra    v5.2d, v8.2d, #28
        adc     x5, x5, x15
        mul     x14, x20, x21
        and     v8.16b, v8.16b, v16.16b
        umulh   x15, x20, x21
        sli     v0.2d, v1.2d, #28
        adds    x10, x10, x14
        adc     x5, x5, x15
        sli     v13.2d, v2.2d, #28
        adds    x3, x10, x3
        adc     x5, x5, xzr
        sli     v14.2d, v3.2d, #28
        and     x10, x3, #0xffffffffffffff
        sli     v15.2d, v4.2d, #28
        extr    x3, x5, x3, #56
        stp     x11, x10, [sp, #464]
        sli     v8.2d, v5.2d, #28
        adds    x2, x13, x2
        sli     v10.2d, v6.2d, #28
        adc     x5, x12, xzr
        and     x10, x2, #0xffffffffffffff
        sli     v11.2d, v7.2d, #28
        extr    x2, x5, x2, #56
        stp     x8, x10, [sp, #496]
        sli     v12.2d, v9.2d, #28
        add     x3, x4, x3
        trn1    v1.2d, v0.2d, v13.2d
        add     x3, x3, x2
        add     x2, x6, x2
        trn1    v2.2d, v14.2d, v15.2d
        and     x4, x3, #0xffffffffffffff
        trn1    v3.2d, v8.2d, v10.2d
        lsr     x3, x3, #56
        add     x3, x7, x3
        trn1    v4.2d, v11.2d, v12.2d
        and     x5, x2, #0xffffffffffffff
        lsr     x2, x2, #56
        stp     q1, q2, [sp, #128]
        add     x2, x9, x2
        stp     q3, q4, [sp, #160]
        stp     x5, x2, [sp, #448]
        stp     x4, x3, [sp, #480]
        trn2    v0.2d, v0.2d, v13.2d
        mov     x2, #0x1fffffffffffffe
        mov     x3, #0x1fffffffffffffc
        trn2    v1.2d, v14.2d, v15.2d
        ldp     x4, x5, [x0, #128]
        trn2    v2.2d, v8.2d, v10.2d
        ldp     x6, x7, [sp, #256]
        add     x8, x4, x2
        trn2    v3.2d, v11.2d, v12.2d
        sub     x8, x8, x6
        stp     q0, q1, [sp, #192]
        add     x4, x4, x6
        add     x6, x5, x2
        stp     q2, q3, [sp, #224]
        sub     x6, x6, x7
        add     x5, x5, x7
        movi    v0.2d, #0xffffffff
        stp     x8, x6, [sp, #320]
        ushr    v0.2d, v0.2d, #4
        stp     x4, x5, [sp, #384]
        ldp     x4, x5, [x0, #144]
        ldp     x6, x7, [sp, #272]
        add     x8, x4, x2
        sub     x8, x8, x6
        add     x4, x4, x6
        add     x6, x5, x2
        sub     x6, x6, x7
        add     x5, x5, x7
        stp     x8, x6, [sp, #336]
        stp     x4, x5, [sp, #400]
        ldp     x4, x5, [x0, #160]
        ldp     x6, x7, [sp, #288]
        add     x8, x4, x3
        sub     x8, x8, x6
        add     x4, x4, x6
        add     x6, x5, x2
        sub     x6, x6, x7
        add     x5, x5, x7
        stp     x8, x6, [sp, #352]
        stp     x4, x5, [sp, #416]
        ldp     x4, x5, [x0, #176]
        ldp     x6, x7, [sp, #304]
        add     x8, x4, x2
        sub     x8, x8, x6
        add     x4, x4, x6
        add     x6, x5, x2
        sub     x6, x6, x7
        add     x5, x5, x7
        stp     x8, x6, [sp, #368]
        stp     x4, x5, [sp, #432]
        ldp     x4, x5, [sp, #192]
        ldp     x6, x7, [sp, #128]
        add     x4, x4, x2
        sub     x4, x4, x6
        add     x5, x5, x2
        sub     x5, x5, x7
        stp     x4, x5, [x0, #448]
        ldp     x4, x5, [sp, #208]
        ldp     x6, x7, [sp, #144]
        add     x4, x4, x2
        sub     x4, x4, x6
        add     x5, x5, x2
        sub     x5, x5, x7
        stp     x4, x5, [x0, #464]
        ldp     x4, x5, [sp, #224]
        ldp     x6, x7, [sp, #160]
        add     x3, x4, x3
        sub     x3, x3, x6
        add     x4, x5, x2
        sub     x4, x4, x7
        stp     x3, x4, [x0, #480]
        ldp     x3, x4, [sp, #240]
        ldp     x5, x6, [sp, #176]
        add     x3, x3, x2
        sub     x3, x3, x5
        add     x2, x4, x2
        sub     x2, x2, x6
        stp     x3, x2, [x0, #496]
        movz    x2, #0xfffd, lsl #0
        movk    x2, #0xffff, lsl #16
        movk    x2, #0xffff, lsl #32
        movk    x2, #0x2ff, lsl #48
        movz    x3, #0xfffa, lsl #0
        movk    x3, #0xffff, lsl #16
        movk    x3, #0xffff, lsl #32
        movk    x3, #0x2ff, lsl #48
        ldp     x4, x5, [sp, #448]
        ldp     x6, x7, [sp, #128]
        ldp     x8, x9, [sp, #192]
        add     x4, x4, x2
        sub     x4, x4, x6
        sub     x4, x4, x8
        and     x6, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x5, x5, x2
        sub     x5, x5, x7
        sub     x5, x5, x9
        add     x4, x5, x4
        and     x5, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        ldp     x7, x8, [sp, #464]
        ldp     x9, x10, [sp, #144]
        ldp     x11, x12, [sp, #208]
        add     x7, x7, x2
        sub     x7, x7, x9
        sub     x7, x7, x11
        add     x4, x7, x4
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x8, x8, x2
        sub     x8, x8, x10
        sub     x8, x8, x12
        add     x4, x8, x4
        and     x8, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        stp     x7, x8, [sp, #272]
        ldp     x7, x8, [sp, #480]
        ldp     x9, x10, [sp, #160]
        ldp     x11, x12, [sp, #224]
        add     x3, x7, x3
        sub     x3, x3, x9
        sub     x3, x3, x11
        add     x3, x3, x4
        and     x4, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        add     x7, x8, x2
        sub     x7, x7, x10
        sub     x7, x7, x12
        add     x3, x7, x3
        and     x7, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        ldp     x8, x9, [sp, #496]
        ldp     x10, x11, [sp, #176]
        ldp     x12, x13, [sp, #240]
        add     x8, x8, x2
        sub     x8, x8, x10
        sub     x8, x8, x12
        add     x3, x8, x3
        and     x8, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        add     x2, x9, x2
        sub     x2, x2, x11
        sub     x2, x2, x13
        add     x2, x2, x3
        and     x3, x2, #0xffffffffffffff
        lsr     x2, x2, #56
        stp     x8, x3, [sp, #304]
        add     x3, x6, x2
        stp     x3, x5, [sp, #256]
        ldr     q1, [sp, #256]
        ldr     q2, [sp, #384]
        trn1    v3.2d, v1.2d, v2.2d
        and     v4.16b, v3.16b, v0.16b
        ushr    v3.2d, v3.2d, #28
        uzp1    v3.4s, v4.4s, v3.4s
        trn2    v1.2d, v1.2d, v2.2d
        and     v2.16b, v1.16b, v0.16b
        ushr    v1.2d, v1.2d, #28
        uzp1    v1.4s, v2.4s, v1.4s
        ldr     q2, [sp, #272]
        ldr     q4, [sp, #400]
        trn1    v5.2d, v2.2d, v4.2d
        and     v6.16b, v5.16b, v0.16b
        ushr    v5.2d, v5.2d, #28
        uzp1    v5.4s, v6.4s, v5.4s
        trn2    v2.2d, v2.2d, v4.2d
        and     v4.16b, v2.16b, v0.16b
        ushr    v2.2d, v2.2d, #28
        uzp1    v2.4s, v4.4s, v2.4s
        add     x2, x4, x2
        stp     x2, x7, [sp, #288]
        ldr     q4, [sp, #288]
        ldr     q6, [sp, #416]
        trn1    v7.2d, v4.2d, v6.2d
        and     v8.16b, v7.16b, v0.16b
        ushr    v7.2d, v7.2d, #28
        uzp1    v7.4s, v8.4s, v7.4s
        trn2    v4.2d, v4.2d, v6.2d
        and     v6.16b, v4.16b, v0.16b
        ushr    v4.2d, v4.2d, #28
        uzp1    v4.4s, v6.4s, v4.4s
        ldr     q6, [sp, #304]
        ldr     q8, [sp, #432]
        trn1    v9.2d, v6.2d, v8.2d
        and     v10.16b, v9.16b, v0.16b
        ushr    v9.2d, v9.2d, #28
        uzp1    v9.4s, v10.4s, v9.4s
        trn2    v6.2d, v6.2d, v8.2d
        and     v8.16b, v6.16b, v0.16b
        ushr    v6.2d, v6.2d, #28
        uzp1    v6.4s, v8.4s, v6.4s
        ldr     q8, [sp, #320]
        ldr     q10, [x0, #448]
        trn1    v11.2d, v8.2d, v10.2d
        and     v12.16b, v11.16b, v0.16b
        ushr    v11.2d, v11.2d, #28
        uzp1    v11.4s, v12.4s, v11.4s
        trn2    v8.2d, v8.2d, v10.2d
        and     v10.16b, v8.16b, v0.16b
        ushr    v8.2d, v8.2d, #28
        uzp1    v8.4s, v10.4s, v8.4s
        ldr     q10, [sp, #336]
        ldr     q12, [x0, #464]
        trn1    v13.2d, v10.2d, v12.2d
        and     v14.16b, v13.16b, v0.16b
        ushr    v13.2d, v13.2d, #28
        uzp1    v13.4s, v14.4s, v13.4s
        trn2    v10.2d, v10.2d, v12.2d
        and     v12.16b, v10.16b, v0.16b
        ushr    v10.2d, v10.2d, #28
        uzp1    v10.4s, v12.4s, v10.4s
        ldr     q12, [sp, #352]
        ldr     q14, [x0, #480]
        trn1    v15.2d, v12.2d, v14.2d
        and     v16.16b, v15.16b, v0.16b
        ushr    v15.2d, v15.2d, #28
        uzp1    v15.4s, v16.4s, v15.4s
        trn2    v12.2d, v12.2d, v14.2d
        and     v14.16b, v12.16b, v0.16b
        ushr    v12.2d, v12.2d, #28
        uzp1    v12.4s, v14.4s, v12.4s
        ldr     q14, [sp, #368]
        ldr     q16, [x0, #496]
        trn1    v17.2d, v14.2d, v16.2d
        and     v18.16b, v17.16b, v0.16b
        ushr    v17.2d, v17.2d, #28
        uzp1    v17.4s, v18.4s, v17.4s
        trn2    v14.2d, v14.2d, v16.2d
        and     v0.16b, v14.16b, v0.16b
        ldp     x2, x3, [sp, #320]
        ushr    v14.2d, v14.2d, #28
        ldp     x4, x5, [sp, #336]
        ldp     x6, x7, [sp, #352]
        uzp1    v0.4s, v0.4s, v14.4s
        ldp     x8, x9, [sp, #368]
        add     x10, sp, #1632
        ldp     x11, x12, [sp, #384]
        ldp     x13, x14, [sp, #400]
        add     v14.4s, v11.4s, v15.4s
        ldp     x15, x16, [sp, #416]
        ldp     x17, x19, [sp, #432]
        add     v16.4s, v8.4s, v12.4s
        add     x20, x2, x6
        add     v18.4s, v13.4s, v17.4s
        add     x21, x3, x7
        add     x22, x4, x8
        add     v19.4s, v10.4s, v0.4s
        add     x23, x5, x9
        add     v20.4s, v14.4s, v15.4s
        add     x24, x11, x15
        add     x25, x12, x16
        add     v21.4s, v16.4s, v12.4s
        add     x26, x13, x17
        add     x27, x14, x19
        add     v22.4s, v18.4s, v17.4s
        stp     x20, x21, [sp, #0]
        add     v23.4s, v19.4s, v0.4s
        stp     x22, x23, [sp, #16]
        stp     x24, x25, [sp, #32]
        stp     q11, q8, [x10, #-112]
        stp     x26, x27, [sp, #48]
        stp     q13, q10, [x10, #-80]
        mul     x28, x2, x11
        umulh   x2, x2, x11
        stp     q15, q12, [x10, #-48]
        mul     x11, x3, x14
        umulh   x3, x3, x14
        stp     q17, q0, [x10, #-16]
        subs    x11, x28, x11
        stp     q14, q16, [x10, #32]
        sbc     x3, x2, x3
        mul     x14, x4, x13
        stp     q18, q19, [x10, #64]
        umulh   x4, x4, x13
        subs    x11, x11, x14
        stp     q20, q21, [x10, #112]
        sbc     x3, x3, x4
        stp     q22, q23, [x10, #144]
        mul     x4, x5, x12
        umulh   x5, x5, x12
        ldur    q0, [x10, #-112]
        subs    x4, x11, x4
        umull   v8.2d, v3.2s, v0.2s
        sbc     x3, x3, x5
        mul     x5, x21, x27
        umull2  v10.2d, v3.4s, v0.4s
        umulh   x11, x21, x27
        mul     x12, x22, x26
        umlal   v10.2d, v1.2s, v0.2s
        umulh   x13, x22, x26
        umull2  v11.2d, v1.4s, v0.4s
        adds    x5, x5, x12
        adc     x11, x11, x13
        umlal   v11.2d, v5.2s, v0.2s
        mul     x12, x23, x25
        umull2  v12.2d, v5.4s, v0.4s
        umulh   x13, x23, x25
        adds    x5, x5, x12
        umlal   v12.2d, v2.2s, v0.2s
        adc     x11, x11, x13
        adds    x4, x4, x5
        ldur    q0, [x10, #-48]
        adc     x3, x3, x11
        umull   v13.2d, v7.2s, v0.2s
        subs    x5, x5, x28
        sbc     x2, x11, x2
        umlal2  v8.2d, v2.4s, v0.4s
        mul     x11, x20, x24
        umull2  v14.2d, v7.4s, v0.4s
        umulh   x12, x20, x24
        adds    x5, x5, x11
        umlal   v14.2d, v4.2s, v0.2s
        adc     x2, x2, x12
        mul     x11, x6, x15
        umull2  v15.2d, v4.4s, v0.4s
        umulh   x6, x6, x15
        umlal   v15.2d, v9.2s, v0.2s
        adds    x4, x4, x11
        adc     x3, x3, x6
        umull2  v16.2d, v9.4s, v0.4s
        mul     x6, x7, x19
        umlal   v16.2d, v6.2s, v0.2s
        umulh   x7, x7, x19
        adds    x5, x5, x6
        ldr     q0, [x10, #0]
        adc     x2, x2, x7
        mul     x6, x8, x17
        umlal2  v8.2d, v3.4s, v0.4s
        umulh   x7, x8, x17
        umlal   v8.2d, v1.2s, v0.2s
        adds    x5, x5, x6
        adc     x2, x2, x7
        umlal2  v10.2d, v1.4s, v0.4s
        mul     x6, x9, x16
        umulh   x7, x9, x16
        umlal   v10.2d, v5.2s, v0.2s
        adds    x5, x5, x6
        umlal2  v11.2d, v5.4s, v0.4s
        adc     x2, x2, x7
        and     x6, x4, #0xffffffffffffff
        umlal   v11.2d, v2.2s, v0.2s
        extr    x3, x3, x4, #56
        umlal   v16.2d, v7.2s, v0.2s
        and     x4, x5, #0xffffffffffffff
        extr    x2, x2, x5, #56
        umlal2  v12.2d, v2.4s, v0.4s
        ldp     x5, x7, [sp, #320]
        ldp     x8, x9, [sp, #384]
        ldr     q0, [x10, #80]
        mul     x11, x5, x9
        umlal2  v13.2d, v7.4s, v0.4s
        umulh   x5, x5, x9
        mul     x9, x7, x8
        umlal   v13.2d, v4.2s, v0.2s
        umulh   x7, x7, x8
        umlal2  v14.2d, v4.4s, v0.4s
        adds    x8, x11, x9
        adc     x5, x5, x7
        umlal   v14.2d, v9.2s, v0.2s
        ldp     x7, x9, [sp, #336]
        ldp     x11, x12, [sp, #400]
        umlal2  v15.2d, v9.4s, v0.4s
        mul     x13, x7, x12
        umlal   v15.2d, v6.2s, v0.2s
        umulh   x7, x7, x12
        subs    x12, x8, x13
        umlal2  v16.2d, v6.4s, v0.4s
        sbc     x7, x5, x7
        ldur    q0, [x10, #-16]
        mul     x13, x9, x11
        umulh   x9, x9, x11
        umlal2  v8.2d, v1.4s, v0.4s
        subs    x11, x12, x13
        sbc     x7, x7, x9
        umlal   v8.2d, v5.2s, v0.2s
        ldp     x9, x12, [sp, #16]
        umlal2  v10.2d, v5.4s, v0.4s
        ldp     x13, x14, [sp, #48]
        mul     x15, x9, x14
        umlal   v10.2d, v2.2s, v0.2s
        umulh   x9, x9, x14
        umlal   v15.2d, v7.2s, v0.2s
        mul     x14, x12, x13
        umulh   x12, x12, x13
        umlal2  v11.2d, v2.4s, v0.4s
        adds    x13, x15, x14
        adc     x9, x9, x12
        umlal2  v16.2d, v7.4s, v0.4s
        adds    x11, x11, x13
        umlal   v16.2d, v4.2s, v0.2s
        adc     x7, x7, x9
        subs    x8, x13, x8
        ldr     q0, [x10, #64]
        sbc     x5, x9, x5
        umlal2  v13.2d, v4.4s, v0.4s
        ldp     x9, x12, [sp, #0]
        ldp     x13, x14, [sp, #32]
        umlal   v13.2d, v9.2s, v0.2s
        mul     x15, x9, x14
        umulh   x9, x9, x14
        umlal2  v14.2d, v9.4s, v0.4s
        adds    x8, x8, x15
        umlal   v14.2d, v6.2s, v0.2s
        adc     x5, x5, x9
        mul     x9, x12, x13
        umlal2  v15.2d, v6.4s, v0.4s
        umulh   x12, x12, x13
        adds    x8, x8, x9
        ldur    q0, [x10, #-32]
        adc     x5, x5, x12
        umlal2  v8.2d, v5.4s, v0.4s
        ldp     x9, x12, [sp, #352]
        ldp     x13, x14, [sp, #416]
        umlal   v8.2d, v2.2s, v0.2s
        mul     x15, x9, x14
        umlal   v14.2d, v7.2s, v0.2s
        umulh   x9, x9, x14
        adds    x11, x11, x15
        umlal2  v10.2d, v2.4s, v0.4s
        adc     x7, x7, x9
        mul     x9, x12, x13
        umlal2  v15.2d, v7.4s, v0.4s
        umulh   x12, x12, x13
        umlal   v15.2d, v4.2s, v0.2s
        adds    x9, x11, x9
        adc     x7, x7, x12
        umlal2  v16.2d, v4.4s, v0.4s
        ldp     x11, x12, [sp, #368]
        umlal   v16.2d, v9.2s, v0.2s
        ldp     x13, x14, [sp, #432]
        mul     x15, x11, x14
        ldr     q0, [x10, #48]
        umulh   x11, x11, x14
        adds    x8, x8, x15
        umlal2  v13.2d, v9.4s, v0.4s
        adc     x5, x5, x11
        umlal   v13.2d, v6.2s, v0.2s
        mul     x11, x12, x13
        umulh   x12, x12, x13
        umlal2  v14.2d, v6.4s, v0.4s
        adds    x8, x8, x11
        ldr     q0, [x10, #32]
        adc     x5, x5, x12
        adds    x3, x9, x3
        umlal2  v13.2d, v6.4s, v0.4s
        adc     x7, x7, xzr
        and     x9, x3, #0xffffffffffffff
        ldur    q0, [x10, #-96]
        extr    x3, x7, x3, #56
        umlal   v10.2d, v3.2s, v0.2s
        adds    x2, x8, x2
        adc     x5, x5, xzr
        umlal2  v11.2d, v3.4s, v0.4s
        and     x7, x2, #0xffffffffffffff
        umlal   v11.2d, v1.2s, v0.2s
        extr    x2, x5, x2, #56
        ldp     x5, x8, [sp, #320]
        umlal2  v12.2d, v1.4s, v0.4s
        ldp     x11, x12, [sp, #400]
        ldp     x13, x14, [sp, #384]
        umlal   v12.2d, v5.2s, v0.2s
        ldp     x15, x16, [sp, #336]
        ldur    q0, [x10, #-80]
        mul     x17, x5, x11
        umulh   x5, x5, x11
        umlal   v11.2d, v3.2s, v0.2s
        mul     x11, x8, x14
        umulh   x8, x8, x14
        umlal2  v12.2d, v3.4s, v0.4s
        adds    x11, x17, x11
        umlal   v12.2d, v1.2s, v0.2s
        adc     x5, x5, x8
        mul     x8, x15, x13
        ldur    q0, [x10, #-64]
        umulh   x13, x15, x13
        umlal   v12.2d, v3.2s, v0.2s
        adds    x8, x11, x8
        adc     x5, x5, x13
        add     v0.2d, v13.2d, v8.2d
        mul     x11, x16, x12
        umulh   x12, x16, x12
        add     v13.2d, v14.2d, v10.2d
        subs    x11, x8, x11
        add     v14.2d, v15.2d, v11.2d
        sbc     x12, x5, x12
        ldp     x13, x14, [sp, #16]
        add     v15.2d, v16.2d, v12.2d
        ldp     x15, x16, [sp, #48]
        ldr     q16, [x10, #32]
        mul     x17, x14, x16
        umulh   x14, x14, x16
        add     v17.4s, v3.4s, v7.4s
        adds    x11, x11, x17
        adc     x12, x12, x14
        add     v18.4s, v1.4s, v4.4s
        subs    x8, x17, x8
        add     v19.4s, v5.4s, v9.4s
        sbc     x5, x14, x5
        ldp     x14, x16, [sp, #0]
        add     v20.4s, v2.4s, v6.4s
        ldp     x17, x19, [sp, #32]
        umull   v21.2d, v17.2s, v16.2s
        mul     x20, x14, x15
        umulh   x14, x14, x15
        umull2  v22.2d, v17.4s, v16.4s
        adds    x8, x8, x20
        adc     x5, x5, x14
        umlal   v22.2d, v18.2s, v16.2s
        mul     x14, x16, x19
        umull2  v23.2d, v18.4s, v16.4s
        umulh   x15, x16, x19
        adds    x8, x8, x14
        umlal   v23.2d, v19.2s, v16.2s
        adc     x5, x5, x15
        umull2  v24.2d, v19.4s, v16.4s
        mul     x14, x13, x17
        umulh   x13, x13, x17
        umlal   v24.2d, v20.2s, v16.2s
        adds    x8, x8, x14
        adc     x5, x5, x13
        ldr     q16, [x10, #160]
        ldp     x13, x14, [sp, #352]
        umlal2  v21.2d, v17.4s, v16.4s
        ldp     x15, x16, [sp, #432]
        ldp     x17, x19, [sp, #416]
        umlal   v21.2d, v18.2s, v16.2s
        ldp     x20, x21, [sp, #368]
        mul     x22, x13, x15
        umlal2  v22.2d, v18.4s, v16.4s
        umulh   x13, x13, x15
        umlal   v22.2d, v19.2s, v16.2s
        adds    x11, x11, x22
        adc     x12, x12, x13
        umlal2  v23.2d, v19.4s, v16.4s
        mul     x13, x14, x19
        umlal   v23.2d, v20.2s, v16.2s
        umulh   x14, x14, x19
        adds    x11, x11, x13
        umlal2  v24.2d, v20.4s, v16.4s
        adc     x12, x12, x14
        mul     x13, x20, x17
        ldr     q16, [x10, #144]
        umulh   x14, x20, x17
        umlal2  v21.2d, v18.4s, v16.4s
        adds    x11, x11, x13
        adc     x12, x12, x14
        umlal   v21.2d, v19.2s, v16.2s
        mul     x13, x21, x16
        umlal2  v22.2d, v19.4s, v16.4s
        umulh   x14, x21, x16
        adds    x8, x8, x13
        umlal   v22.2d, v20.2s, v16.2s
        adc     x5, x5, x14
        adds    x3, x11, x3
        umlal2  v23.2d, v20.4s, v16.4s
        adc     x11, x12, xzr
        ldr     q16, [x10, #128]
        and     x12, x3, #0xffffffffffffff
        extr    x3, x11, x3, #56
        umlal2  v21.2d, v19.4s, v16.4s
        adds    x2, x8, x2
        umlal   v21.2d, v20.2s, v16.2s
        adc     x5, x5, xzr
        and     x8, x2, #0xffffffffffffff
        umlal2  v22.2d, v20.4s, v16.4s
        extr    x2, x5, x2, #56
        ldp     x5, x11, [sp, #320]
        ldr     q16, [x10, #112]
        ldp     x13, x14, [sp, #400]
        umlal2  v21.2d, v20.4s, v16.4s
        ldp     x15, x16, [sp, #336]
        ldp     x17, x19, [sp, #384]
        ldr     q16, [x10, #48]
        mul     x20, x5, x14
        umlal   v22.2d, v17.2s, v16.2s
        umulh   x5, x5, x14
        mul     x14, x11, x13
        umlal2  v23.2d, v17.4s, v16.4s
        umulh   x11, x11, x13
        adds    x13, x20, x14
        umlal   v23.2d, v18.2s, v16.2s
        adc     x5, x5, x11
        umlal2  v24.2d, v18.4s, v16.4s
        mul     x11, x15, x19
        umulh   x14, x15, x19
        umlal   v24.2d, v19.2s, v16.2s
        adds    x11, x13, x11
        ldr     q16, [x10, #64]
        adc     x5, x5, x14
        mul     x13, x16, x17
        umlal   v23.2d, v17.2s, v16.2s
        umulh   x14, x16, x17
        adds    x11, x11, x13
        umlal2  v24.2d, v17.4s, v16.4s
        adc     x5, x5, x14
        umlal   v24.2d, v18.2s, v16.2s
        ldp     x13, x14, [sp, #0]
        ldp     x15, x16, [sp, #48]
        ldr     q16, [x10, #80]
        ldp     x17, x19, [sp, #16]
        ldp     x20, x21, [sp, #32]
        umlal   v24.2d, v17.2s, v16.2s
        mul     x22, x13, x16
        sub     v8.2d, v21.2d, v8.2d
        umulh   x13, x13, x16
        mul     x16, x14, x15
        sub     v10.2d, v22.2d, v10.2d
        umulh   x14, x14, x15
        sub     v11.2d, v23.2d, v11.2d
        adds    x15, x22, x16
        adc     x13, x13, x14
        sub     v12.2d, v24.2d, v12.2d
        mul     x14, x17, x21
        umulh   x16, x17, x21
        ldur    q16, [x10, #-104]
        adds    x14, x15, x14
        umull   v21.2d, v3.2s, v16.2s
        adc     x13, x13, x16
        mul     x15, x19, x20
        umull2  v22.2d, v3.4s, v16.4s
        umulh   x16, x19, x20
        umlal   v22.2d, v1.2s, v16.2s
        adds    x14, x14, x15
        adc     x13, x13, x16
        umull2  v23.2d, v1.4s, v16.4s
        subs    x14, x14, x11
        sbc     x13, x13, x5
        umlal   v23.2d, v5.2s, v16.2s
        ldp     x15, x16, [sp, #352]
        umull2  v24.2d, v5.4s, v16.4s
        ldp     x17, x19, [sp, #432]
        ldp     x20, x21, [sp, #368]
        umlal   v24.2d, v2.2s, v16.2s
        ldp     x22, x23, [sp, #416]
        ldur    q16, [x10, #-40]
        mul     x24, x15, x19
        umulh   x15, x15, x19
        umull   v25.2d, v7.2s, v16.2s
        adds    x11, x11, x24
        adc     x5, x5, x15
        umlal2  v21.2d, v2.4s, v16.4s
        mul     x15, x16, x17
        umull2  v26.2d, v7.4s, v16.4s
        umulh   x16, x16, x17
        adds    x11, x11, x15
        umlal   v26.2d, v4.2s, v16.2s
        adc     x5, x5, x16
        umull2  v27.2d, v4.4s, v16.4s
        mul     x15, x20, x23
        umulh   x16, x20, x23
        umlal   v27.2d, v9.2s, v16.2s
        adds    x11, x11, x15
        adc     x5, x5, x16
        umull2  v28.2d, v9.4s, v16.4s
        mul     x15, x21, x22
        umlal   v28.2d, v6.2s, v16.2s
        umulh   x16, x21, x22
        adds    x11, x11, x15
        ldur    q16, [x10, #-120]
        adc     x5, x5, x16
        adds    x3, x11, x3
        umlal2  v21.2d, v3.4s, v16.4s
        adc     x5, x5, xzr
        umlal2  v22.2d, v1.4s, v16.4s
        and     x11, x3, #0xffffffffffffff
        extr    x3, x5, x3, #56
        umlal2  v23.2d, v5.4s, v16.4s
        stp     x12, x11, [x0, #144]
        umlal2  v24.2d, v2.4s, v16.4s
        adds    x2, x14, x2
        adc     x5, x13, xzr
        ldur    q16, [x10, #-56]
        and     x11, x2, #0xffffffffffffff
        extr    x2, x5, x2, #56
        umlal2  v25.2d, v7.4s, v16.4s
        stp     x8, x11, [x0, #176]
        umlal2  v26.2d, v4.4s, v16.4s
        add     x3, x4, x3
        add     x3, x3, x2
        umlal2  v27.2d, v9.4s, v16.4s
        add     x2, x6, x2
        umlal   v24.2d, v3.2s, v16.2s
        and     x4, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        umlal2  v28.2d, v6.4s, v16.4s
        add     x3, x7, x3
        and     x5, x2, #0xffffffffffffff
        ldur    q16, [x10, #8]
        lsr     x2, x2, #56
        umlal   v21.2d, v1.2s, v16.2s
        add     x2, x9, x2
        stp     x5, x2, [x0, #128]
        umlal   v22.2d, v5.2s, v16.2s
        stp     x4, x3, [x0, #160]
        umlal   v23.2d, v2.2s, v16.2s
        ldp     x2, x3, [sp, #256]
        ldp     x4, x5, [sp, #272]
        umlal   v28.2d, v7.2s, v16.2s
        ldp     x6, x7, [sp, #288]
        ldp     x8, x9, [sp, #304]
        ldur    q16, [x10, #88]
        ldp     x11, x12, [x0, #448]
        umlal   v25.2d, v4.2s, v16.2s
        ldp     x13, x14, [x0, #464]
        ldp     x15, x16, [x0, #480]
        umlal   v26.2d, v9.2s, v16.2s
        ldp     x17, x19, [x0, #496]
        umlal   v27.2d, v6.2s, v16.2s
        add     x20, x2, x6
        add     x21, x3, x7
        ldur    q16, [x10, #-8]
        add     x22, x4, x8
        add     x23, x5, x9
        umlal2  v21.2d, v1.4s, v16.4s
        add     x24, x11, x15
        umlal   v21.2d, v5.2s, v16.2s
        add     x25, x12, x16
        add     x26, x13, x17
        umlal2  v22.2d, v5.4s, v16.4s
        add     x27, x14, x19
        stp     x20, x21, [sp, #0]
        umlal   v22.2d, v2.2s, v16.2s
        stp     x22, x23, [sp, #16]
        umlal   v27.2d, v7.2s, v16.2s
        stp     x24, x25, [sp, #32]
        stp     x26, x27, [sp, #48]
        umlal2  v23.2d, v2.4s, v16.4s
        mul     x28, x2, x11
        umlal2  v28.2d, v7.4s, v16.4s
        umulh   x2, x2, x11
        mul     x11, x3, x14
        umlal   v28.2d, v4.2s, v16.2s
        umulh   x3, x3, x14
        subs    x11, x28, x11
        ldur    q16, [x10, #72]
        sbc     x3, x2, x3
        umlal2  v25.2d, v4.4s, v16.4s
        mul     x14, x4, x13
        umulh   x4, x4, x13
        umlal   v25.2d, v9.2s, v16.2s
        subs    x11, x11, x14
        umlal2  v26.2d, v9.4s, v16.4s
        sbc     x3, x3, x4
        mul     x4, x5, x12
        umlal   v26.2d, v6.2s, v16.2s
        umulh   x5, x5, x12
        subs    x4, x11, x4
        umlal2  v27.2d, v6.4s, v16.4s
        sbc     x3, x3, x5
        ldur    q16, [x10, #-24]
        mul     x5, x21, x27
        umulh   x11, x21, x27
        umlal2  v21.2d, v5.4s, v16.4s
        mul     x12, x22, x26
        umlal   v21.2d, v2.2s, v16.2s
        umulh   x13, x22, x26
        adds    x5, x5, x12
        umlal   v26.2d, v7.2s, v16.2s
        adc     x11, x11, x13
        mul     x12, x23, x25
        umlal2  v22.2d, v2.4s, v16.4s
        umulh   x13, x23, x25
        umlal2  v27.2d, v7.4s, v16.4s
        adds    x5, x5, x12
        adc     x11, x11, x13
        umlal   v27.2d, v4.2s, v16.2s
        adds    x4, x4, x5
        umlal2  v28.2d, v4.4s, v16.4s
        adc     x3, x3, x11
        subs    x5, x5, x28
        umlal   v28.2d, v9.2s, v16.2s
        sbc     x2, x11, x2
        mul     x11, x20, x24
        ldur    q2, [x10, #56]
        umulh   x12, x20, x24
        umlal2  v25.2d, v9.4s, v2.4s
        adds    x5, x5, x11
        adc     x2, x2, x12
        umlal   v25.2d, v6.2s, v2.2s
        mul     x11, x6, x15
        umlal2  v26.2d, v6.4s, v2.4s
        umulh   x6, x6, x15
        adds    x4, x4, x11
        ldur    q2, [x10, #40]
        adc     x3, x3, x6
        mul     x6, x7, x19
        umlal2  v25.2d, v6.4s, v2.4s
        umulh   x7, x7, x19
        ldur    q2, [x10, #-88]
        adds    x5, x5, x6
        adc     x2, x2, x7
        umlal   v22.2d, v3.2s, v2.2s
        mul     x6, x8, x17
        umulh   x7, x8, x17
        umlal2  v23.2d, v3.4s, v2.4s
        adds    x5, x5, x6
        umlal   v23.2d, v1.2s, v2.2s
        adc     x2, x2, x7
        mul     x6, x9, x16
        umlal2  v24.2d, v1.4s, v2.4s
        umulh   x7, x9, x16
        umlal   v24.2d, v5.2s, v2.2s
        adds    x5, x5, x6
        adc     x2, x2, x7
        ldur    q2, [x10, #-72]
        and     x6, x4, #0xffffffffffffff
        extr    x3, x3, x4, #56
        umlal   v23.2d, v3.2s, v2.2s
        and     x4, x5, #0xffffffffffffff
        umlal2  v24.2d, v3.4s, v2.4s
        extr    x2, x2, x5, #56
        ldp     x5, x7, [sp, #256]
        umlal   v24.2d, v1.2s, v2.2s
        ldp     x8, x9, [x0, #448]
        add     v1.2d, v25.2d, v21.2d
        mul     x11, x5, x9
        umulh   x5, x5, x9
        add     v2.2d, v26.2d, v22.2d
        mul     x9, x7, x8
        umulh   x7, x7, x8
        add     v3.2d, v27.2d, v23.2d
        adds    x8, x11, x9
        add     v4.2d, v28.2d, v24.2d
        adc     x5, x5, x7
        ldp     x7, x9, [sp, #272]
        ldur    q5, [x10, #40]
        ldp     x11, x12, [x0, #464]
        umull   v6.2d, v17.2s, v5.2s
        mul     x13, x7, x12
        umulh   x7, x7, x12
        umull2  v7.2d, v17.4s, v5.4s
        subs    x12, x8, x13
        sbc     x7, x5, x7
        umlal   v7.2d, v18.2s, v5.2s
        mul     x13, x9, x11
        umull2  v9.2d, v18.4s, v5.4s
        umulh   x9, x9, x11
        subs    x11, x12, x13
        umlal   v9.2d, v19.2s, v5.2s
        sbc     x7, x7, x9
        umull2  v16.2d, v19.4s, v5.4s
        ldp     x9, x12, [sp, #16]
        ldp     x13, x14, [sp, #48]
        umlal   v16.2d, v20.2s, v5.2s
        mul     x15, x9, x14
        umulh   x9, x9, x14
        ldur    q5, [x10, #24]
        mul     x14, x12, x13
        umlal2  v6.2d, v17.4s, v5.4s
        umulh   x12, x12, x13
        adds    x13, x15, x14
        umlal2  v7.2d, v18.4s, v5.4s
        adc     x9, x9, x12
        adds    x11, x11, x13
        umlal2  v9.2d, v19.4s, v5.4s
        adc     x7, x7, x9
        umlal2  v16.2d, v20.4s, v5.4s
        subs    x8, x13, x8
        sbc     x5, x9, x5
        ldur    q5, [x10, #168]
        ldp     x9, x12, [sp, #0]
        umlal   v6.2d, v18.2s, v5.2s
        ldp     x13, x14, [sp, #32]
        mul     x15, x9, x14
        umlal   v7.2d, v19.2s, v5.2s
        umulh   x9, x9, x14
        adds    x8, x8, x15
        umlal   v9.2d, v20.2s, v5.2s
        adc     x5, x5, x9
        ldur    q5, [x10, #152]
        mul     x9, x12, x13
        umulh   x12, x12, x13
        umlal2  v6.2d, v18.4s, v5.4s
        adds    x8, x8, x9
        umlal   v6.2d, v19.2s, v5.2s
        adc     x5, x5, x12
        ldp     x9, x12, [sp, #288]
        umlal2  v7.2d, v19.4s, v5.4s
        ldp     x13, x14, [x0, #480]
        mul     x15, x9, x14
        umlal   v7.2d, v20.2s, v5.2s
        umulh   x9, x9, x14
        umlal2  v9.2d, v20.4s, v5.4s
        adds    x11, x11, x15
        adc     x7, x7, x9
        ldur    q5, [x10, #136]
        mul     x9, x12, x13
        umlal2  v6.2d, v19.4s, v5.4s
        umulh   x12, x12, x13
        adds    x9, x11, x9
        umlal   v6.2d, v20.2s, v5.2s
        adc     x7, x7, x12
        ldp     x11, x12, [sp, #304]
        umlal2  v7.2d, v20.4s, v5.4s
        ldp     x13, x14, [x0, #496]
        ldur    q5, [x10, #120]
        mul     x15, x11, x14
        umulh   x11, x11, x14
        umlal2  v6.2d, v20.4s, v5.4s
        adds    x8, x8, x15
        ldur    q5, [x10, #56]
        adc     x5, x5, x11
        mul     x11, x12, x13
        umlal   v7.2d, v17.2s, v5.2s
        umulh   x12, x12, x13
        adds    x8, x8, x11
        umlal2  v9.2d, v17.4s, v5.4s
        adc     x5, x5, x12
        umlal   v9.2d, v18.2s, v5.2s
        adds    x3, x9, x3
        adc     x7, x7, xzr
        umlal2  v16.2d, v18.4s, v5.4s
        and     x9, x3, #0xffffffffffffff
        umlal   v16.2d, v19.2s, v5.2s
        extr    x3, x7, x3, #56
        adds    x2, x8, x2
        ldur    q5, [x10, #72]
        adc     x5, x5, xzr
        and     x7, x2, #0xffffffffffffff
        umlal   v9.2d, v17.2s, v5.2s
        extr    x2, x5, x2, #56
        umlal2  v16.2d, v17.4s, v5.4s
        ldp     x5, x8, [sp, #256]
        ldp     x11, x12, [x0, #464]
        umlal   v16.2d, v18.2s, v5.2s
        ldp     x13, x14, [x0, #448]
        ldp     x15, x16, [sp, #272]
        ldur    q5, [x10, #88]
        mul     x10, x5, x11
        umlal   v16.2d, v17.2s, v5.2s
        umulh   x5, x5, x11
        mul     x11, x8, x14
        sub     v5.2d, v6.2d, v21.2d
        umulh   x8, x8, x14
        sub     v6.2d, v7.2d, v22.2d
        adds    x10, x10, x11
        adc     x5, x5, x8
        sub     v7.2d, v9.2d, v23.2d
        mul     x8, x15, x13
        umulh   x11, x15, x13
        sub     v9.2d, v16.2d, v24.2d
        adds    x8, x10, x8
        movi    v16.2d, #0xffffffff
        adc     x5, x5, x11
        mul     x10, x16, x12
        ushr    v16.2d, v16.2d, #4
        umulh   x11, x16, x12
        usra    v1.2d, v0.2d, #28
        subs    x10, x8, x10
        sbc     x11, x5, x11
        and     v0.16b, v0.16b, v16.16b
        ldp     x12, x13, [sp, #16]
        ldp     x14, x15, [sp, #48]
        usra    v5.2d, v8.2d, #28
        mul     x16, x13, x15
        and     v8.16b, v8.16b, v16.16b
        umulh   x13, x13, x15
        adds    x10, x10, x16
        usra    v13.2d, v1.2d, #28
        adc     x11, x11, x13
        and     v1.16b, v1.16b, v16.16b
        subs    x8, x16, x8
        sbc     x5, x13, x5
        usra    v10.2d, v5.2d, #28
        ldp     x13, x15, [sp, #0]
        ldp     x16, x17, [sp, #32]
        and     v5.16b, v5.16b, v16.16b
        mul     x19, x13, x14
        usra    v2.2d, v13.2d, #28
        umulh   x13, x13, x14
        adds    x8, x8, x19
        and     v13.16b, v13.16b, v16.16b
        adc     x5, x5, x13
        usra    v6.2d, v10.2d, #28
        mul     x13, x15, x17
        umulh   x14, x15, x17
        and     v10.16b, v10.16b, v16.16b
        adds    x8, x8, x13
        adc     x5, x5, x14
        usra    v14.2d, v2.2d, #28
        mul     x13, x12, x16
        and     v2.16b, v2.16b, v16.16b
        umulh   x12, x12, x16
        adds    x8, x8, x13
        usra    v11.2d, v6.2d, #28
        adc     x5, x5, x12
        ldp     x12, x13, [sp, #288]
        and     v6.16b, v6.16b, v16.16b
        ldp     x14, x15, [x0, #496]
        usra    v3.2d, v14.2d, #28
        ldp     x16, x17, [x0, #480]
        ldp     x19, x20, [sp, #304]
        and     v14.16b, v14.16b, v16.16b
        mul     x21, x12, x14
        usra    v7.2d, v11.2d, #28
        umulh   x12, x12, x14
        adds    x10, x10, x21
        and     v11.16b, v11.16b, v16.16b
        adc     x11, x11, x12
        mul     x12, x13, x17
        usra    v15.2d, v3.2d, #28
        umulh   x13, x13, x17
        and     v3.16b, v3.16b, v16.16b
        adds    x10, x10, x12
        adc     x11, x11, x13
        usra    v12.2d, v7.2d, #28
        mul     x12, x19, x16
        and     v7.16b, v7.16b, v16.16b
        umulh   x13, x19, x16
        adds    x10, x10, x12
        usra    v4.2d, v15.2d, #28
        adc     x11, x11, x13
        mul     x12, x20, x15
        and     v15.16b, v15.16b, v16.16b
        umulh   x13, x20, x15
        usra    v9.2d, v12.2d, #28
        adds    x8, x8, x12
        adc     x5, x5, x13
        and     v12.16b, v12.16b, v16.16b
        adds    x3, x10, x3
        usra    v8.2d, v4.2d, #28
        adc     x10, x11, xzr
        and     x11, x3, #0xffffffffffffff
        usra    v8.2d, v9.2d, #28
        extr    x3, x10, x3, #56
        adds    x2, x8, x2
        usra    v0.2d, v9.2d, #28
        adc     x5, x5, xzr
        and     v4.16b, v4.16b, v16.16b
        and     x8, x2, #0xffffffffffffff
        extr    x2, x5, x2, #56
        and     v9.16b, v9.16b, v16.16b
        ldp     x5, x10, [sp, #256]
        usra    v1.2d, v0.2d, #28
        ldp     x12, x13, [x0, #464]
        ldp     x14, x15, [sp, #272]
        and     v0.16b, v0.16b, v16.16b
        ldp     x16, x17, [x0, #448]
        mul     x19, x5, x13
        usra    v5.2d, v8.2d, #28
        umulh   x5, x5, x13
        and     v8.16b, v8.16b, v16.16b
        mul     x13, x10, x12
        umulh   x10, x10, x12
        sli     v0.2d, v1.2d, #28
        adds    x12, x19, x13
        adc     x5, x5, x10
        sli     v13.2d, v2.2d, #28
        mul     x10, x14, x17
        sli     v14.2d, v3.2d, #28
        umulh   x13, x14, x17
        adds    x10, x12, x10
        sli     v15.2d, v4.2d, #28
        adc     x5, x5, x13
        sli     v8.2d, v5.2d, #28
        mul     x12, x15, x16
        umulh   x13, x15, x16
        sli     v10.2d, v6.2d, #28
        adds    x10, x10, x12
        adc     x5, x5, x13
        sli     v11.2d, v7.2d, #28
        ldp     x12, x13, [sp, #0]
        sli     v12.2d, v9.2d, #28
        ldp     x14, x15, [sp, #48]
        ldp     x16, x17, [sp, #16]
        trn1    v1.2d, v0.2d, v13.2d
        ldp     x19, x20, [sp, #32]
        trn1    v2.2d, v14.2d, v15.2d
        mul     x21, x12, x15
        umulh   x12, x12, x15
        trn1    v3.2d, v8.2d, v10.2d
        mul     x15, x13, x14
        umulh   x13, x13, x14
        trn1    v4.2d, v11.2d, v12.2d
        adds    x14, x21, x15
        stp     q1, q2, [x0, #0]
        adc     x12, x12, x13
        mul     x13, x16, x20
        stp     q3, q4, [x0, #32]
        umulh   x15, x16, x20
        trn2    v0.2d, v0.2d, v13.2d
        adds    x13, x14, x13
        adc     x12, x12, x15
        trn2    v1.2d, v14.2d, v15.2d
        mul     x14, x17, x19
        umulh   x15, x17, x19
        trn2    v2.2d, v8.2d, v10.2d
        adds    x13, x13, x14
        trn2    v3.2d, v11.2d, v12.2d
        adc     x12, x12, x15
        subs    x13, x13, x10
        stp     q0, q1, [x0, #64]
        sbc     x12, x12, x5
        stp     q2, q3, [x0, #96]
        ldp     x14, x15, [sp, #288]
        ldp     x16, x17, [x0, #496]
        ldp     x19, x20, [sp, #304]
        ldp     x21, x22, [x0, #480]
        mul     x23, x14, x17
        umulh   x14, x14, x17
        adds    x10, x10, x23
        adc     x5, x5, x14
        mul     x14, x15, x16
        umulh   x15, x15, x16
        adds    x10, x10, x14
        adc     x5, x5, x15
        mul     x14, x19, x22
        umulh   x15, x19, x22
        adds    x10, x10, x14
        adc     x5, x5, x15
        mul     x14, x20, x21
        umulh   x15, x20, x21
        adds    x10, x10, x14
        adc     x5, x5, x15
        adds    x3, x10, x3
        adc     x5, x5, xzr
        and     x10, x3, #0xffffffffffffff
        extr    x3, x5, x3, #56
        stp     x11, x10, [x0, #208]
        adds    x2, x13, x2
        adc     x5, x12, xzr
        and     x10, x2, #0xffffffffffffff
        extr    x2, x5, x2, #56
        stp     x8, x10, [x0, #240]
        add     x3, x4, x3
        add     x3, x3, x2
        add     x2, x6, x2
        and     x4, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        add     x3, x7, x3
        and     x5, x2, #0xffffffffffffff
        lsr     x2, x2, #56
        add     x2, x9, x2
        stp     x5, x2, [x0, #192]
        stp     x4, x3, [x0, #224]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmulbase_alt_madd)

// Local subroutine: the doubling of the accumulator X, Y, Z (projective)
// at x0, giving X, Y, Z, T in extended coordinates.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmulbase_alt_dbl)

Ledwards448_scalarmulbase_alt_dbl:
        CFI_START
        movi    v0.2d, #0xffffffff
        ushr    v0.2d, v0.2d, #4
        ldr     q1, [x0, #0]
        ldr     q2, [x0, #64]
        trn1    v3.2d, v1.2d, v2.2d
        and     v4.16b, v3.16b, v0.16b
        ushr    v3.2d, v3.2d, #28
        ldp     x2, x3, [x0]
        uzp1    v3.4s, v4.4s, v3.4s
        ldp     x4, x5, [x0, #64]
        add     x2, x2, x4
        trn2    v1.2d, v1.2d, v2.2d
        add     x3, x3, x5
        stp     x2, x3, [sp, #320]
        and     v2.16b, v1.16b, v0.16b
        ldp     x2, x3, [x0, #16]
        ushr    v1.2d, v1.2d, #28
        ldp     x4, x5, [x0, #80]
        add     x2, x2, x4
        uzp1    v1.4s, v2.4s, v1.4s
        add     x3, x3, x5
        stp     x2, x3, [sp, #336]
        ldr     q2, [x0, #16]
        ldp     x2, x3, [x0, #32]
        ldp     x4, x5, [x0, #96]
        ldr     q4, [x0, #80]
        add     x2, x2, x4
        trn1    v5.2d, v2.2d, v4.2d
        add     x3, x3, x5
        stp     x2, x3, [sp, #352]
        and     v6.16b, v5.16b, v0.16b
        ldp     x2, x3, [x0, #48]
        ldp     x4, x5, [x0, #112]
        ushr    v5.2d, v5.2d, #28
        add     x2, x2, x4
        add     x3, x3, x5
        uzp1    v5.4s, v6.4s, v5.4s
        stp     x2, x3, [sp, #368]
        trn2    v2.2d, v2.2d, v4.2d
        ldp     x2, x3, [x0, #128]
        ldp     x4, x5, [x0, #144]
        and     v4.16b, v2.16b, v0.16b
        ldp     x6, x7, [x0, #160]
        ldp     x8, x9, [x0, #176]
        ushr    v2.2d, v2.2d, #28
        add     x10, x2, x6
        add     x11, x3, x7
        uzp1    v2.4s, v4.4s, v2.4s
        add     x12, x4, x8
        ldr     q4, [x0, #32]
        add     x13, x5, x9
        lsl     x14, x2, #1
        ldr     q6, [x0, #96]
        lsl     x15, x3, #1
        lsl     x16, x4, #1
        trn1    v7.2d, v4.2d, v6.2d
        lsl     x5, x5, #1
        lsl     x17, x6, #1
        and     v8.16b, v7.16b, v0.16b
        lsl     x19, x7, #1
        ushr    v7.2d, v7.2d, #28
        lsl     x20, x8, #1
        lsl     x9, x9, #1
        uzp1    v7.4s, v8.4s, v7.4s
        lsl     x21, x10, #1
        lsl     x22, x11, #1
        trn2    v4.2d, v4.2d, v6.2d
        lsl     x23, x12, #1
        lsl     x24, x13, #1
        and     v6.16b, v4.16b, v0.16b
        stp     x10, x11, [sp, #0]
        ushr    v4.2d, v4.2d, #28
        stp     x12, x13, [sp, #16]
        stp     x21, x22, [sp, #32]
        uzp1    v4.4s, v6.4s, v4.4s
        stp     x23, x24, [sp, #48]
        stp     x14, x15, [sp, #64]
        ldr     q6, [x0, #48]
        stp     x16, x5, [sp, #80]
        ldr     q8, [x0, #112]
        stp     x17, x19, [sp, #96]
        stp     x20, x9, [sp, #112]
        trn1    v9.2d, v6.2d, v8.2d
        mul     x13, x2, x2
        umulh   x2, x2, x2
        and     v10.16b, v9.16b, v0.16b
        mul     x14, x3, x5
        umulh   x3, x3, x5
        ushr    v9.2d, v9.2d, #28
        subs    x5, x13, x14
        uzp1    v9.4s, v10.4s, v9.4s
        sbc     x3, x2, x3
        mul     x14, x4, x4
        trn2    v6.2d, v6.2d, v8.2d
        umulh   x4, x4, x4
        subs    x5, x5, x14
        and     v0.16b, v6.16b, v0.16b
        sbc     x3, x3, x4
        mul     x4, x11, x24
        ushr    v6.2d, v6.2d, #28
        umulh   x11, x11, x24
        uzp1    v0.4s, v0.4s, v6.4s
        mul     x14, x12, x12
        umulh   x12, x12, x12
        add     v6.4s, v3.4s, v7.4s
        adds    x4, x4, x14
        adc     x11, x11, x12
        add     v8.4s, v1.4s, v4.4s
        adds    x5, x5, x4
        adc     x3, x3, x11
        add     v10.4s, v5.4s, v9.4s
        subs    x4, x4, x13
        add     v11.4s, v2.4s, v0.4s
        sbc     x2, x11, x2
        mul     x11, x10, x10
        umull2  v12.2d, v6.4s, v11.4s
        umulh   x10, x10, x10
        adds    x4, x4, x11
        umull2  v13.2d, v6.4s, v11.4s
        adc     x2, x2, x10
        mul     x10, x6, x6
        umlal   v12.2d, v8.2s, v11.2s
        umulh   x6, x6, x6
        umlal   v13.2d, v8.2s, v11.2s
        adds    x5, x5, x10
        adc     x3, x3, x6
        umull2  v14.2d, v8.4s, v11.4s
        mul     x6, x7, x9
        umulh   x7, x7, x9
        umull2  v15.2d, v8.4s, v11.4s
        adds    x4, x4, x6
        adc     x2, x2, x7
        umlal   v14.2d, v10.2s, v11.2s
        mul     x6, x8, x8
        umlal   v15.2d, v10.2s, v11.2s
        umulh   x7, x8, x8
        adds    x4, x4, x6
        umull2  v16.2d, v10.4s, v11.4s
        adc     x2, x2, x7
        and     x6, x5, #0xffffffffffffff
        umull2  v17.2d, v10.4s, v11.4s
        extr    x3, x3, x5, #56
        and     x5, x4, #0xffffffffffffff
        umull   v18.2d, v6.2s, v11.2s
        extr    x2, x2, x4, #56
        umlal2  v12.2d, v8.4s, v10.4s
        ldp     x4, x7, [x0, #128]
        ldp     x7, x8, [sp, #64]
        umlal2  v13.2d, v8.4s, v10.4s
        mul     x7, x4, x8
        umulh   x4, x4, x8
        umlal   v17.2d, v6.2s, v10.2s
        ldp     x8, x9, [x0, #144]
        ldp     x9, x10, [sp, #80]
        umlal2  v18.2d, v6.4s, v10.4s
        mul     x9, x8, x10
        umlal   v18.2d, v8.2s, v10.2s
        umulh   x8, x8, x10
        subs    x9, x7, x9
        umlal2  v13.2d, v7.4s, v0.4s
        sbc     x8, x4, x8
        ldp     x10, x11, [sp, #16]
        umlal   v13.2d, v4.2s, v0.2s
        ldp     x11, x12, [sp, #48]
        mul     x11, x10, x12
        umlal2  v15.2d, v4.4s, v0.4s
        umulh   x10, x10, x12
        umlal   v15.2d, v9.2s, v0.2s
        adds    x9, x9, x11
        adc     x8, x8, x10
        umlal2  v17.2d, v9.4s, v0.4s
        subs    x7, x11, x7
        sbc     x4, x10, x4
        umull   v19.2d, v7.2s, v0.2s
        ldp     x10, x11, [sp, #0]
        ldp     x11, x12, [sp, #32]
        umlal2  v13.2d, v4.4s, v9.4s
        mul     x11, x10, x12
        umlal   v16.2d, v7.2s, v9.2s
        umulh   x10, x10, x12
        adds    x7, x7, x11
        umlal2  v19.2d, v7.4s, v9.4s
        adc     x4, x4, x10
        ldp     x10, x11, [x0, #160]
        umlal   v19.2d, v4.2s, v9.2s
        ldp     x11, x12, [sp, #96]
        mul     x11, x10, x12
        umlal   v14.2d, v7.2s, v4.2s
        umulh   x10, x10, x12
        umlal2  v16.2d, v7.4s, v4.4s
        adds    x9, x9, x11
        adc     x8, x8, x10
        umlal   v15.2d, v6.2s, v8.2s
        ldp     x10, x11, [x0, #176]
        ldp     x11, x12, [sp, #112]
        umlal2  v17.2d, v6.4s, v8.4s
        mul     x11, x10, x12
        umulh   x10, x10, x12
        umlal   v19.2d, v3.2s, v2.2s
        adds    x7, x7, x11
        umlsl2  v12.2d, v3.4s, v2.4s
        adc     x4, x4, x10
        adds    x3, x9, x3
        umlsl   v12.2d, v1.2s, v2.2s
        adc     x8, x8, xzr
        and     x9, x3, #0xffffffffffffff
        umlsl2  v14.2d, v1.4s, v2.4s
        extr    x3, x8, x3, #56
        adds    x2, x7, x2
        umlsl   v14.2d, v5.2s, v2.2s
        adc     x4, x4, xzr
        umlsl2  v16.2d, v5.4s, v2.4s
        and     x7, x2, #0xffffffffffffff
        extr    x2, x4, x2, #56
        umlsl   v18.2d, v3.2s, v2.2s
        ldp     x4, x8, [x0, #128]
        ldp     x10, x11, [sp, #80]
        umlal   v16.2d, v3.2s, v5.2s
        mul     x11, x4, x10
        umulh   x4, x4, x10
        umlal2  v19.2d, v3.4s, v5.4s
        mul     x10, x8, x8
        umlal   v19.2d, v1.2s, v5.2s
        umulh   x8, x8, x8
        adds    x10, x11, x10
        umlsl2  v12.2d, v1.4s, v5.4s
        adc     x4, x4, x8
        ldp     x8, x11, [x0, #144]
        umlsl   v17.2d, v3.2s, v5.2s
        mul     x8, x11, x11
        umulh   x11, x11, x11
        umlsl2  v18.2d, v3.4s, v5.4s
        subs    x8, x10, x8
        umlsl   v18.2d, v1.2s, v5.2s
        sbc     x11, x4, x11
        ldp     x12, x13, [sp, #16]
        umlal   v14.2d, v3.2s, v1.2s
        mul     x12, x13, x13
        umulh   x13, x13, x13
        umlal2  v16.2d, v3.4s, v1.4s
        adds    x8, x8, x12
        adc     x11, x11, x13
        umlsl   v15.2d, v3.2s, v1.2s
        subs    x10, x12, x10
        umlsl2  v17.2d, v3.4s, v1.4s
        sbc     x4, x13, x4
        ldp     x12, x13, [sp, #0]
        add     v12.2d, v12.2d, v12.2d
        ldp     x14, x15, [sp, #48]
        mul     x15, x12, x14
        add     v13.2d, v13.2d, v13.2d
        umulh   x12, x12, x14
        adds    x10, x10, x15
        add     v14.2d, v14.2d, v14.2d
        adc     x4, x4, x12
        add     v15.2d, v15.2d, v15.2d
        mul     x12, x13, x13
        umulh   x13, x13, x13
        add     v16.2d, v16.2d, v16.2d
        adds    x10, x10, x12
        adc     x4, x4, x13
        add     v17.2d, v17.2d, v17.2d
        ldp     x12, x13, [x0, #160]
        ldp     x14, x15, [sp, #112]
        add     v18.2d, v18.2d, v18.2d
        mul     x15, x12, x14
        add     v19.2d, v19.2d, v19.2d
        umulh   x12, x12, x14
        adds    x8, x8, x15
        umlal   v12.2d, v3.2s, v3.2s
        adc     x11, x11, x12
        mul     x12, x13, x13
        umlal   v12.2d, v10.2s, v10.2s
        umulh   x13, x13, x13
        adds    x8, x8, x12
        umlal   v13.2d, v10.2s, v10.2s
        adc     x11, x11, x13
        umlal   v12.2d, v7.2s, v7.2s
        ldp     x12, x13, [x0, #176]
        mul     x12, x13, x13
        umlal   v13.2d, v9.2s, v9.2s
        umulh   x13, x13, x13
        adds    x10, x10, x12
        umlal   v13.2d, v6.2s, v6.2s
        adc     x4, x4, x13
        adds    x3, x8, x3
        umlal2  v14.2d, v3.4s, v3.4s
        adc     x8, x11, xzr
        umlal2  v14.2d, v10.4s, v10.4s
        and     x11, x3, #0xffffffffffffff
        extr    x3, x8, x3, #56
        umlal2  v15.2d, v10.4s, v10.4s
        adds    x2, x10, x2
        adc     x4, x4, xzr
        umlal2  v14.2d, v7.4s, v7.4s
        and     x8, x2, #0xffffffffffffff
        extr    x2, x4, x2, #56
        umlal2  v15.2d, v9.4s, v9.4s
        ldp     x4, x10, [x0, #128]
        umlal2  v15.2d, v6.4s, v6.4s
        ldp     x12, x13, [sp, #80]
        mul     x14, x4, x13
        umlal   v16.2d, v1.2s, v1.2s
        umulh   x4, x4, x13
        mul     x13, x10, x12
        umlal   v16.2d, v11.2s, v11.2s
        umulh   x10, x10, x12
        adds    x12, x14, x13
        umlal   v17.2d, v11.2s, v11.2s
        adc     x4, x4, x10
        umlal   v16.2d, v4.2s, v4.2s
        ldp     x10, x13, [sp, #0]
        ldp     x14, x15, [sp, #48]
        umlal   v17.2d, v0.2s, v0.2s
        mul     x16, x10, x15
        umulh   x10, x10, x15
        umlal   v17.2d, v8.2s, v8.2s
        mul     x15, x13, x14
        umulh   x13, x13, x14
        umlal2  v19.2d, v1.4s, v1.4s
        adds    x14, x16, x15
        umlal2  v19.2d, v11.4s, v11.4s
        adc     x10, x10, x13
        subs    x13, x14, x12
        umlal2  v18.2d, v11.4s, v11.4s
        sbc     x10, x10, x4
        ldp     x14, x15, [x0, #160]
        umlal2  v19.2d, v4.4s, v4.4s
        ldp     x16, x17, [sp, #112]
        mul     x19, x14, x17
        umlal2  v18.2d, v0.4s, v0.4s
        umulh   x14, x14, x17
        umlal2  v18.2d, v8.4s, v8.4s
        adds    x12, x12, x19
        adc     x4, x4, x14
        umlsl   v13.2d, v3.2s, v3.2s
        mul     x14, x15, x16
        umulh   x15, x15, x16
        umlsl   v12.2d, v5.2s, v5.2s
        adds    x12, x12, x14
        adc     x4, x4, x15
        umlsl2  v15.2d, v3.4s, v3.4s
        adds    x3, x12, x3
        umlsl2  v14.2d, v5.4s, v5.4s
        adc     x4, x4, xzr
        and     x12, x3, #0xffffffffffffff
        umlsl   v17.2d, v1.2s, v1.2s
        extr    x3, x4, x3, #56
        stp     x11, x12, [sp, #272]
        umlsl   v16.2d, v2.2s, v2.2s
        adds    x2, x13, x2
        umlsl2  v18.2d, v1.4s, v1.4s
        adc     x4, x10, xzr
        and     x10, x2, #0xffffffffffffff
        umlsl2  v19.2d, v2.4s, v2.4s
        extr    x2, x4, x2, #56
        stp     x8, x10, [sp, #304]
        ext     v20.16b, v11.16b, v11.16b, #8
        add     x3, x5, x3
        add     x3, x3, x2
        umull   v21.2d, v8.2s, v20.2s
        add     x2, x6, x2
        umull   v22.2d, v8.2s, v20.2s
        and     x4, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        umull   v23.2d, v10.2s, v20.2s
        add     x3, x7, x3
        and     x5, x2, #0xffffffffffffff
        umull   v24.2d, v10.2s, v20.2s
        lsr     x2, x2, #56
        add     x2, x9, x2
        umull   v25.2d, v11.2s, v20.2s
        stp     x5, x2, [sp, #256]
        umull   v26.2d, v11.2s, v20.2s
        stp     x4, x3, [sp, #288]
        ldp     x2, x3, [sp, #320]
        umull   v20.2d, v6.2s, v20.2s
        ldp     x4, x5, [sp, #336]
        ldp     x6, x7, [sp, #352]
        ext     v11.16b, v10.16b, v11.16b, #8
        ldp     x8, x9, [sp, #368]
        add     x10, x2, x6
        umlal2  v21.2d, v8.4s, v11.4s
        add     x11, x3, x7
        umlal2  v22.2d, v8.4s, v11.4s
        add     x12, x4, x8
        add     x13, x5, x9
        umlal   v21.2d, v10.2s, v11.2s
        lsl     x14, x2, #1
        lsl     x15, x3, #1
        umlal   v22.2d, v10.2s, v11.2s
        lsl     x16, x4, #1
        lsl     x5, x5, #1
        umlal2  v23.2d, v10.4s, v11.4s
        lsl     x17, x6, #1
        umlal2  v24.2d, v10.4s, v11.4s
        lsl     x19, x7, #1
        lsl     x20, x8, #1
        umlal   v26.2d, v6.2s, v11.2s
        lsl     x9, x9, #1
        lsl     x21, x10, #1
        umlal2  v20.2d, v6.4s, v11.4s
        lsl     x22, x11, #1
        lsl     x23, x12, #1
        umlal   v20.2d, v8.2s, v11.2s
        lsl     x24, x13, #1
        ext     v11.16b, v7.16b, v4.16b, #8
        stp     x10, x11, [sp, #0]
        stp     x12, x13, [sp, #16]
        umlal   v21.2d, v7.2s, v11.2s
        stp     x21, x22, [sp, #32]
        stp     x23, x24, [sp, #48]
        umlal2  v23.2d, v7.4s, v11.4s
        stp     x14, x15, [sp, #64]
        stp     x16, x5, [sp, #80]
        ext     v11.16b, v0.16b, v0.16b, #8
        stp     x17, x19, [sp, #96]
        umlal   v22.2d, v4.2s, v11.2s
        stp     x20, x9, [sp, #112]
        mul     x13, x2, x2
        umlal   v24.2d, v9.2s, v11.2s
        umulh   x2, x2, x2
        mul     x14, x3, x5
        umlal   v26.2d, v0.2s, v11.2s
        umulh   x3, x3, x5
        subs    x5, x13, x14
        umull   v11.2d, v7.2s, v11.2s
        sbc     x3, x2, x3
        ext     v0.16b, v9.16b, v0.16b, #8
        mul     x14, x4, x4
        umulh   x4, x4, x4
        umlal2  v22.2d, v4.4s, v0.4s
        subs    x5, x5, x14
        sbc     x3, x3, x4
        umlal   v22.2d, v9.2s, v0.2s
        mul     x4, x11, x24
        umulh   x11, x11, x24
        umlal2  v24.2d, v9.4s, v0.4s
        mul     x14, x12, x12
        umlal   v25.2d, v7.2s, v0.2s
        umulh   x12, x12, x12
        adds    x4, x4, x14
        umlal2  v11.2d, v7.4s, v0.4s
        adc     x11, x11, x12
        adds    x5, x5, x4
        umlal   v11.2d, v4.2s, v0.2s
        adc     x3, x3, x11
        subs    x4, x4, x13
        ext     v0.16b, v6.16b, v8.16b, #8
        sbc     x2, x11, x2
        umlal   v22.2d, v6.2s, v0.2s
        mul     x11, x10, x10
        umulh   x10, x10, x10
        umlal2  v24.2d, v6.4s, v0.4s
        adds    x4, x4, x11
        adc     x2, x2, x10
        ext     v0.16b, v4.16b, v9.16b, #8
        mul     x10, x6, x6
        umulh   x6, x6, x6
        umlal   v23.2d, v7.2s, v0.2s
        adds    x5, x5, x10
        umlal2  v25.2d, v7.4s, v0.4s
        adc     x3, x3, x6
        mul     x6, x7, x9
        umlal   v25.2d, v4.2s, v0.2s
        umulh   x7, x7, x9
        adds    x4, x4, x6
        umlal2  v11.2d, v4.4s, v0.4s
        adc     x2, x2, x7
        mul     x6, x8, x8
        ext     v0.16b, v8.16b, v10.16b, #8
        umulh   x7, x8, x8
        umlal   v24.2d, v6.2s, v0.2s
        adds    x4, x4, x6
        adc     x2, x2, x7
        umlal2  v26.2d, v6.4s, v0.4s
        and     x6, x5, #0xffffffffffffff
        extr    x3, x3, x5, #56
        umlal   v26.2d, v8.2s, v0.2s
        and     x5, x4, #0xffffffffffffff
        extr    x2, x2, x4, #56
        umlal2  v20.2d, v8.4s, v0.4s
        ldp     x4, x7, [sp, #320]
        ext     v0.16b, v3.16b, v1.16b, #8
        ldp     x7, x8, [sp, #64]
        mul     x7, x4, x8
        umlal   v21.2d, v3.2s, v0.2s
        umulh   x4, x4, x8
        ldp     x8, x9, [sp, #336]
        umlal2  v23.2d, v3.4s, v0.4s
        ldp     x9, x10, [sp, #80]
        mul     x9, x8, x10
        umlsl   v22.2d, v3.2s, v0.2s
        umulh   x8, x8, x10
        umlsl2  v24.2d, v3.4s, v0.4s
        subs    x9, x7, x9
        sbc     x8, x4, x8
        ext     v0.16b, v2.16b, v7.16b, #8
        ldp     x10, x11, [sp, #16]
        ldp     x11, x12, [sp, #48]
        umlal   v11.2d, v3.2s, v0.2s
        mul     x11, x10, x12
        umulh   x10, x10, x12
        umlsl   v21.2d, v1.2s, v0.2s
        adds    x9, x9, x11
        umlsl   v23.2d, v5.2s, v0.2s
        adc     x8, x8, x10
        subs    x7, x11, x7
        umlsl   v25.2d, v2.2s, v0.2s
        sbc     x4, x10, x4
        ldp     x10, x11, [sp, #0]
        umlsl   v20.2d, v3.2s, v0.2s
        ldp     x11, x12, [sp, #32]
        mul     x11, x10, x12
        ext     v0.16b, v5.16b, v2.16b, #8
        umulh   x10, x10, x12
        umlal   v25.2d, v3.2s, v0.2s
        adds    x7, x7, x11
        adc     x4, x4, x10
        umlal2  v11.2d, v3.4s, v0.4s
        ldp     x10, x11, [sp, #352]
        ldp     x11, x12, [sp, #96]
        umlal   v11.2d, v1.2s, v0.2s
        mul     x11, x10, x12
        umulh   x10, x10, x12
        umlsl2  v21.2d, v1.4s, v0.4s
        adds    x9, x9, x11
        umlsl   v21.2d, v5.2s, v0.2s
        adc     x8, x8, x10
        ldp     x10, x11, [sp, #368]
        umlsl2  v23.2d, v5.4s, v0.4s
        ldp     x11, x12, [sp, #112]
        mul     x11, x10, x12
        umlsl   v26.2d, v3.2s, v0.2s
        umulh   x10, x10, x12
        adds    x7, x7, x11
        umlsl2  v20.2d, v3.4s, v0.4s
        adc     x4, x4, x10
        umlsl   v20.2d, v1.2s, v0.2s
        adds    x3, x9, x3
        adc     x8, x8, xzr
        ext     v0.16b, v1.16b, v5.16b, #8
        and     x9, x3, #0xffffffffffffff
        extr    x3, x8, x3, #56
        umlal   v23.2d, v3.2s, v0.2s
        adds    x2, x7, x2
        adc     x4, x4, xzr
        umlal2  v25.2d, v3.4s, v0.4s
        and     x7, x2, #0xffffffffffffff
        umlal   v25.2d, v1.2s, v0.2s
        extr    x2, x4, x2, #56
        ldp     x4, x8, [sp, #320]
        umlal2  v11.2d, v1.4s, v0.4s
        ldp     x10, x11, [sp, #80]
        mul     x11, x4, x10
        umlsl   v24.2d, v3.2s, v0.2s
        umulh   x4, x4, x10
        mul     x10, x8, x8
        umlsl2  v26.2d, v3.4s, v0.4s
        umulh   x8, x8, x8
        umlsl   v26.2d, v1.2s, v0.2s
        adds    x10, x11, x10
        adc     x4, x4, x8
        umlsl2  v20.2d, v1.4s, v0.4s
        ldp     x8, x11, [sp, #336]
        mul     x8, x11, x11
        add     v0.2d, v21.2d, v21.2d
        umulh   x11, x11, x11
        subs    x8, x10, x8
        add     v1.2d, v22.2d, v22.2d
        sbc     x11, x4, x11
        add     v2.2d, v23.2d, v23.2d
        ldp     x12, x13, [sp, #16]
        mul     x12, x13, x13
        add     v3.2d, v24.2d, v24.2d
        umulh   x13, x13, x13
        adds    x8, x8, x12
        add     v4.2d, v25.2d, v25.2d
        adc     x11, x11, x13
        subs    x10, x12, x10
        add     v5.2d, v26.2d, v26.2d
        sbc     x4, x13, x4
        add     v6.2d, v20.2d, v20.2d
        ldp     x12, x13, [sp, #0]
        ldp     x14, x15, [sp, #48]
        add     v7.2d, v11.2d, v11.2d
        mul     x15, x12, x14
        umulh   x12, x12, x14
        movi    v8.2d, #0xffffffff
        adds    x10, x10, x15
        adc     x4, x4, x12
        ushr    v8.2d, v8.2d, #4
        mul     x12, x13, x13
        usra    v0.2d, v12.2d, #28
        umulh   x13, x13, x13
        adds    x10, x10, x12
        and     v9.16b, v12.16b, v8.16b
        adc     x4, x4, x13
        ldp     x12, x13, [sp, #352]
        usra    v1.2d, v13.2d, #28
        ldp     x14, x15, [sp, #112]
        mul     x15, x12, x14
        and     v10.16b, v13.16b, v8.16b
        umulh   x12, x12, x14
        usra    v14.2d, v0.2d, #28
        adds    x8, x8, x15
        adc     x11, x11, x12
        and     v0.16b, v0.16b, v8.16b
        mul     x12, x13, x13
        umulh   x13, x13, x13
        usra    v15.2d, v1.2d, #28
        adds    x8, x8, x12
        adc     x11, x11, x13
        and     v1.16b, v1.16b, v8.16b
        ldp     x12, x13, [sp, #368]
        usra    v2.2d, v14.2d, #28
        mul     x12, x13, x13
        umulh   x13, x13, x13
        and     v11.16b, v14.16b, v8.16b
        adds    x10, x10, x12
        adc     x4, x4, x13
        usra    v3.2d, v15.2d, #28
        adds    x3, x8, x3
        and     v12.16b, v15.16b, v8.16b
        adc     x8, x11, xzr
        and     x11, x3, #0xffffffffffffff
        usra    v16.2d, v2.2d, #28
        extr    x3, x8, x3, #56
        adds    x2, x10, x2
        and     v2.16b, v2.16b, v8.16b
        adc     x4, x4, xzr
        and     x8, x2, #0xffffffffffffff
        usra    v17.2d, v3.2d, #28
        extr    x2, x4, x2, #56
        and     v3.16b, v3.16b, v8.16b
        ldp     x4, x10, [sp, #320]
        ldp     x12, x13, [sp, #80]
        usra    v4.2d, v16.2d, #28
        mul     x14, x4, x13
        umulh   x4, x4, x13
        and     v13.16b, v16.16b, v8.16b
        mul     x13, x10, x12
        umulh   x10, x10, x12
        usra    v5.2d, v17.2d, #28
        adds    x12, x14, x13
        and     v14.16b, v17.16b, v8.16b
        adc     x4, x4, x10
        ldp     x10, x13, [sp, #0]
        usra    v19.2d, v4.2d, #28
        ldp     x14, x15, [sp, #48]
        mul     x16, x10, x15
        and     v4.16b, v4.16b, v8.16b
        umulh   x10, x10, x15
        mul     x15, x13, x14
        usra    v18.2d, v5.2d, #28
        umulh   x13, x13, x14
        and     v5.16b, v5.16b, v8.16b
        adds    x14, x16, x15
        adc     x10, x10, x13
        usra    v7.2d, v19.2d, #28
        subs    x13, x14, x12
        sbc     x10, x10, x4
        and     v15.16b, v19.16b, v8.16b
        ldp     x14, x15, [sp, #352]
        ldp     x16, x17, [sp, #112]
        usra    v6.2d, v18.2d, #28
        mul     x19, x14, x17
        and     v16.16b, v18.16b, v8.16b
        umulh   x14, x14, x17
        adds    x12, x12, x19
        usra    v10.2d, v7.2d, #28
        adc     x4, x4, x14
        mul     x14, x15, x16
        usra    v10.2d, v6.2d, #28
        umulh   x15, x15, x16
        adds    x12, x12, x14
        usra    v9.2d, v6.2d, #28
        adc     x4, x4, x15
        and     v7.16b, v7.16b, v8.16b
        adds    x3, x12, x3
        adc     x4, x4, xzr
        and     v6.16b, v6.16b, v8.16b
        and     x12, x3, #0xffffffffffffff
        extr    x3, x4, x3, #56
        usra    v0.2d, v9.2d, #28
        stp     x11, x12, [sp, #400]
        adds    x2, x13, x2
        and     v9.16b, v9.16b, v8.16b
        adc     x4, x10, xzr
        usra    v1.2d, v10.2d, #28
        and     x10, x2, #0xffffffffffffff
        extr    x2, x4, x2, #56
        and     v8.16b, v10.16b, v8.16b
        stp     x8, x10, [sp, #432]
        add     x3, x5, x3
        sli     v9.2d, v0.2d, #28
        add     x3, x3, x2
        add     x2, x6, x2
        sli     v11.2d, v2.2d, #28
        and     x4, x3, #0xffffffffffffff
        sli     v13.2d, v4.2d, #28
        lsr     x3, x3, #56
        add     x3, x7, x3
        sli     v15.2d, v7.2d, #28
        and     x5, x2, #0xffffffffffffff
        lsr     x2, x2, #56
        sli     v8.2d, v1.2d, #28
        add     x2, x9, x2
        stp     x5, x2, [sp, #384]
        sli     v12.2d, v3.2d, #28
        stp     x4, x3, [sp, #416]
        sli     v14.2d, v5.2d, #28
        mov     x2, #0x1fffffffffffffe
        mov     x3, #0x1fffffffffffffc
        sli     v16.2d, v6.2d, #28
        trn1    v0.2d, v9.2d, v11.2d
        trn1    v1.2d, v13.2d, v15.2d
        trn1    v2.2d, v8.2d, v12.2d
        trn1    v3.2d, v14.2d, v16.2d
        stp     q0, q1, [sp, #128]
        ldp     x4, x5, [sp, #128]
        stp     q2, q3, [sp, #160]
        trn2    v0.2d, v9.2d, v11.2d
        trn2    v1.2d, v13.2d, v15.2d
        trn2    v2.2d, v8.2d, v12.2d
        trn2    v3.2d, v14.2d, v16.2d
        stp     q0, q1, [sp, #192]
        ldp     x6, x7, [sp, #192]
        add     x8, x4, x6
        add     x6, x6, x2
        sub     x4, x6, x4
        add     x6, x5, x7
        add     x7, x7, x2
        sub     x5, x7, x5
        stp     x8, x6, [sp, #320]
        stp     x4, x5, [sp, #448]
        ldp     x4, x5, [sp, #144]
        ldp     x6, x7, [sp, #208]
        add     x8, x4, x6
        add     x6, x6, x2
        sub     x4, x6, x4
        add     x6, x5, x7
        add     x7, x7, x2
        sub     x5, x7, x5
        stp     x8, x6, [sp, #336]
        stp     x4, x5, [sp, #464]
        ldp     x4, x5, [sp, #160]
        stp     q2, q3, [sp, #224]
        ldp     x6, x7, [sp, #224]
        add     x8, x4, x6
        movi    v0.2d, #0xffffffff
        add     x3, x6, x3
        sub     x3, x3, x4
        ushr    v0.2d, v0.2d, #4
        add     x4, x5, x7
        add     x6, x7, x2
        sub     x5, x6, x5
        stp     x8, x4, [sp, #352]
        stp     x3, x5, [sp, #480]
        ldp     x3, x4, [sp, #176]
        ldp     x5, x6, [sp, #240]
        add     x7, x3, x5
        add     x5, x5, x2
        sub     x3, x5, x3
        add     x5, x4, x6
        add     x2, x6, x2
        sub     x2, x2, x4
        stp     x7, x5, [sp, #368]
        stp     x3, x2, [sp, #496]
        movz    x2, #0xfffd, lsl #0
        movk    x2, #0xffff, lsl #16
        movk    x2, #0xffff, lsl #32
        movk    x2, #0x2ff, lsl #48
        movz    x3, #0xfffa, lsl #0
        movk    x3, #0xffff, lsl #16
        movk    x3, #0xffff, lsl #32
        movk    x3, #0x2ff, lsl #48
        ldp     x4, x5, [sp, #384]
        ldp     x6, x7, [sp, #128]
        ldp     x8, x9, [sp, #192]
        add     x4, x4, x2
        sub     x4, x4, x6
        sub     x4, x4, x8
        and     x6, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x5, x5, x2
        sub     x5, x5, x7
        sub     x5, x5, x9
        add     x4, x5, x4
        and     x5, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        ldp     x7, x8, [sp, #400]
        ldp     x9, x10, [sp, #144]
        ldp     x11, x12, [sp, #208]
        add     x7, x7, x2
        sub     x7, x7, x9
        sub     x7, x7, x11
        add     x4, x7, x4
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x8, x8, x2
        sub     x8, x8, x10
        sub     x8, x8, x12
        add     x4, x8, x4
        and     x8, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        stp     x7, x8, [x0, #464]
        ldp     x7, x8, [sp, #416]
        ldp     x9, x10, [sp, #160]
        ldp     x11, x12, [sp, #224]
        add     x7, x7, x3
        sub     x7, x7, x9
        sub     x7, x7, x11
        add     x4, x7, x4
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x8, x8, x2
        sub     x8, x8, x10
        sub     x8, x8, x12
        add     x4, x8, x4
        and     x8, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        ldp     x9, x10, [sp, #432]
        ldp     x11, x12, [sp, #176]
        ldp     x13, x14, [sp, #240]
        add     x9, x9, x2
        sub     x9, x9, x11
        sub     x9, x9, x13
        add     x4, x9, x4
        and     x9, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x10, x10, x2
        sub     x10, x10, x12
        sub     x10, x10, x14
        add     x4, x10, x4
        and     x10, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        stp     x9, x10, [x0, #496]
        add     x6, x6, x4
        stp     x6, x5, [x0, #448]
        ldr     q1, [x0, #448]
        ldr     q2, [sp, #320]
        trn1    v3.2d, v1.2d, v2.2d
        and     v4.16b, v3.16b, v0.16b
        ushr    v3.2d, v3.2d, #28
        uzp1    v3.4s, v4.4s, v3.4s
        trn2    v1.2d, v1.2d, v2.2d
        and     v2.16b, v1.16b, v0.16b
        ushr    v1.2d, v1.2d, #28
        uzp1    v1.4s, v2.4s, v1.4s
        ldr     q2, [x0, #464]
        ldr     q4, [sp, #336]
        trn1    v5.2d, v2.2d, v4.2d
        and     v6.16b, v5.16b, v0.16b
        ushr    v5.2d, v5.2d, #28
        uzp1    v5.4s, v6.4s, v5.4s
        trn2    v2.2d, v2.2d, v4.2d
        and     v4.16b, v2.16b, v0.16b
        ushr    v2.2d, v2.2d, #28
        uzp1    v2.4s, v4.4s, v2.4s
        add     x4, x7, x4
        stp     x4, x8, [x0, #480]
        ldr     q4, [x0, #480]
        ldr     q6, [sp, #352]
        trn1    v7.2d, v4.2d, v6.2d
        and     v8.16b, v7.16b, v0.16b
        ushr    v7.2d, v7.2d, #28
        uzp1    v7.4s, v8.4s, v7.4s
        trn2    v4.2d, v4.2d, v6.2d
        and     v6.16b, v4.16b, v0.16b
        ushr    v4.2d, v4.2d, #28
        uzp1    v4.4s, v6.4s, v4.4s
        ldr     q6, [x0, #496]
        ldr     q8, [sp, #368]
        trn1    v9.2d, v6.2d, v8.2d
        and     v10.16b, v9.16b, v0.16b
        ushr    v9.2d, v9.2d, #28
        uzp1    v9.4s, v10.4s, v9.4s
        trn2    v6.2d, v6.2d, v8.2d
        and     v8.16b, v6.16b, v0.16b
        ushr    v6.2d, v6.2d, #28
        uzp1    v6.4s, v8.4s, v6.4s
        ldp     x4, x5, [sp, #256]
        ldp     x6, x7, [sp, #128]
        ldp     x8, x9, [sp, #192]
        add     x4, x4, x4
        add     x4, x4, x2
        sub     x4, x4, x6
        sub     x4, x4, x8
        and     x6, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x5, x5, x5
        add     x5, x5, x2
        sub     x5, x5, x7
        sub     x5, x5, x9
        add     x4, x5, x4
        and     x5, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        ldp     x7, x8, [sp, #272]
        ldp     x9, x10, [sp, #144]
        ldp     x11, x12, [sp, #208]
        add     x7, x7, x7
        add     x7, x7, x2
        sub     x7, x7, x9
        sub     x7, x7, x11
        add     x4, x7, x4
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x8, x8, x8
        add     x8, x8, x2
        sub     x8, x8, x10
        sub     x8, x8, x12
        add     x4, x8, x4
        and     x8, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        stp     x7, x8, [sp, #400]
        ldp     x7, x8, [sp, #288]
        ldp     x9, x10, [sp, #160]
        ldp     x11, x12, [sp, #224]
        add     x7, x7, x7
        add     x3, x7, x3
        sub     x3, x3, x9
        sub     x3, x3, x11
        add     x3, x3, x4
        and     x4, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        add     x7, x8, x8
        add     x7, x7, x2
        sub     x7, x7, x10
        sub     x7, x7, x12
        add     x3, x7, x3
        and     x7, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        ldp     x8, x9, [sp, #304]
        ldp     x10, x11, [sp, #176]
        ldp     x12, x13, [sp, #240]
        add     x8, x8, x8
        add     x8, x8, x2
        sub     x8, x8, x10
        sub     x8, x8, x12
        add     x3, x8, x3
        and     x8, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        add     x9, x9, x9
        add     x2, x9, x2
        sub     x2, x2, x11
        sub     x2, x2, x13
        add     x2, x2, x3
        and     x3, x2, #0xffffffffffffff
        lsr     x2, x2, #56
        stp     x8, x3, [sp, #432]
        add     x3, x6, x2
        stp     x3, x5, [sp, #384]
        ldr     q8, [sp, #384]
        ldr     q10, [sp, #448]
        trn1    v11.2d, v8.2d, v10.2d
        and     v12.16b, v11.16b, v0.16b
        ushr    v11.2d, v11.2d, #28
        uzp1    v11.4s, v12.4s, v11.4s
        trn2    v8.2d, v8.2d, v10.2d
        and     v10.16b, v8.16b, v0.16b
        ushr    v8.2d, v8.2d, #28
        uzp1    v8.4s, v10.4s, v8.4s
        ldr     q10, [sp, #400]
        ldr     q12, [sp, #464]
        trn1    v13.2d, v10.2d, v12.2d
        and     v14.16b, v13.16b, v0.16b
        ushr    v13.2d, v13.2d, #28
        uzp1    v13.4s, v14.4s, v13.4s
        trn2    v10.2d, v10.2d, v12.2d
        and     v12.16b, v10.16b, v0.16b
        ushr    v10.2d, v10.2d, #28
        uzp1    v10.4s, v12.4s, v10.4s
        add     x2, x4, x2
        stp     x2, x7, [sp, #416]
        ldr     q12, [sp, #416]
        ldr     q14, [sp, #480]
        trn1    v15.2d, v12.2d, v14.2d
        and     v16.16b, v15.16b, v0.16b
        ushr    v15.2d, v15.2d, #28
        uzp1    v15.4s, v16.4s, v15.4s
        trn2    v12.2d, v12.2d, v14.2d
        and     v14.16b, v12.16b, v0.16b
        ushr    v12.2d, v12.2d, #28
        uzp1    v12.4s, v14.4s, v12.4s
        ldr     q14, [sp, #432]
        ldr     q16, [sp, #496]
        trn1    v17.2d, v14.2d, v16.2d
        and     v18.16b, v17.16b, v0.16b
        ushr    v17.2d, v17.2d, #28
        uzp1    v17.4s, v18.4s, v17.4s
        trn2    v14.2d, v14.2d, v16.2d
        and     v0.16b, v14.16b, v0.16b
        ushr    v14.2d, v14.2d, #28
        uzp1    v0.4s, v0.4s, v14.4s
        add     x2, sp, #1632
        add     v14.4s, v11.4s, v15.4s
        add     v16.4s, v8.4s, v12.4s
        add     v18.4s, v13.4s, v17.4s
        add     v19.4s, v10.4s, v0.4s
        add     v20.4s, v14.4s, v15.4s
        add     v21.4s, v16.4s, v12.4s
        add     v22.4s, v18.4s, v17.4s
        add     v23.4s, v19.4s, v0.4s
        ldp     x3, x4, [sp, #320]
        ldp     x5, x6, [sp, #336]
        stp     q11, q8, [x2, #-112]
        ldp     x7, x8, [sp, #352]
        ldp     x9, x10, [sp, #368]
        stp     q13, q10, [x2, #-80]
        ldp     x11, x12, [sp, #384]
        stp     q15, q12, [x2, #-48]
        ldp     x13, x14, [sp, #400]
        ldp     x15, x16, [sp, #416]
        stp     q17, q0, [x2, #-16]
        ldp     x17, x19, [sp, #432]
        add     x20, x3, x7
        stp     q14, q16, [x2, #32]
        add     x21, x4, x8
        add     x22, x5, x9
        stp     q18, q19, [x2, #64]
        add     x23, x6, x10
        stp     q20, q21, [x2, #112]
        add     x24, x11, x15
        add     x25, x12, x16
        stp     q22, q23, [x2, #144]
        add     x26, x13, x17
        add     x27, x14, x19
        ldur    q0, [x2, #-112]
        stp     x20, x21, [sp, #0]
        stp     x22, x23, [sp, #16]
        umull   v8.2d, v3.2s, v0.2s
        stp     x24, x25, [sp, #32]
        umull2  v10.2d, v3.4s, v0.4s
        stp     x26, x27, [sp, #48]
        mul     x28, x3, x11
        umlal   v10.2d, v1.2s, v0.2s
        umulh   x3, x3, x11
        mul     x11, x4, x14
        umull2  v11.2d, v1.4s, v0.4s
        umulh   x4, x4, x14
        subs    x11, x28, x11
        umlal   v11.2d, v5.2s, v0.2s
        sbc     x4, x3, x4
        umull2  v12.2d, v5.4s, v0.4s
        mul     x14, x5, x13
        umulh   x5, x5, x13
        umlal   v12.2d, v2.2s, v0.2s
        subs    x11, x11, x14
        sbc     x4, x4, x5
        ldur    q0, [x2, #-48]
        mul     x5, x6, x12
        umulh   x6, x6, x12
        umull   v13.2d, v7.2s, v0.2s
        subs    x5, x11, x5
        umlal2  v8.2d, v2.4s, v0.4s
        sbc     x4, x4, x6
        mul     x6, x21, x27
        umull2  v14.2d, v7.4s, v0.4s
        umulh   x11, x21, x27
        mul     x12, x22, x26
        umlal   v14.2d, v4.2s, v0.2s
        umulh   x13, x22, x26
        adds    x6, x6, x12
        umull2  v15.2d, v4.4s, v0.4s
        adc     x11, x11, x13
        umlal   v15.2d, v9.2s, v0.2s
        mul     x12, x23, x25
        umulh   x13, x23, x25
        umull2  v16.2d, v9.4s, v0.4s
        adds    x6, x6, x12
        adc     x11, x11, x13
        umlal   v16.2d, v6.2s, v0.2s
        adds    x5, x5, x6
        adc     x4, x4, x11
        ldr     q0, [x2, #0]
        subs    x6, x6, x28
        umlal2  v8.2d, v3.4s, v0.4s
        sbc     x3, x11, x3
        mul     x11, x20, x24
        umlal   v8.2d, v1.2s, v0.2s
        umulh   x12, x20, x24
        adds    x6, x6, x11
        umlal2  v10.2d, v1.4s, v0.4s
        adc     x3, x3, x12
        mul     x11, x7, x15
        umlal   v10.2d, v5.2s, v0.2s
        umulh   x7, x7, x15
        umlal2  v11.2d, v5.4s, v0.4s
        adds    x5, x5, x11
        adc     x4, x4, x7
        umlal   v11.2d, v2.2s, v0.2s
        mul     x7, x8, x19
        umulh   x8, x8, x19
        umlal   v16.2d, v7.2s, v0.2s
        adds    x6, x6, x7
        adc     x3, x3, x8
        umlal2  v12.2d, v2.4s, v0.4s
        mul     x7, x9, x17
        ldr     q0, [x2, #80]
        umulh   x8, x9, x17
        adds    x6, x6, x7
        umlal2  v13.2d, v7.4s, v0.4s
        adc     x3, x3, x8
        mul     x7, x10, x16
        umlal   v13.2d, v4.2s, v0.2s
        umulh   x8, x10, x16
        adds    x6, x6, x7
        umlal2  v14.2d, v4.4s, v0.4s
        adc     x3, x3, x8
        umlal   v14.2d, v9.2s, v0.2s
        and     x7, x5, #0xffffffffffffff
        extr    x4, x4, x5, #56
        umlal2  v15.2d, v9.4s, v0.4s
        and     x5, x6, #0xffffffffffffff
        extr    x3, x3, x6, #56
        umlal   v15.2d, v6.2s, v0.2s
        ldp     x6, x8, [sp, #320]
        ldp     x9, x10, [sp, #384]
        umlal2  v16.2d, v6.4s, v0.4s
        mul     x11, x6, x10
        ldur    q0, [x2, #-16]
        umulh   x6, x6, x10
        mul     x10, x8, x9
        umlal2  v8.2d, v1.4s, v0.4s
        umulh   x8, x8, x9
        adds    x9, x11, x10
        umlal   v8.2d, v5.2s, v0.2s
        adc     x6, x6, x8
        ldp     x8, x10, [sp, #336]
        umlal2  v10.2d, v5.4s, v0.4s
        ldp     x11, x12, [sp, #400]
        umlal   v10.2d, v2.2s, v0.2s
        mul     x13, x8, x12
        umulh   x8, x8, x12
        umlal   v15.2d, v7.2s, v0.2s
        subs    x12, x9, x13
        sbc     x8, x6, x8
        umlal2  v11.2d, v2.4s, v0.4s
        mul     x13, x10, x11
        umulh   x10, x10, x11
        umlal2  v16.2d, v7.4s, v0.4s
        subs    x11, x12, x13
        umlal   v16.2d, v4.2s, v0.2s
        sbc     x8, x8, x10
        ldp     x10, x12, [sp, #16]
        ldr     q0, [x2, #64]
        ldp     x13, x14, [sp, #48]
        mul     x15, x10, x14
        umlal2  v13.2d, v4.4s, v0.4s
        umulh   x10, x10, x14
        mul     x14, x12, x13
        umlal   v13.2d, v9.2s, v0.2s
        umulh   x12, x12, x13
        umlal2  v14.2d, v9.4s, v0.4s
        adds    x13, x15, x14
        adc     x10, x10, x12
        umlal   v14.2d, v6.2s, v0.2s
        adds    x11, x11, x13
        adc     x8, x8, x10
        umlal2  v15.2d, v6.4s, v0.4s
        subs    x9, x13, x9
        sbc     x6, x10, x6
        ldur    q0, [x2, #-32]
        ldp     x10, x12, [sp, #0]
        umlal2  v8.2d, v5.4s, v0.4s
        ldp     x13, x14, [sp, #32]
        mul     x15, x10, x14
        umlal   v8.2d, v2.2s, v0.2s
        umulh   x10, x10, x14
        adds    x9, x9, x15
        umlal   v14.2d, v7.2s, v0.2s
        adc     x6, x6, x10
        umlal2  v10.2d, v2.4s, v0.4s
        mul     x10, x12, x13
        umulh   x12, x12, x13
        umlal2  v15.2d, v7.4s, v0.4s
        adds    x9, x9, x10
        adc     x6, x6, x12
        umlal   v15.2d, v4.2s, v0.2s
        ldp     x10, x12, [sp, #352]
        ldp     x13, x14, [sp, #416]
        umlal2  v16.2d, v4.4s, v0.4s
        mul     x15, x10, x14
        umlal   v16.2d, v9.2s, v0.2s
        umulh   x10, x10, x14
        adds    x11, x11, x15
        ldr     q0, [x2, #48]
        adc     x8, x8, x10
        mul     x10, x12, x13
        umlal2  v13.2d, v9.4s, v0.4s
        umulh   x12, x12, x13
        adds    x10, x11, x10
        umlal   v13.2d, v6.2s, v0.2s
        adc     x8, x8, x12
        umlal2  v14.2d, v6.4s, v0.4s
        ldp     x11, x12, [sp, #368]
        ldp     x13, x14, [sp, #432]
        ldr     q0, [x2, #32]
        mul     x15, x11, x14
        umulh   x11, x11, x14
        umlal2  v13.2d, v6.4s, v0.4s
        adds    x9, x9, x15
        adc     x6, x6, x11
        ldur    q0, [x2, #-96]
        mul     x11, x12, x13
        umlal   v10.2d, v3.2s, v0.2s
        umulh   x12, x12, x13
        adds    x9, x9, x11
        umlal2  v11.2d, v3.4s, v0.4s
        adc     x6, x6, x12
        adds    x4, x10, x4
        umlal   v11.2d, v1.2s, v0.2s
        adc     x8, x8, xzr
        and     x10, x4, #0xffffffffffffff
        umlal2  v12.2d, v1.4s, v0.4s
        extr    x4, x8, x4, #56
        umlal   v12.2d, v5.2s, v0.2s
        adds    x3, x9, x3
        adc     x6, x6, xzr
        ldur    q0, [x2, #-80]
        and     x8, x3, #0xffffffffffffff
        extr    x3, x6, x3, #56
        umlal   v11.2d, v3.2s, v0.2s
        ldp     x6, x9, [sp, #320]
        ldp     x11, x12, [sp, #400]
        umlal2  v12.2d, v3.4s, v0.4s
        ldp     x13, x14, [sp, #384]
        umlal   v12.2d, v1.2s, v0.2s
        ldp     x15, x16, [sp, #336]
        mul     x17, x6, x11
        ldur    q0, [x2, #-64]
        umulh   x6, x6, x11
        mul     x11, x9, x14
        umlal   v12.2d, v3.2s, v0.2s
        umulh   x9, x9, x14
        adds    x11, x17, x11
        add     v0.2d, v13.2d, v8.2d
        adc     x6, x6, x9
        add     v13.2d, v14.2d, v10.2d
        mul     x9, x15, x13
        umulh   x13, x15, x13
        add     v14.2d, v15.2d, v11.2d
        adds    x9, x11, x9
        adc     x6, x6, x13
        add     v15.2d, v16.2d, v12.2d
        mul     x11, x16, x12
        umulh   x12, x16, x12
        ldr     q16, [x2, #32]
        subs    x11, x9, x11
        add     v17.4s, v3.4s, v7.4s
        sbc     x12, x6, x12
        ldp     x13, x14, [sp, #16]
        add     v18.4s, v1.4s, v4.4s
        ldp     x15, x16, [sp, #48]
        mul     x17, x14, x16
        add     v19.4s, v5.4s, v9.4s
        umulh   x14, x14, x16
        adds    x11, x11, x17
        add     v20.4s, v2.4s, v6.4s
        adc     x12, x12, x14
        umull   v21.2d, v17.2s, v16.2s
        subs    x9, x17, x9
        sbc     x6, x14, x6
        umull2  v22.2d, v17.4s, v16.4s
        ldp     x14, x16, [sp, #0]
        ldp     x17, x19, [sp, #32]
        umlal   v22.2d, v18.2s, v16.2s
        mul     x20, x14, x15
        umulh   x14, x14, x15
        umull2  v23.2d, v18.4s, v16.4s
        adds    x9, x9, x20
        umlal   v23.2d, v19.2s, v16.2s
        adc     x6, x6, x14
        mul     x14, x16, x19
        umull2  v24.2d, v19.4s, v16.4s
        umulh   x15, x16, x19
        adds    x9, x9, x14
        umlal   v24.2d, v20.2s, v16.2s
        adc     x6, x6, x15
        mul     x14, x13, x17
        ldr     q16, [x2, #160]
        umulh   x13, x13, x17
        umlal2  v21.2d, v17.4s, v16.4s
        adds    x9, x9, x14
        adc     x6, x6, x13
        umlal   v21.2d, v18.2s, v16.2s
        ldp     x13, x14, [sp, #352]
        ldp     x15, x16, [sp, #432]
        umlal2  v22.2d, v18.4s, v16.4s
        ldp     x17, x19, [sp, #416]
        ldp     x20, x21, [sp, #368]
        umlal   v22.2d, v19.2s, v16.2s
        mul     x22, x13, x15
        umlal2  v23.2d, v19.4s, v16.4s
        umulh   x13, x13, x15
        adds    x11, x11, x22
        umlal   v23.2d, v20.2s, v16.2s
        adc     x12, x12, x13
        mul     x13, x14, x19
        umlal2  v24.2d, v20.4s, v16.4s
        umulh   x14, x14, x19
        adds    x11, x11, x13
        ldr     q16, [x2, #144]
        adc     x12, x12, x14
        umlal2  v21.2d, v18.4s, v16.4s
        mul     x13, x20, x17
        umulh   x14, x20, x17
        umlal   v21.2d, v19.2s, v16.2s
        adds    x11, x11, x13
        adc     x12, x12, x14
        umlal2  v22.2d, v19.4s, v16.4s
        mul     x13, x21, x16
        umulh   x14, x21, x16
        umlal   v22.2d, v20.2s, v16.2s
        adds    x9, x9, x13
        umlal2  v23.2d, v20.4s, v16.4s
        adc     x6, x6, x14
        adds    x4, x11, x4
        ldr     q16, [x2, #128]
        adc     x11, x12, xzr
        and     x12, x4, #0xffffffffffffff
        umlal2  v21.2d, v19.4s, v16.4s
        extr    x4, x11, x4, #56
        adds    x3, x9, x3
        umlal   v21.2d, v20.2s, v16.2s
        adc     x6, x6, xzr
        umlal2  v22.2d, v20.4s, v16.4s
        and     x9, x3, #0xffffffffffffff
        extr    x3, x6, x3, #56
        ldr     q16, [x2, #112]
        ldp     x6, x11, [sp, #320]
        ldp     x13, x14, [sp, #400]
        umlal2  v21.2d, v20.4s, v16.4s
        ldp     x15, x16, [sp, #336]
        ldp     x17, x19, [sp, #384]
        ldr     q16, [x2, #48]
        mul     x20, x6, x14
        umlal   v22.2d, v17.2s, v16.2s
        umulh   x6, x6, x14
        mul     x14, x11, x13
        umlal2  v23.2d, v17.4s, v16.4s
        umulh   x11, x11, x13
        adds    x13, x20, x14
        umlal   v23.2d, v18.2s, v16.2s
        adc     x6, x6, x11
        mul     x11, x15, x19
        umlal2  v24.2d, v18.4s, v16.4s
        umulh   x14, x15, x19
        umlal   v24.2d, v19.2s, v16.2s
        adds    x11, x13, x11
        adc     x6, x6, x14
        ldr     q16, [x2, #64]
        mul     x13, x16, x17
        umulh   x14, x16, x17
        umlal   v23.2d, v17.2s, v16.2s
        adds    x11, x11, x13
        adc     x6, x6, x14
        umlal2  v24.2d, v17.4s, v16.4s
        ldp     x13, x14, [sp, #0]
        umlal   v24.2d, v18.2s, v16.2s
        ldp     x15, x16, [sp, #48]
        ldp     x17, x19, [sp, #16]
        ldr     q16, [x2, #80]
        ldp     x20, x21, [sp, #32]
        mul     x22, x13, x16
        umlal   v24.2d, v17.2s, v16.2s
        umulh   x13, x13, x16
        mul     x16, x14, x15
        sub     v8.2d, v21.2d, v8.2d
        umulh   x14, x14, x15
        sub     v10.2d, v22.2d, v10.2d
        adds    x15, x22, x16
        adc     x13, x13, x14
        sub     v11.2d, v23.2d, v11.2d
        mul     x14, x17, x21
        umulh   x16, x17, x21
        sub     v12.2d, v24.2d, v12.2d
        adds    x14, x15, x14
        adc     x13, x13, x16
        ldur    q16, [x2, #-104]
        mul     x15, x19, x20
        umull   v21.2d, v3.2s, v16.2s
        umulh   x16, x19, x20
        adds    x14, x14, x15
        umull2  v22.2d, v3.4s, v16.4s
        adc     x13, x13, x16
        subs    x14, x14, x11
        umlal   v22.2d, v1.2s, v16.2s
        sbc     x13, x13, x6
        ldp     x15, x16, [sp, #352]
        umull2  v23.2d, v1.4s, v16.4s
        ldp     x17, x19, [sp, #432]
        umlal   v23.2d, v5.2s, v16.2s
        ldp     x20, x21, [sp, #368]
        ldp     x22, x23, [sp, #416]
        umull2  v24.2d, v5.4s, v16.4s
        mul     x24, x15, x19
        umulh   x15, x15, x19
        umlal   v24.2d, v2.2s, v16.2s
        adds    x11, x11, x24
        adc     x6, x6, x15
        ldur    q16, [x2, #-40]
        mul     x15, x16, x17
        umull   v25.2d, v7.2s, v16.2s
        umulh   x16, x16, x17
        adds    x11, x11, x15
        umlal2  v21.2d, v2.4s, v16.4s
        adc     x6, x6, x16
        mul     x15, x20, x23
        umull2  v26.2d, v7.4s, v16.4s
        umulh   x16, x20, x23
        adds    x11, x11, x15
        umlal   v26.2d, v4.2s, v16.2s
        adc     x6, x6, x16
        umull2  v27.2d, v4.4s, v16.4s
        mul     x15, x21, x22
        umulh   x16, x21, x22
        umlal   v27.2d, v9.2s, v16.2s
        adds    x11, x11, x15
        adc     x6, x6, x16
        umull2  v28.2d, v9.4s, v16.4s
        adds    x4, x11, x4
        adc     x6, x6, xzr
        umlal   v28.2d, v6.2s, v16.2s
        and     x11, x4, #0xffffffffffffff
        ldur    q16, [x2, #-120]
        extr    x4, x6, x4, #56
        stp     x12, x11, [x0, #144]
        umlal2  v21.2d, v3.4s, v16.4s
        adds    x3, x14, x3
        adc     x6, x13, xzr
        umlal2  v22.2d, v1.4s, v16.4s
        and     x11, x3, #0xffffffffffffff
        extr    x3, x6, x3, #56
        umlal2  v23.2d, v5.4s, v16.4s
        stp     x9, x11, [x0, #176]
        umlal2  v24.2d, v2.4s, v16.4s
        add     x4, x5, x4
        add     x4, x4, x3
        ldur    q16, [x2, #-56]
        add     x3, x7, x3
        and     x5, x4, #0xffffffffffffff
        umlal2  v25.2d, v7.4s, v16.4s
        lsr     x4, x4, #56
        umlal2  v26.2d, v4.4s, v16.4s
        add     x4, x8, x4
        and     x6, x3, #0xffffffffffffff
        umlal2  v27.2d, v9.4s, v16.4s
        lsr     x3, x3, #56
        add     x3, x10, x3
        umlal   v24.2d, v3.2s, v16.2s
        stp     x6, x3, [x0, #128]
        stp     x5, x4, [x0, #160]
        umlal2  v28.2d, v6.4s, v16.4s
        ldp     x3, x4, [x0, #448]
        ldur    q16, [x2, #8]
        ldp     x5, x6, [x0, #464]
        ldp     x7, x8, [x0, #480]
        umlal   v21.2d, v1.2s, v16.2s
        ldp     x9, x10, [x0, #496]
        ldp     x11, x12, [sp, #448]
        umlal   v22.2d, v5.2s, v16.2s
        ldp     x13, x14, [sp, #464]
        ldp     x15, x16, [sp, #480]
        umlal   v23.2d, v2.2s, v16.2s
        ldp     x17, x19, [sp, #496]
        umlal   v28.2d, v7.2s, v16.2s
        add     x20, x3, x7
        add     x21, x4, x8
        ldur    q16, [x2, #88]
        add     x22, x5, x9
        add     x23, x6, x10
        umlal   v25.2d, v4.2s, v16.2s
        add     x24, x11, x15
        add     x25, x12, x16
        umlal   v26.2d, v9.2s, v16.2s
        add     x26, x13, x17
        umlal   v27.2d, v6.2s, v16.2s
        add     x27, x14, x19
        stp     x20, x21, [sp, #0]
        ldur    q16, [x2, #-8]
        stp     x22, x23, [sp, #16]
        stp     x24, x25, [sp, #32]
        umlal2  v21.2d, v1.4s, v16.4s
        stp     x26, x27, [sp, #48]
        mul     x28, x3, x11
        umlal   v21.2d, v5.2s, v16.2s
        umulh   x3, x3, x11
        umlal2  v22.2d, v5.4s, v16.4s
        mul     x11, x4, x14
        umulh   x4, x4, x14
        umlal   v22.2d, v2.2s, v16.2s
        subs    x11, x28, x11
        sbc     x4, x3, x4
        umlal   v27.2d, v7.2s, v16.2s
        mul     x14, x5, x13
        umulh   x5, x5, x13
        umlal2  v23.2d, v2.4s, v16.4s
        subs    x11, x11, x14
        umlal2  v28.2d, v7.4s, v16.4s
        sbc     x4, x4, x5
        mul     x5, x6, x12
        umlal   v28.2d, v4.2s, v16.2s
        umulh   x6, x6, x12
        subs    x5, x11, x5
        ldur    q16, [x2, #72]
        sbc     x4, x4, x6
        mul     x6, x21, x27
        umlal2  v25.2d, v4.4s, v16.4s
        umulh   x11, x21, x27
        umlal   v25.2d, v9.2s, v16.2s
        mul     x12, x22, x26
        umulh   x13, x22, x26
        umlal2  v26.2d, v9.4s, v16.4s
        adds    x6, x6, x12
        adc     x11, x11, x13
        umlal   v26.2d, v6.2s, v16.2s
        mul     x12, x23, x25
        umulh   x13, x23, x25
        umlal2  v27.2d, v6.4s, v16.4s
        adds    x6, x6, x12
        ldur    q16, [x2, #-24]
        adc     x11, x11, x13
        adds    x5, x5, x6
        umlal2  v21.2d, v5.4s, v16.4s
        adc     x4, x4, x11
        subs    x6, x6, x28
        umlal   v21.2d, v2.2s, v16.2s
        sbc     x3, x11, x3
        mul     x11, x20, x24
        umlal   v26.2d, v7.2s, v16.2s
        umulh   x12, x20, x24
        umlal2  v22.2d, v2.4s, v16.4s
        adds    x6, x6, x11
        adc     x3, x3, x12
        umlal2  v27.2d, v7.4s, v16.4s
        mul     x11, x7, x15
        umulh   x7, x7, x15
        umlal   v27.2d, v4.2s, v16.2s
        adds    x5, x5, x11
        adc     x4, x4, x7
        umlal2  v28.2d, v4.4s, v16.4s
        mul     x7, x8, x19
        umlal   v28.2d, v9.2s, v16.2s
        umulh   x8, x8, x19
        adds    x6, x6, x7
        ldur    q2, [x2, #56]
        adc     x3, x3, x8
        mul     x7, x9, x17
        umlal2  v25.2d, v9.4s, v2.4s
        umulh   x8, x9, x17
        adds    x6, x6, x7
        umlal   v25.2d, v6.2s, v2.2s
        adc     x3, x3, x8
        umlal2  v26.2d, v6.4s, v2.4s
        mul     x7, x10, x16
        umulh   x8, x10, x16
        ldur    q2, [x2, #40]
        adds    x6, x6, x7
        adc     x3, x3, x8
        umlal2  v25.2d, v6.4s, v2.4s
        and     x7, x5, #0xffffffffffffff
        extr    x4, x4, x5, #56
        ldur    q2, [x2, #-88]
        and     x5, x6, #0xffffffffffffff
        umlal   v22.2d, v3.2s, v2.2s
        extr    x3, x3, x6, #56
        ldp     x6, x8, [x0, #448]
        umlal2  v23.2d, v3.4s, v2.4s
        ldp     x9, x10, [sp, #448]
        mul     x11, x6, x10
        umlal   v23.2d, v1.2s, v2.2s
        umulh   x6, x6, x10
        mul     x10, x8, x9
        umlal2  v24.2d, v1.4s, v2.4s
        umulh   x8, x8, x9
        umlal   v24.2d, v5.2s, v2.2s
        adds    x9, x11, x10
        adc     x6, x6, x8
        ldur    q2, [x2, #-72]
        ldp     x8, x10, [x0, #464]
        ldp     x11, x12, [sp, #464]
        umlal   v23.2d, v3.2s, v2.2s
        mul     x13, x8, x12
        umulh   x8, x8, x12
        umlal2  v24.2d, v3.4s, v2.4s
        subs    x12, x9, x13
        umlal   v24.2d, v1.2s, v2.2s
        sbc     x8, x6, x8
        mul     x13, x10, x11
        add     v1.2d, v25.2d, v21.2d
        umulh   x10, x10, x11
        subs    x11, x12, x13
        add     v2.2d, v26.2d, v22.2d
        sbc     x8, x8, x10
        ldp     x10, x12, [sp, #16]
        add     v3.2d, v27.2d, v23.2d
        ldp     x13, x14, [sp, #48]
        add     v4.2d, v28.2d, v24.2d
        mul     x15, x10, x14
        umulh   x10, x10, x14
        ldur    q5, [x2, #40]
        mul     x14, x12, x13
        umulh   x12, x12, x13
        umull   v6.2d, v17.2s, v5.2s
        adds    x13, x15, x14
        adc     x10, x10, x12
        umull2  v7.2d, v17.4s, v5.4s
        adds    x11, x11, x13
        umlal   v7.2d, v18.2s, v5.2s
        adc     x8, x8, x10
        subs    x9, x13, x9
        umull2  v9.2d, v18.4s, v5.4s
        sbc     x6, x10, x6
        ldp     x10, x12, [sp, #0]
        umlal   v9.2d, v19.2s, v5.2s
        ldp     x13, x14, [sp, #32]
        mul     x15, x10, x14
        umull2  v16.2d, v19.4s, v5.4s
        umulh   x10, x10, x14
        umlal   v16.2d, v20.2s, v5.2s
        adds    x9, x9, x15
        adc     x6, x6, x10
        ldur    q5, [x2, #24]
        mul     x10, x12, x13
        umulh   x12, x12, x13
        umlal2  v6.2d, v17.4s, v5.4s
        adds    x9, x9, x10
        adc     x6, x6, x12
        umlal2  v7.2d, v18.4s, v5.4s
        ldp     x10, x12, [x0, #480]
        umlal2  v9.2d, v19.4s, v5.4s
        ldp     x13, x14, [sp, #480]
        mul     x15, x10, x14
        umlal2  v16.2d, v20.4s, v5.4s
        umulh   x10, x10, x14
        adds    x11, x11, x15
        ldur    q5, [x2, #168]
        adc     x8, x8, x10
        mul     x10, x12, x13
        umlal   v6.2d, v18.2s, v5.2s
        umulh   x12, x12, x13
        umlal   v7.2d, v19.2s, v5.2s
        adds    x10, x11, x10
        adc     x8, x8, x12
        umlal   v9.2d, v20.2s, v5.2s
        ldp     x11, x12, [x0, #496]
        ldp     x13, x14, [sp, #496]
        ldur    q5, [x2, #152]
        mul     x15, x11, x14
        umulh   x11, x11, x14
        umlal2  v6.2d, v18.4s, v5.4s
        adds    x9, x9, x15
        umlal   v6.2d, v19.2s, v5.2s
        adc     x6, x6, x11
        mul     x11, x12, x13
        umlal2  v7.2d, v19.4s, v5.4s
        umulh   x12, x12, x13
        adds    x9, x9, x11
        umlal   v7.2d, v20.2s, v5.2s
        adc     x6, x6, x12
        adds    x4, x10, x4
        umlal2  v9.2d, v20.4s, v5.4s
        adc     x8, x8, xzr
        ldur    q5, [x2, #136]
        and     x10, x4, #0xffffffffffffff
        extr    x4, x8, x4, #56
        umlal2  v6.2d, v19.4s, v5.4s
        adds    x3, x9, x3
        adc     x6, x6, xzr
        umlal   v6.2d, v20.2s, v5.2s
        and     x8, x3, #0xffffffffffffff
        extr    x3, x6, x3, #56
        umlal2  v7.2d, v20.4s, v5.4s
        ldp     x6, x9, [x0, #448]
        ldur    q5, [x2, #120]
        ldp     x11, x12, [sp, #464]
        ldp     x13, x14, [sp, #448]
        umlal2  v6.2d, v20.4s, v5.4s
        ldp     x15, x16, [x0, #464]
        mul     x17, x6, x11
        ldur    q5, [x2, #56]
        umulh   x6, x6, x11
        mul     x11, x9, x14
        umlal   v7.2d, v17.2s, v5.2s
        umulh   x9, x9, x14
        umlal2  v9.2d, v17.4s, v5.4s
        adds    x11, x17, x11
        adc     x6, x6, x9
        umlal   v9.2d, v18.2s, v5.2s
        mul     x9, x15, x13
        umulh   x13, x15, x13
        umlal2  v16.2d, v18.4s, v5.4s
        adds    x9, x11, x9
        adc     x6, x6, x13
        umlal   v16.2d, v19.2s, v5.2s
        mul     x11, x16, x12
        ldur    q5, [x2, #72]
        umulh   x12, x16, x12
        subs    x11, x9, x11
        umlal   v9.2d, v17.2s, v5.2s
        sbc     x12, x6, x12
        ldp     x13, x14, [sp, #16]
        umlal2  v16.2d, v17.4s, v5.4s
        ldp     x15, x16, [sp, #48]
        mul     x17, x14, x16
        umlal   v16.2d, v18.2s, v5.2s
        umulh   x14, x14, x16
        ldur    q5, [x2, #88]
        adds    x2, x11, x17
        adc     x11, x12, x14
        umlal   v16.2d, v17.2s, v5.2s
        subs    x9, x17, x9
        sbc     x6, x14, x6
        sub     v5.2d, v6.2d, v21.2d
        ldp     x12, x14, [sp, #0]
        sub     v6.2d, v7.2d, v22.2d
        ldp     x16, x17, [sp, #32]
        mul     x19, x12, x15
        sub     v7.2d, v9.2d, v23.2d
        umulh   x12, x12, x15
        adds    x9, x9, x19
        sub     v9.2d, v16.2d, v24.2d
        adc     x6, x6, x12
        mul     x12, x14, x17
        movi    v16.2d, #0xffffffff
        umulh   x14, x14, x17
        ushr    v16.2d, v16.2d, #4
        adds    x9, x9, x12
        adc     x6, x6, x14
        usra    v1.2d, v0.2d, #28
        mul     x12, x13, x16
        umulh   x13, x13, x16
        and     v0.16b, v0.16b, v16.16b
        adds    x9, x9, x12
        adc     x6, x6, x13
        usra    v5.2d, v8.2d, #28
        ldp     x12, x13, [x0, #480]
        and     v8.16b, v8.16b, v16.16b
        ldp     x14, x15, [sp, #496]
        ldp     x16, x17, [sp, #480]
        usra    v13.2d, v1.2d, #28
        ldp     x19, x20, [x0, #496]
        mul     x21, x12, x14
        and     v1.16b, v1.16b, v16.16b
        umulh   x12, x12, x14
        adds    x2, x2, x21
        usra    v10.2d, v5.2d, #28
        adc     x11, x11, x12
        and     v5.16b, v5.16b, v16.16b
        mul     x12, x13, x17
        umulh   x13, x13, x17
        usra    v2.2d, v13.2d, #28
        adds    x2, x2, x12
        adc     x11, x11, x13
        and     v13.16b, v13.16b, v16.16b
        mul     x12, x19, x16
        umulh   x13, x19, x16
        usra    v6.2d, v10.2d, #28
        adds    x2, x2, x12
        and     v10.16b, v10.16b, v16.16b
        adc     x11, x11, x13
        mul     x12, x20, x15
        usra    v14.2d, v2.2d, #28
        umulh   x13, x20, x15
        adds    x9, x9, x12
        and     v2.16b, v2.16b, v16.16b
        adc     x6, x6, x13
        adds    x2, x2, x4
        usra    v11.2d, v6.2d, #28
        adc     x4, x11, xzr
        and     v6.16b, v6.16b, v16.16b
        and     x11, x2, #0xffffffffffffff
        extr    x2, x4, x2, #56
        usra    v3.2d, v14.2d, #28
        adds    x3, x9, x3
        adc     x4, x6, xzr
        and     v14.16b, v14.16b, v16.16b
        and     x6, x3, #0xffffffffffffff
        extr    x3, x4, x3, #56
        usra    v7.2d, v11.2d, #28
        ldp     x4, x9, [x0, #448]
        and     v11.16b, v11.16b, v16.16b
        ldp     x12, x13, [sp, #464]
        ldp     x14, x15, [x0, #464]
        usra    v15.2d, v3.2d, #28
        ldp     x16, x17, [sp, #448]
        mul     x19, x4, x13
        and     v3.16b, v3.16b, v16.16b
        umulh   x4, x4, x13
        mul     x13, x9, x12
        usra    v12.2d, v7.2d, #28
        umulh   x9, x9, x12
        and     v7.16b, v7.16b, v16.16b
        adds    x12, x19, x13
        adc     x4, x4, x9
        usra    v4.2d, v15.2d, #28
        mul     x9, x14, x17
        umulh   x13, x14, x17
        and     v15.16b, v15.16b, v16.16b
        adds    x9, x12, x9
        adc     x4, x4, x13
        usra    v9.2d, v12.2d, #28
        mul     x12, x15, x16
        and     v12.16b, v12.16b, v16.16b
        umulh   x13, x15, x16
        adds    x9, x9, x12
        usra    v8.2d, v4.2d, #28
        adc     x4, x4, x13
        ldp     x12, x13, [sp, #0]
        usra    v8.2d, v9.2d, #28
        ldp     x14, x15, [sp, #48]
        ldp     x16, x17, [sp, #16]
        usra    v0.2d, v9.2d, #28
        ldp     x19, x20, [sp, #32]
        and     v4.16b, v4.16b, v16.16b
        mul     x21, x12, x15
        umulh   x12, x12, x15
        and     v9.16b, v9.16b, v16.16b
        mul     x15, x13, x14
        umulh   x13, x13, x14
        usra    v1.2d, v0.2d, #28
        adds    x14, x21, x15
        adc     x12, x12, x13
        and     v0.16b, v0.16b, v16.16b
        mul     x13, x16, x20
        usra    v5.2d, v8.2d, #28
        umulh   x15, x16, x20
        adds    x13, x14, x13
        and     v8.16b, v8.16b, v16.16b
        adc     x12, x12, x15
        mul     x14, x17, x19
        sli     v0.2d, v1.2d, #28
        umulh   x15, x17, x19
        adds    x13, x13, x14
        sli     v13.2d, v2.2d, #28
        adc     x12, x12, x15
        sli     v14.2d, v3.2d, #28
        subs    x13, x13, x9
        sbc     x12, x12, x4
        sli     v15.2d, v4.2d, #28
        ldp     x14, x15, [x0, #480]
        ldp     x16, x17, [sp, #496]
        sli     v8.2d, v5.2d, #28
        ldp     x19, x20, [x0, #496]
        ldp     x21, x22, [sp, #480]
        sli     v10.2d, v6.2d, #28
        mul     x23, x14, x17
        sli     v11.2d, v7.2d, #28
        umulh   x14, x14, x17
        adds    x9, x9, x23
        sli     v12.2d, v9.2d, #28
        adc     x4, x4, x14
        mul     x14, x15, x16
        trn1    v1.2d, v0.2d, v13.2d
        umulh   x15, x15, x16
        adds    x9, x9, x14
        trn1    v2.2d, v14.2d, v15.2d
        adc     x4, x4, x15
        trn1    v3.2d, v8.2d, v10.2d
        mul     x14, x19, x22
        umulh   x15, x19, x22
        trn1    v4.2d, v11.2d, v12.2d
        adds    x9, x9, x14
        adc     x4, x4, x15
        stp     q1, q2, [x0, #0]
        mul     x14, x20, x21
        umulh   x15, x20, x21
        stp     q3, q4, [x0, #32]
        adds    x9, x9, x14
        trn2    v0.2d, v0.2d, v13.2d
        adc     x4, x4, x15
        adds    x2, x9, x2
        trn2    v1.2d, v14.2d, v15.2d
        adc     x4, x4, xzr
        and     x9, x2, #0xffffffffffffff
        trn2    v2.2d, v8.2d, v10.2d
        extr    x2, x4, x2, #56
        stp     x11, x9, [x0, #208]
        trn2    v3.2d, v11.2d, v12.2d
        adds    x3, x13, x3
        stp     q0, q1, [x0, #64]
        adc     x4, x12, xzr
        and     x9, x3, #0xffffffffffffff
        stp     q2, q3, [x0, #96]
        extr    x3, x4, x3, #56
        stp     x6, x9, [x0, #240]
        add     x2, x5, x2
        add     x2, x2, x3
        add     x3, x7, x3
        and     x4, x2, #0xffffffffffffff
        lsr     x2, x2, #56
        add     x2, x8, x2
        and     x5, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        add     x3, x10, x3
        stp     x5, x3, [x0, #192]
        stp     x4, x2, [x0, #224]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmulbase_alt_dbl)

// Local copy of bignum_inv_p448, identical to arm/curve448/bignum_inv_p448.S

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmulbase_alt_bignum_inv_p448)

Ledwards448_scalarmulbase_alt_bignum_inv_p448:
        CFI_START
        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x22)
        CFI_DEC_SP(128)
        mov     x20, x0
        ldp     x2, x3, [x1, #0]
        ldp     x4, x5, [x1, #16]
        ldp     x6, x7, [x1, #32]
        ldr     x8, [x1, #48]
        mov     x11, #0xffffffffffffffff
        subs    x11, x2, x11
        mov     x12, #0xffffffffffffffff
        sbcs    x12, x3, x12
        mov     x13, #0xffffffffffffffff
        sbcs    x13, x4, x13
        mov     x14, #0xfffffffeffffffff
        sbcs    x14, x5, x14
        mov     x15, #0xffffffffffffffff
        sbcs    x15, x6, x15
        mov     x16, #0xffffffffffffffff
        sbcs    x16, x7, x16
        mov     x17, #0xffffffffffffffff
        sbcs    x17, x8, x17
        csel    x2, x11, x2, cs
        csel    x3, x12, x3, cs
        csel    x4, x13, x4, cs
        csel    x5, x14, x5, cs
        csel    x6, x15, x6, cs
        csel    x7, x16, x7, cs
        csel    x8, x17, x8, cs
        mov     x13, #0x3fffffff
        ubfx    x0, x2, #0, #30
        orr     x0, x13, x0, lsl #32
        str     x0, [sp, #0]
        ubfx    x0, x2, #30, #30
        orr     x0, x13, x0, lsl #32
        str     x0, [sp, #8]
        extr    x0, x3, x2, #60
        and     x0, x0, #0x3fffffff
        orr     x0, x13, x0, lsl #32
        str     x0, [sp, #16]
        ubfx    x0, x3, #26, #30
        orr     x0, x13, x0, lsl #32
        str     x0, [sp, #24]
        extr    x0, x4, x3, #56
        and     x0, x0, #0x3fffffff
        orr     x0, x13, x0, lsl #32
        str     x0, [sp, #32]
        ubfx    x0, x4, #22, #30
        orr     x0, x13, x0, lsl #32
        str     x0, [sp, #40]
        extr    x0, x5, x4, #52
        and     x0, x0, #0x3fffffff
        orr     x0, x13, x0, lsl #32
        str     x0, [sp, #48]
        movz    x12, #0xbfff, lsl #0
        movk    x12, #0x3fff, lsl #16
        ubfx    x0, x5, #18, #30
        orr     x0, x12, x0, lsl #32
        str     x0, [sp, #56]
        extr    x0, x6, x5, #48
        and     x0, x0, #0x3fffffff
        orr     x0, x13, x0, lsl #32
        str     x0, [sp, #64]
        ubfx    x0, x6, #14, #30
        orr     x0, x13, x0, lsl #32
        str     x0, [sp, #72]
        extr    x0, x7, x6, #44
        and     x0, x0, #0x3fffffff
        orr     x0, x13, x0, lsl #32
        str     x0, [sp, #80]
        ubfx    x0, x7, #10, #30
        orr     x0, x13, x0, lsl #32
        str     x0, [sp, #88]
        extr    x0, x8, x7, #40
        and     x0, x0, #0x3fffffff
        orr     x0, x13, x0, lsl #32
        str     x0, [sp, #96]
        ubfx    x0, x8, #6, #30
        orr     x0, x13, x0, lsl #32
        str     x0, [sp, #104]
        mov     x12, #0xfffffff
        ubfx    x0, x8, #36, #28
        orr     x0, x12, x0, lsl #32
        str     x0, [sp, #112]
        str     xzr, [sp, #120]
        ldp     q0, q1, [sp, #0]
        ldp     q2, q3, [sp, #32]
        ldp     q4, q5, [sp, #64]
        ldp     q6, q7, [sp, #96]
        mov     x0, #0x100000000
        fmov    d16, x0
        movi    v17.2d, #0
        movi    v18.2d, #0
        movi    v19.2d, #0
        movi    v20.2d, #0
        movi    v21.2d, #0
        movi    v22.2d, #0
        movi    v23.2d, #0
        and     x3, x2, #0x3fffffff
        lsr     x8, x2, #30
        mov     x19, #0x40000000
        movz    x2, #0xffff, lsl #0
        movk    x2, #0xbfff, lsl #16
        mov     x1, xzr
        mov     x4, #0x1fffffff
        orr     x5, x3, #0x4000000000000000
        mov     x9, #0x1
        mul     w9, w3, w9
        sub     w22, w8, w9
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        mov     x21, #34
Ledwards448_scalarmulbase_alt_bignum_inv_p448_loop:
        add     x8, x4, x19
        add     x9, x5, x19, lsl #1
        asr     x8, x8, #31
        asr     x9, x9, #32
        lsl     x10, x4, #1
        mov     x11, x5
        madd    x12, x8, x22, x10
        madd    x13, x9, x22, x11
        ubfx    x4, x12, #1, #29
        and     x14, x13, #0x3fffffff
        orr     x5, x14, #0x4000000000000000
        add     x10, x10, #1
        sub     x10, x10, x8, lsl #32
        sub     x11, x11, x9, lsl #32
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        and     w12, w12, #0x3fffffff
        orr     w12, w12, #1
        and     w13, w13, #0x3fffffff
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        mov     w14, #1
        msub    w15, w12, w12, w14
        madd    w15, w12, w15, w12
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        msub    w16, w12, w15, w14
        madd    w15, w15, w16, w15
        msub    w16, w12, w15, w14
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        madd    w15, w15, w16, w15
        msub    w12, w12, w15, w14
        madd    w12, w15, w12, w15
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        lsl     w14, w10, #30
        msub    w14, w8, w3, w14
        mul     w14, w14, w2
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        lsl     w15, w11, #30
        msub    w15, w9, w3, w15
        mul     w15, w15, w2
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        orr     x16, x14, x15, lsl #32
        mov     w17, w8
        orr     x17, x17, x9, lsl #32
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        fmov    d24, x16
        mov     v24.d[1], x17
        sxtw    x14, w14
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        ldr     w16, [sp, #8]
        madd    x10, x14, x16, x10
        ldr     w16, [sp, #12]
        smull   v25.2d, v24.2s, v0.s[0]
        smlal2  v25.2d, v24.4s, v0.s[1]
        smull   v26.2d, v24.2s, v0.s[2]
        smlal2  v26.2d, v24.4s, v0.s[3]
        ssra    v26.2d, v25.2d, #30
        smull   v25.2d, v24.2s, v1.s[0]
        smlal2  v25.2d, v24.4s, v1.s[1]
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        madd    x10, x8, x16, x10
        ldr     w16, [sp, #16]
        mul     x14, x14, x16
        ssra    v25.2d, v26.2d, #30
        uzp1    v0.4s, v26.4s, v25.4s
        shl     v0.4s, v0.4s, #2
        ushr    v0.4s, v0.4s, #2
        smull   v26.2d, v24.2s, v1.s[2]
        smlal2  v26.2d, v24.4s, v1.s[3]
        ssra    v26.2d, v25.2d, #30
        smull   v25.2d, v24.2s, v2.s[0]
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        ldr     w16, [sp, #20]
        madd    x8, x8, x16, x14
        add     x8, x10, x8, lsl #30
        smlal2  v25.2d, v24.4s, v2.s[1]
        ssra    v25.2d, v26.2d, #30
        uzp1    v1.4s, v26.4s, v25.4s
        shl     v1.4s, v1.4s, #2
        ushr    v1.4s, v1.4s, #2
        smull   v26.2d, v24.2s, v2.s[2]
        smlal2  v26.2d, v24.4s, v2.s[3]
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        lsr     x8, x8, #30
        sxtw    x10, w15
        ldr     w14, [sp, #8]
        ssra    v26.2d, v25.2d, #30
        smull   v25.2d, v24.2s, v3.s[0]
        smlal2  v25.2d, v24.4s, v3.s[1]
        ssra    v25.2d, v26.2d, #30
        uzp1    v2.4s, v26.4s, v25.4s
        shl     v2.4s, v2.4s, #2
        ushr    v2.4s, v2.4s, #2
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        madd    x11, x10, x14, x11
        ldr     w14, [sp, #12]
        madd    x11, x9, x14, x11
        smull   v26.2d, v24.2s, v3.s[2]
        smlal2  v26.2d, v24.4s, v3.s[3]
        ssra    v26.2d, v25.2d, #30
        smull   v25.2d, v24.2s, v4.s[0]
        smlal2  v25.2d, v24.4s, v4.s[1]
        ssra    v25.2d, v26.2d, #30
        uzp1    v3.4s, v26.4s, v25.4s
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        ldr     w14, [sp, #16]
        mul     x10, x10, x14
        ldr     w14, [sp, #20]
        shl     v3.4s, v3.4s, #2
        ushr    v3.4s, v3.4s, #2
        smull   v26.2d, v24.2s, v4.s[2]
        smlal2  v26.2d, v24.4s, v4.s[3]
        ssra    v26.2d, v25.2d, #30
        smull   v25.2d, v24.2s, v5.s[0]
        smlal2  v25.2d, v24.4s, v5.s[1]
        ssra    v25.2d, v26.2d, #30
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        madd    x9, x9, x14, x10
        add     x9, x11, x9, lsl #30
        lsr     x9, x9, #30
        uzp1    v4.4s, v26.4s, v25.4s
        shl     v4.4s, v4.4s, #2
        ushr    v4.4s, v4.4s, #2
        smull   v26.2d, v24.2s, v5.s[2]
        smlal2  v26.2d, v24.4s, v5.s[3]
        ssra    v26.2d, v25.2d, #30
        smull   v25.2d, v24.2s, v6.s[0]
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        mul     w10, w13, w12
        mul     w10, w10, w8
        sub     w22, w9, w10
        smlal2  v25.2d, v24.4s, v6.s[1]
        ssra    v25.2d, v26.2d, #30
        uzp1    v5.4s, v26.4s, v25.4s
        shl     v5.4s, v5.4s, #2
        ushr    v5.4s, v5.4s, #2
        smull   v26.2d, v24.2s, v6.s[2]
        smlal2  v26.2d, v24.4s, v6.s[3]
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        mov     w2, w12
        mov     w3, w13
        ssra    v26.2d, v25.2d, #30
        smull   v25.2d, v24.2s, v7.s[0]
        smlal2  v25.2d, v24.4s, v7.s[1]
        ssra    v25.2d, v26.2d, #30
        uzp1    v6.4s, v26.4s, v25.4s
        shl     v6.4s, v6.4s, #2
        ushr    v6.4s, v6.4s, #2
        smull   v26.2d, v24.2s, v7.s[2]
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        smlal2  v26.2d, v24.4s, v7.s[3]
        ssra    v26.2d, v25.2d, #30
        sshr    v25.2d, v26.2d, #30
        shl     v27.2d, v25.2d, #30
        sub     v26.2d, v26.2d, v27.2d
        uzp1    v7.4s, v26.4s, v25.4s
        smull   v25.2d, v24.2s, v16.s[0]
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        smlal2  v25.2d, v24.4s, v16.s[1]
        shl     v26.2d, v25.2d, #34
        ushr    v26.2d, v26.2d, #34
        sub     v25.2d, v25.2d, v26.2d
        smull   v27.2d, v24.2s, v16.s[2]
        smlal2  v27.2d, v24.4s, v16.s[3]
        ssra    v27.2d, v25.2d, #30
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        smull   v25.2d, v24.2s, v17.s[0]
        smlal2  v25.2d, v24.4s, v17.s[1]
        ssra    v25.2d, v27.2d, #30
        uzp1    v16.4s, v27.4s, v25.4s
        shl     v16.4s, v16.4s, #2
        ushr    v16.4s, v16.4s, #2
        smull   v27.2d, v24.2s, v17.s[2]
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        smlal2  v27.2d, v24.4s, v17.s[3]
        ssra    v27.2d, v25.2d, #30
        smull   v25.2d, v24.2s, v18.s[0]
        smlal2  v25.2d, v24.4s, v18.s[1]
        ssra    v25.2d, v27.2d, #30
        uzp1    v17.4s, v27.4s, v25.4s
        shl     v17.4s, v17.4s, #2
        ushr    v17.4s, v17.4s, #2
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        smull   v27.2d, v24.2s, v18.s[2]
        smlal2  v27.2d, v24.4s, v18.s[3]
        ssra    v27.2d, v25.2d, #30
        smull   v25.2d, v24.2s, v19.s[0]
        smlal2  v25.2d, v24.4s, v19.s[1]
        ssra    v25.2d, v27.2d, #30
        uzp1    v18.4s, v27.4s, v25.4s
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        shl     v18.4s, v18.4s, #2
        ushr    v18.4s, v18.4s, #2
        smull   v27.2d, v24.2s, v19.s[2]
        smlal2  v27.2d, v24.4s, v19.s[3]
        shl     v28.2d, v26.2d, #14
        sub     v27.2d, v27.2d, v28.2d
        ssra    v27.2d, v25.2d, #30
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        smull   v25.2d, v24.2s, v20.s[0]
        smlal2  v25.2d, v24.4s, v20.s[1]
        ssra    v25.2d, v27.2d, #30
        uzp1    v19.4s, v27.4s, v25.4s
        shl     v19.4s, v19.4s, #2
        ushr    v19.4s, v19.4s, #2
        smull   v27.2d, v24.2s, v20.s[2]
        smlal2  v27.2d, v24.4s, v20.s[3]
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        ssra    v27.2d, v25.2d, #30
        smull   v25.2d, v24.2s, v21.s[0]
        smlal2  v25.2d, v24.4s, v21.s[1]
        ssra    v25.2d, v27.2d, #30
        uzp1    v20.4s, v27.4s, v25.4s
        shl     v20.4s, v20.4s, #2
        ushr    v20.4s, v20.4s, #2
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        smull   v27.2d, v24.2s, v21.s[2]
        smlal2  v27.2d, v24.4s, v21.s[3]
        ssra    v27.2d, v25.2d, #30
        smull   v25.2d, v24.2s, v22.s[0]
        smlal2  v25.2d, v24.4s, v22.s[1]
        ssra    v25.2d, v27.2d, #30
        uzp1    v21.4s, v27.4s, v25.4s
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        shl     v21.4s, v21.4s, #2
        ushr    v21.4s, v21.4s, #2
        smull   v27.2d, v24.2s, v22.s[2]
        smlal2  v27.2d, v24.4s, v22.s[3]
        ssra    v27.2d, v25.2d, #30
        smull   v25.2d, v24.2s, v23.s[0]
        smlal2  v25.2d, v24.4s, v23.s[1]
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        shl     v26.2d, v26.2d, #28
        add     v25.2d, v25.2d, v26.2d
        ssra    v25.2d, v27.2d, #30
        uzp1    v22.4s, v27.4s, v25.4s
        shl     v22.4s, v22.4s, #2
        ushr    v22.4s, v22.4s, #2
        smull   v26.2d, v24.2s, v23.s[2]
        smlal2  v26.2d, v24.4s, v23.s[3]
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        ssra    v26.2d, v25.2d, #30
        sshr    v25.2d, v26.2d, #30
        shl     v27.2d, v25.2d, #30
        sub     v26.2d, v26.2d, v27.2d
        uzp1    v23.4s, v26.4s, v25.4s
        str     q0, [sp, #0]
        str     q1, [sp, #16]
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        subs    x21, x21, #1
        bne     Ledwards448_scalarmulbase_alt_bignum_inv_p448_loop
        add     x8, x4, x19
        asr     x8, x8, #31
        lsl     x9, x4, #1
        madd    x10, x8, x22, x9
        sbfx    x10, x10, #29, #1
        add     x9, x9, #1
        sub     x9, x9, x8, lsl #32
        lsl     w9, w9, #30
        msub    w9, w8, w3, w9
        mul     w9, w9, w2
        eor     w9, w9, w10
        sub     w9, w9, w10
        eor     x8, x8, x10
        sub     x8, x8, x10
        mov     w8, w8
        fmov    d24, x9
        mov     v24.d[1], x8
        smull   v25.2d, v24.2s, v16.s[0]
        smlal2  v25.2d, v24.4s, v16.s[1]
        shl     v26.2d, v25.2d, #34
        ushr    v26.2d, v26.2d, #34
        sub     v25.2d, v25.2d, v26.2d
        smull   v27.2d, v24.2s, v16.s[2]
        smlal2  v27.2d, v24.4s, v16.s[3]
        ssra    v27.2d, v25.2d, #30
        smull   v25.2d, v24.2s, v17.s[0]
        smlal2  v25.2d, v24.4s, v17.s[1]
        ssra    v25.2d, v27.2d, #30
        uzp1    v16.4s, v27.4s, v25.4s
        shl     v16.4s, v16.4s, #2
        ushr    v16.4s, v16.4s, #2
        smull   v27.2d, v24.2s, v17.s[2]
        smlal2  v27.2d, v24.4s, v17.s[3]
        ssra    v27.2d, v25.2d, #30
        smull   v25.2d, v24.2s, v18.s[0]
        smlal2  v25.2d, v24.4s, v18.s[1]
        ssra    v25.2d, v27.2d, #30
        uzp1    v17.4s, v27.4s, v25.4s
        shl     v17.4s, v17.4s, #2
        ushr    v17.4s, v17.4s, #2
        smull   v27.2d, v24.2s, v18.s[2]
        smlal2  v27.2d, v24.4s, v18.s[3]
        ssra    v27.2d, v25.2d, #30
        smull   v25.2d, v24.2s, v19.s[0]
        smlal2  v25.2d, v24.4s, v19.s[1]
        ssra    v25.2d, v27.2d, #30
        uzp1    v18.4s, v27.4s, v25.4s
        shl     v18.4s, v18.4s, #2
        ushr    v18.4s, v18.4s, #2
        smull   v27.2d, v24.2s, v19.s[2]
        smlal2  v27.2d, v24.4s, v19.s[3]
        shl     v28.2d, v26.2d, #14
        sub     v27.2d, v27.2d, v28.2d
        ssra    v27.2d, v25.2d, #30
        smull   v25.2d, v24.2s, v20.s[0]
        smlal2  v25.2d, v24.4s, v20.s[1]
        ssra    v25.2d, v27.2d, #30
        uzp1    v19.4s, v27.4s, v25.4s
        shl     v19.4s, v19.4s, #2
        ushr    v19.4s, v19.4s, #2
        smull   v27.2d, v24.2s, v20.s[2]
        smlal2  v27.2d, v24.4s, v20.s[3]
        ssra    v27.2d, v25.2d, #30
        smull   v25.2d, v24.2s, v21.s[0]
        smlal2  v25.2d, v24.4s, v21.s[1]
        ssra    v25.2d, v27.2d, #30
        uzp1    v20.4s, v27.4s, v25.4s
        shl     v20.4s, v20.4s, #2
        ushr    v20.4s, v20.4s, #2
        smull   v27.2d, v24.2s, v21.s[2]
        smlal2  v27.2d, v24.4s, v21.s[3]
        ssra    v27.2d, v25.2d, #30
        smull   v25.2d, v24.2s, v22.s[0]
        smlal2  v25.2d, v24.4s, v22.s[1]
        ssra    v25.2d, v27.2d, #30
        uzp1    v21.4s, v27.4s, v25.4s
        shl     v21.4s, v21.4s, #2
        ushr    v21.4s, v21.4s, #2
        smull   v27.2d, v24.2s, v22.s[2]
        smlal2  v27.2d, v24.4s, v22.s[3]
        ssra    v27.2d, v25.2d, #30
        smull   v25.2d, v24.2s, v23.s[0]
        smlal2  v25.2d, v24.4s, v23.s[1]
        shl     v26.2d, v26.2d, #28
        add     v25.2d, v25.2d, v26.2d
        ssra    v25.2d, v27.2d, #30
        uzp1    v22.4s, v27.4s, v25.4s
        shl     v22.4s, v22.4s, #2
        ushr    v22.4s, v22.4s, #2
        smull   v26.2d, v24.2s, v23.s[2]
        smlal2  v26.2d, v24.4s, v23.s[3]
        ssra    v26.2d, v25.2d, #30
        sshr    v25.2d, v26.2d, #30
        shl     v27.2d, v25.2d, #30
        sub     v26.2d, v26.2d, v27.2d
        uzp1    v23.4s, v26.4s, v25.4s
        stp     q16, q17, [sp, #0]
        stp     q18, q19, [sp, #32]
        stp     q20, q21, [sp, #64]
        stp     q22, q23, [sp, #96]
        ldr     w0, [sp, #0]
        lsl     x2, x0, #0
        ldr     w0, [sp, #8]
        orr     x2, x2, x0, lsl #30
        ldr     w0, [sp, #16]
        orr     x2, x2, x0, lsl #60
        ldr     w0, [sp, #16]
        lsr     x3, x0, #4
        ldr     w0, [sp, #24]
        orr     x3, x3, x0, lsl #26
        ldr     w0, [sp, #32]
        orr     x3, x3, x0, lsl #56
        ldr     w0, [sp, #32]
        lsr     x4, x0, #8
        ldr     w0, [sp, #40]
        orr     x4, x4, x0, lsl #22
        ldr     w0, [sp, #48]
        orr     x4, x4, x0, lsl #52
        ldr     w0, [sp, #48]
        lsr     x5, x0, #12
        ldr     w0, [sp, #56]
        orr     x5, x5, x0, lsl #18
        ldr     w0, [sp, #64]
        orr     x5, x5, x0, lsl #48
        ldr     w0, [sp, #64]
        lsr     x6, x0, #16
        ldr     w0, [sp, #72]
        orr     x6, x6, x0, lsl #14
        ldr     w0, [sp, #80]
        orr     x6, x6, x0, lsl #44
        ldr     w0, [sp, #80]
        lsr     x7, x0, #20
        ldr     w0, [sp, #88]
        orr     x7, x7, x0, lsl #10
        ldr     w0, [sp, #96]
        orr     x7, x7, x0, lsl #40
        ldr     w0, [sp, #96]
        lsr     x8, x0, #24
        ldr     w0, [sp, #104]
        orr     x8, x8, x0, lsl #6
        ldr     w0, [sp, #112]
        orr     x8, x8, x0, lsl #36
        ldr     w0, [sp, #112]
        lsr     x9, x0, #28
        ldr     w0, [sp, #120]
        sxtw    x0, w0
        asr     x1, x0, #63
        lsl     x12, x0, #2
        extr    x0, x1, x0, #62
        adds    x9, x9, x12
        mov     x12, #0xffffffffffffffc0
        adds    x2, x2, x12
        mov     x12, #0xffffffffffffffff
        adcs    x3, x3, x12
        mov     x12, #0xffffffffffffffff
        adcs    x4, x4, x12
        mov     x12, #0xffffffbfffffffff
        adcs    x5, x5, x12
        mov     x12, #0xffffffffffffffff
        adcs    x6, x6, x12
        mov     x12, #0xffffffffffffffff
        adcs    x7, x7, x12
        mov     x12, #0xffffffffffffffff
        adcs    x8, x8, x12
        mov     x12, #0x3f
        adc     x9, x9, x12
        mov     x12, x9
        mov     x9, xzr
        mov     x13, x12
        mov     x14, xzr
        mov     x15, xzr
        mov     x16, xzr
        mov     x0, #0x100000000
        mul     x1, x12, x0
        umulh   x17, x12, x0
        adds    x16, x16, x1
        adc     x17, x17, xzr
        adds    x2, x2, x13
        adcs    x3, x3, x14
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x6, x6, x17
        adcs    x7, x7, xzr
        adcs    x8, x8, xzr
        adc     x9, x9, xzr
        mov     x12, x9
        mov     x9, xzr
        mov     x13, x12
        mov     x14, xzr
        mov     x15, xzr
        mov     x16, xzr
        mov     x0, #0x100000000
        mul     x1, x12, x0
        umulh   x17, x12, x0
        adds    x16, x16, x1
        adc     x17, x17, xzr
        adds    x2, x2, x13
        adcs    x3, x3, x14
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x6, x6, x17
        adcs    x7, x7, xzr
        adcs    x8, x8, xzr
        adc     x9, x9, xzr
        mov     x12, #0xffffffffffffffff
        subs    x12, x2, x12
        mov     x13, #0xffffffffffffffff
        sbcs    x13, x3, x13
        mov     x14, #0xffffffffffffffff
        sbcs    x14, x4, x14
        mov     x15, #0xfffffffeffffffff
        sbcs    x15, x5, x15
        mov     x16, #0xffffffffffffffff
        sbcs    x16, x6, x16
        mov     x17, #0xffffffffffffffff
        sbcs    x17, x7, x17
        mov     x0, #0xffffffffffffffff
        sbcs    x0, x8, x0
        csel    x2, x12, x2, cs
        csel    x3, x13, x3, cs
        csel    x4, x14, x4, cs
        csel    x5, x15, x5, cs
        csel    x6, x16, x6, cs
        csel    x7, x17, x7, cs
        csel    x8, x0, x8, cs
        stp     x2, x3, [x20, #0]
        stp     x4, x5, [x20, #16]
        stp     x6, x7, [x20, #32]
        str     x8, [x20, #48]
        CFI_INC_SP(128)
        CFI_POP2(x21,x22)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmulbase_alt_bignum_inv_p448)

#if defined(__ELF__)
.section .rodata
.type S2N_BN_SYMBOL(edwards448_scalarmulbase_alt_table), %object
.size S2N_BN_SYMBOL(edwards448_scalarmulbase_alt_table), 30720
#elif defined(__APPLE__)
.const_data
#endif

        .balign 64
S2N_BN_SYMBOL(edwards448_scalarmulbase_alt_table):
        .quad   0xf293d0e34e56f356, 0x92b9299938da89a1, 0xc45bb87050136748, 0x4fc866637aebe547
        .quad   0x6fb67f8bced3a587, 0x714a182a0cbcc393, 0xcd4ca6c0db2b7e69, 0xf2eedccfbc62269e
        .quad   0xd2b83381f9dbc727, 0x85696b7d63397a60, 0x1d8c1f7cfffa786f, 0x9303d0adf4242bcb
        .quad   0x50904124ec62ecab, 0xba25c4b869992605, 0xc9d5d729af69c2d2, 0x11c734d7de7ec5ea
        .quad   0x3d0fdf196cb11c82, 0xcccf59d131fc1541, 0x1a7f5a0d90dc4c83, 0xd1de4b7ed13271cd
        .quad   0x7948dafdbdc3e4ef, 0x3ff2fcc2c06d4f38, 0xe8c6945e44501a72, 0x10cbb7ac937f6eba
        .quad   0x519806bc5df2aa1c, 0x7635c23e8df6728c, 0xd4670d3b7d4943e5, 0xc6f2cc5024276e31
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xad617981db78f3af, 0xd916c80a2736a980, 0x2413191e157c0f68, 0xf42c7de3130a294e
        .quad   0xf0ebb17d13723c3b, 0x3442f0dce50053f9, 0xd412c3f42f762ed1, 0x8ff4b18aad3d6fb8
        .quad   0x60601ff3f9be1bdd, 0x4315adc3fa614368, 0xf2dbb3e88d77f256, 0x61f4fbae492a952b
        .quad   0x381f4a32a47a944b, 0xd8deeb5c7631bb40, 0xee6eb3995ed49ed6, 0x631e39be43f185c7
        .quad   0xa08c0b519d70f984, 0x48318a34b8981ef2, 0x39c02446618ae736, 0xe8dfccb5a67ba8f6
        .quad   0x0d4afa4758930874, 0x4d9bfab3cff0e897, 0x976134c063948a02, 0x444466a3a0ff2b77
        .quad   0x9283ea54b4373b55, 0x0de04057d755ead9, 0x2caea19b20a74d49, 0xd421eeeddccb4ead
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xc4ae1adc936f140f, 0xfe7dac757878ea7e, 0x5e018c0329e9ad38, 0xeb7d9eedbe03af2c
        .quad   0xb934157fc66714d9, 0x18d275961313317f, 0x45b085c40fc59fe1, 0xc90c4867078ff7a1
        .quad   0x469988faae35b45d, 0xe66248af582dfa01, 0xa583fe14da4c38a3, 0x6c8071960afe684c
        .quad   0x08cf721c94de8d56, 0xe28f2739809be66a, 0x70c64af812fd14c5, 0x02f10367aaf3fbb5
        .quad   0x6b093751c29ff967, 0x169f67820e763aab, 0xf2332a817fa7355c, 0x8bc19cf0c02c11bc
        .quad   0xac6ea282db388cf8, 0xcd79181d95727e8c, 0x98eb330f25bcff73, 0x2bc424029ea8d063
        .quad   0x767f1bd3795a2dae, 0x0a06e4ef9a02a126, 0xb2973929089b8ca5, 0x2e1b6eb0a758ebee
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xee8e11a6799705d8, 0xbfdf7cb60e4777f3, 0xaac3f9699a3aeae6, 0x33394ba7df7654e1
        .quad   0x4bd01b20f1179a4d, 0xaaefb54334be2963, 0x352db0aa3fd15957, 0xa86ad48f7cdc5f68
        .quad   0x6fa8d6c713e5a108, 0xcc8b590d32457265, 0xd54cfd7d65e4781c, 0x801b3776a57131c0
        .quad   0xc8235a960b6ac965, 0x070d691209f7670a, 0xb8fd9a88d266a364, 0xd8744497bdd6b38d
        .quad   0xb3a6b531bc0a0683, 0x455112b5c47c40af, 0x583aef795318aa42, 0x6330d7f10adfbba5
        .quad   0xa28ac65a51477ed7, 0xba91a00ee79818eb, 0x792849bcdd8b1dde, 0x603fd5e0f229252a
        .quad   0x5c3e6bcf8a2b9174, 0x7390a56985185e60, 0x374a0fd705156d0f, 0x54acc5f2c935b9bf
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x97c1954c747ec5fc, 0x2ecfb367024528b9, 0x8b63f8575af84b25, 0x4fd9584227ac6323
        .quad   0x90fe7a3001e03d9d, 0x02c39e95d1fb6f1c, 0xf0033da6931abae6, 0x444a80e46c37a5f6
        .quad   0x6fbb67512461b4ac, 0xacb809fe5b9c8303, 0x38e2a3f81f92eb67, 0x44bc6859144b4f2a
        .quad   0xadf50b021f022d6d, 0x392dd07505eb8474, 0x8c6cf0e072fa7ab4, 0x6d0fe4c34a4c8920
        .quad   0x1b8ed2ae36e5451f, 0x90aefcf14a60c32b, 0xbe2775cb0ec228f1, 0x66a97d94e34764c0
        .quad   0xae3f02dda75b8513, 0x9a36e0059adf2a0c, 0x3c31036814771f1a, 0xe877dbfbce49b85f
        .quad   0xeb24937152ccda02, 0x717f3a1cf6f4ad41, 0xa1c989f2149f4ebe, 0x59390ca374f7384f
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x58d32dccf48c851f, 0xf2d7df7087173e9f, 0xb7fffb762e2f2b3d, 0x943129d0f19d3112
        .quad   0x8ac87813773498f1, 0xc6b2641e0deb4aa0, 0xf3c8f4697c22055e, 0xf7f91d46110110bb
        .quad   0x43552363f38b0c6b, 0x0028b7a357225f71, 0x748456ca9e146751, 0xb03d643b2a81ee68
        .quad   0x87405538a27db9e9, 0x7f4a5a4fe8267d37, 0x21e5e48533de1bbc, 0x24d559eab2c816ca
        .quad   0x9a4763f8d042a3ec, 0xbb5707ccb459fe7e, 0x0175a332e76b555c, 0xba7a4cdac24529a9
        .quad   0x4f904b517fecbc1c, 0x7c1af822af715f9c, 0xa659ec6907118b5c, 0xf011b0bb0e626f98
        .quad   0x958c415e2c18f98e, 0xa6f7ab19d5b59a13, 0x581296930f35c8f7, 0x9dd2dc587c493f8c
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xf9a8b02b411c846a, 0x1049c033d4669f5e, 0xc6b6c3efcb6dcfee, 0x5e47118b82b4f8eb
        .quad   0x2bd07134144ce5ef, 0x4335ba1419d92348, 0xaf2955d25947d76b, 0x78c3ebdcb2b9de2b
        .quad   0x43f82c18c3ec53bc, 0x1e1500a778a543b4, 0xbfde790f64e1aaa6, 0xb7d69911874a52dc
        .quad   0x673d27decfe15e9e, 0x3fda312e84193b58, 0x3de32a9488832f7d, 0x6742c5bdb52631a1
        .quad   0x70f9b7b0b197439a, 0x7da7cc32aad0b803, 0x0289510519110c77, 0x4b0e1ac6e23df40e
        .quad   0xdcf2c1e110d73f63, 0xa9341cc54731573b, 0xb0f41fbd92b85e4f, 0x08fd838597b49579
        .quad   0x3220216e784e9553, 0x45cccfe070faf711, 0x767d7a047f67ed9d, 0x3686833ad11c97d7
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x38e6f136f5e8cc36, 0xa740474bceb56f0d, 0x8d64c8d621e7fedf, 0x2f93d516dbaaf724
        .quad   0x3886b1e406c14abe, 0x5b11295c39c55a6d, 0x1b90e761b7dbc601, 0xd371389721d33fa2
        .quad   0x85e52903fee19196, 0x548326f12bf6174a, 0x72aa6fe6cc1d5a9e, 0x4eec982ddbe5e4bd
        .quad   0xe981db3a60bf923d, 0xfbde805f6f708405, 0x7e799ab224940b6b, 0x951f2cb882c52201
        .quad   0xec5e112a2bf8c59d, 0x2973ca47d73a944a, 0x512ab15ec610f4ef, 0x94ee35ac3871478a
        .quad   0x5e181377ab57b41b, 0x29d54e4810d99600, 0x7066920f19767110, 0xd2aab75f2d6bacd3
        .quad   0x757aa455e6b10e83, 0xbbf04f509fd5251a, 0x9cb2b885bc5cb097, 0x37614cbd9c9d201a
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xd55b0f89c59c357f, 0x631fd7d9b3a3abf3, 0xfe11562402c3cc90, 0xf4b52e4ae8059dbc
        .quad   0x23cd552c1c61f156, 0x4fb227c95beaa4ff, 0x7eb624c50d150939, 0x40eea1b8daf2263e
        .quad   0x2c49b0d9d1381d09, 0x230b61534a146f9c, 0x5106929547867179, 0x524c97bcc26904c3
        .quad   0x4f51db3c438d6486, 0x0f6bd8041c83e608, 0x31445f781479632e, 0xb6b159384c29f497
        .quad   0x19c01a7e6d581b6e, 0x845530e463e4f94d, 0xa13fffb457ee28be, 0x6cfc122f8ee9a0b6
        .quad   0xd891416152ddbbc6, 0x1f91a07b90ce8da6, 0xc38a9cba6d653c98, 0xdff51cbf9276f5e2
        .quad   0xbb8c478afa278747, 0xcaded36eb72e1380, 0x17e9727f75ad75cc, 0x559fbf26fac725d4
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xdb06dfa29229d4da, 0xc31ad7199b876ce3, 0xec411676557b231e, 0xf2e8f8bb1d43356f
        .quad   0xdd11600099c6e005, 0xc1dbacf421318c88, 0xe4bb19dc80af170e, 0xaaa7893cf166f734
        .quad   0x7e544873ad200072, 0xa3d2bffba96b7be3, 0x4d029c0cc71de2e7, 0x2141f76e5f323c7b
        .quad   0x806b8a773f6a7076, 0x161097b4a07e6a92, 0x2fa68c174278d5a2, 0x3e09c2884ca593c3
        .quad   0x76bab4aa9b7c501c, 0x3380ed208d58a80f, 0xc716ad6bfbe5ff4f, 0x713ca8492b14c383
        .quad   0xe90f13164801a825, 0x4e5bb6223e240bd9, 0x2a63c8ec7df6c11a, 0x0227b4e9c65d630d
        .quad   0x477980da201efa7b, 0xc6d35865e90a65e0, 0xb9904ffc561d5973, 0x373627307133d444
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x543a6d53092fa7e4, 0x8aedd78eb4d699c4, 0x91e56aca81876e88, 0x8eb9bbb7a1d342d2
        .quad   0xf1f1b90e6e45b3a7, 0xd21016251bfca72d, 0xced45e82ac0a460c, 0xe45a1234db449e35
        .quad   0x71805bda27f2f3de, 0x3460a6910a30850e, 0x3af46fe1db2ca1c2, 0x2556651394c3e65d
        .quad   0x4bb6c9788dec62f1, 0xd133885e19b05a62, 0xe43887147d22ef2e, 0x20b4a167c15235fc
        .quad   0x67969a5feb069c72, 0xc8fd7c90aaa9a302, 0x769896b59fd2dd65, 0x2dc085fbe5c1498c
        .quad   0x78fabcee68e7c052, 0x0911614eccef7b29, 0x94227fe2c5d2a855, 0x096e02147f02dc53
        .quad   0xe474d7392ab2b04a, 0x7478fd89aaaa9058, 0x05603ad682aadf69, 0xedb4151e6e2b420f
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x143fa611a84ba1fc, 0xaa3bad7e5b8ce7d1, 0x66eab8f98306f992, 0x4bfbf43479ed081e
        .quad   0x068f293c095dae07, 0x3223045c8e670aa7, 0x17417db74c42adeb, 0xbdce93e013711f00
        .quad   0x08451733311653ef, 0x9dabdc54fe02f10a, 0xf3c9f28d0fbef97c, 0x605ef6c174df9e9e
        .quad   0x368ab3d98ebf3bbd, 0xbec89d57249d3d0e, 0x8b36314a1e77847d, 0xaf4c337dd0e0711b
        .quad   0x077c14a70fa30733, 0x9698b0165998f655, 0x61ea86d9898fe429, 0x3332c9ffdb75f593
        .quad   0xb181ccb5c3bc30d8, 0x3b5fe307db0a12da, 0xb939f39727b896c1, 0x2f6a029e3c479d22
        .quad   0x6ae93772d9485522, 0xebc406b08e125400, 0x68a783b7faa3f783, 0x53a76fdf3c42b3c7
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x58a1d5f883daab72, 0xe9520ad02edda6a1, 0xc9c72ad9890c48b4, 0x5b517b674135c6ef
        .quad   0xafac763fbbc84207, 0x6f656ec0766c88e7, 0x028c8909514d2acc, 0xe9d5ef076212cbc5
        .quad   0x6c5dee1a8b7dba9b, 0xb15cb29c2cefbc6b, 0x18662263a5c00e42, 0xadc87fead843082d
        .quad   0xbeee93f731a8d057, 0xb7a1c79d3c5faea5, 0x4f97df9b69419d9d, 0x4221674c3fbbdb25
        .quad   0xb0b4675414d9068a, 0xdb515b179a54eac7, 0x2db970413920162c, 0x88c152155d40a9ae
        .quad   0xd6c56ed3b0312d95, 0x83950cc665e79314, 0xc83c563485f5ebb5, 0x80fd45e96385ae8d
        .quad   0x61b4e5a1e48b0548, 0xc34a9448c486206b, 0x9b9c1411f6c6dfef, 0xc3e90d0e2127a9cc
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x848fd6a4254f9469, 0xe371f064c38d34c4, 0x042e746f9cd41b1f, 0xeb7f2e89afc3298d
        .quad   0x9543e14876ba21b1, 0x3a2ec89ccfb32df9, 0xfae20bdcdaeb7f07, 0xbb68b665bda6d890
        .quad   0xad6e9f8b8dd70efd, 0x45aacf718010827e, 0x795553c5462635c0, 0xd8dd20da437549b4
        .quad   0x97c7afc7251cb58e, 0x4c60a288cec5cb9c, 0xc6827a69170807b1, 0xd38cef6d939244a8
        .quad   0x4b595b163a85abbb, 0xbd070098cb3e27b8, 0x3329a8031c502d79, 0xb712b8c8af263a38
        .quad   0x01d50ca188e5c21a, 0xcfbe3fd0f4de59b2, 0x09a349a2dfabbafb, 0xbbc7d32156563f58
        .quad   0x7e10035e9e3340db, 0xe03bc7eec5491479, 0x468e415bcdfb3f86, 0x63454b66eaaa512d
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xab692a13edbbdfb6, 0xaf21bfed79c78217, 0x835f32575ccae46c, 0xe811b68bacbb7c0b
        .quad   0xf75040be1d483e00, 0xff02454f0279bb7b, 0x3a635b16de1afa16, 0x667d2465e518f816
        .quad   0xc3158a3f33a1b0aa, 0xac6ca11def2f172f, 0xa1e6452a69ea8895, 0xb4a8319ad4ee54ba
        .quad   0xab7da64211fc8a16, 0x8e6c73a69cda398f, 0xb1ccc3d3f6a2f279, 0x59c13699834d6436
        .quad   0x3885decaf11aac3e, 0x9d5d463541bd125e, 0x4519ac0048dbcc9b, 0xee60a18168d9bf5a
        .quad   0x354e226a8274a70d, 0xe93c0823af0d4c10, 0x7fccaf4a7bf9fc28, 0x4cd7e6bb01b7e637
        .quad   0x44244a550141c437, 0x8f700e78dd46eb61, 0x9ca265da42fd2467, 0xc40cbe15f9cc7505
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x5fd4769f73b56671, 0x470e2f19325d7551, 0xbec93239f1a3b180, 0x2ad0404767ae3607
        .quad   0x1756640d7e968719, 0xcc1bd7b676eeaeed, 0x0be4217e066790a0, 0xa9e3f9ec30a0332e
        .quad   0x18ef44ece9a1c050, 0x2a1bd3d7216f9f10, 0xcae23c92c84b9f11, 0x2068c6df9b933a4a
        .quad   0xaf23e54196791358, 0x1af07b1a0f955784, 0x6b58b750cbd0dc73, 0x6c8e6e26306d0e17
        .quad   0xed5d6686e17601fa, 0xa4b3609d55bf22a0, 0xf6c7f25f80eb0517, 0x99949a2db515489f
        .quad   0x619366686d1f2a20, 0x58c9cc9c93a51086, 0x9a18c6c8972305f0, 0x7594dd3a2a8e34eb
        .quad   0xad1a80f8a8416125, 0x0aa5f1b0f42a9077, 0x3c9f9b13a8993de8, 0xa40a88954a345d48
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x0e57aa60d5fa779c, 0x95e2f1e92f6958aa, 0xc29d557cfc391216, 0x79e0b4882d187f85
        .quad   0x4b941ee62ddfd065, 0x8f93e5dc441f1f88, 0x4212dc6f76883f1b, 0x6b7b71da01b169f6
        .quad   0x578e156efad7d967, 0x05ab8efd9edcd2ed, 0x808b8b4df73e1fab, 0x8d0a603d272bf4a5
        .quad   0x6f3a734ed5e556e3, 0x7b786134be13db03, 0x154cb33004aee007, 0x39925dc6c6170ece
        .quad   0x339f3f828a71dd92, 0x54d8f92aa2505c95, 0xc74a83b3078ded3c, 0x9f64785124eb8089
        .quad   0xe302bec812b8f3d9, 0xf762510b68d1ac5e, 0x681c5c8856499607, 0x4c80ce67bf132d9b
        .quad   0xdcd6d3c4b3e8efaf, 0x9dd10536a94f612e, 0xebdf8f31cbc17c05, 0xe293c05bdfba6bc6
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xb59e16c87cadadb7, 0x864458e098a11851, 0xc6ab33b545527544, 0xf28407379fc9a9e3
        .quad   0x87db2d4f31bae9d5, 0x325cd12ce05db7ff, 0x11d129979cf306cc, 0x8066a3c61e7edb2a
        .quad   0xda492f8aaaca7c94, 0x97dfa8fb4863ce70, 0xde21a8bcb2d00727, 0x2b94e2778b954cfd
        .quad   0x493b6a6409f79a88, 0x675e1c7a4831dfe0, 0xe88c0be5176f10dd, 0x11c26fdb8e5344e6
        .quad   0x80701b1614420ed9, 0x270594c525fd27c3, 0x887ed2fbe1f5b9fc, 0xf31713faaf15abb7
        .quad   0xcd15431672b9a08c, 0x24452b1d71332a51, 0x5e911048151caf5d, 0x9b26fb6d51f6532b
        .quad   0x48ff0be66b4485a2, 0x26f341d61c16648a, 0x8e9607bcd44317c1, 0x75b65febd7195d2e
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x3d3ef677b98b0e83, 0x81b05ee0947d0d18, 0xd609a626269917a1, 0x134cc4b02d0a74bf
        .quad   0x74d3671a8d8c5a72, 0xcab043033856ccc4, 0x7026111615caa7a4, 0x0a36febb6e34d65c
        .quad   0x71ae4345899fdbc8, 0x32c5afc10f78ad3a, 0x95baa42bce25dfb1, 0xb1c6330a33c9495a
        .quad   0x9d3eaa7bf78c17c0, 0x348d5fd07c21710f, 0x7935e9540980aac9, 0x78b552cba0788c58
        .quad   0x1e0d023d9ebab4f5, 0x451c0d743b7effbc, 0x2f9d36bf4be9d0fa, 0x3f27c02730d03edc
        .quad   0x3b7d572920584e84, 0xa00043a357e961f8, 0x61acf26712d42e3b, 0x5e19f3a12501b32d
        .quad   0x00da55ed4ebfd383, 0xc6c453adde0561ea, 0x841a695dba74c073, 0x480fdab18c1b2ddf
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xe703b8fb734424e4, 0x9ef60ff59aeb4157, 0xe924e36f987a9a62, 0x4aca2bb024146388
        .quad   0x3c2b1180a31d0124, 0x036c0fcfcf33fe16, 0xcf74bb308b85bf1b, 0x3a8b5bf9b79b8e44
        .quad   0xbba069a9070630fd, 0x674a727f5f0f7bc5, 0x749466fb7d32be1d, 0xbd65dcbe50351863
        .quad   0x0ab89fd3c3a00a9e, 0xf6f3e5373c073afa, 0xddb317b798fde43a, 0x8cd819b50fd64401
        .quad   0x0c4b480eab651444, 0x7767a302cdcf83d4, 0xc39c16a3205a0da8, 0x8202cd69a7228c9b
        .quad   0x4cb0e6a4bc01f4ee, 0xfa4fdb0816a8f830, 0x65275606a07eb35d, 0xba98da18ae8890ff
        .quad   0x84c410e027c1497c, 0x5ebe3fb8b99a546f, 0x9885ace3803ef7f2, 0x9f842939f034076c
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x94cd07a20f24c007, 0x84009781dc80e010, 0xdee65644f798d4e9, 0x69b30bf4987e6dcd
        .quad   0xe427a59fd5b1fa4c, 0x96521b332cd94868, 0xf5eebfc72873c116, 0x737b152618dc34be
        .quad   0x873dd98b02729aff, 0x83ec13e921649775, 0x65727a495699bf18, 0xd122f082e60145ff
        .quad   0x009dd8286518336c, 0x843f2646aa631525, 0x509e74a78f879a60, 0x4b802519947dd50f
        .quad   0xd3818a9a4a89eaaf, 0xa805267229fd416c, 0x25f0895cda8be91c, 0xc5fe8aee115cf5de
        .quad   0x30d028c5d3c0b381, 0x44c16bcbaf0b9583, 0x004a1204d1c85524, 0xd40640f7c526460b
        .quad   0xc57c1b48ffe0c595, 0x9c316e403673b3e7, 0x1f87963b22c3f6e4, 0x2cea31e534e28011
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xcceb987b25fb4a77, 0x4287772c29a2de9b, 0xdcb3ae19e2af3757, 0x2ef5fd4baa418ed5
        .quad   0xf2e4a23c9c377ddd, 0x312f16d9ae857454, 0x9b6c0a506fc13ded, 0xf279d578059c5b3e
        .quad   0x8666aa5e44e9c59a, 0xbf7234e32244d199, 0xdfaff954ebf9bec7, 0x4c8a6c0047a2c473
        .quad   0xc489be6d0b603b72, 0x5dd13c781044c44e, 0x3744a74113391850, 0x946226b472b38eb5
        .quad   0xaf50b7a1def6589d, 0xf13b6431782c3a8e, 0x38b786848b4c5ec3, 0xb5b04062636579e7
        .quad   0x17f81da5f4798350, 0x563bd73862105ecd, 0x49667d54392da739, 0x01b9e90fe2bd5d77
        .quad   0x77bf361e89f9c3ae, 0xd2952c8f120d92b7, 0x87e603300188a456, 0xa5f63bbaf687aeb4
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xe0bef3f51fbec709, 0x503c7d9062e8d32e, 0xb7ca28969b2e5356, 0xabf41b46c5a7e232
        .quad   0x36bea547bb413492, 0x063b5db5640f19c1, 0x91c757d3298e9a00, 0x74df1fa934fd9c81
        .quad   0x0a50830dd088d876, 0x1b212ca8c85ee0c3, 0xbefac412396a149c, 0x1218b64ae65345ce
        .quad   0xb782b4f4b092d795, 0xda1e1d36aa52933c, 0xca3d82126a8587f5, 0x32534e1d08db3d51
        .quad   0xcc0d7ab47ae39570, 0x1eedd5958f4eeb6a, 0xcc2e87ec2effad4e, 0xde41e6f86d00cf33
        .quad   0x0d40e2d8acd6b686, 0x90ed6fde8dc9398a, 0x22b8e8e61048a765, 0x2b2cfe83cbd23148
        .quad   0x898eb8a0bdb571a7, 0x4702c8ac6b0e8144, 0x84888636fa66a0e6, 0xd913426b15df795f
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x295d08a214750347, 0x30ff412ba22d1d3f, 0xde43a30f3d7bbfbe, 0xad42642da8a72eb0
        .quad   0x7c2d7e7dcb7f58db, 0x95f8d290aedec18e, 0x7730ba597ca89f78, 0x19ea03b60fe5014f
        .quad   0xfd9c9064ccfc3512, 0xab81677d324ad861, 0x257a62a2708ec70a, 0x7da71fd48443a44e
        .quad   0x289a77e4b0dd3dbb, 0xb5b51c2ecc4a602f, 0x6218ebed996caee8, 0xf2950a45c0e22149
        .quad   0x93e3028b1760334a, 0x1dd12a707e4cdc75, 0x96c792f69cd3e7e5, 0x5f07f0df07e3f098
        .quad   0x426deca24f69abc3, 0x8a433146b3c37a63, 0x5d9f513ca690e792, 0x35bbfbbfe295c62d
        .quad   0x6e79738f0df1d38c, 0x83abb5d64829efac, 0x2834870ea81437eb, 0x7021c9a444fc9cfa
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xc68f4480eb1cc2b0, 0xc3f4d022da53e4b6, 0x7d7890cfe98e5cdd, 0xbb56feb728971ad3
        .quad   0x519a1a8dfc2bb107, 0x12bf64d4e9c1c5d9, 0x7fb0a469a5e55fbc, 0x7bd47abc35f5601c
        .quad   0xdfb3694533845b1a, 0xa159d44dc1b11816, 0xe2b256654626e5fd, 0xaf894bc3ce77cc98
        .quad   0xd3162c05da087944, 0x9ed8854293eb2def, 0x7a1658aec8806cdb, 0xd1f6af6289b4730c
        .quad   0x11367fbe7dd3500a, 0x420ed3a5f57185df, 0xe231737b27b6fd8c, 0x1fe98c1461553a84
        .quad   0xc58919193fac4c2c, 0xb46fd53fa6cc88cc, 0x2aaea40da4b7c42e, 0xf21db3365c02f852
        .quad   0x18de82297a0dc77f, 0x5b29952d9ab08221, 0x288e412219b9ac68, 0x1250d616cf29ad84
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x9ac551cb35c046ee, 0xdf71e16deb304ebb, 0xaac4ad3875e2880b, 0xd42d025c48cdcc95
        .quad   0x2973286c4d9c1878, 0x8903848a58fc55e9, 0xb0b56798159d3ead, 0xf9564b7a1d759163
        .quad   0x5d62c4007287809a, 0xa790b4aa2a4b3fef, 0x8443e425cd5e4474, 0xec903298aaac8086
        .quad   0x6f22529c9c8f06ea, 0x44237e51bf376041, 0x36213745dafc9d01, 0x1564d7dbd6363323
        .quad   0x49d9b8b4b1c5abdd, 0xbc5949250f815597, 0x397195cc052ce113, 0xe687519ce652e348
        .quad   0x0476fedca1e70cd2, 0xbc6f6b733fcc4495, 0xad3be948651a178a, 0x85de5fee292d6052
        .quad   0x4525b093b3a62df7, 0x44b5dd60241e7ef9, 0xbe35dc4844878e0f, 0xcba641eba2d89289
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x9dd9460a11e27e3f, 0x48bbb2390a1c14ae, 0x91f4fdfd1311c9cd, 0x48ce9eb9ae4718b5
        .quad   0x8cdd7c53f96f75cb, 0xab2bd30499526db1, 0xf68c29b04ec57936, 0xd52858202cc1d2a8
        .quad   0x8ef9e504d10b177c, 0xae147225286d9228, 0x11541e0a1cd2052d, 0x1ee3d4a38f20c2b6
        .quad   0x8a4ffd56248e5afc, 0xe65abe025b9d33cd, 0x423c97a5433d030e, 0x9fe9b2dcdb02ab6c
        .quad   0xdd73027303741b44, 0xd8a252cc008bbc8c, 0xa71a31e6535c0df5, 0x4ef43d579cd3aeef
        .quad   0x06d95b99177ea72b, 0xcf08fd265d8dbb1f, 0x29658b5a5ed865bc, 0x03ae5c8cfe90fa8a
        .quad   0xc06d9f63bd6c7532, 0xe476c489707a29a3, 0xd766c684f39d5f99, 0x0d22302274ef7047
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xbbca658f1c4cc349, 0x8fb8ba72c635508e, 0x78c4dea3fa67b39f, 0x19cb7e9c70e029dc
        .quad   0x640b7aa8dcdc8ea9, 0x167e1d801c29d7ef, 0x41f027396470753d, 0x8fe36d0d7e419f73
        .quad   0x20ca1e2c7e47dadd, 0x91761cafab860246, 0xa952a12e15a5d3a1, 0xbab8ee1abcaf6ac4
        .quad   0x0474accdcfb57a48, 0xcc2e81cb4a590dfd, 0xc5055bbc9dd77f8a, 0x0e14310b93af1e91
        .quad   0x75868dc4ac55dd70, 0xd1c78444bdb55fe2, 0x0a9e7c6284231835, 0xe91d7755322dd367
        .quad   0x9041d5203d00457e, 0xe9acf8968b15e60b, 0xe59512e9362795b0, 0x71289ecfbef61f11
        .quad   0x0eb3009dcbdc1029, 0x665a69a2d12e3d59, 0xfcb35781d634e9e6, 0xf255f972764a18b7
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x3000a9d23950a9d4, 0x6f67559e5e514fb8, 0x3d6bd1d434033516, 0x8ffd1eb67cb5f9d5
        .quad   0x7f2e3171ba7d2373, 0x7aec98fdc225049a, 0xce0f278ac472e5fe, 0x8a793479b8f64929
        .quad   0xab5b33565ec1b890, 0x0a42d1ee7f573c6b, 0x45ccddff3eeb4c0b, 0x3915be62ac707ffd
        .quad   0x0ed3c7b6ba54c7f9, 0x38e45ed1a0a1e741, 0x34a831f76b57c376, 0xe3c1ec547224d5d7
        .quad   0x592a59b570a1ae81, 0x7f4ebde35f05e810, 0x756eea72e8050c26, 0x509ca0b46383478a
        .quad   0x649bad1546ca69ac, 0x466e230789171854, 0xe8f029e9dbf45dc5, 0xcaacc99548cc8ae9
        .quad   0xb0d2a3307a007677, 0xaf22e49baeb06351, 0x3d289a1263416056, 0x285fb312dc9190e0
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x6984ac618a978977, 0x1e2fe1fbaff7bc63, 0x598b5b080935d040, 0x1914edfff13103c7
        .quad   0x1f4fccb3783c28ff, 0x2b4d64d88a13d3c8, 0x42432ceb7782779c, 0xe12e79753011df2f
        .quad   0x87674902888acc66, 0xf08a440947ca80cb, 0x86259978317183b5, 0xbe3ffd24cf3424fd
        .quad   0xbd5b01133912f880, 0xad1899160f642cab, 0x082e33b7815aa938, 0x9df82f55a327accc
        .quad   0x636cc0675f1c4877, 0xbdddac5ee8b4dcc8, 0x16b1dec9c220b830, 0x701a0ef3852197f3
        .quad   0x12d51e6d05a049ae, 0xa3ec8b4cdf213e1d, 0xafd475581fa59c24, 0x918ca2c47341efe4
        .quad   0x3455de97294c89a8, 0x35f4f35ed87ec845, 0x9f4f1b728e20ab7c, 0x3c037cd2e7f7c118
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x0f0009a6b55748bb, 0xc8e1ddb382abfaf5, 0x8add66d35b74c44a, 0x38d6b6be5d9e8d61
        .quad   0x1bdcc64b69312c95, 0x82c1eb99beb913a9, 0x187a60ccb7ac1b51, 0x6c441dca3cca999e
        .quad   0xcc9248a65d240ddc, 0xead81b221a926304, 0x12902c5ec78f9ff1, 0xc85667b5c21736f7
        .quad   0x139533e8b1a610d9, 0x4de8f22dcf6723d8, 0xc2b69637ed279153, 0xd60f2a229c13622e
        .quad   0x5bdcdbe62f231a4a, 0xb1f85ae95d6e2eb7, 0xba1d8d3d404cfe88, 0x151c61870ba060b3
        .quad   0x7453fb70ff6a56a1, 0x18386891c3453709, 0x8addaa73545e30de, 0xafa1708de638edb7
        .quad   0xf3275b75f14cffcb, 0x80c2e50380bb339d, 0xe419fccd676a532f, 0x13dfdff7027b75ff
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xf8fdab9ecc9c8b07, 0xbda907127e3bf9df, 0xd5e8cb505fc67d61, 0x06370c66c8424bd5
        .quad   0x9103396820de765e, 0x12eb90fac6152c58, 0x6581c3573040df46, 0x3db9f722b29899c7
        .quad   0x4e8cb1fa76eeea77, 0xd281d8678fc261b8, 0x9d94c60d439b8d79, 0x07714ac0b13ef608
        .quad   0x1ffc1e1f162eff41, 0x5fed78ce2ee7a561, 0xd25bb5bcf02e22c2, 0xfbc5e58c8994ba8c
        .quad   0xe999b2cb76b719c3, 0x48d6685d92bade02, 0xad5a361bfb964859, 0xf03e363f635657f6
        .quad   0xdf150bf23c59a10f, 0xc77e3adb80b47a73, 0xf6fa69f547ecd804, 0xf0fad1576b467fba
        .quad   0xc87aacaf37b2b30b, 0x19a4669954bb2bed, 0x4160061e141799cf, 0x6f2b0f20337ea0fe
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x21eb1b1417085559, 0x8ed2bde18c0ea8cc, 0x4bd758289a4ba99e, 0xca71d6674818b1b4
        .quad   0x5b83f5cf2bfcc011, 0x226e9556133fb46b, 0x487a7671a33be7f2, 0x95d39f04b7829dbe
        .quad   0x9153e76b9d92e8d1, 0x868d993260726fd5, 0xfe8914e843b5a8b0, 0x609194c472c5b03b
        .quad   0x4472650b9d7aad06, 0x70da5e6f1277e166, 0x03245963f3c46f8c, 0x7628c4a2cd98f0dd
        .quad   0x1e6d13de2f3c0f32, 0x9fcf1945ec7db208, 0xdea20c53bf912b3b, 0x1f959cfbbbfcfeea
        .quad   0x19f81e6d27ca43b8, 0xfce869ab5f35eeee, 0x759e8f001f16baab, 0x7501906e49838a44
        .quad   0xbb6e53f95eac7afd, 0x175ba0dccdf0fb38, 0x9f5b43a9f3754728, 0x226dc0a0be6fd6a3
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x0442234d0ef7c8dc, 0x029affa00330af54, 0x145e881f318cbdab, 0xd2b0800801409707
        .quad   0xfb805fb2ab1b13e1, 0x474a6845da4a9970, 0xd1c49decd7294989, 0xe9a6199995bc4383
        .quad   0xf5ba35bf08df34af, 0xa372b30cd5628f96, 0xf112faa770dd1251, 0x2c42441838f3920a
        .quad   0x6711451928b4787e, 0x2355c8620982ce01, 0xe890288beb5ba3e9, 0x4ac45df1d687cbd9
        .quad   0xc297ca5bc2a34bf5, 0x4dfa14d0ad9daae5, 0x18e0c5ef9a5461c4, 0xbd098209c6c7b7c8
        .quad   0x9bb1bba322248414, 0x42b30eb9a6f97624, 0xd1b09678ad6aa7e2, 0xd4f9d9067c3b14c9
        .quad   0x5023142b023c5205, 0xe7fd13716102d722, 0x171633b637d773eb, 0x2b2479bce47c9bb0
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x46c947c85a3b3ca5, 0xe6c153a102bad068, 0x637b24a1f14a259b, 0xb39d5198d8d28a76
        .quad   0xe2d9cc90c2843b20, 0xdd2a971e479a47ff, 0x145ba6d2a728a095, 0x604e2bfe843102f7
        .quad   0xad9117fe9bf1fbe6, 0xeef137afeb5bde17, 0xe33c00a171990df9, 0x3337ba98442121e1
        .quad   0xa497ff65266bf466, 0x169f85061222739c, 0xe95d5585cd7f2364, 0x62b0775204253c3c
        .quad   0xff570c87e766507d, 0x08e7bb149a67afdc, 0x4ea64855ac1dc4f2, 0x5be80dfb75d3746d
        .quad   0x8440a74afea7dc35, 0x02c748948d011897, 0xba2a42c3218a4470, 0xf89ce9e6e5941bc8
        .quad   0x62e1ec10ff6f7cb3, 0x71ce66848a8244ea, 0x7a7b6327b73a0c80, 0xc7e08800acd3ca0a
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xfaebc1b4cf8db951, 0xa5428656e4a9e196, 0xc964d05ad8e63662, 0x5e7748c07f1efb61
        .quad   0x1f2d07fe71e1b96c, 0xe5aa9c5dd8a3def9, 0x939624a5ac26750f, 0xe0402d17308bb037
        .quad   0x60188f4e0b704b77, 0xf1394b9a3cc03c7d, 0xee36f33ac7e6cd4b, 0xc66b18b4dc82872c
        .quad   0x87a1fefabb815092, 0xd95a035ef61ff416, 0x3dcae39ab4ecfa5f, 0x2fcdf471117ca120
        .quad   0x33dc6ce5772ac68b, 0xb99027bae7caaa36, 0x9be494dfcab36164, 0x0c0639bcc17d1b35
        .quad   0x1f517575c19142da, 0xf519029a93f6df92, 0xe9b8de6bde548cfa, 0x7905513025579f0a
        .quad   0xb4271c707639f50e, 0x2bbf695c40564f7c, 0xe87745448cb21d64, 0xcba73d03b849aa05
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x8a24a3251b5513ef, 0x7cb254b61034aedc, 0xbe4d7d891c87a672, 0x1ce06e15c2e327ab
        .quad   0x09d1ba94a1e9e6e3, 0xa28ff017402dec56, 0x9b94827a9782f49a, 0x56b22d21ad9a7781
        .quad   0x0df64957b87d8c8f, 0x6a533758254b0fcb, 0xe02a7f259e3450e6, 0x10c160092bccc897
        .quad   0x3390f2e982731342, 0x2d751693f06ff437, 0x026aae74e772de4d, 0x45fefef7c1ffb0c9
        .quad   0xae84d9431786fd53, 0x669cb7c659975f6f, 0x137967b60d3eea14, 0x7e22cb87c755092e
        .quad   0x8f3c06c8e73c18fe, 0xefb64f0d59eb3606, 0x905958caed002c3a, 0x8a787e5b83dd584e
        .quad   0xb3cc511604890c7c, 0x66d21578c0b57a32, 0x05c67bfd6db6323b, 0xb86407e324f39045
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xb86428b9b1a941e8, 0x21f1119abaceffb4, 0x2d7adeb2e6cb0538, 0x5b4cfb38f2a23987
        .quad   0x4620fd26fb603efd, 0x29769b04d8f7a9d7, 0x566be279029ad990, 0x1b418e5d24508fce
        .quad   0x8214cb9eb974c587, 0xeaf0083abfe05666, 0x5e4b8994affd05dc, 0x951ab292dfe20b7e
        .quad   0xda1ddf9d51bff3bd, 0xec24d46565dd2f53, 0xf8b4f637ceb97144, 0x79194a1cfe087491
        .quad   0xf15c220ccd326e9f, 0x92281df182e379de, 0x43ca748814c7e046, 0xe61c199921a671d4
        .quad   0xab537a5863e9c664, 0x879af649209b6317, 0x88dfd1cb11a8b84d, 0xac618e6a2a65ea70
        .quad   0x0be728c955259088, 0xa1e98d869ba21dde, 0x3c57ed5d4ef21fd0, 0x4ec21bfafb491450
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xe66ce0ccb7cf8a6c, 0x75f1be34f178585d, 0x6e56a4206d29b5b7, 0x188e8906737280ca
        .quad   0xa2a370c9406530be, 0x592d0cda247c1f8d, 0x2e1840f768c73cb6, 0x2071a678b499f16b
        .quad   0x2ab4cb603533b7f2, 0x5759f93168b3f41f, 0x89542dfdf634449d, 0x62b889d73465ab74
        .quad   0x3a7a3b1eed2f2c26, 0x44df4690165cd65a, 0xde5a85da07d6e708, 0xcbd67cf890ce7f8b
        .quad   0xd5b829b68b6b460a, 0x9767e95155bc8082, 0xb093f1e312ec2778, 0x424892c9b2f8d200
        .quad   0x5de851f920720f5c, 0xd1e7375d6011d2b5, 0x39b2c7e4d6d20afe, 0x3f7deb4fa6ed00a6
        .quad   0xc256501ff1a7d6ae, 0x42b18a7417ed7833, 0xc9e6fa5422e543be, 0xa71fdc9351a0937e
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xc50b89c7976bd579, 0x478ce98209628144, 0xd289c863ebecba83, 0xa54dfc7f8ca782a3
        .quad   0xc9c41d4a28db2673, 0x0496a00911c55fb6, 0x77cfcbba1352efc2, 0x9faf3bfb5e00c41d
        .quad   0x2a188c63a007ec8f, 0xc028b7a52b324e63, 0xbc02aded1734f084, 0xc3e69f19f3f4e74e
        .quad   0x4567ea5767536fbf, 0x97ccae0c0cac7d18, 0x93bbc826864a18af, 0xf6b947525b15a001
        .quad   0x55fd8bbb3de36336, 0xc38246b063017348, 0x2defd4882e43bb30, 0x7fee09c3d5e8c728
        .quad   0xd4a260512c542955, 0xfd16490a6857778a, 0xd73a9a424a01028a, 0x0c64bf4f829c7d01
        .quad   0x8979b5a72c54303e, 0x86db5dd4f8ffa398, 0x81f8a4b7a8cadf18, 0xaa4e64fe693d4379
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x4133fc966d7ec59c, 0xc348f447c26f5218, 0xcebcfbcb6838e8af, 0x9e62ae65e52f8527
        .quad   0x9578094c17e4e422, 0xb7b73653642da277, 0xb3605c001c8ad790, 0x71df722541f47f3b
        .quad   0xc24cc5eb92e22825, 0x1335530ec43f6632, 0xc4f180279b1d9617, 0x2b17f4dbc7304006
        .quad   0x13594fc39df381a6, 0xba18291c8abe2420, 0xdf6986d9742d1ea8, 0x3b66168027299131
        .quad   0x0432a06963ef9393, 0xbafc56ee05c1b190, 0x2fd75b949202232d, 0xa92e41dfd6679a1d
        .quad   0xc795b6416e1fbfb2, 0x1b25017dc73bd01d, 0x460e5a099192d199, 0xcbec7361b3659cce
        .quad   0xd9695c1270fec7bb, 0xc1c04c6b3ea19b98, 0xe5cc48a324e3be38, 0xa5fca612805fa4a9
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x1a2b3ba0920e253f, 0xc18648b9fa801aa7, 0xf38e33e7c985bae8, 0x1de16ef74d2cd787
        .quad   0xff35d7ad9cb686bf, 0x80e61078e20de32b, 0xe11490c1567911cf, 0xb399e7147699f868
        .quad   0xd28f26f6c28bf254, 0xef502188beaeaff9, 0xb344c5519b4643a1, 0x41c3062af2b63b79
        .quad   0xdc5f98b7703ea9d4, 0x4c66a199dbd8c012, 0x2214b7050e663110, 0xc4f364e66276cc51
        .quad   0x2d03e7a30247c78f, 0xb8f1ea0ebaa86383, 0xf46073c22d761a9a, 0x63906a770651c68b
        .quad   0x4eae80e69bebc13b, 0x862cd63b25107f78, 0x52167edbdf47b1b0, 0xe866baa422ed15a1
        .quad   0xfbbe855a2619cf93, 0x46da709323d394b9, 0x8c6b204c4ac01649, 0x0ef94ef1e4059c2c
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x2523d953cfda653f, 0x26167d694fdb88a1, 0x819c8ff03e1720c4, 0xaccbe0b70d80a1ee
        .quad   0xd3c56efe6e03b40b, 0x303af5a95d729e35, 0xd944238e5dcc4154, 0x2dbca4375f2f1295
        .quad   0x8e2bafb868c32089, 0x5af75bc5e62a4c8b, 0xdc2d4c26b428eec4, 0xb57e3d25d9694758
        .quad   0x2b69d4ebfaa16d34, 0xda9edd839b6119fe, 0x4fee5777c4adc21d, 0x23e20494041db16d
        .quad   0x0031caecf49bba27, 0xefe8866236ee6df0, 0x12a838bd5971e93f, 0xca19b757d2aa9da8
        .quad   0xeec60062066f89a8, 0x9da1986a7b0e2a70, 0xc26470ebc20f27f1, 0xe1e532f44c9da03e
        .quad   0xaebb2117cc8349b3, 0xe66b3f19d19f9a93, 0xfb1765f842cf7678, 0x4cfc4f6ed3d0e764
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x7586ba44f7b14355, 0x2462e01819b9a6f0, 0x2e097b1115eeb282, 0xdff2370fb474fc4b
        .quad   0x0378bcad2d877b47, 0x41fc279f8d7d7290, 0x5d53f2796c6ee371, 0xb3979edac65d8be6
        .quad   0x3a273d15cd426c66, 0x5c3b6b9884833f39, 0x4d19c7a4005c69a0, 0xfa0d44549f11b859
        .quad   0xbda91b78629afdd4, 0xb26339dcbce432fd, 0xa6056128b52a20a8, 0x8cf19f57416bea49
        .quad   0x007897eb168a8c23, 0x9084b0049e9a8ca5, 0x51ad62fe3602b159, 0xf4ca6043f6a3d1e1
        .quad   0x78733ed519fb9e98, 0x9fdf2feafce3bc3e, 0x6ba69555d14cb849, 0x8b837ceca8081c31
        .quad   0xd27f11272ae395a4, 0x6d94982a62ff1067, 0x6e049208a1f994b1, 0x43d0424393195520
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xdb126c1a84d5005a, 0x4030ecfbb57ced2c, 0x850de1668f3859b3, 0xfe507f0caba3cf21
        .quad   0xee43f3ffdab93155, 0x093d526f16f35839, 0xe78a496254d1826b, 0xe64b4602b35ebc07
        .quad   0xce326f1ce98d70ab, 0xc55be3bffd594b9d, 0xd1cf20c854880383, 0x8b998311687c7344
        .quad   0x23b9dca2f75dadf6, 0x5497ef9c996f65d1, 0x00da42be9056d9b6, 0x7fc1bbed300d6806
        .quad   0x71aca60f502f247c, 0x31ff35310472ab39, 0xa90ef5e7191d0a03, 0xcb747f090980388b
        .quad   0xe78cec70b93a8952, 0x8bd269efaf88b3b6, 0xf14359dd1fe671eb, 0x46defe39ffc8c114
        .quad   0x54d5785281edb3d9, 0xc8639a7679e34c83, 0xffe033cff6720e30, 0x36ea76190b02a67d
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x26fd94fcd00e09a7, 0xdf405b46b08d9e70, 0xeb9cd4889b942d8a, 0x4fdf4aaa6ab388af
        .quad   0x87772d41e944e206, 0x43521dd7faedbfdb, 0x7203caf5ab0f8374, 0x06313eaae9c01300
        .quad   0x81ede572605c43d5, 0xdde961ae48a82a82, 0x3a851a3429ae2a62, 0xea0d510e49b5d729
        .quad   0x1cea64385a85ae21, 0x17ab3fafcc71eaac, 0x455bf24589fbf012, 0xfe503c1625b138fc
        .quad   0x6ed66900d875da87, 0x060e0f405c01f660, 0xf8bed73470573c83, 0xaf2f29e3a08e3baa
        .quad   0x90935b23c77c889a, 0x9e47a121930bc749, 0xfc7c861a57e6e4d5, 0x4f66f3dff5108e9a
        .quad   0xd7f2969402f802bc, 0xf8a61d9d3ce558f4, 0x12fc8bcfac074466, 0x1ec204d971bc896e
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x4233eb189068fb46, 0x75582e26b8b304cc, 0x8a8a9a9a53e7f237, 0x3d75dc8d584bc16e
        .quad   0x11b9b7eda530c230, 0x3438b32d7d4b7dcd, 0x2689217ee9638661, 0x89d24c6468a0a02d
        .quad   0xe001606f57f13bd9, 0x708c01dbfe784e98, 0x8332bafa807b0cdc, 0xacb7b9e80f7fdf8f
        .quad   0x4e828a29788a946e, 0x43b2da02c7f85975, 0x8c70e13266cf3f8a, 0x36fd8b7f7effd5b0
        .quad   0xe7a82ed159524d83, 0xf78be008edb5632a, 0x28f86f9573c6a232, 0xfa201879967de7b7
        .quad   0x05887a721efea56d, 0xae8c6f65c79d92bc, 0x38cee73061e61810, 0x793507bdbdba90fb
        .quad   0x1da48c0103df3344, 0x6c5b68cd398e7786, 0xa13688d30e864dcd, 0xdc96c07e4b5a836d
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x656f1a05b8f2f82b, 0xc290e3316cf55665, 0x247bcfb5ff6c13c1, 0xad232e38fc2ce096
        .quad   0x6b1020dce5f497b3, 0x497a90f663070040, 0x3eb4df09d16c4b54, 0x70b915f5b26fce7f
        .quad   0x957444d89355af21, 0xeb3b0bd093ad662c, 0x05aa597ce50c92d1, 0xd247a3a8070c99f6
        .quad   0x9ee7c9a21de9b7df, 0xdaf209bb8140a1be, 0x39d3d365b84f274c, 0x48246284bd6a34cb
        .quad   0x116da5dfd3b6389c, 0x15bf793993996c2c, 0x0dcc517cbf11ee52, 0x3a176c0f1547804a
        .quad   0x5605c2d53ae8da20, 0xf9e8a2ca36499152, 0x2bd5c29214dff31b, 0x3b83562271aa5a23
        .quad   0x0161163cfb8b1f45, 0x776a2fe0e23dbf01, 0x3f7cc1a1160184c8, 0xee9cdc8aff6b1a25
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x2a3b06d9ba05b512, 0x448fd5ff826c1147, 0xf02ab818719bb5d2, 0xa5bd5fc1e568c794
        .quad   0x0ef4375ed9b573e4, 0xb6856b5a63509435, 0x2e41c67709c2d61d, 0x6fe4e823ee405145
        .quad   0x9806e8bdcf3dcb7a, 0x648c7eb70d7afe31, 0x9e2eafde46250d54, 0x8a825e4a2db7a529
        .quad   0x650bbefc4564b954, 0x97b4b9cae9e4eca8, 0xe9f61da008267310, 0xf2bc2ba24fc3c94c
        .quad   0x7d6a592a2b56f248, 0xc483ccd63dc0c99f, 0x6ae194caf55c741f, 0xa75a3254902568ba
        .quad   0xadbf6ac2d4a5da60, 0xc6811919168bfc2c, 0x62c383a5ad71f6d1, 0xc42df08466572c1a
        .quad   0x2941b5443f3a099e, 0xd6fc6bf989405136, 0xce66034eb57cba6a, 0x74113898a7a7a63c
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x3e93e924cec0aeea, 0xffe0b6c286a778ee, 0xced0690fbad4e9d8, 0x5013b5f8a10d07d0
        .quad   0x2b337575bb29f92d, 0x3a9c88748885c3f1, 0x5a3004f30bac21e2, 0x5c11f085cee8df3d
        .quad   0x7426dc7b2cba9d31, 0x0587d6eed4694612, 0xbcbc13721d7d3985, 0x0c69f24f17c753da
        .quad   0x91c04ff01467d808, 0x1240b8a3065fb8e9, 0xbe01889e463789db, 0x7d394445c3c3eaea
        .quad   0xd80b6d4043daea86, 0x2d5102138a886b33, 0x2c3a0fa77801f2b2, 0x5fa07ae5db94c18d
        .quad   0x19808b1bffe85c75, 0xb8300eb42c9c056b, 0x05a0a974610db212, 0x5dba5785d92c78fb
        .quad   0xfc37e9305489f94a, 0xd50af9ebc4308f96, 0xde92a2fc163fbb8f, 0x37b48e3dc354ff0e
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x2349506fee5c2f1d, 0x2415ca8e66c983e7, 0x08bb646a85c900d0, 0x4df29db3fd482bd7
        .quad   0x2f7471b8ecf3ad65, 0xcc80dbe513d05882, 0x80cf1dfebce9c653, 0x7a3b728999bffc2d
        .quad   0xf246cd652341e0f3, 0x7d126cea5d51c5da, 0xa6552108504db599, 0xef0323cb9c95e95f
        .quad   0x14b159b1c2daf867, 0xb215d1a3ee4f85de, 0x7ffc50d5a7775318, 0x51426a9c547bc855
        .quad   0x9ee6ff2685cb8b5c, 0x10df767831cf6c77, 0x60f14a6e2ce25d18, 0xde95cee93705cd4c
        .quad   0x398c20c53d5e8799, 0x8fb00673c9286e7a, 0x1f51315a6fb314ba, 0xb5ed0137ec9cc78d
        .quad   0x86cd6aef172321f8, 0x2d5f3612c81a7301, 0x134a40d6e7b6c798, 0x5bdd3f8c3e3cee92
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x586a46468661ce1c, 0x6165eee774106f83, 0x9631638181a6fed4, 0x5ee80f635dba2c52
        .quad   0x2fb895441a848dc5, 0x29a2eb4196771bc6, 0xedc125be2aa5c62c, 0x312fc5c226a2b4f7
        .quad   0x61a5c2c2d61b70d4, 0xe2f58102e391e4cb, 0x57fbdcce3928970a, 0x58f83043cff55db8
        .quad   0xec73ebcfff9e0f1d, 0x3aa82d9c107e3522, 0xf705726d5a47d64c, 0x3c9460a2917f2237
        .quad   0x1e66ef39b3b592e3, 0x570cbccd266d6788, 0xc8627e0a7eef0443, 0x11a912ac2cc1f605
        .quad   0x62a25a9d752f3af5, 0x9cb4d9b6bc1f6a8b, 0xd69a2bf36508da1f, 0x3a9f22ecf8f9be39
        .quad   0x05ac0531f26362e0, 0xa4027c6a8e799953, 0x8469b5c39c18b9c1, 0xd5a03868a61a8ee0
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xcf4f4a79b6c7737f, 0x9660f983c183e9c1, 0x6679717f1eeb703d, 0x77a17e5239c819e6
        .quad   0x2da346d1ecd26824, 0x8fea0e04d4ff87db, 0xc03ee51ef95fd9f5, 0xa19a8ac6cff0c4c7
        .quad   0xc767e42751ee8111, 0x5a2741f7500509e5, 0x3d580fe50f3e7cdd, 0xfdf9b6affc16e7cd
        .quad   0x87d3a4cfcd637efa, 0xc81cb637b12ef1d1, 0x8b4c891cec45f095, 0xe6dfe0c8a907aa74
        .quad   0xcd1d9529837b77e8, 0xc1d6b936c95534d4, 0x591137c7709c27f7, 0xae213ab2526e2571
        .quad   0xed1f5b50504c635d, 0x5e767d419a0a2b8f, 0xcdafd0ed3b9e10c7, 0x6b7e9b0337eed357
        .quad   0x935073e8abef6f90, 0xdc456b2b07638a5e, 0xd85cc9745087c90b, 0xdc67aaf8976ae3ba
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x5d14585b9d1b300b, 0x9257d7d5144bffdf, 0xcb1921a9a1cdbdac, 0x765f6074cfd383c0
        .quad   0x39b0ebce318fb789, 0x76daf498502d5b25, 0x384d7ab207b2e75c, 0xbf29e10db75e1491
        .quad   0xcedabc10079d48e0, 0xa9493a48669b2980, 0xf32be188e2c581f5, 0x6ac7ac24b7e5e00b
        .quad   0x395fe7c3e25451ef, 0xe809f64461b30766, 0x063145b1ca7e75d9, 0x5c9ad962bf3d7750
        .quad   0x45c04f5ffd1d20e6, 0x9314cff7e5822f3c, 0xfd0e2a3b99b8a919, 0xb5e29c28b5e88fb8
        .quad   0xb2ae015f3cddcc27, 0x35d2ac59625797f9, 0x5044fef357d3db02, 0x155932e5d527015e
        .quad   0x8461a227de28ae22, 0xd3b5cbe139a245e5, 0xcce9a1eeabddf9a7, 0x01f2e3eb0a2618cb
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x2e5d7b2b1e494320, 0x11d6731ebd8d00a3, 0x635d33237b2632b7, 0xef268a4064d561d3
        .quad   0x4de6451a15708c0f, 0xe1a406cc62bec51e, 0x296d0b2b53743cb8, 0x853e1695f2f28508
        .quad   0x1f5588550992e475, 0xa65b035ab87d74f3, 0x83e2ce63da0d4f78, 0x3a0931da1c51eeb4
        .quad   0xcc36bffc897b881d, 0x91327dee7e035d50, 0xdae82f977043bb89, 0x0bc38284f91eda63
        .quad   0x674501a92194e500, 0xbc9d949f8dd001a6, 0x1b311cfdaf3f5649, 0x45b532608e22f76f
        .quad   0xd0a769f36cecc733, 0xae504b948c2b367e, 0x8fd4f1d73ed2774b, 0x4c8c22bdc2bea54f
        .quad   0x27aa1cace4c67445, 0x9cbaf89ca6552e76, 0xd0868ba8f8535bc4, 0x09f4d31fa2c9eebb
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xa786932ec7b7dd44, 0x6d86c46a3fb98ee3, 0x3ee9085df3a6b4e0, 0xdadbd7ad9d2a2cbe
        .quad   0xe113e17209799339, 0x32c32bd273a8fb2f, 0xc51fce3d6d06f164, 0xea934ce1ead167e4
        .quad   0xc8cd3f04bbfb047e, 0x1884fea701fbacd5, 0x389f6f03f1f76654, 0x09e4c388691ea7ca
        .quad   0xbb63332dff38021e, 0xf89c8e2c66a36c2b, 0xc23ca362ab2093a1, 0x3f05e8dd4cd7589f
        .quad   0x42905e6d318388ca, 0x7f3e3d1461a2ef99, 0xc95b7e32d1002572, 0x7f7ec7d6ab00bc81
        .quad   0xdf8521ba518d732b, 0xafde192ce298700c, 0x15824803edd2580e, 0x54e838775cd21a49
        .quad   0x06e6d1d27ba3ba25, 0x48f7aa4022550bbf, 0xd31c1ebe8ec14a1c, 0xa63d7d1b3b6b6ca3
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x7d3553033f64b816, 0xae962466fef8e37a, 0x82bd0163258bc70c, 0x514b5e331271e08b
        .quad   0x0b896023352c12a8, 0xe0eafc5c18610f14, 0x20374351b07853f4, 0x535a6bedca493b39
        .quad   0xb1ab61d4b7e951d8, 0xf5511a29e8dd1b21, 0xba50efbd9f5d4089, 0x20ff2eacf2b4057c
        .quad   0xb2f806835e5fa634, 0x1ba04e922d07d69f, 0x82447369e899ebee, 0xb36bc6bd3c8b0521
        .quad   0xdbf912d3bb8daf5d, 0x2f8cadfeb93edb0f, 0x3015071d84ab75a0, 0x96b8f1eabe6b584b
        .quad   0xefe9e704432d7a56, 0xdf428947c8356881, 0xa654d017aa1671c0, 0x9e3c7fe748ddc6b4
        .quad   0xfa2297f7dacb8600, 0x868f670adaf8c2a4, 0x712cf788c482999b, 0xe5c791ff749056d6
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x2d332853cb6286f0, 0xa074f9c93ee4c567, 0x6ad30046a65a7764, 0x3a82c260f752b9b7
        .quad   0xb8515c653ca88411, 0x19f92a8f868d2186, 0xce97e5326266b89d, 0x2467ab9e99d68dcc
        .quad   0x3b2949850fbea52d, 0x4fbc9ac1dfc24098, 0x1d17145a67430b64, 0x7f6bd92d7513937d
        .quad   0xbe88a0b566e2ca08, 0xea08d3f50e034a24, 0x68e2981944828a19, 0x458eb7ce4b8cc718
        .quad   0x16597cb5f7150fdd, 0x88aa19c2988b44d2, 0x07c432f79eceadd6, 0x977694827d8c950e
        .quad   0x19bcd05777513d34, 0x24030802f6683444, 0x6c9e4e45a57a3f49, 0x1bcfaffa36e24d34
        .quad   0x1da7bc0d2ba4bb5b, 0xc6120b6755eacba2, 0x33af3fe05d529e61, 0xbdfb452878f3c684
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x5beef6bffe154e81, 0xc2004b52d6453a52, 0xd0cb32b75e0127fe, 0xa40ece2b71e4fc86
        .quad   0x1a53d4240adb7011, 0xa45d387d818c0485, 0xbedc95fc7dd7a12f, 0x760c1fd182e0c672
        .quad   0x39230eeff8776155, 0xf1461bfb8e86488e, 0x7c98aa1beacce13c, 0x812afe76c66d0b4a
        .quad   0x7c73a425d9a6176a, 0x869fd69ebf6a85ff, 0xe00ccda786c7e252, 0xa54ce100a715ea17
        .quad   0x3b858bf19bbea3d8, 0xfa3be80e0dcf7ff8, 0xbe0281460fe012bf, 0x9b43953e2db3a9c2
        .quad   0x44217c93559187ce, 0x2e66918d0968adbf, 0x742a80ff0893aeb2, 0x9345564edadb66a6
        .quad   0x229cca7186314938, 0x1d6d3561162cb7ae, 0x443996d3671ee781, 0xd36d521c0c0dc94b
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xf2011aace058f7e7, 0x032b8cfe087f0277, 0x4170e9d580337e83, 0xa7ffe089b2637ded
        .quad   0x9731f59c356d4d1f, 0x8c6611b6618d8275, 0xc96a08650c45b188, 0xc7fbf13e87b39720
        .quad   0x32ffe54fdfa21262, 0x53c6d81a91f398dd, 0xfe785db121642a06, 0x3e81bfe6a19fc37e
        .quad   0x309f5645a70cd378, 0x91855d8a094aa710, 0x04c1c52d2d32efd0, 0x1aa2a8ee4a9f86b0
        .quad   0x13fc429650477c36, 0x94701c72847f2cac, 0x380a0f268f7fbea4, 0xf58688d50e03a923
        .quad   0x144d3e7af07d71c7, 0x815b1b0769c2923d, 0x76a875ddfb6961f3, 0x98aa126ed0c781e8
        .quad   0x6ff2b707465f7b0b, 0x4ea050b7f882f0c1, 0x1ff880d1a042fbb8, 0x9a5204397419db99
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x3ee17e5de1848591, 0x702ed992e1d8399e, 0xcd92ded270f51112, 0xd8e4cbbf1f7fa390
        .quad   0x0f49b95411aedd6e, 0x1982e8b8b9af94f6, 0x1fa16952a8b9553a, 0x70be6daac17a77d7
        .quad   0x0539442e5f4747ec, 0x2ce62056cec5927e, 0xe5f9feaded3fadec, 0x4f99c51f47f30b85
        .quad   0x176ee6c938d40902, 0x6a0da4d70dbb35b2, 0x08c8b60b78b5b9f4, 0xe3b39c346cd140dd
        .quad   0xcd83ceaa7fbb31c8, 0x77c13d92b324f0e7, 0x0b4263f3a79ec420, 0x221ff7babed0d734
        .quad   0x4b1c3701cfc750e7, 0x1309627b9e9df5e8, 0x2bf2406977c1040d, 0x83758e57db9bc4ee
        .quad   0x23593968ce7b55d9, 0xa698dd1f56c0aa24, 0x1f9bab6d2e00985a, 0x1da7a033dd46bd4b
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x39a035d65550c71f, 0x16b445a8d0775497, 0xf978de2334be7bfa, 0x5c0ce49a44e63ba7
        .quad   0x011c3542c3334525, 0x16b80771eb359f47, 0x20a4171bdf3e7cdf, 0x7a2551b87daf4dfe
        .quad   0xa7e4e7cfa3c08646, 0x4570f010c9e0149c, 0x4407878695a82ec1, 0xcc6a0d40e1ac952f
        .quad   0x17dba107e1fb20cd, 0xa9d34a5daf9fe961, 0xc779675857cabd23, 0xa55cb1777459842f
        .quad   0xef5d8e09e6503605, 0xec69bc294929643b, 0x4edf04f063f2b2c0, 0x1ecd4d773c1b5273
        .quad   0x63f80989f831f577, 0x86d258e8417c8b86, 0x8647373c6cfdaca7, 0x217eb13ed4c88252
        .quad   0xdc87dca82e13d27d, 0x05933d36698f957b, 0x9ad3bf8b15144adb, 0x2749e4cc3ee8c650
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x408c9cc023043377, 0xc0eb1e54f863fb18, 0x98bcfdb0f1161c8f, 0x0b365286e439a146
        .quad   0xc7c4cdbe8ead8ada, 0x9ed467ef6e8d89c1, 0x3f7effa0920ad209, 0x1b0c074ca9630d06
        .quad   0xe5b1701d9616ed6a, 0x8224a78f3a1f9ec7, 0x6c6787299e236a5d, 0x7a08d6125989dd1f
        .quad   0x09dba15f16cbf9fd, 0xe5d94b48d823ef46, 0xab062d05b53a5310, 0xaa9e3bd29e200e01
        .quad   0x3127882016fdb045, 0x0de7372541748785, 0x9e4f809bf828f363, 0x8fe85c74b02bfeef
        .quad   0xb9b7902db7b7dac6, 0x55a9c3d96465bf3c, 0x773429dea382b671, 0x9952c4c185f76c8b
        .quad   0xbe5f73fcba4fe0eb, 0xaa914940ae999b7e, 0x942567820d0233a1, 0xde127320752505ba
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xfcd2f87a70b5b179, 0xcce694be911c11bd, 0xbe734ac535b7da6c, 0x89ca7a198e7c067a
        .quad   0x496713c8f3bad692, 0x00a422a6da21a1a6, 0x83becdc35b040ebb, 0x29b03f6653becc65
        .quad   0x4bf281a8c79f46f3, 0x1b33405cf5e01553, 0x1562971c9ca91676, 0x0d2a48bdafdc1081
        .quad   0xe05b17a77eb6cbb6, 0x200e30903fa5d984, 0x312eba166055ab6f, 0xf1be33a22fb0ed13
        .quad   0x64e9e75fcd93f4ef, 0xd2c41890ba3f7b36, 0xd3a3c81bf66d055e, 0x6825a803fb0338a2
        .quad   0xd6d072759beeb50d, 0xe484a82b23c8fa1c, 0xb909f04b04a21e50, 0xd43d927ec903d2f7
        .quad   0x3d0c0be8e65bb540, 0x2e083276b4874ca7, 0x74080f8f2abd5fc9, 0x05324bd503205edd
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xb82519de9b0b774c, 0x20f426c7f8035689, 0xdbb89c54c2f6cabf, 0xa21e30efa77a7361
        .quad   0x3d104d2b029ac109, 0xc305701e770f0605, 0xc92c4016e28792ab, 0x492f0455f7214116
        .quad   0xa2ff33ce11e189ca, 0x8bf30db6164007b3, 0xff62c4eb984c21f9, 0x03bc810068ccf31e
        .quad   0xf742edfa442f0ec2, 0x7c4423e63ca0ab29, 0xeb2619964e6fdeef, 0x30211b03101c8d38
        .quad   0xe0e590c411f46e01, 0x65fc605365b00407, 0xe2660a1274eb5e2f, 0x67b106ec7a8811ca
        .quad   0xeb9e8751955dbdba, 0x2c5198eeb515ee7f, 0xa66297ed67e6fbfc, 0xba16333281b59e5a
        .quad   0x69ca3d973dbb4c6e, 0xe63d6b3a0b3582ae, 0x3a55a8ce48081b88, 0x0f006e50196e2e7f
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x24255e392c017914, 0x2fc7f630f899b43c, 0x25e48826a239d6a0, 0x2c91a15d2d08eb19
        .quad   0x6be695ca219050aa, 0x8008e8d4b7f83b04, 0xec849b21e0c2e68a, 0x5d093b8dcc3ac4ea
        .quad   0x49289b90795562f1, 0x6e658265c6dd1357, 0xb8b014f6072b9b9d, 0xfd6d3106d6eb392a
        .quad   0x60d22afa2a45403c, 0x1699e63340df45ab, 0xa23ffb19c4e71062, 0xb3a638bd2f996433
        .quad   0xae4df1a831ac6ba0, 0xf71260c24960728f, 0x615b68ffe1fe7d28, 0xb0fe0dd970ddeefc
        .quad   0xa3ddaaa748675ac6, 0xf68e8f738199b451, 0xf4bd1cbb4f4dd069, 0xd7f7528cefb45db5
        .quad   0x58c6e1552fe4561b, 0xe109e6290c0cc0ef, 0x9028a85af78eea4f, 0x0bbbf0c3261c4c4f
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x5a8bcba70b3fc644, 0x937c36c4a5c469ee, 0xa9b73eab49585d15, 0xee0b94a12ad3b05d
        .quad   0x89eaaeb36e320014, 0xc78f81767e71e48f, 0xa0d5d1fd9dddf522, 0x821056b2dda0413c
        .quad   0xe7b38d6b68e2a6ce, 0x8a1ab691eb715d58, 0xad74eef81bfe7791, 0x7df7228d29dd59aa
        .quad   0xb6014d238df9b5a1, 0x7f646f99067a2186, 0x7c73c17a0feae8e4, 0x5f05572550e88428
        .quad   0x5a0c842e8754c27b, 0xea68f45d7eb735dc, 0x68740078dcb777b3, 0x21550578e19951f8
        .quad   0x2c6b8d097f929182, 0xe2fd7a600e58394e, 0xa76634f499a80070, 0x184dcde08f9fad7a
        .quad   0xe5527ebe07d6bb60, 0xa9bccb0812afc2e1, 0xe4c3ed39c55dac13, 0x8f6eb661ab61ce5e
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xc417d081b2df1f60, 0xd1be2e9a5766f808, 0xb756b64e659bf3b7, 0x05a9dd6b2b366913
        .quad   0x907da5daeef34c87, 0x92371f54f8bc045a, 0x03f7083bccc1b9e6, 0xf4969a2791d8d282
        .quad   0x2f1f3ac4fb5b6a65, 0xd24a8c247adac287, 0x8d5bb52d7e924261, 0x1036c9cf6c0dd263
        .quad   0x9f500fd2a6ca68f8, 0x36aeeb152bff1bf9, 0x925b2b8d688f5622, 0x2767fcd6be88cde5
        .quad   0x446fa37195123e9a, 0x0134c462504193d7, 0xead477bd0a96dbb9, 0x303c237f2dd0ba7e
        .quad   0xc7279b57ef723032, 0x3367db1b508443fb, 0xb9c57043549e3d84, 0x0638f9f64d05767c
        .quad   0x4e974a6ee0153cc5, 0xd6823ec6e6202a18, 0x4a97ca54466f94d9, 0x46e9b51df5a40378
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x92377355b7b02895, 0x119f8e47e2a199e1, 0xce3b6029e1f2d2f4, 0x6e34e88f8e8ae60e
        .quad   0x0ce8d28d0dc9cba7, 0x16cdc3807ec36877, 0xb45a59a756d79866, 0x6766f37471bdd135
        .quad   0xc30f78b008efd0b9, 0x7df50db0fb831f2a, 0x9ba83a23ccd88923, 0x524c38c299a4aea9
        .quad   0x1f6298b8f5e79000, 0x9e0b19cb07a99705, 0xa874f6779b864960, 0x4746a193daa7a756
        .quad   0x0d363500cdd1bbf7, 0x1c5078d340d53bef, 0x2af2662777c4cd0c, 0x616265fc8f1cfe45
        .quad   0x743a62d1946ffb5d, 0xaf8177cca6115cbc, 0x8b1354d19a6c0fd2, 0x510d2f8c86f7a733
        .quad   0x7361240ec2126050, 0x4e95f1821e37d3aa, 0x0326abbf6e67c4f9, 0xde21d920383d950d
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xcd3dcbfa992358b7, 0x2acc7e1afef7a786, 0x96129b5579b1d647, 0xec635131d8847629
        .quad   0xa55db1bfc138568b, 0x87f32d8857b2c444, 0x2bcceda4fd465aea, 0xe47b363d066cba29
        .quad   0x7f5fc96c1b4edb6d, 0xbc455aece18e2c92, 0x611c7bb87b1bdfeb, 0x5b0c9edbdc2fe282
        .quad   0xd9ce07d072b0a435, 0xfbae8926a2f6a647, 0x022adc32b21c9468, 0x0138fa401347851e
        .quad   0x5f92bd11d7dc755c, 0x1a3706481a1d0fc5, 0x5b161c96ca9edbb2, 0xd9dde040597a49cf
        .quad   0x0e142bf778d349f3, 0x00aa8461724f0fd6, 0x90a0fba72ddcb29d, 0x4560de46210ee24f
        .quad   0x15c3bd19d3e04c2f, 0x9c6ce19052a93d84, 0x7eceef3a3cf2983d, 0xa68f38179c972f6c
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xa4a42486b1564aba, 0xda936b906312198f, 0x9766bad3e97eb06b, 0xc5281feb7a5e6535
        .quad   0xae550aafa4256aab, 0xa840cf1ea46ef5b7, 0x0c108e13fa4e840e, 0x48cb540b646d4dbf
        .quad   0xcc929b1486eb7555, 0x313b1289c121cc42, 0xc0c640188317ecd9, 0x21b8c6f7da15cb53
        .quad   0x3393a022278ddb1c, 0x30a01ace28aa92ce, 0x625613fcde8ca2b3, 0x9d59afe1ea012049
        .quad   0xdbce66bc3fe6649f, 0x7da0af81f14321a3, 0x3a9f9dac066255eb, 0xdd02f5007c365c6a
        .quad   0xd86f821c5a2b9dce, 0x6840bb7c5f7ecd40, 0x5254617cbcecc83d, 0xb0f5ccc226bbdf30
        .quad   0xa4784711dc7c2d81, 0x8fd50d8eb519b950, 0x223fbea3c015bb0f, 0x7c84aaf1f2149624
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x44d8f9ad1f6ed188, 0xca0ee7533bb26e4e, 0x2efc5d2fe0b94049, 0xe3ac8627ec30ff00
        .quad   0x32a9b5a0266c76e5, 0x746f68f4fcc44d2d, 0x6226f34d94c48998, 0x8a7f5d0d00a31463
        .quad   0x318d88fde05e0090, 0xd9ab04f67629cddc, 0x9b0e15096f86400a, 0xfb747d7346f1f85e
        .quad   0xcd8d11753b0aff74, 0xc9c8f959dbb9dde2, 0xb3006e5b7e3afe04, 0xd27c8705328fe24e
        .quad   0xb5aab6dadf0dcccc, 0x8bee47e7d574f541, 0x15466946434a3c5e, 0x51d2c28e6061c110
        .quad   0x99e7a5a57989d14c, 0x23c955dcb7a72aac, 0xe298d4ba0184a355, 0x4daf394f59ef4c6d
        .quad   0xe111058156ceeaba, 0x2821332923f29a0c, 0xa17d5ee2fb33d1b1, 0x20c81e4a0c6411c8
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x7dafa5f0aa9ef854, 0x1a3a14f601cf9f6e, 0x92cb6b607d5232f6, 0xd7627cb6d0b2c602
        .quad   0x4c8ddd452b7976c2, 0xa130903bb30306df, 0x79af1fcc8e344e62, 0xeba02c5160978ad4
        .quad   0x79ba2d1a0906a6a0, 0x389713cfebcc784e, 0x0e28c7aac8fe9d2c, 0xd7727f4a3612c1a2
        .quad   0x4180e50044ed2c2e, 0x1ea2a4122deffd57, 0x5f5437cd9a2a73bd, 0x53c5c5998db36462
        .quad   0x7559cbf68727b58f, 0xddb5bbf0d306d87e, 0xdebdbce1e1961026, 0x6443c42c6d16787b
        .quad   0x5f00db0bbb1a5b83, 0xadc152a9c3ad743b, 0x6734a016abcff5c7, 0x9003fc1cb2aca21f
        .quad   0x92e8c9c6d6b94df6, 0x43e6a319c15e0433, 0x0c4bb79a43c2cd45, 0xd952fc4b731e56f8
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x3b682633b2b37bae, 0xbeaccd1b67708b37, 0x5be89598ba41ff8f, 0xc0fafc937f686168
        .quad   0xa0a625f02d759667, 0x8f6520209ac116dc, 0x131a459f68897839, 0x8c6b833df3ad613d
        .quad   0xae86b3085dfb6fac, 0xf4a385dd83ef0e9d, 0xb3329d5691a00af2, 0xd52f763c3e650a8e
        .quad   0x97bd5c15688ba397, 0xc09d2fc6a18f47d5, 0xb4585c2913fce8b5, 0xc2085fd90843376f
        .quad   0xe26b5cd14bf6f9e6, 0x150f69f03dba9fb1, 0x623d0b18f41d51e7, 0x8ec8319e918a72cf
        .quad   0x191e05ed15d6d4a0, 0xf86b32486ed18554, 0x8a1f0079676a71c8, 0xcf2bec1ab0ecd31d
        .quad   0x312e73be386a4c14, 0xecc9f2a16a56d1df, 0xffed699b42cbacc3, 0x37a3d0c9a2fee2e2
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x35ac985e4ee656fe, 0x3ee2c210647c353b, 0x004c6e2122ca3976, 0x7e3b9f6b29a4cbb2
        .quad   0xce5c2722c24257e8, 0x618b7b8c3cb8f20f, 0xa3606794c1ecdb0f, 0xd89e30211c473d22
        .quad   0x9c618a15a0711d71, 0xcf26438572ca2384, 0x9a1f523d8beeffad, 0x32ee5f2273232de9
        .quad   0xbd43d0d32167c491, 0x66ece0bad5dbe0db, 0x48899411adf3843d, 0x948339da54b39db6
        .quad   0x28dcbb9f7cdbf8d0, 0x400b07705ddaf743, 0x95782117fc13699c, 0x4e1d70c55747071c
        .quad   0x8b9e2fed2f016977, 0xc8f4f84876c3289d, 0xf6fbaff4b204f956, 0x83897edfbd7d1448
        .quad   0x7559ab293ef3ad20, 0xb20ea5d0c7ab3bbd, 0x4bdc6e7f2d1a5d0a, 0xa9f1dde9652e57ca
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xc9cdab3dcc3f4e67, 0xa1270010d339cbaf, 0x46e95821b5a3755b, 0x52c2840da0d4eb06
        .quad   0x86138f88c9f2a599, 0xe4296bbba8f0d1ae, 0xcf3e345dace0b748, 0x0e0ba1bc1c329d91
        .quad   0xef5002fbd47fb7b1, 0xba8aa9a1d14973f8, 0xadebd4505edd1f11, 0x0572d150aaaf7f1c
        .quad   0xdae5797409ff43b6, 0x4a640d1f48ba2509, 0xac6af2283bd89026, 0x5c7f439a4166c42b
        .quad   0x2f7031f7e207b84b, 0x52444c62961923cf, 0x4ab73e0c27b56740, 0xb5bd4661b0cc97fc
        .quad   0xc33a68f1dcd288b6, 0x119a9af9662b333b, 0x0d5b471f758eb195, 0x48b34a27d8c564e9
        .quad   0x276082684e38de77, 0x0630ac1b86b12230, 0x3ab8639aac94d961, 0xc27448b5fa87a5f0
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xb710ff2bfd512893, 0xba6ca0b22de8a78f, 0xa478657fc7689051, 0x4a2c51c77c0a7877
        .quad   0x656890ebac2b1347, 0x478fd201d24cdc2e, 0x3c4ee9702a36bdaf, 0x53fa049bfa71ff64
        .quad   0x5f04699207be64ae, 0x5e0e39a1a213b38e, 0x25dd2ac5548de27e, 0xa82c735f62502402
        .quad   0x2f739818c3a86d79, 0xcd137a7e4f2608b3, 0xb4f77355df070f51, 0xac632b907564dd62
        .quad   0xddf19d7d67d2a4ae, 0xed34854f4ead90e1, 0xd73c5a7daf0664de, 0x16ecba1d701cb19b
        .quad   0x7791b4569ae7995c, 0xf1dcb23233925f52, 0x6e9b65b35e0ad365, 0x603e37ce38b1186f
        .quad   0x649d5dd7d950447f, 0x3be5dc78690b0dbf, 0x186a8201c089f0b3, 0xa5858d79645bfe57
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x38ca489d5e29f37c, 0x232d94799a4cd24c, 0xc13498a84cc231f8, 0x435c272d5bc650c0
        .quad   0x5a5053d8a72612f4, 0x1eda9f3f1c8aaea3, 0x325bbd66993fbc50, 0xffcddfef6d94289c
        .quad   0x60d8dc4514cc28c9, 0x0417a0c978657eba, 0x5b9fea73da39fefb, 0x2c5f08cf0e34cb0a
        .quad   0x5e8c07d60713085c, 0xd3655a88db6bd104, 0x93d33df82a2db829, 0x7cbceca771317189
        .quad   0xa86992d24be7b236, 0x3aa1f899ef4b123f, 0x91906d0e0a49466d, 0x2f5bc2cbf4ff736f
        .quad   0xc530d2f786976c4d, 0x5f4edf8b666d079a, 0xc8bc23ad9e643f66, 0x545f41ae391a3ab9
        .quad   0xa5860c79bc9b01d3, 0x7cc37555e17ef058, 0x2bb91e2f994fb17b, 0xfed5f9cffbfd6eae
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xb29ce3c9cd927312, 0x0fb64ba6bd4571c1, 0xf93509770309d181, 0x5bd1a18db2d22b38
        .quad   0x8ed45894f3ec1b63, 0xf6385f48bcb50704, 0xacd2c56cbc96fc24, 0x7a1d9b6660c7f98c
        .quad   0x883ea793b86ab3ce, 0x643f69f24b1c103b, 0x6ea8abfe5bebb5e1, 0x7f048b1b4c696a6e
        .quad   0xd15c29055147bae0, 0x7cd357bfbc5af5b8, 0xaec5d0e9022631c9, 0x16a0a40649ed8287
        .quad   0x8e76617806db4eb8, 0xabe270291cdfae70, 0x741518918a7c8967, 0xa33d1844865d8c52
        .quad   0xbe5257bc22438e5d, 0x202af1cd98bf60a6, 0xad64551034b08bad, 0x261233bcb366b634
        .quad   0xfcaf4b60a89e5296, 0x8057d2778e4b3961, 0x3d5831a37d4113b2, 0x4356977c74d5ce5e
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x10897300f562f9bb, 0x6dd7710c12f22cad, 0x1529d43b19471a84, 0xb3a74cf76bbbf63b
        .quad   0xf56f76fb3b2e2658, 0xe314bec80f8c93d8, 0x0ac606f4159c1453, 0x5b81404a02dc0a71
        .quad   0x337def3932088cc5, 0x6bffc9579c594cd3, 0x570efa11b47950d7, 0x63a2345c04844742
        .quad   0xa91b1e8065687379, 0xaf840beafec7c8a7, 0x31f7623df4b4e9ba, 0x1b670bf2bc522894
        .quad   0x947c02a9fcef57b2, 0x93617214d127bdb3, 0xf5fc32d0f7dd6bc0, 0xce98ce054175ac6c
        .quad   0x9793c680ef0d3c31, 0xf6d4032b53ed7880, 0xf863b44d023aca4f, 0xacf6980b7990faf1
        .quad   0x8e4bbee692099f4b, 0xc7cb7f8251044303, 0x5cb029a028811570, 0x48fbae626fc9fd0e
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x38fab227492fd13c, 0x6bcdb819b76c73e3, 0xe5684242c3473e21, 0x3ac5779db488f166
        .quad   0x1c1d4935959d77e3, 0x9eceed15c1410f7f, 0x0d7d45e5955746f9, 0xdd1ac1825c9c3517
        .quad   0x7f2eccc8f1db71ca, 0xce7204f53e179007, 0xe25297a078ff4fc0, 0x09e9c18cb88be717
        .quad   0x30bd4d49b4f43c38, 0x578c241baf57260a, 0xf3c6347ed87273f0, 0x258079a76ae18b33
        .quad   0x404673ffd47eca53, 0x28da1b9121c6a4d4, 0x9edd678fae551f4a, 0x21bda6d09e12f293
        .quad   0xe6c0d3d0cd31af7c, 0xb80d0067cf2040b2, 0x6023920b0590472f, 0x22856d4c0e2abaac
        .quad   0x33428962168edcc3, 0x35fb42a12e6dc113, 0x603080ad95149181, 0xdbc09518b12d6510
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x9bb17b810b03aa27, 0x2a2f32f6584403c6, 0x802038194180e389, 0x460e29c1e66cb94c
        .quad   0x913b5f0ed695f3da, 0x4e998c6570dfcfe7, 0xdbb6a9aa31c95ef5, 0xcb4fc71f0c141b4f
        .quad   0x0920cefa37163b35, 0x86cd63642e4db253, 0x6844d2d95296ff63, 0x09cec65a237dfa17
        .quad   0x272f71a09399ea9b, 0x7493694f771a1f90, 0x2bd7030f18b068ac, 0x159044244cffb2b5
        .quad   0x8466179fda21d032, 0x573f013f8d9d03cd, 0x9bfdfb4aefea1ec8, 0x74e1ce97c8ac5662
        .quad   0x52f7f158040a6018, 0x484e3830d87e4338, 0xd61a87b4ae2c3431, 0x560c7eaf70019c11
        .quad   0x8b7a7a08f4b12811, 0x60eea2bab660a081, 0xde215c65f64b552d, 0xf8e0067299ca2f28
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x5ffee69cca552899, 0x734e79f9304108c0, 0x193ed877799dd80b, 0x340b0dfe3b2e068c
        .quad   0xbffdcee7948abe02, 0xfceaed6f1be8a8b6, 0xee7a7d96d93476f3, 0x4a0f3479438884aa
        .quad   0x3403b263b5b8b9e9, 0xfba63939772ffeb0, 0x69532c680b5ba9bd, 0xeaedde1ccb6e622c
        .quad   0xbc169f11a739b21c, 0xa41d0657e759cbf3, 0x6723de3afd6db031, 0x9a6b406d0c6662b9
        .quad   0x4bf6ca36923e9be5, 0xe40d26ade22b1547, 0x22bda32b3bd41919, 0x726167d2a603c0c4
        .quad   0x3de7b759ace59ed6, 0x6dcc33ff7a35f791, 0x2271558235270142, 0x65253f8a730417b2
        .quad   0x3896ef87bf695c78, 0xb4f9403cc4cf3382, 0x82a3b344a3be1dfe, 0xa387c6b7ad088879
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x3ccc234420e8893c, 0x6aaf4da469945fb4, 0xb845b2c10abd692d, 0x8a5746f6d848a37c
        .quad   0x0074b7843fa05cc5, 0xa0aa153ba22bdd3f, 0x05e9461c95315e5e, 0x00aef92c9a13d526
        .quad   0x7c3e74b28bf5d233, 0x7fc9770f9748ab8d, 0xeaacc1162d41ec8c, 0x0c04a119946ee295
        .quad   0x8547c896be6c20fa, 0xf15d895124c99c8f, 0x0a3bd61ee4fa4f70, 0xf7835cf20eb6ae11
        .quad   0x99d76fecd9e5c3ff, 0xa768ec44a6dae6a7, 0xe019bb6d06a73242, 0x9f81d3a11e57a1c1
        .quad   0xd7cae74b35431a6d, 0x4bd922973b9b8b11, 0x5aea34d267337195, 0x95892793f2d64134
        .quad   0xb97bf88b78013e3d, 0x4318c0057b870729, 0xce52f0d336b608c5, 0x50c2e8b6454d55e3
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xc22d242a93f80464, 0xf7df3efd4566a8ac, 0x6cea254b966cc0ae, 0xd14fa38782a17be2
        .quad   0x1b9a76aff29ec087, 0x0752f69c1886c9d8, 0x18388e5210344d9e, 0xc329304552557190
        .quad   0x977eec3f12b20f9e, 0x2dbc3d5a42f80d13, 0x52a1586e291e9ec4, 0x6e5e4e31360e6e48
        .quad   0x0f6ffd227801396f, 0x4491e762a9b4786e, 0x7845cb693d26aa33, 0x9c4e69b5920997f8
        .quad   0xf8cd8999ad499b2f, 0x31e5e5f56097ffb6, 0x0c7829f5b4df8953, 0x0030c42aa9278167
        .quad   0x27e5c2abdc75e57d, 0x7a3c51e93a18eb1b, 0x62b3f48a5ce90ea1, 0xa6d8399e3210d9de
        .quad   0xe88d563fcd733563, 0x17c5e52198768913, 0x6826a22c3f3df2b1, 0x0367919ec6f45dd7
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x7f634ec41bc24854, 0x86b502225deb90f2, 0x40fcfd186ccb133c, 0x6904b83cf0b431dd
        .quad   0xb96c6a06a613f96a, 0x41d73e30512275b8, 0x67b0d75f070c3b21, 0xe69cd701f0c46c85
        .quad   0x26758e576a85f521, 0x524fa2a6ef5d75e3, 0x69dce43064fb3feb, 0x388f45412720dd4f
        .quad   0x929648b4bff37072, 0x396da81b11fdc262, 0x6f2430b83506aa36, 0x1204f408b0f9c6f7
        .quad   0x682a15d3ba22b28b, 0x29f2318897045a9e, 0xed2a71594f8f54ef, 0xfab4d08c8298b639
        .quad   0xe7fc7257f9151f0b, 0xa356ccb16e5222e2, 0x26e25fc939ca7f3b, 0x90c18edd8ddeb57d
        .quad   0xb3d30cad1fdbb21e, 0xab5a3517177bdf5a, 0xd9cfc58255740631, 0xe00d82bb5b7d6d89
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xeed5f20e727d84d7, 0x6dc53e492856846f, 0x24e59757836ba62b, 0x0081d38ef2c2b4cc
        .quad   0x4fe85f5073e31aa6, 0x130901500d0dfa13, 0xe7d9283c1e559eff, 0xd6f4cdccce0fd0e7
        .quad   0xb5208b50fb486a1b, 0x5f95834485e75313, 0x075e158b16a69234, 0x282912076762a08f
        .quad   0x855eba936469e236, 0xbf8809a2965cbf27, 0x135a5e8b10500ebe, 0x609e2eb686728245
        .quad   0x968cff0761f77de1, 0xb0a8cf0e1c7d3920, 0x5491d153e7843f9b, 0xb745e4d0b0ab6d58
        .quad   0x7894b0b33f3716e9, 0x4f40a9ebf7884826, 0x744e72ab18883ae1, 0x962f646814ba6e34
        .quad   0x776430787a941827, 0xe91a435779ae931f, 0x3dbdea07c41a237d, 0x518d854a353517f2
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x4e09bc136aa7c081, 0x1fd57a39b1809515, 0xb055c72770d54385, 0x5589bc469fe1f25b
        .quad   0x750f4c7a13c566ae, 0x5bd2f093b3e11df9, 0x5fe4ff6fa99ea96c, 0x863d565c89e137f1
        .quad   0x946d9c72cc554dba, 0xd84e8e1055160c88, 0x92bf7f558fc468b5, 0xee8671d83b872045
        .quad   0x41bf816eb18a54f4, 0xa9e256e042efa0e5, 0x326c57a530f2e005, 0x026e314dab967143
        .quad   0x711488d829d084c1, 0xed515dd26d02dd82, 0x5d47ed6441de5bd4, 0x0bf8f80cdf19960b
        .quad   0x15c6ec677bc4d10a, 0x3ffda0e806d6eee7, 0x1252f1a335ad9df9, 0x6677b689d7599638
        .quad   0xcfc365ec564168a9, 0x19292bade52323e8, 0x1622c4c890aa8bd9, 0xbbcfdad2d8f91881
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xb67e05fe869a61b8, 0xdc1bb36f009f7c86, 0xbedce39bfe5bebfb, 0x591af17e99410809
        .quad   0x25a9eb27d57b90e2, 0xff493760e4904c2d, 0x16d2f545863dea1d, 0xe90d55f89d5781eb
        .quad   0xc38efea762a33670, 0x674140df44d3843d, 0x5d0d3989f2641587, 0x55e99e0c065712b2
        .quad   0xcaf853a06a87e888, 0xc984b92a67d9e640, 0x27cede5fcb1e5f08, 0x480ce3a0f17e56e6
        .quad   0x014292fe70874bdc, 0x866f2b7a63bad47a, 0x1531b341b3c7fa11, 0xbf548a0c3636e053
        .quad   0x85b62b9359abfdf8, 0x237cdfe1887c00ad, 0x7a6d70e80c8105a2, 0x836ff7c925ed24f6
        .quad   0x1849e388c499a112, 0x97ee1b974d686636, 0x3cb651bd2aec8d96, 0xdb0bd107a16fa61f
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x0066aadb8f84712b, 0x47a82025012214cb, 0xcfe90355cee23119, 0x9b68d34096f7c371
        .quad   0xc8a9906231fb4a1b, 0x0553b583147fa4b9, 0x500213e9eb4142c5, 0x02d47024b93398cb
        .quad   0xb131682e9883025c, 0x9b1888e2a35ecf00, 0x633864298bc56021, 0xaa87a1e3dbe774b3
        .quad   0xde575d03e671b9eb, 0xb71422673dc9e108, 0x905a4a13f68abebd, 0x718d5c28447fe0bf
        .quad   0x58b06bdcaa48fb2a, 0xf454f149cc3a5d71, 0xa1d7140dcb554f1b, 0x6d05fc582ddc8ea2
        .quad   0xfd9bac3b0e079d56, 0xa22be4992df7a7c9, 0xda9fdc894828764b, 0x7172df248b0dceac
        .quad   0x3458e0b8539907b1, 0xb8ffd8b0d3e3ed86, 0x92b020f89f73faf8, 0xa0dcd94e6bc8b05a
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xb982b3fe6e994720, 0x1c559402c8b2268f, 0x555ec6075aaac1bc, 0x4c5616953e239dfa
        .quad   0x1518e7429025e75f, 0x3c8b12f49fd675f7, 0xe8c0cccad797a6bf, 0x4a38201a0739326a
        .quad   0xcbe1b9b5047a16cd, 0xebf1bbecf7966f59, 0x8d40977f7eb9c9dd, 0x505bbf0cd3719c07
        .quad   0x6afc827b2762ab12, 0xfe2173db908ddadd, 0x7cf4c5f9cb706ee3, 0x3432b62821e5c7b7
        .quad   0x801a8f3819b8a277, 0x4f84b9be7c77d634, 0xbafb3b5c601f20cc, 0xdddd71b205124a54
        .quad   0xb43b188890cc9b77, 0xe0f1d8010f60838d, 0x40212beb187521ab, 0x9f57c951ccc8a564
        .quad   0x06db665097f295b2, 0xb7292c37435ce566, 0xec8b60bc034b1505, 0x6291d3dd4382e5ba
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x7678034dee1e1edf, 0x580b2ba8f2aaf07e, 0xad3e7ae548b94489, 0x3b0a344bd984d126
        .quad   0x30a46d3069ad62c1, 0x7ce187229a7625c4, 0x94f97e35e154bb89, 0x5cbdbcaafcf8e457
        .quad   0x0cc5c1a67e317b05, 0xa5da7d4fcfd2935e, 0xccbd3a1bca3e1ae5, 0xf76f86344587f1fb
        .quad   0x6b06aba27dc2d599, 0x761fb4f901415ff1, 0x5651904768ba7b9f, 0xd2c471c3bfe4b304
        .quad   0x479479c02657f3aa, 0x90dc43a61d3ce613, 0x7343df4b5a3b6898, 0x0d31b2cf8f9d0aaa
        .quad   0x029242b87dd20ea1, 0x3aad6503b4454086, 0xe16b1dfcc6795829, 0xdf4b6aaf02b5f127
        .quad   0x68eaed062d0035b9, 0xe276375a34482102, 0xbe4cfd693cafa9de, 0xb9084ca825fb67dc
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x8efb97f013e4be0e, 0x56e6eaabd197e0d9, 0x5a217efffcb63a54, 0x38bc2dc487c89482
        .quad   0x157c1682b90af629, 0x32ab2d7bcb95f214, 0x542dc3751f004e0a, 0x3d89c4c2c92b0756
        .quad   0xb5f57383aaba7f6d, 0x83b1f7c61ff49beb, 0x28e716b4b62c8f98, 0xd9e4093911755017
        .quad   0x623fb4c78a579896, 0xacbde6788426e3b0, 0xc3a01abf82992a52, 0xacfae0dfe4f8e0c4
        .quad   0x899d973b83e3f205, 0x83c55bef99259618, 0x8a7c1596109e8324, 0x7849b988ac8589f6
        .quad   0x064468f083b35924, 0x46080e581d09e05e, 0x3a592c01af48ea36, 0xb3b1dd824f17489e
        .quad   0x4742f93d041a5b42, 0xa0b696ccccdb1312, 0x0352a17d56e5f2c8, 0xb9c35dc574fed608
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xada39609ffb2eea7, 0x3abf5d97ef20dcd1, 0xb559f148dac768b0, 0x1e3b01f6add2d1e2
        .quad   0x9ef186e54c3f385f, 0x6b6dbd427e267f71, 0xb8d0a1761569734d, 0x5c4b7d351610499f
        .quad   0xce1757e9b8eab5d0, 0x99efeaf2ed2aa79f, 0xc4103326fd2f2df0, 0x5096b0f6dd164239
        .quad   0x905e88569338639c, 0xcb4d76a0ec044558, 0xc25459a4a277ae87, 0x5aa5bf51ca71505b
        .quad   0x276424e33d2b3b7f, 0x7261e75c8e480c5c, 0x7cd9f31cfa70ed7e, 0xfd5647f4638cf33d
        .quad   0x015dc5696ed46200, 0xf14508aebcf90a7e, 0x3915b69dc42dfb52, 0xcc2c174d1cfb9788
        .quad   0x893c01038a9f211f, 0x38c5be6c918205ce, 0x8fe4e06d4a76ec87, 0x34013333f8981b20
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x867acf972ef96b44, 0x0c2a9a9d6ea0a613, 0xa49d9ac8a9056e6a, 0xdfe349a954042505
        .quad   0xdeefa9f19c4eae2b, 0xf322fceb007c023e, 0x103239699f1e4bc5, 0x28612536c5eeb23d
        .quad   0x3a88b77b48d10d6c, 0xf97a0378aaca15cf, 0x180de3bce758f16b, 0x9fe49334e28fead8
        .quad   0x649a09ee819ea195, 0xa56e0699e9b8f40b, 0xc8a3ea03bf376348, 0xbf2af9473265a3cf
        .quad   0xd2154cb0210c5671, 0xfe1b18d98416c6d3, 0xc6863e1c1a3b5228, 0xc9b7a9d9e1636172
        .quad   0xb2528012d20b00dc, 0x6cc6b01f4998754f, 0x01d9d62e1233f375, 0x0254ae8e6a0f597b
        .quad   0x7eadb7dfecd7cabb, 0xb94ddf2c76b9c6e4, 0x987bb987754d225a, 0x181e78f8da3ad12d
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xca020e23f5185df8, 0xc3006c92cde367af, 0xad38e927efffc339, 0x9dbd20bdb3e0fa55
        .quad   0xb70c8349702e01cf, 0x4ce2782e6054f9f9, 0x86b2015a39c9077a, 0xc90b6b815bb53d63
        .quad   0x5eed130d7ca269a1, 0x464abbeef105badb, 0x99dfe5243eb49cc2, 0xa4a1502ed9efb430
        .quad   0x43253a8a55f11a36, 0x84be3b91e59c4484, 0x4fc9d64d496bea7e, 0xe88617370027aa1a
        .quad   0x5d1dde0f1d8d12f1, 0x216a9e0c7af6448b, 0x329baddc21f5374d, 0x4b72eb97784861b0
        .quad   0x83569079fc74a100, 0xc68369617a43918c, 0x6780c2f123c0810d, 0xa92d6c18ebbbb1db
        .quad   0xf32b96a1d4e73a98, 0x31bf11611274e795, 0xf9f9289389f07123, 0xf799a0bd001df3b2
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xf8a7904d62d04e45, 0x6b74c03662648883, 0xc367f7562b7143a7, 0x0134534f76003730
        .quad   0x59acbbafd4d95157, 0xcac261b1843618ba, 0xc61490a6c8c1c39e, 0x83b19447286d1645
        .quad   0x1abc0979048d7115, 0x60ad6388922c12ed, 0x20bb15111836cec0, 0xc8c1154fc971e51b
        .quad   0xe662fee23dbf4dde, 0xa06b3c84d85f62e8, 0x5c62c8948493763b, 0xe8b648d6d3036490
        .quad   0x1eac020d01815aa2, 0x257eddcbc84dffc7, 0x5c60b2549f39407d, 0x2c11464d22d877e8
        .quad   0x2419d46c4cd13682, 0x46f989e37c96dc85, 0x24d266553d0c8332, 0x5a749258c84253b5
        .quad   0x4d60317516adbf30, 0x1694bfdba9ce7845, 0xfb74ca15e11af5bf, 0xab1eb7d76e1bc5dc
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x560c6e2226be030b, 0xa0cd281870c3c2b8, 0xe3dc1828cbd5098d, 0x02f74da3f1ee65dd
        .quad   0xfdb0cd73f7d10049, 0x661d38d9693a6d11, 0x0f979bb4bb5c6acd, 0x58a2862192b3fd02
        .quad   0xa4949f7554eb6d06, 0x9337e71bf6995a63, 0xdd3cd38c74aef630, 0xfccf0b2565192226
        .quad   0x630b168bc0c7c836, 0xf6ef16cdae216aa6, 0x21065f05061c1371, 0xd08b4d918d8cb9c0
        .quad   0x39cd116315cc5279, 0xdf620e78e640ff94, 0xf79375348afbfb3c, 0xb15c0f616cfb16e5
        .quad   0x75b29154bd5df239, 0x8fdc1baa32ad844a, 0x0237d3bd2f0b7ff8, 0x090f2d6eb5929511
        .quad   0x7e81908c84e316d3, 0xf802911b3fbd1a0f, 0xde675f303a7482ab, 0x528e8a45294197f0
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xbc35548671b8771a, 0xa0637db69ba2e094, 0x7b18c451d80b07a9, 0x4d9a7a0bcfd0b78a
        .quad   0x7697ce8738dad820, 0x4c5a65175a239f44, 0x167628abe1614ac7, 0xcff21654105bf525
        .quad   0x8eaa90947b8a3d53, 0x97c4893715474d23, 0xfce8256369217ee9, 0x09f20d43337ea047
        .quad   0x147511b1d6137598, 0xa31380940540b339, 0x73f4f499a46045f6, 0x9b49a7145f307f8b
        .quad   0x8fc663ce4410a59d, 0xec606bab9a30494b, 0x806cb0b8fbcd92cc, 0xe2f7b6182459bd1b
        .quad   0xeb20636311b142da, 0x628d29e2f166a48e, 0x580c46c576675ad2, 0xd95ae84d64fdc57d
        .quad   0x32ab5abd4c1416aa, 0xbadd5f71cd65e1af, 0xd87af726a8e6c6fc, 0x32973148a719f1cf
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xa4668aecf5a6be90, 0x8d2443e625e2e997, 0x03b8f7290df3ffa2, 0xf585439732bb2108
        .quad   0x9f834dae74f888e2, 0x571bb487efb8c3e8, 0xcd9125058bd369d3, 0xb8ce59a52e5131d4
        .quad   0x51049c10fd5bf9c9, 0xbcecd38c80938c3f, 0x89327a1d7756558c, 0x713d727ba981025a
        .quad   0x5ebf92c041b1cb26, 0x1e48a66e6a28d922, 0x474ebcd24828c33c, 0xaa8ea0337a35f6f4
        .quad   0x71b42fc1be370be7, 0x919ddfcd9f2e069b, 0xbf893c8b1a9ef221, 0x36b7e3cb795e84b1
        .quad   0x8f6526573e0b6d6f, 0xf96e89d6044d96ee, 0xe0c75afa90048f34, 0xa17880e86a4cdb69
        .quad   0xdd72f085fe9c22dd, 0x98ee7921078c4340, 0xbbd84eff40a5ea7f, 0x7113c51d338b1400
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xbd18ab1dc4e3e74e, 0x5a1943c806d66cd8, 0x641aef1cd2d80cc0, 0x1c1c1b018dd4eba6
        .quad   0x8fb1b65d717be5e5, 0x8d57a0ce4a417a8c, 0xf0aff6acc4875ad8, 0x8a33ab66c5bae061
        .quad   0xe766141dd5237aa7, 0xe0634f88500c35cc, 0x89b5a08841be67e7, 0x36d07b786c8333c3
        .quad   0x67b998c1833097e0, 0x684d63c04419d677, 0x5b41dcfd25769f00, 0xd01ca1c8fbac1497
        .quad   0x7a417172d38ef25f, 0x1aab6be863e559d3, 0x2b700cc3c44ee915, 0x125333f0fa2a8975
        .quad   0x0791879f824c4e55, 0xc82e42fcf9037182, 0x0a52e3c4bbef2741, 0x778790fc9006d876
        .quad   0xeea03e424dc1a3f7, 0xb8c76fd538e151f8, 0xf53fa5740e13f0ae, 0xdc901b69dba2746d
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xc993a789a6e5958f, 0xb910a8cbabaa0dd4, 0x72c5503e317beefc, 0x5d615d506d0afe80
        .quad   0xc296f32c6fe5cf46, 0x6613c735d76a50a9, 0xf643b02caa047a20, 0xdfb7f8d8431f7236
        .quad   0xae11ee1ca7ec551a, 0x203e5aea73ea97dc, 0x3b5971b69a192808, 0x83b35d2f18a6a3b3
        .quad   0x1f5882ea839f20d9, 0x9b8104a7d0047211, 0x87f3a5c7f03dcf9d, 0xf9225842163c00a1
        .quad   0x1509008c00c07d24, 0x9007758c94a5436a, 0x8360ec4e4d954880, 0x381fd3524a6966c9
        .quad   0x10fb4edbff7d7b3b, 0x5299b1ee4216a1d2, 0xefa6bbadb5a1cc27, 0x4e0602c2bbb6d788
        .quad   0xec22d583271e4263, 0x9b80b6e65ba5053c, 0x60b370b02df4a5f4, 0x55fce43e95c8b395
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xe6409ff4c44334a8, 0x8fae59db57a83be5, 0x4861b2acf8b819c2, 0x94c2af75cb744848
        .quad   0x418327307f17eef4, 0x4dce4ca3ff897334, 0xfa4b00e1fea8cd9a, 0x422bd8a4f0b92cdb
        .quad   0x3a12bee0f4a9066a, 0xfe048fb076409954, 0x831bb8bb4e5f8ee0, 0xf67d5cff3661f4f4
        .quad   0x1fbcff1423003daa, 0x9c37a0ce6160bd47, 0xc971a9dc367404d1, 0x6b340a69003b0a0e
        .quad   0xaa1715d236fd0a03, 0x0590084f7a9d204c, 0x6ac1e2675f65e6f1, 0x8cada6a9bdcd4228
        .quad   0xbd81773ac4270e79, 0x3de549e799bb20f6, 0x4fcc202973a9ca3c, 0x647c85ebd0a62532
        .quad   0x241f45f45eb364f6, 0xcd9140e37185e46f, 0xccf39007866c4789, 0xd6dd55719e3bfb3b
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xd39e702906b242a0, 0x09fb7c298c187b26, 0x454a92f8eb97756d, 0x1b26f74a4958da47
        .quad   0x2e238900fa0de037, 0x069800dcdfb21ba6, 0x588c8cfba07a2b6d, 0x06fbbff0743ebcc1
        .quad   0xd3a2d10011bc4406, 0x494e0d03fd26be97, 0xb282be4c4951f634, 0xfddb763618af1399
        .quad   0xabf10968b6c01aef, 0x087f7c623131ed97, 0x49edd6a3ae1f383e, 0x8cf1413c6b7c640f
        .quad   0x793fc16e78a247bd, 0x88f03998084e930d, 0x52b5c33dc507aacc, 0x79c3a6628a24da0f
        .quad   0x26412aa9232f9aa9, 0xb417913a6976bffe, 0xb4eb3aff9453d88d, 0x7faebcb6585a56af
        .quad   0x41cc87cab2ea9d8c, 0x8a6fe2eb3aaad0ee, 0x865e9712305e3537, 0x7c89d1ff547481dd
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x27d37e3a7b78eaa8, 0xfa354010d3ea06d8, 0x64be49bed99eca42, 0x5e14b46d615a1a87
        .quad   0xba98157a40bf8f35, 0xb341880598216282, 0x76745d2bcc2f8723, 0x85cbf7b72c8e8b58
        .quad   0x36deb8e02022c238, 0xc09ad0ed939842b9, 0x3aa8c20d012702cd, 0x84bac3adc885289d
        .quad   0xc69a0076a4863b03, 0x4d39c94be9fb8dd0, 0xcb9033b34372cdc8, 0xf0fb0cb773583b64
        .quad   0xaefbf2dab6ac3a8d, 0xb097f331327647d7, 0xc56db0d21f09d472, 0x1fc10940ac9a146b
        .quad   0x4c943aa04beef52c, 0x7cf3b095dddaa67c, 0x1e6935ab943a41e3, 0x808805a7fb689d8c
        .quad   0x76136ae28ae58f40, 0x9b2d0e7bd4f4cdf0, 0x2e00368b210fc926, 0x2d8c4f4379eb187e
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x60695d805a96d2de, 0xd726592e2af74fc8, 0x42d9da0d1b23edba, 0xd34550ff586d2be8
        .quad   0xa53e5a728ca5752f, 0xe3a43bb8c7dfd33e, 0x54a7de7014dd2820, 0x6bf13c949f6c4107
        .quad   0x609a8f31650c4ec3, 0x2d9251af639aa68d, 0x0ad0145ed658666d, 0xa2c3bf4cd5ebdb6f
        .quad   0xd4bc58f67f5e46ad, 0x4c65562ce213e997, 0xfb2a3cb4890cd0a4, 0x388c0f30a4164684
        .quad   0x1d2834f4d51a87b2, 0xb0eabce8a71779bf, 0x409f37aa2bbed1e8, 0x84f9dc8e3dcf2359
        .quad   0x0d6e71e8c97e9d53, 0x7341b0ae8f33b9a8, 0x2e92373f7c23fe77, 0xe5915c69bceed891
        .quad   0x1b5d630881e382a6, 0xfc89056091b62ca2, 0x8d6a03e0dfe3f8bd, 0xd3b5ad2aae0f6636
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xd2d2f9e96eb6a2b4, 0xa2f1b07dfe0027eb, 0x8dc25a515f8da28b, 0x571e2d53b2502489
        .quad   0x11b176f68b71fef7, 0xa3ece3813b66b55f, 0x60b90554501b3a6f, 0x8f79876df03403de
        .quad   0xc97ff0baf0a86033, 0x9c2a18874f6ac84d, 0x2c28f195b5f1b8f9, 0xcc1a98b93a52bd02
        .quad   0x156fffceb150bbb9, 0xd8f293015d7f397d, 0xdbeaed47bc61964d, 0xfef2af36567a3aa1
        .quad   0x4e1b952bd7fe8bb2, 0xc5eb4de31ff6efe7, 0x9805b5b092e6b07a, 0xeb4c2b4946f9a176
        .quad   0xaf4171026db2f5be, 0xb91f4d732fa151bf, 0xb8c3dcff92bd6536, 0xabe95c32aeafb738
        .quad   0xe9f77f4e00496b9d, 0x1a7f2e8525f5c279, 0x26a1c232d66144f4, 0xe6fabbded9ad7712
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xc1241fadfc863457, 0x3b41bbb5a4b778cd, 0x73c0f26be87be753, 0x76c65581eb476253
        .quad   0x0cd82671ce30e5e8, 0x37c16cd9b81aaa24, 0xf50e3668cacfe258, 0x5192591c383c5131
        .quad   0xd910572c9bd1796d, 0xa25b815fc94fdc17, 0x9f09a2b942d92fb5, 0x4a8e53bc3b87a0c6
        .quad   0xa479308b6860b2ef, 0x7decbfd160aa6d52, 0x1d1f53805958926a, 0xc33e9668314062c2
        .quad   0xe137dbaa5434ba24, 0xef06d66cb2266238, 0x1c616a7ba61f9759, 0x2b808de13bcdf247
        .quad   0x000966ee3eca8465, 0xa2443e9d748e10e6, 0x129ee19553e240f6, 0xf6d997d0afe1131f
        .quad   0xe0a580dad2afe470, 0x0f28d784942700f8, 0x8802b990575c1fdd, 0xc2c1e48231daa018
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xe85771bbf349384f, 0xd523bb57c03de105, 0x9a3539ec9be0ec21, 0xc660c7bee6bec308
        .quad   0xa90ae0abd2291bfb, 0x4f09ed53214fc440, 0x6231dacaf14558e5, 0xc9a890fb604d5666
        .quad   0x0d6ffe9117f4b778, 0xe96a8aba0a6d2719, 0x51dc29d7bc8917b7, 0x7ab7f85af47374a5
        .quad   0xa6f21271a73d5eb4, 0x4ef6d11b8d7d0cfe, 0xcaccaf4d6b1d6ed6, 0xfb111709510c4480
        .quad   0x630606f66cabaea4, 0x9091783c4fb39d11, 0x252db2249401a9a4, 0x8052b2deb02d28cc
        .quad   0x85533024fa9a2d87, 0xf7c00f21727a18d2, 0x059569f4c0f90e92, 0x53070ce7b0e71075
        .quad   0xcb4579cb6a8c45ab, 0xf8a0c8ed19e7c9c0, 0x0a42061fcfdafdd7, 0x70623f2408db4bc7
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xf8fc37152e5344c0, 0xa0adfaecd4f48a6f, 0x334e955bbbec22d5, 0x6cc98b79bd0a1206
        .quad   0x4bde70cc86a68473, 0x185f93305bc38ff4, 0x12a1d5910c07eec8, 0xbb1632c3a3f6a385
        .quad   0x4e9f736b601eeb15, 0xae24380c59b7785b, 0xc0ed6ed02657f213, 0x8c7da7853d07cae3
        .quad   0x7e90b17f42d39c6a, 0x5cb69d763f0b4a6a, 0xa0afe0e175dabc6e, 0x8df3202046abf150
        .quad   0x5669f93c9f21b487, 0xe2a56976c4aa2ff2, 0x402c6a294af96a5d, 0xfa7f63ccab0dc514
        .quad   0x2c620cbee5b0ed27, 0xcf74dcfe592acd5c, 0x9e7fed2301992ec4, 0x4dc1e459652c80c9
        .quad   0xc74efd5d41e093d2, 0x7eccd4af49223175, 0x1c039e7cf86f1c16, 0xc7768d82dd5ded5a
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x6c49630ca29b6464, 0x228aed50cf6ab02b, 0x1a5d50a0067a2b10, 0xa16b05cb4102af86
        .quad   0x6358ef23c443e4ec, 0xcbde4a8ca3c54c5e, 0xcf4d4b3776265a15, 0x2363c638f3f25d8c
        .quad   0x0b69dd0a6d7282c9, 0x8ef4828ad94df201, 0x3655f6824f9e2877, 0xa4a57f60a3bd1330
        .quad   0x517ccbd0c56455f1, 0x65a42e50baf908c4, 0x738a1b993c0edc59, 0x10a83a9d32e390c3
        .quad   0xa33b5cd7dd29f831, 0xd963dd15c1d0fa17, 0xedfdcbfbb118e268, 0x432bc19c4ad754b9
        .quad   0x79d0b7b279efa596, 0xa4010fef78261585, 0x22099fa6dd650916, 0xe6fc96c0e5c150e8
        .quad   0xf74cce12548d2919, 0xb635971eb226d37a, 0x01a1bad80abac326, 0x57fc98e526682c99
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xdf1dc4092fff895d, 0xce08b9c85c68aee5, 0x228b44f1d865feec, 0xb326396a61661c3c
        .quad   0xbb880073022f8436, 0x75b0dc44618f632d, 0x48ab0c7faf5d4766, 0x9a0f0930b6b964ed
        .quad   0x30d36021f2d63d5a, 0x7d71e76839fba31e, 0x5d3665287bdad78a, 0xb764c1cb52b168a9
        .quad   0x5161cf48b0b87db1, 0x038167e942b47da8, 0xb70d206954dfb9e9, 0xd6c06ef060bcf5e9
        .quad   0xc45514594821b524, 0x95cf67b0a2bebbba, 0x9cc05fe65561344e, 0xdd00005db4c173f4
        .quad   0xb41f98ccab27daf0, 0x551c366c0354a367, 0x39a8aaf296087180, 0x862a68b275e7e858
        .quad   0x1936a10ac45e423d, 0x791646ca4588de2c, 0x7ab9c9177ae23132, 0x83b1d5e2bd04cc73
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x49fb1c8853593ca4, 0xdbb3ee4e38af76f6, 0x74ab9a567dfc37eb, 0x0eaa847408da2f10
        .quad   0xb85236b6afd9bd78, 0x7e4d67924412127d, 0xbaf29ad7b84ea975, 0x4f69e12f46784738
        .quad   0xd125d7122e9e350f, 0xc833a82e6e344577, 0x20c6d519b0841228, 0xf2b4ea0896bd7da9
        .quad   0x378b4cf12315b7b1, 0x648739e2d8a3c8f2, 0xfa8d8292610a54e9, 0x6afe062ad7087ecd
        .quad   0xa970806c00c920b4, 0x14fe34b016241e2b, 0xa3f196c9fe306761, 0xbd0037a82c4dfe17
        .quad   0x9e9f2ab17b6380ca, 0xbfe96699565241c2, 0x49bd9542902e855f, 0xb3d46739eaf5340d
        .quad   0xff0588abf26351bb, 0x3e1250751f273683, 0xa8143cd7ba9f2ac4, 0xe12cc8a56381a758
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xf75c7d5e74b9bcdb, 0xaf65657d7b1f9bfd, 0xfeb5636745e452fc, 0x963c24dae7c1ffc5
        .quad   0x266f7535c31b6e70, 0x408b1d240be9bf9d, 0x12f1f3b650ccb84e, 0x06d1ca3ae21286ed
        .quad   0xd00edc414eabfc00, 0x4f260cec15f11232, 0xb6b7bf5a48ca7d28, 0x863ae11dd647f50a
        .quad   0x21347d9b5fcb43ae, 0x25f76e78a32211cd, 0x1c8a08341ef40d4f, 0x0cf20fc782802874
        .quad   0x4b4b3d11dc0649e7, 0x4524d2a3af7ff066, 0xd8f051ca7b3234b8, 0xa8780d7ea189bc78
        .quad   0x990203946e3e16a5, 0x00b83d4485fb2011, 0x71be76b976c5b756, 0xb77f91b99e7c2300
        .quad   0x41dfd6dcbf57b956, 0x15108c691627fe4a, 0x34415cb708326f77, 0x38aa177df96246dc
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xcd9dc55a122d7d46, 0x5abf0ebadc7528c0, 0xaaaf9b43025a196e, 0x7ab19efaa80ad62b
        .quad   0x53b71e0ed7c19e0a, 0x9271e685cfdba8a3, 0x2c786a97e8ca900c, 0x7b83fdace09014bc
        .quad   0x29863967f223d437, 0x81f58502af2afced, 0xbc43987a1e677b46, 0x30daadf9fa1f4914
        .quad   0x442624375dc0f7ed, 0x30ae6d12343c66c5, 0x82fd632c744a5099, 0xa877c427ec9b9d5e
        .quad   0x897dea9f81bd7da4, 0xe50ce63ed12937a8, 0xcf5ed82f0b4592c7, 0x694ef2cfc223b9c0
        .quad   0xde12f289bbd3c48f, 0x1db86890db733c58, 0xaf1a5c8c00668817, 0x79019f2fcc203e2c
        .quad   0xb19f437d75bd484a, 0x33fd90809c25e05c, 0xc596ea516d3bf82c, 0x0bd9d06b9504ff2a
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xd07b1b3388da2f70, 0xb8dbc9961e3167b0, 0x11706cef602c50a9, 0x8891737705c726f8
        .quad   0x5d129bf1986342c3, 0xb39b2ddea8ed0ee1, 0x1fab475cfc32efe0, 0xde26fa808b0bc9d3
        .quad   0x007210aebf81de62, 0x79b43b818bae7745, 0xd3b9fb03d80b67fc, 0x625dc41f8e369d38
        .quad   0x3c2251502f491a5e, 0xa688f06ee75a5fac, 0x1117c93da5dbb2b9, 0x8989631a5211060c
        .quad   0xc63db0ff593a67b3, 0x7c463f090f78196d, 0x1da48e6ed0c254e3, 0xd4df79fa333894bf
        .quad   0x5ebf60e222f8bf6a, 0x04fe3f589995dcf7, 0xb83e5e9afe11b952, 0xfe5ec1e7c4c73f3c
        .quad   0xca7c40581820d3c8, 0x5500228fce8a9c81, 0xab1b451ee9c6e7ec, 0x8a9d91e85a654bf7
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xfd0b650b91c081ae, 0x07fa204704917f71, 0x57635092361b6b30, 0x99780cdaeabf991b
        .quad   0xd7a6c5e94598f338, 0x3de549a962df5977, 0x4553803e15fdc886, 0xf9747a4ca45d6403
        .quad   0x4c8ba20d77d73555, 0x4cb3db54cfe9e55d, 0xf7172849a3a8db89, 0x6d48dc5f2178947f
        .quad   0xc8cc5d37c2a80bd4, 0xb07300e001b9f2cb, 0x3adf662ce2420ccb, 0x6f3b17b5f7c11692
        .quad   0xa203b683a49ad6ad, 0xae666f5b6c9784d9, 0x829990af53533c97, 0xbc7984669bbb0641
        .quad   0xb4fc1ec65a4c1ee7, 0x564b0ff9dbcab3f8, 0xa1eb0a8b3af4d223, 0x437593bbac351ea2
        .quad   0x9491303214c71e9d, 0xdb4ab7978cf29603, 0xf1be7e03f55abe9f, 0x8e72848f83cf99b7
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xaab6ee9da2e39f14, 0x98b9177ebba4fda7, 0xc780ace23c1df7b8, 0xcb601091ec14be2d
        .quad   0xc12d5e3801bf2558, 0x26bcb3ba11b16010, 0x1b7f42056c9aa2cf, 0x1c347b9dd8de75be
        .quad   0xe149da4d25ea685b, 0x6c4551bece41fa88, 0x5b78ebc7e0e05859, 0x4ec8413ac9b9d4a1
        .quad   0xf418e5a090b9db77, 0x16ecf2f2ef6c9888, 0x90f2e3fbc1a61011, 0x1aed951642484078
        .quad   0xa2e4cba42c276b63, 0x046cd4b403e2d81d, 0x9a5e298cb71ac7b9, 0xb8513646abaadad4
        .quad   0xb0945fb23cff9891, 0x4bd97ccd40835a46, 0x8b0c8a074f9d9594, 0x5732e565d0762f97
        .quad   0x8112de3de90a4102, 0x51145e697edd488b, 0xf3c05f6f96d06364, 0xf84861d631b09ffd
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x418ba608dbbddb1f, 0xcbe2ed861d0115a2, 0x23cfb2ea0a9bcf01, 0xb3bd9cca60625e5b
        .quad   0x17c882b63634b94f, 0x8bcdd2fd7ea8ca29, 0x9c5c367d0267718e, 0x93526b1153538a35
        .quad   0xd1ac87ad9ac4b3d6, 0xe24fa1a078f8dad4, 0x6bb8d4a8e0bd8048, 0xa33ad5fb12774bbe
        .quad   0xdbd1dfaf7bab4ecd, 0x37047d34bf933c43, 0x1d1bed8471d293d0, 0x4d3066e5e8d067a2
        .quad   0xe0f4232d2ebd3004, 0x6baff4ab27a9591d, 0x40de06bcb30fe61c, 0x7ebe8fcfc649ba7c
        .quad   0xb4956c96e14e9f3b, 0xff6889c36bbb374a, 0x1f44fd96d0f1bd92, 0xde4b21d8d8fc1f76
        .quad   0x3bf517ae2487e139, 0x1c0f0dbcd57c6151, 0xd19c442b53cc0170, 0x714db75fb41c8b30
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xab11607591388b86, 0x3b648ac84e08dbcd, 0x82aff4dafa8a2916, 0x408d79898a3dcf06
        .quad   0x96404288d6342604, 0xd1d73c25f8bcda52, 0xf913032fe3d65b82, 0xc830522012f9c979
        .quad   0xb020c6aca6b89d78, 0x5c7e15bd71964f3b, 0xc87e9a0d26fb7a46, 0x8498901377a1b2c2
        .quad   0x5c2b992e90276eb2, 0x9bf1219287169e09, 0x3fdd39da6a5557de, 0xeca3e6ad6cc14459
        .quad   0x701e8d3d1947721c, 0x592eb27d6c7b6950, 0x2262f731b0b42274, 0x392badcd90a47085
        .quad   0x36ce22bd1152d083, 0xc9e1b08a59b09e95, 0xcdfe584481893b32, 0x4374f439d6a024a1
        .quad   0x5781c1c06c3dac55, 0x1b29ba9237c3d8f0, 0x437c5f70e98e7c3d, 0xf8e27a1c6f3508fd
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
