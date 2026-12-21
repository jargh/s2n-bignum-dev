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
// Each table lookup scans the 32 entries of a block's window in full with
// NEON instructions, so the timing and memory access pattern do not depend
// on the scalar. Except for the first two, the scans are interleaved with
// the mixed addition before the one that uses their result. The field
// arithmetic is inline, with scalar instructions in radix 2^56 (8 limbs
// per field element, not fully reduced); the table entries are stored in
// the same form, and the final inversion is a call of a local copy of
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
//              the selected table entry SX, SY, SK (= d * SX * SY) and T6
//   sp + 1024  the scalar word w = 2^(14 - i) * u in round i (8 words)
//   sp + 1096  the result pointer
//   sp + 1104  the table pointer
//   sp + 1112  the round counter
//   sp + 1120  Z in 7 words for the inverse, and its inverse
//
// The local subroutine for the inverse uses 304 bytes below sp.

#define NSPACE 1184

S2N_BN_SYMBOL(edwards448_scalarmulbase_alt):
        CFI_START

// Save registers and make room for temporaries

        CFI_PUSH2N(x19,x20,96)
        CFI_STACKSAVE2X(x21,x22,16,24)
        CFI_STACKSAVE2X(x23,x24,32,40)
        CFI_STACKSAVE2X(x25,x26,48,56)
        CFI_STACKSAVE2X(x27,x28,64,72)
        CFI_STACKSAVE2X(x29,x30,80,88)
        CFI_DEC_SP(NSPACE)

// Save the result pointer and recode the scalar into w (8 words)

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

// The table pointer, and x0 = the point block (accumulator and selection)

#if defined(__ELF__)
        adrp    x2, S2N_BN_SYMBOL(edwards448_scalarmulbase_alt_table)
        add     x2, x2, :lo12:S2N_BN_SYMBOL(edwards448_scalarmulbase_alt_table)
#else
        adrp    x2, S2N_BN_SYMBOL(edwards448_scalarmulbase_alt_table)@PAGE
        add     x2, x2, S2N_BN_SYMBOL(edwards448_scalarmulbase_alt_table)@PAGEOFF
#endif
        str     x2, [sp, #1104]
        add     x0, sp, #512

// The first round (i = 14). The digit computations take from w the index
// and sign of the entry of block m, and x1 = its window. The entry of
// block 4 is selected and becomes the accumulator (Z = 1), the entry of
// block 3 is selected, and then each mixed addition of the selected entry
// selects the next one: blocks 2, 1, 0, then block 4 of the next round
// (after shifting w).

        ldr     x4, [sp, #1064]
        ldr     x5, [sp, #1072]
        ldr     x6, [sp, #1080]
        ubfx    x4, x4, #54, #1
        ubfx    x7, x5, #5, #1
        ubfx    x8, x5, #20, #1
        ubfx    x9, x5, #35, #1
        ubfx    x5, x5, #50, #1
        ubfx    x6, x6, #1, #1
        orr     x4, x4, x7, lsl #1
        orr     x4, x4, x8, lsl #2
        orr     x4, x4, x9, lsl #3
        orr     x4, x4, x5, lsl #4
        sub     x5, x6, #1
        and     x6, x5, #0x1f
        eor     x4, x4, x6
        add     x2, x4, #1
        mov     x3, x5
        ldr     x4, [sp, #1104]
        mov     x1, x4
        CFI_BL(Ledwards448_scalarmulbase_alt_select)
        ldp     x4, x5, [x0, #256]
        and     x6, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x5, x4
        and     x5, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        ldp     x7, x8, [x0, #272]
        add     x4, x7, x4
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x8, x4
        and     x8, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        stp     x7, x8, [x0, #16]
        ldp     x7, x8, [x0, #288]
        add     x4, x7, x4
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x8, x4
        and     x8, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        ldp     x9, x10, [x0, #304]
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
        ldp     x4, x5, [x0, #320]
        ldp     x6, x7, [x0, #336]
        ldp     x8, x9, [x0, #352]
        ldp     x10, x11, [x0, #368]
        stp     x4, x5, [x0, #64]
        stp     x6, x7, [x0, #80]
        stp     x8, x9, [x0, #96]
        stp     x10, x11, [x0, #112]
        mov     x4, #1
        stp     x4, xzr, [x0, #128]
        stp     xzr, xzr, [x0, #144]
        stp     xzr, xzr, [x0, #160]
        stp     xzr, xzr, [x0, #176]
        ldp     x4, x5, [x0, #256]
        ldp     x6, x7, [x0, #272]
        ldp     x8, x9, [x0, #288]
        ldp     x10, x11, [x0, #304]
        ldp     x12, x13, [x0, #320]
        ldp     x14, x15, [x0, #336]
        ldp     x16, x17, [x0, #352]
        ldp     x19, x20, [x0, #368]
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
        ldp     x7, x9, [x0, #256]
        ldp     x10, x11, [x0, #320]
        mul     x12, x7, x11
        umulh   x7, x7, x11
        mul     x11, x9, x10
        umulh   x9, x9, x10
        adds    x10, x12, x11
        adc     x7, x7, x9
        ldp     x9, x11, [x0, #272]
        ldp     x12, x13, [x0, #336]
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
        ldp     x11, x13, [x0, #288]
        ldp     x14, x15, [x0, #352]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x12, x12, x16
        adc     x9, x9, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x11, x12, x11
        adc     x9, x9, x13
        ldp     x12, x13, [x0, #304]
        ldp     x14, x15, [x0, #368]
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
        ldp     x7, x10, [x0, #256]
        ldp     x12, x13, [x0, #336]
        ldp     x14, x15, [x0, #320]
        ldp     x16, x17, [x0, #272]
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
        ldp     x14, x15, [x0, #288]
        ldp     x16, x17, [x0, #368]
        ldp     x19, x20, [x0, #352]
        ldp     x21, x22, [x0, #304]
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
        ldp     x7, x12, [x0, #256]
        ldp     x14, x15, [x0, #336]
        ldp     x16, x17, [x0, #272]
        ldp     x19, x20, [x0, #320]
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
        ldp     x16, x17, [x0, #288]
        ldp     x19, x20, [x0, #368]
        ldp     x21, x22, [x0, #304]
        ldp     x23, x24, [x0, #352]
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
        ldr     x4, [sp, #1056]
        ldr     x5, [sp, #1064]
        ubfx    x6, x4, #28, #1
        ubfx    x7, x4, #43, #1
        ubfx    x4, x4, #58, #1
        ubfx    x8, x5, #9, #1
        ubfx    x9, x5, #24, #1
        ubfx    x5, x5, #39, #1
        orr     x6, x6, x7, lsl #1
        orr     x4, x6, x4, lsl #2
        orr     x4, x4, x8, lsl #3
        orr     x4, x4, x9, lsl #4
        sub     x5, x5, #1
        and     x6, x5, #0x1f
        eor     x4, x4, x6
        add     x2, x4, #1
        mov     x3, x5
        ldr     x4, [sp, #1104]
        mov     x5, #6144
        add     x1, x4, x5
        CFI_BL(Ledwards448_scalarmulbase_alt_select)
        ldr     x4, [sp, #1048]
        ldr     x5, [sp, #1056]
        ubfx    x6, x4, #2, #1
        ubfx    x7, x4, #17, #1
        ubfx    x8, x4, #32, #1
        ubfx    x9, x4, #47, #1
        ubfx    x4, x4, #62, #1
        ubfx    x5, x5, #13, #1
        orr     x6, x6, x7, lsl #1
        orr     x6, x6, x8, lsl #2
        orr     x6, x6, x9, lsl #3
        orr     x4, x6, x4, lsl #4
        sub     x5, x5, #1
        and     x6, x5, #0x1f
        eor     x4, x4, x6
        add     x2, x4, #1
        mov     x3, x5
        ldr     x4, [sp, #1104]
        mov     x5, #12288
        add     x1, x4, x5
        CFI_BL(Ledwards448_scalarmulbase_alt_madd_scan)
        ldr     x4, [sp, #1032]
        ldr     x5, [sp, #1040]
        ubfx    x6, x4, #40, #1
        ubfx    x4, x4, #55, #1
        ubfx    x7, x5, #6, #1
        ubfx    x8, x5, #21, #1
        ubfx    x9, x5, #36, #1
        ubfx    x5, x5, #51, #1
        orr     x4, x6, x4, lsl #1
        orr     x4, x4, x7, lsl #2
        orr     x4, x4, x8, lsl #3
        orr     x4, x4, x9, lsl #4
        sub     x5, x5, #1
        and     x6, x5, #0x1f
        eor     x4, x4, x6
        add     x2, x4, #1
        mov     x3, x5
        ldr     x4, [sp, #1104]
        mov     x5, #18432
        add     x1, x4, x5
        CFI_BL(Ledwards448_scalarmulbase_alt_madd_scan)
        ldr     x4, [sp, #1024]
        ldr     x5, [sp, #1032]
        ubfx    x6, x4, #14, #1
        ubfx    x7, x4, #29, #1
        ubfx    x8, x4, #44, #1
        ubfx    x4, x4, #59, #1
        ubfx    x9, x5, #10, #1
        ubfx    x5, x5, #25, #1
        orr     x6, x6, x7, lsl #1
        orr     x6, x6, x8, lsl #2
        orr     x4, x6, x4, lsl #3
        orr     x4, x4, x9, lsl #4
        sub     x5, x5, #1
        and     x6, x5, #0x1f
        eor     x4, x4, x6
        add     x2, x4, #1
        mov     x3, x5
        ldr     x4, [sp, #1104]
        mov     x5, #24576
        add     x1, x4, x5
        CFI_BL(Ledwards448_scalarmulbase_alt_madd_scan)
        add     x4, sp, #1024
        ldp     x5, x6, [x4]
        ldp     x7, x8, [x4, #16]
        ldp     x9, x10, [x4, #32]
        ldp     x11, x12, [x4, #48]
        lsl     x13, x5, #1
        extr    x5, x6, x5, #63
        extr    x6, x7, x6, #63
        extr    x7, x8, x7, #63
        extr    x8, x9, x8, #63
        extr    x9, x10, x9, #63
        extr    x10, x11, x10, #63
        extr    x11, x12, x11, #63
        stp     x13, x5, [x4]
        stp     x6, x7, [x4, #16]
        stp     x8, x9, [x4, #32]
        stp     x10, x11, [x4, #48]
        ldr     x4, [sp, #1064]
        ldr     x5, [sp, #1072]
        ldr     x6, [sp, #1080]
        ubfx    x4, x4, #54, #1
        ubfx    x7, x5, #5, #1
        ubfx    x8, x5, #20, #1
        ubfx    x9, x5, #35, #1
        ubfx    x5, x5, #50, #1
        ubfx    x6, x6, #1, #1
        orr     x4, x4, x7, lsl #1
        orr     x4, x4, x8, lsl #2
        orr     x4, x4, x9, lsl #3
        orr     x4, x4, x5, lsl #4
        sub     x5, x6, #1
        and     x6, x5, #0x1f
        eor     x4, x4, x6
        add     x2, x4, #1
        mov     x3, x5
        ldr     x4, [sp, #1104]
        mov     x1, x4
        CFI_BL(Ledwards448_scalarmulbase_alt_madd_scan)

// The other 14 rounds (i = 13, ..., 0): a doubling, then the additions of
// the entries of blocks 4, ..., 0, each with the selection of the next. In
// the last round the last selection is not used.

        mov     x2, #13
        str     x2, [sp, #1112]
Ledwards448_scalarmulbase_alt_loop:
        CFI_BL(Ledwards448_scalarmulbase_alt_dbl)
        ldr     x4, [sp, #1056]
        ldr     x5, [sp, #1064]
        ubfx    x6, x4, #28, #1
        ubfx    x7, x4, #43, #1
        ubfx    x4, x4, #58, #1
        ubfx    x8, x5, #9, #1
        ubfx    x9, x5, #24, #1
        ubfx    x5, x5, #39, #1
        orr     x6, x6, x7, lsl #1
        orr     x4, x6, x4, lsl #2
        orr     x4, x4, x8, lsl #3
        orr     x4, x4, x9, lsl #4
        sub     x5, x5, #1
        and     x6, x5, #0x1f
        eor     x4, x4, x6
        add     x2, x4, #1
        mov     x3, x5
        ldr     x4, [sp, #1104]
        mov     x5, #6144
        add     x1, x4, x5
        CFI_BL(Ledwards448_scalarmulbase_alt_madd_scan)
        ldr     x4, [sp, #1048]
        ldr     x5, [sp, #1056]
        ubfx    x6, x4, #2, #1
        ubfx    x7, x4, #17, #1
        ubfx    x8, x4, #32, #1
        ubfx    x9, x4, #47, #1
        ubfx    x4, x4, #62, #1
        ubfx    x5, x5, #13, #1
        orr     x6, x6, x7, lsl #1
        orr     x6, x6, x8, lsl #2
        orr     x6, x6, x9, lsl #3
        orr     x4, x6, x4, lsl #4
        sub     x5, x5, #1
        and     x6, x5, #0x1f
        eor     x4, x4, x6
        add     x2, x4, #1
        mov     x3, x5
        ldr     x4, [sp, #1104]
        mov     x5, #12288
        add     x1, x4, x5
        CFI_BL(Ledwards448_scalarmulbase_alt_madd_scan)
        ldr     x4, [sp, #1032]
        ldr     x5, [sp, #1040]
        ubfx    x6, x4, #40, #1
        ubfx    x4, x4, #55, #1
        ubfx    x7, x5, #6, #1
        ubfx    x8, x5, #21, #1
        ubfx    x9, x5, #36, #1
        ubfx    x5, x5, #51, #1
        orr     x4, x6, x4, lsl #1
        orr     x4, x4, x7, lsl #2
        orr     x4, x4, x8, lsl #3
        orr     x4, x4, x9, lsl #4
        sub     x5, x5, #1
        and     x6, x5, #0x1f
        eor     x4, x4, x6
        add     x2, x4, #1
        mov     x3, x5
        ldr     x4, [sp, #1104]
        mov     x5, #18432
        add     x1, x4, x5
        CFI_BL(Ledwards448_scalarmulbase_alt_madd_scan)
        ldr     x4, [sp, #1024]
        ldr     x5, [sp, #1032]
        ubfx    x6, x4, #14, #1
        ubfx    x7, x4, #29, #1
        ubfx    x8, x4, #44, #1
        ubfx    x4, x4, #59, #1
        ubfx    x9, x5, #10, #1
        ubfx    x5, x5, #25, #1
        orr     x6, x6, x7, lsl #1
        orr     x6, x6, x8, lsl #2
        orr     x4, x6, x4, lsl #3
        orr     x4, x4, x9, lsl #4
        sub     x5, x5, #1
        and     x6, x5, #0x1f
        eor     x4, x4, x6
        add     x2, x4, #1
        mov     x3, x5
        ldr     x4, [sp, #1104]
        mov     x5, #24576
        add     x1, x4, x5
        CFI_BL(Ledwards448_scalarmulbase_alt_madd_scan)
        add     x4, sp, #1024
        ldp     x5, x6, [x4]
        ldp     x7, x8, [x4, #16]
        ldp     x9, x10, [x4, #32]
        ldp     x11, x12, [x4, #48]
        lsl     x13, x5, #1
        extr    x5, x6, x5, #63
        extr    x6, x7, x6, #63
        extr    x7, x8, x7, #63
        extr    x8, x9, x8, #63
        extr    x9, x10, x9, #63
        extr    x10, x11, x10, #63
        extr    x11, x12, x11, #63
        stp     x13, x5, [x4]
        stp     x6, x7, [x4, #16]
        stp     x8, x9, [x4, #32]
        stp     x10, x11, [x4, #48]
        ldr     x4, [sp, #1064]
        ldr     x5, [sp, #1072]
        ldr     x6, [sp, #1080]
        ubfx    x4, x4, #54, #1
        ubfx    x7, x5, #5, #1
        ubfx    x8, x5, #20, #1
        ubfx    x9, x5, #35, #1
        ubfx    x5, x5, #50, #1
        ubfx    x6, x6, #1, #1
        orr     x4, x4, x7, lsl #1
        orr     x4, x4, x8, lsl #2
        orr     x4, x4, x9, lsl #3
        orr     x4, x4, x5, lsl #4
        sub     x5, x6, #1
        and     x6, x5, #0x1f
        eor     x4, x4, x6
        add     x2, x4, #1
        mov     x3, x5
        ldr     x4, [sp, #1104]
        mov     x1, x4
        CFI_BL(Ledwards448_scalarmulbase_alt_madd_scan)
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

        CFI_INC_SP(NSPACE)
        CFI_STACKLOAD2(x29,x30,80)
        CFI_STACKLOAD2(x27,x28,64)
        CFI_STACKLOAD2(x25,x26,48)
        CFI_STACKLOAD2(x23,x24,32)
        CFI_STACKLOAD2(x21,x22,16)
        CFI_POP2N(x19,x20,96)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(edwards448_scalarmulbase_alt)

// Local subroutine: select entry x2 - 1 (1 <= x2 <= 32) of the window at
// x1, negated (x and k replaced by 2 * p_448 - x and 2 * p_448 - k, limb
// by limb) if x3 = -1 (not if x3 = 0), into SX, SY, SK of the point block
// at x0, by a full scan of the window.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmulbase_alt_select)

Ledwards448_scalarmulbase_alt_select:
        CFI_START
        ldr     q0, [x1, #0]
        ldr     q1, [x1, #16]
        ldr     q2, [x1, #32]
        ldr     q3, [x1, #48]
        ldr     q4, [x1, #64]
        ldr     q5, [x1, #80]
        ldr     q6, [x1, #96]
        ldr     q7, [x1, #112]
        ldr     q16, [x1, #128]
        ldr     q17, [x1, #144]
        ldr     q18, [x1, #160]
        ldr     q19, [x1, #176]
        dup     v20.2d, x2
        dup     v21.2d, x3
        mov     x2, #1
        dup     v22.2d, x2
        cmhi    v23.2d, v20.2d, v22.2d
        add     v24.2d, v22.2d, v22.2d
        ldr     q25, [x1, #192]
        bit     v0.16b, v25.16b, v23.16b
        ldr     q25, [x1, #208]
        bit     v1.16b, v25.16b, v23.16b
        ldr     q25, [x1, #224]
        bit     v2.16b, v25.16b, v23.16b
        ldr     q25, [x1, #240]
        bit     v3.16b, v25.16b, v23.16b
        ldr     q25, [x1, #256]
        bit     v4.16b, v25.16b, v23.16b
        ldr     q25, [x1, #272]
        bit     v5.16b, v25.16b, v23.16b
        ldr     q25, [x1, #288]
        bit     v6.16b, v25.16b, v23.16b
        ldr     q25, [x1, #304]
        bit     v7.16b, v25.16b, v23.16b
        ldr     q25, [x1, #320]
        bit     v16.16b, v25.16b, v23.16b
        ldr     q25, [x1, #336]
        bit     v17.16b, v25.16b, v23.16b
        ldr     q25, [x1, #352]
        bit     v18.16b, v25.16b, v23.16b
        ldr     q25, [x1, #368]
        bit     v19.16b, v25.16b, v23.16b
        cmhi    v23.2d, v20.2d, v24.2d
        add     v24.2d, v24.2d, v22.2d
        ldr     q25, [x1, #384]
        bit     v0.16b, v25.16b, v23.16b
        ldr     q25, [x1, #400]
        bit     v1.16b, v25.16b, v23.16b
        ldr     q25, [x1, #416]
        bit     v2.16b, v25.16b, v23.16b
        ldr     q25, [x1, #432]
        bit     v3.16b, v25.16b, v23.16b
        ldr     q25, [x1, #448]
        bit     v4.16b, v25.16b, v23.16b
        ldr     q25, [x1, #464]
        bit     v5.16b, v25.16b, v23.16b
        ldr     q25, [x1, #480]
        bit     v6.16b, v25.16b, v23.16b
        ldr     q25, [x1, #496]
        bit     v7.16b, v25.16b, v23.16b
        ldr     q25, [x1, #512]
        bit     v16.16b, v25.16b, v23.16b
        ldr     q25, [x1, #528]
        bit     v17.16b, v25.16b, v23.16b
        ldr     q25, [x1, #544]
        bit     v18.16b, v25.16b, v23.16b
        ldr     q25, [x1, #560]
        bit     v19.16b, v25.16b, v23.16b
        cmhi    v23.2d, v20.2d, v24.2d
        add     v24.2d, v24.2d, v22.2d
        ldr     q25, [x1, #576]
        bit     v0.16b, v25.16b, v23.16b
        ldr     q25, [x1, #592]
        bit     v1.16b, v25.16b, v23.16b
        ldr     q25, [x1, #608]
        bit     v2.16b, v25.16b, v23.16b
        ldr     q25, [x1, #624]
        bit     v3.16b, v25.16b, v23.16b
        ldr     q25, [x1, #640]
        bit     v4.16b, v25.16b, v23.16b
        ldr     q25, [x1, #656]
        bit     v5.16b, v25.16b, v23.16b
        ldr     q25, [x1, #672]
        bit     v6.16b, v25.16b, v23.16b
        ldr     q25, [x1, #688]
        bit     v7.16b, v25.16b, v23.16b
        ldr     q25, [x1, #704]
        bit     v16.16b, v25.16b, v23.16b
        ldr     q25, [x1, #720]
        bit     v17.16b, v25.16b, v23.16b
        ldr     q25, [x1, #736]
        bit     v18.16b, v25.16b, v23.16b
        ldr     q25, [x1, #752]
        bit     v19.16b, v25.16b, v23.16b
        cmhi    v23.2d, v20.2d, v24.2d
        add     v24.2d, v24.2d, v22.2d
        ldr     q25, [x1, #768]
        bit     v0.16b, v25.16b, v23.16b
        ldr     q25, [x1, #784]
        bit     v1.16b, v25.16b, v23.16b
        ldr     q25, [x1, #800]
        bit     v2.16b, v25.16b, v23.16b
        ldr     q25, [x1, #816]
        bit     v3.16b, v25.16b, v23.16b
        ldr     q25, [x1, #832]
        bit     v4.16b, v25.16b, v23.16b
        ldr     q25, [x1, #848]
        bit     v5.16b, v25.16b, v23.16b
        ldr     q25, [x1, #864]
        bit     v6.16b, v25.16b, v23.16b
        ldr     q25, [x1, #880]
        bit     v7.16b, v25.16b, v23.16b
        ldr     q25, [x1, #896]
        bit     v16.16b, v25.16b, v23.16b
        ldr     q25, [x1, #912]
        bit     v17.16b, v25.16b, v23.16b
        ldr     q25, [x1, #928]
        bit     v18.16b, v25.16b, v23.16b
        ldr     q25, [x1, #944]
        bit     v19.16b, v25.16b, v23.16b
        cmhi    v23.2d, v20.2d, v24.2d
        add     v24.2d, v24.2d, v22.2d
        ldr     q25, [x1, #960]
        bit     v0.16b, v25.16b, v23.16b
        ldr     q25, [x1, #976]
        bit     v1.16b, v25.16b, v23.16b
        ldr     q25, [x1, #992]
        bit     v2.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1008]
        bit     v3.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1024]
        bit     v4.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1040]
        bit     v5.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1056]
        bit     v6.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1072]
        bit     v7.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1088]
        bit     v16.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1104]
        bit     v17.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1120]
        bit     v18.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1136]
        bit     v19.16b, v25.16b, v23.16b
        cmhi    v23.2d, v20.2d, v24.2d
        add     v24.2d, v24.2d, v22.2d
        ldr     q25, [x1, #1152]
        bit     v0.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1168]
        bit     v1.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1184]
        bit     v2.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1200]
        bit     v3.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1216]
        bit     v4.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1232]
        bit     v5.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1248]
        bit     v6.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1264]
        bit     v7.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1280]
        bit     v16.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1296]
        bit     v17.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1312]
        bit     v18.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1328]
        bit     v19.16b, v25.16b, v23.16b
        cmhi    v23.2d, v20.2d, v24.2d
        add     v24.2d, v24.2d, v22.2d
        ldr     q25, [x1, #1344]
        bit     v0.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1360]
        bit     v1.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1376]
        bit     v2.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1392]
        bit     v3.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1408]
        bit     v4.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1424]
        bit     v5.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1440]
        bit     v6.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1456]
        bit     v7.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1472]
        bit     v16.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1488]
        bit     v17.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1504]
        bit     v18.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1520]
        bit     v19.16b, v25.16b, v23.16b
        cmhi    v23.2d, v20.2d, v24.2d
        add     v24.2d, v24.2d, v22.2d
        ldr     q25, [x1, #1536]
        bit     v0.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1552]
        bit     v1.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1568]
        bit     v2.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1584]
        bit     v3.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1600]
        bit     v4.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1616]
        bit     v5.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1632]
        bit     v6.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1648]
        bit     v7.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1664]
        bit     v16.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1680]
        bit     v17.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1696]
        bit     v18.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1712]
        bit     v19.16b, v25.16b, v23.16b
        cmhi    v23.2d, v20.2d, v24.2d
        add     v24.2d, v24.2d, v22.2d
        ldr     q25, [x1, #1728]
        bit     v0.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1744]
        bit     v1.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1760]
        bit     v2.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1776]
        bit     v3.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1792]
        bit     v4.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1808]
        bit     v5.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1824]
        bit     v6.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1840]
        bit     v7.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1856]
        bit     v16.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1872]
        bit     v17.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1888]
        bit     v18.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1904]
        bit     v19.16b, v25.16b, v23.16b
        cmhi    v23.2d, v20.2d, v24.2d
        add     v24.2d, v24.2d, v22.2d
        ldr     q25, [x1, #1920]
        bit     v0.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1936]
        bit     v1.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1952]
        bit     v2.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1968]
        bit     v3.16b, v25.16b, v23.16b
        ldr     q25, [x1, #1984]
        bit     v4.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2000]
        bit     v5.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2016]
        bit     v6.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2032]
        bit     v7.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2048]
        bit     v16.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2064]
        bit     v17.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2080]
        bit     v18.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2096]
        bit     v19.16b, v25.16b, v23.16b
        cmhi    v23.2d, v20.2d, v24.2d
        add     v24.2d, v24.2d, v22.2d
        ldr     q25, [x1, #2112]
        bit     v0.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2128]
        bit     v1.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2144]
        bit     v2.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2160]
        bit     v3.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2176]
        bit     v4.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2192]
        bit     v5.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2208]
        bit     v6.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2224]
        bit     v7.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2240]
        bit     v16.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2256]
        bit     v17.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2272]
        bit     v18.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2288]
        bit     v19.16b, v25.16b, v23.16b
        cmhi    v23.2d, v20.2d, v24.2d
        add     v24.2d, v24.2d, v22.2d
        ldr     q25, [x1, #2304]
        bit     v0.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2320]
        bit     v1.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2336]
        bit     v2.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2352]
        bit     v3.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2368]
        bit     v4.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2384]
        bit     v5.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2400]
        bit     v6.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2416]
        bit     v7.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2432]
        bit     v16.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2448]
        bit     v17.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2464]
        bit     v18.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2480]
        bit     v19.16b, v25.16b, v23.16b
        cmhi    v23.2d, v20.2d, v24.2d
        add     v24.2d, v24.2d, v22.2d
        ldr     q25, [x1, #2496]
        bit     v0.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2512]
        bit     v1.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2528]
        bit     v2.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2544]
        bit     v3.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2560]
        bit     v4.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2576]
        bit     v5.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2592]
        bit     v6.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2608]
        bit     v7.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2624]
        bit     v16.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2640]
        bit     v17.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2656]
        bit     v18.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2672]
        bit     v19.16b, v25.16b, v23.16b
        cmhi    v23.2d, v20.2d, v24.2d
        add     v24.2d, v24.2d, v22.2d
        ldr     q25, [x1, #2688]
        bit     v0.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2704]
        bit     v1.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2720]
        bit     v2.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2736]
        bit     v3.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2752]
        bit     v4.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2768]
        bit     v5.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2784]
        bit     v6.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2800]
        bit     v7.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2816]
        bit     v16.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2832]
        bit     v17.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2848]
        bit     v18.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2864]
        bit     v19.16b, v25.16b, v23.16b
        cmhi    v23.2d, v20.2d, v24.2d
        add     v24.2d, v24.2d, v22.2d
        ldr     q25, [x1, #2880]
        bit     v0.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2896]
        bit     v1.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2912]
        bit     v2.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2928]
        bit     v3.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2944]
        bit     v4.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2960]
        bit     v5.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2976]
        bit     v6.16b, v25.16b, v23.16b
        ldr     q25, [x1, #2992]
        bit     v7.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3008]
        bit     v16.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3024]
        bit     v17.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3040]
        bit     v18.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3056]
        bit     v19.16b, v25.16b, v23.16b
        cmhi    v23.2d, v20.2d, v24.2d
        add     v24.2d, v24.2d, v22.2d
        ldr     q25, [x1, #3072]
        bit     v0.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3088]
        bit     v1.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3104]
        bit     v2.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3120]
        bit     v3.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3136]
        bit     v4.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3152]
        bit     v5.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3168]
        bit     v6.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3184]
        bit     v7.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3200]
        bit     v16.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3216]
        bit     v17.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3232]
        bit     v18.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3248]
        bit     v19.16b, v25.16b, v23.16b
        cmhi    v23.2d, v20.2d, v24.2d
        add     v24.2d, v24.2d, v22.2d
        ldr     q25, [x1, #3264]
        bit     v0.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3280]
        bit     v1.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3296]
        bit     v2.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3312]
        bit     v3.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3328]
        bit     v4.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3344]
        bit     v5.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3360]
        bit     v6.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3376]
        bit     v7.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3392]
        bit     v16.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3408]
        bit     v17.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3424]
        bit     v18.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3440]
        bit     v19.16b, v25.16b, v23.16b
        cmhi    v23.2d, v20.2d, v24.2d
        add     v24.2d, v24.2d, v22.2d
        ldr     q25, [x1, #3456]
        bit     v0.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3472]
        bit     v1.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3488]
        bit     v2.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3504]
        bit     v3.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3520]
        bit     v4.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3536]
        bit     v5.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3552]
        bit     v6.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3568]
        bit     v7.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3584]
        bit     v16.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3600]
        bit     v17.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3616]
        bit     v18.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3632]
        bit     v19.16b, v25.16b, v23.16b
        cmhi    v23.2d, v20.2d, v24.2d
        add     v24.2d, v24.2d, v22.2d
        ldr     q25, [x1, #3648]
        bit     v0.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3664]
        bit     v1.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3680]
        bit     v2.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3696]
        bit     v3.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3712]
        bit     v4.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3728]
        bit     v5.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3744]
        bit     v6.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3760]
        bit     v7.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3776]
        bit     v16.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3792]
        bit     v17.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3808]
        bit     v18.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3824]
        bit     v19.16b, v25.16b, v23.16b
        cmhi    v23.2d, v20.2d, v24.2d
        add     v24.2d, v24.2d, v22.2d
        ldr     q25, [x1, #3840]
        bit     v0.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3856]
        bit     v1.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3872]
        bit     v2.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3888]
        bit     v3.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3904]
        bit     v4.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3920]
        bit     v5.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3936]
        bit     v6.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3952]
        bit     v7.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3968]
        bit     v16.16b, v25.16b, v23.16b
        ldr     q25, [x1, #3984]
        bit     v17.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4000]
        bit     v18.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4016]
        bit     v19.16b, v25.16b, v23.16b
        cmhi    v23.2d, v20.2d, v24.2d
        add     v24.2d, v24.2d, v22.2d
        ldr     q25, [x1, #4032]
        bit     v0.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4048]
        bit     v1.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4064]
        bit     v2.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4080]
        bit     v3.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4096]
        bit     v4.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4112]
        bit     v5.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4128]
        bit     v6.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4144]
        bit     v7.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4160]
        bit     v16.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4176]
        bit     v17.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4192]
        bit     v18.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4208]
        bit     v19.16b, v25.16b, v23.16b
        cmhi    v23.2d, v20.2d, v24.2d
        add     v24.2d, v24.2d, v22.2d
        ldr     q25, [x1, #4224]
        bit     v0.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4240]
        bit     v1.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4256]
        bit     v2.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4272]
        bit     v3.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4288]
        bit     v4.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4304]
        bit     v5.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4320]
        bit     v6.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4336]
        bit     v7.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4352]
        bit     v16.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4368]
        bit     v17.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4384]
        bit     v18.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4400]
        bit     v19.16b, v25.16b, v23.16b
        cmhi    v23.2d, v20.2d, v24.2d
        add     v24.2d, v24.2d, v22.2d
        ldr     q25, [x1, #4416]
        bit     v0.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4432]
        bit     v1.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4448]
        bit     v2.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4464]
        bit     v3.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4480]
        bit     v4.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4496]
        bit     v5.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4512]
        bit     v6.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4528]
        bit     v7.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4544]
        bit     v16.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4560]
        bit     v17.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4576]
        bit     v18.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4592]
        bit     v19.16b, v25.16b, v23.16b
        cmhi    v23.2d, v20.2d, v24.2d
        add     v24.2d, v24.2d, v22.2d
        ldr     q25, [x1, #4608]
        bit     v0.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4624]
        bit     v1.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4640]
        bit     v2.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4656]
        bit     v3.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4672]
        bit     v4.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4688]
        bit     v5.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4704]
        bit     v6.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4720]
        bit     v7.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4736]
        bit     v16.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4752]
        bit     v17.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4768]
        bit     v18.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4784]
        bit     v19.16b, v25.16b, v23.16b
        cmhi    v23.2d, v20.2d, v24.2d
        add     v24.2d, v24.2d, v22.2d
        ldr     q25, [x1, #4800]
        bit     v0.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4816]
        bit     v1.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4832]
        bit     v2.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4848]
        bit     v3.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4864]
        bit     v4.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4880]
        bit     v5.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4896]
        bit     v6.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4912]
        bit     v7.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4928]
        bit     v16.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4944]
        bit     v17.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4960]
        bit     v18.16b, v25.16b, v23.16b
        ldr     q25, [x1, #4976]
        bit     v19.16b, v25.16b, v23.16b
        cmhi    v23.2d, v20.2d, v24.2d
        add     v24.2d, v24.2d, v22.2d
        ldr     q25, [x1, #4992]
        bit     v0.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5008]
        bit     v1.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5024]
        bit     v2.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5040]
        bit     v3.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5056]
        bit     v4.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5072]
        bit     v5.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5088]
        bit     v6.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5104]
        bit     v7.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5120]
        bit     v16.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5136]
        bit     v17.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5152]
        bit     v18.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5168]
        bit     v19.16b, v25.16b, v23.16b
        cmhi    v23.2d, v20.2d, v24.2d
        add     v24.2d, v24.2d, v22.2d
        ldr     q25, [x1, #5184]
        bit     v0.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5200]
        bit     v1.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5216]
        bit     v2.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5232]
        bit     v3.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5248]
        bit     v4.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5264]
        bit     v5.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5280]
        bit     v6.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5296]
        bit     v7.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5312]
        bit     v16.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5328]
        bit     v17.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5344]
        bit     v18.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5360]
        bit     v19.16b, v25.16b, v23.16b
        cmhi    v23.2d, v20.2d, v24.2d
        add     v24.2d, v24.2d, v22.2d
        ldr     q25, [x1, #5376]
        bit     v0.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5392]
        bit     v1.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5408]
        bit     v2.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5424]
        bit     v3.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5440]
        bit     v4.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5456]
        bit     v5.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5472]
        bit     v6.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5488]
        bit     v7.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5504]
        bit     v16.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5520]
        bit     v17.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5536]
        bit     v18.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5552]
        bit     v19.16b, v25.16b, v23.16b
        cmhi    v23.2d, v20.2d, v24.2d
        add     v24.2d, v24.2d, v22.2d
        ldr     q25, [x1, #5568]
        bit     v0.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5584]
        bit     v1.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5600]
        bit     v2.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5616]
        bit     v3.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5632]
        bit     v4.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5648]
        bit     v5.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5664]
        bit     v6.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5680]
        bit     v7.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5696]
        bit     v16.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5712]
        bit     v17.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5728]
        bit     v18.16b, v25.16b, v23.16b
        ldr     q25, [x1, #5744]
        bit     v19.16b, v25.16b, v23.16b
        cmhi    v23.2d, v20.2d, v24.2d
        add     v22.2d, v24.2d, v22.2d
        ldr     q24, [x1, #5760]
        bit     v0.16b, v24.16b, v23.16b
        ldr     q24, [x1, #5776]
        bit     v1.16b, v24.16b, v23.16b
        ldr     q24, [x1, #5792]
        bit     v2.16b, v24.16b, v23.16b
        ldr     q24, [x1, #5808]
        bit     v3.16b, v24.16b, v23.16b
        ldr     q24, [x1, #5824]
        bit     v4.16b, v24.16b, v23.16b
        ldr     q24, [x1, #5840]
        bit     v5.16b, v24.16b, v23.16b
        ldr     q24, [x1, #5856]
        bit     v6.16b, v24.16b, v23.16b
        ldr     q24, [x1, #5872]
        bit     v7.16b, v24.16b, v23.16b
        ldr     q24, [x1, #5888]
        bit     v16.16b, v24.16b, v23.16b
        ldr     q24, [x1, #5904]
        bit     v17.16b, v24.16b, v23.16b
        ldr     q24, [x1, #5920]
        bit     v18.16b, v24.16b, v23.16b
        ldr     q24, [x1, #5936]
        bit     v19.16b, v24.16b, v23.16b
        cmhi    v20.2d, v20.2d, v22.2d
        ldr     q22, [x1, #5952]
        bit     v0.16b, v22.16b, v20.16b
        ldr     q22, [x1, #5968]
        bit     v1.16b, v22.16b, v20.16b
        ldr     q22, [x1, #5984]
        bit     v2.16b, v22.16b, v20.16b
        ldr     q22, [x1, #6000]
        bit     v3.16b, v22.16b, v20.16b
        ldr     q22, [x1, #6016]
        bit     v4.16b, v22.16b, v20.16b
        ldr     q22, [x1, #6032]
        bit     v5.16b, v22.16b, v20.16b
        ldr     q22, [x1, #6048]
        bit     v6.16b, v22.16b, v20.16b
        ldr     q22, [x1, #6064]
        bit     v7.16b, v22.16b, v20.16b
        ldr     q22, [x1, #6080]
        bit     v16.16b, v22.16b, v20.16b
        ldr     q22, [x1, #6096]
        bit     v17.16b, v22.16b, v20.16b
        ldr     q22, [x1, #6112]
        bit     v18.16b, v22.16b, v20.16b
        ldr     q22, [x1, #6128]
        bit     v19.16b, v22.16b, v20.16b
        mov     x2, #0x1fffffffffffffe
        mov     x3, #0x1fffffffffffffc
        dup     v20.2d, x2
        dup     v22.2d, x2
        mov     v22.d[0], x3
        sub     v23.2d, v20.2d, v0.2d
        bit     v0.16b, v23.16b, v21.16b
        sub     v23.2d, v20.2d, v1.2d
        bit     v1.16b, v23.16b, v21.16b
        sub     v23.2d, v22.2d, v2.2d
        bit     v2.16b, v23.16b, v21.16b
        sub     v23.2d, v20.2d, v3.2d
        bit     v3.16b, v23.16b, v21.16b
        sub     v23.2d, v20.2d, v16.2d
        bit     v16.16b, v23.16b, v21.16b
        sub     v23.2d, v20.2d, v17.2d
        bit     v17.16b, v23.16b, v21.16b
        sub     v22.2d, v22.2d, v18.2d
        bit     v18.16b, v22.16b, v21.16b
        sub     v20.2d, v20.2d, v19.2d
        bit     v19.16b, v20.16b, v21.16b
        stp     q0, q1, [x0, #256]
        stp     q2, q3, [x0, #288]
        stp     q4, q5, [x0, #320]
        stp     q6, q7, [x0, #352]
        stp     q16, q17, [x0, #384]
        stp     q18, q19, [x0, #416]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmulbase_alt_select)

// Local subroutine: the mixed addition of the selected entry SX, SY, SK to
// the accumulator X, Y, Z, T of the point block at x0, with the scan for
// the next selection (x1, x2, x3 as for select) interleaved.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmulbase_alt_madd_scan)

Ledwards448_scalarmulbase_alt_madd_scan:
        CFI_START
        ldp     x4, x5, [x0]
        ldp     x6, x7, [x0, #64]
        add     x4, x4, x6
        add     x5, x5, x7
        stp     x4, x5, [sp, #320]
        ldp     x4, x5, [x0, #16]
        ldp     x6, x7, [x0, #80]
        add     x4, x4, x6
        add     x5, x5, x7
        stp     x4, x5, [sp, #336]
        ldp     x4, x5, [x0, #32]
        ldp     x6, x7, [x0, #96]
        add     x4, x4, x6
        add     x5, x5, x7
        stp     x4, x5, [sp, #352]
        ldp     x4, x5, [x0, #48]
        ldp     x6, x7, [x0, #112]
        add     x4, x4, x6
        add     x5, x5, x7
        stp     x4, x5, [sp, #368]
        ldp     x4, x5, [x0, #256]
        ldp     x6, x7, [x0, #320]
        add     x4, x4, x6
        add     x5, x5, x7
        stp     x4, x5, [sp, #384]
        ldp     x4, x5, [x0, #272]
        ldp     x6, x7, [x0, #336]
        add     x4, x4, x6
        add     x5, x5, x7
        stp     x4, x5, [sp, #400]
        ldp     x4, x5, [x0, #288]
        ldp     x6, x7, [x0, #352]
        add     x4, x4, x6
        add     x5, x5, x7
        stp     x4, x5, [sp, #416]
        ldp     x4, x5, [x0, #304]
        ldp     x6, x7, [x0, #368]
        add     x4, x4, x6
        add     x5, x5, x7
        stp     x4, x5, [sp, #432]
        ldp     x4, x5, [x0]
        ldp     x6, x7, [x0, #16]
        ldp     x8, x9, [x0, #32]
        ldp     x10, x11, [x0, #48]
        ldp     x12, x13, [x0, #256]
        ldp     x14, x15, [x0, #272]
        ldp     x16, x17, [x0, #288]
        ldp     x19, x20, [x0, #304]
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
        ldp     x10, x11, [x0, #256]
        mul     x12, x7, x11
        umulh   x7, x7, x11
        mul     x11, x9, x10
        umulh   x9, x9, x10
        adds    x10, x12, x11
        adc     x7, x7, x9
        ldp     x9, x11, [x0, #16]
        ldp     x12, x13, [x0, #272]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        subs    x13, x10, x14
        ldr     q0, [x1, #0]
        sbc     x9, x7, x9
        mul     x14, x11, x12
        ldr     q1, [x1, #16]
        umulh   x11, x11, x12
        subs    x12, x13, x14
        ldr     q2, [x1, #32]
        sbc     x9, x9, x11
        ldp     x11, x13, [sp, #16]
        ldr     q3, [x1, #48]
        ldp     x14, x15, [sp, #48]
        mul     x16, x11, x15
        ldr     q4, [x1, #64]
        umulh   x11, x11, x15
        mul     x15, x13, x14
        ldr     q5, [x1, #80]
        umulh   x13, x13, x14
        adds    x14, x16, x15
        ldr     q6, [x1, #96]
        adc     x11, x11, x13
        adds    x12, x12, x14
        ldr     q7, [x1, #112]
        adc     x9, x9, x11
        subs    x10, x14, x10
        ldr     q16, [x1, #128]
        sbc     x7, x11, x7
        ldp     x11, x13, [sp, #0]
        ldr     q17, [x1, #144]
        ldp     x14, x15, [sp, #32]
        mul     x16, x11, x15
        ldr     q18, [x1, #160]
        umulh   x11, x11, x15
        adds    x10, x10, x16
        ldr     q19, [x1, #176]
        adc     x7, x7, x11
        mul     x11, x13, x14
        dup     v20.2d, x2
        umulh   x2, x13, x14
        adds    x10, x10, x11
        dup     v21.2d, x3
        adc     x2, x7, x2
        ldp     x3, x7, [x0, #32]
        mov     x11, #1
        ldp     x13, x14, [x0, #288]
        mul     x15, x3, x14
        dup     v22.2d, x11
        umulh   x3, x3, x14
        adds    x11, x12, x15
        cmhi    v23.2d, v20.2d, v22.2d
        adc     x3, x9, x3
        mul     x9, x7, x13
        add     v24.2d, v22.2d, v22.2d
        umulh   x7, x7, x13
        adds    x9, x11, x9
        ldr     q25, [x1, #192]
        adc     x3, x3, x7
        ldp     x7, x11, [x0, #48]
        bit     v0.16b, v25.16b, v23.16b
        ldp     x12, x13, [x0, #304]
        mul     x14, x7, x13
        ldr     q25, [x1, #208]
        umulh   x7, x7, x13
        adds    x10, x10, x14
        adc     x2, x2, x7
        bit     v1.16b, v25.16b, v23.16b
        mul     x7, x11, x12
        umulh   x11, x11, x12
        ldr     q25, [x1, #224]
        adds    x7, x10, x7
        adc     x2, x2, x11
        bit     v2.16b, v25.16b, v23.16b
        adds    x5, x9, x5
        adc     x3, x3, xzr
        ldr     q25, [x1, #240]
        and     x9, x5, #0xffffffffffffff
        extr    x3, x3, x5, #56
        bit     v3.16b, v25.16b, v23.16b
        adds    x4, x7, x4
        adc     x2, x2, xzr
        ldr     q25, [x1, #256]
        and     x5, x4, #0xffffffffffffff
        extr    x2, x2, x4, #56
        bit     v4.16b, v25.16b, v23.16b
        ldp     x4, x7, [x0]
        ldp     x10, x11, [x0, #272]
        ldr     q25, [x1, #272]
        ldp     x12, x13, [x0, #256]
        ldp     x14, x15, [x0, #16]
        bit     v5.16b, v25.16b, v23.16b
        mul     x16, x4, x10
        umulh   x4, x4, x10
        ldr     q25, [x1, #288]
        mul     x10, x7, x13
        umulh   x7, x7, x13
        bit     v6.16b, v25.16b, v23.16b
        adds    x10, x16, x10
        adc     x4, x4, x7
        ldr     q25, [x1, #304]
        mul     x7, x14, x12
        umulh   x12, x14, x12
        bit     v7.16b, v25.16b, v23.16b
        adds    x7, x10, x7
        adc     x4, x4, x12
        ldr     q25, [x1, #320]
        mul     x10, x15, x11
        umulh   x11, x15, x11
        bit     v16.16b, v25.16b, v23.16b
        subs    x10, x7, x10
        sbc     x11, x4, x11
        ldr     q25, [x1, #336]
        ldp     x12, x13, [sp, #16]
        ldp     x14, x15, [sp, #48]
        bit     v17.16b, v25.16b, v23.16b
        mul     x16, x13, x15
        umulh   x13, x13, x15
        ldr     q25, [x1, #352]
        adds    x10, x10, x16
        adc     x11, x11, x13
        bit     v18.16b, v25.16b, v23.16b
        subs    x7, x16, x7
        sbc     x4, x13, x4
        ldr     q25, [x1, #368]
        ldp     x13, x15, [sp, #0]
        ldp     x16, x17, [sp, #32]
        bit     v19.16b, v25.16b, v23.16b
        mul     x19, x13, x14
        umulh   x13, x13, x14
        cmhi    v23.2d, v20.2d, v24.2d
        adds    x7, x7, x19
        adc     x4, x4, x13
        add     v24.2d, v24.2d, v22.2d
        mul     x13, x15, x17
        umulh   x14, x15, x17
        ldr     q25, [x1, #384]
        adds    x7, x7, x13
        adc     x4, x4, x14
        mul     x13, x12, x16
        bit     v0.16b, v25.16b, v23.16b
        umulh   x12, x12, x16
        adds    x7, x7, x13
        ldr     q25, [x1, #400]
        adc     x4, x4, x12
        ldp     x12, x13, [x0, #32]
        bit     v1.16b, v25.16b, v23.16b
        ldp     x14, x15, [x0, #304]
        ldp     x16, x17, [x0, #288]
        ldr     q25, [x1, #416]
        ldp     x19, x20, [x0, #48]
        mul     x21, x12, x14
        bit     v2.16b, v25.16b, v23.16b
        umulh   x12, x12, x14
        adds    x10, x10, x21
        ldr     q25, [x1, #432]
        adc     x11, x11, x12
        mul     x12, x13, x17
        bit     v3.16b, v25.16b, v23.16b
        umulh   x13, x13, x17
        adds    x10, x10, x12
        ldr     q25, [x1, #448]
        adc     x11, x11, x13
        mul     x12, x19, x16
        bit     v4.16b, v25.16b, v23.16b
        umulh   x13, x19, x16
        adds    x10, x10, x12
        ldr     q25, [x1, #464]
        adc     x11, x11, x13
        mul     x12, x20, x15
        bit     v5.16b, v25.16b, v23.16b
        umulh   x13, x20, x15
        adds    x7, x7, x12
        ldr     q25, [x1, #480]
        adc     x4, x4, x13
        adds    x3, x10, x3
        bit     v6.16b, v25.16b, v23.16b
        adc     x10, x11, xzr
        and     x11, x3, #0xffffffffffffff
        ldr     q25, [x1, #496]
        extr    x3, x10, x3, #56
        adds    x2, x7, x2
        bit     v7.16b, v25.16b, v23.16b
        adc     x4, x4, xzr
        and     x7, x2, #0xffffffffffffff
        ldr     q25, [x1, #512]
        extr    x2, x4, x2, #56
        ldp     x4, x10, [x0]
        bit     v16.16b, v25.16b, v23.16b
        ldp     x12, x13, [x0, #272]
        ldp     x14, x15, [x0, #16]
        ldr     q25, [x1, #528]
        ldp     x16, x17, [x0, #256]
        mul     x19, x4, x13
        bit     v17.16b, v25.16b, v23.16b
        umulh   x4, x4, x13
        mul     x13, x10, x12
        ldr     q25, [x1, #544]
        umulh   x10, x10, x12
        adds    x12, x19, x13
        bit     v18.16b, v25.16b, v23.16b
        adc     x4, x4, x10
        mul     x10, x14, x17
        ldr     q25, [x1, #560]
        umulh   x13, x14, x17
        adds    x10, x12, x10
        bit     v19.16b, v25.16b, v23.16b
        adc     x4, x4, x13
        mul     x12, x15, x16
        cmhi    v23.2d, v20.2d, v24.2d
        umulh   x13, x15, x16
        adds    x10, x10, x12
        adc     x4, x4, x13
        add     v24.2d, v24.2d, v22.2d
        ldp     x12, x13, [sp, #0]
        ldp     x14, x15, [sp, #48]
        ldr     q25, [x1, #576]
        ldp     x16, x17, [sp, #16]
        ldp     x19, x20, [sp, #32]
        bit     v0.16b, v25.16b, v23.16b
        mul     x21, x12, x15
        umulh   x12, x12, x15
        ldr     q25, [x1, #592]
        mul     x15, x13, x14
        umulh   x13, x13, x14
        bit     v1.16b, v25.16b, v23.16b
        adds    x14, x21, x15
        adc     x12, x12, x13
        ldr     q25, [x1, #608]
        mul     x13, x16, x20
        umulh   x15, x16, x20
        bit     v2.16b, v25.16b, v23.16b
        adds    x13, x14, x13
        adc     x12, x12, x15
        ldr     q25, [x1, #624]
        mul     x14, x17, x19
        umulh   x15, x17, x19
        bit     v3.16b, v25.16b, v23.16b
        adds    x13, x13, x14
        adc     x12, x12, x15
        ldr     q25, [x1, #640]
        subs    x13, x13, x10
        sbc     x12, x12, x4
        bit     v4.16b, v25.16b, v23.16b
        ldp     x14, x15, [x0, #32]
        ldp     x16, x17, [x0, #304]
        ldr     q25, [x1, #656]
        ldp     x19, x20, [x0, #48]
        ldp     x21, x22, [x0, #288]
        bit     v5.16b, v25.16b, v23.16b
        mul     x23, x14, x17
        umulh   x14, x14, x17
        ldr     q25, [x1, #672]
        adds    x10, x10, x23
        adc     x4, x4, x14
        bit     v6.16b, v25.16b, v23.16b
        mul     x14, x15, x16
        umulh   x15, x15, x16
        ldr     q25, [x1, #688]
        adds    x10, x10, x14
        adc     x4, x4, x15
        bit     v7.16b, v25.16b, v23.16b
        mul     x14, x19, x22
        umulh   x15, x19, x22
        ldr     q25, [x1, #704]
        adds    x10, x10, x14
        adc     x4, x4, x15
        bit     v16.16b, v25.16b, v23.16b
        mul     x14, x20, x21
        umulh   x15, x20, x21
        ldr     q25, [x1, #720]
        adds    x10, x10, x14
        adc     x4, x4, x15
        bit     v17.16b, v25.16b, v23.16b
        adds    x3, x10, x3
        adc     x4, x4, xzr
        ldr     q25, [x1, #736]
        and     x10, x3, #0xffffffffffffff
        extr    x3, x4, x3, #56
        bit     v18.16b, v25.16b, v23.16b
        stp     x11, x10, [sp, #144]
        adds    x2, x13, x2
        ldr     q25, [x1, #752]
        adc     x4, x12, xzr
        and     x10, x2, #0xffffffffffffff
        extr    x2, x4, x2, #56
        bit     v19.16b, v25.16b, v23.16b
        stp     x7, x10, [sp, #176]
        add     x3, x6, x3
        cmhi    v23.2d, v20.2d, v24.2d
        add     x3, x3, x2
        add     x2, x8, x2
        add     v24.2d, v24.2d, v22.2d
        and     x4, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        ldr     q25, [x1, #768]
        add     x3, x5, x3
        and     x5, x2, #0xffffffffffffff
        bit     v0.16b, v25.16b, v23.16b
        lsr     x2, x2, #56
        add     x2, x9, x2
        ldr     q25, [x1, #784]
        stp     x5, x2, [sp, #128]
        stp     x4, x3, [sp, #160]
        bit     v1.16b, v25.16b, v23.16b
        ldp     x2, x3, [x0, #64]
        ldp     x4, x5, [x0, #80]
        ldr     q25, [x1, #800]
        ldp     x6, x7, [x0, #96]
        ldp     x8, x9, [x0, #112]
        bit     v2.16b, v25.16b, v23.16b
        ldp     x10, x11, [x0, #320]
        ldp     x12, x13, [x0, #336]
        ldr     q25, [x1, #816]
        ldp     x14, x15, [x0, #352]
        ldp     x16, x17, [x0, #368]
        bit     v3.16b, v25.16b, v23.16b
        add     x19, x2, x6
        add     x20, x3, x7
        ldr     q25, [x1, #832]
        add     x21, x4, x8
        add     x22, x5, x9
        bit     v4.16b, v25.16b, v23.16b
        add     x23, x10, x14
        add     x24, x11, x15
        ldr     q25, [x1, #848]
        add     x25, x12, x16
        add     x26, x13, x17
        bit     v5.16b, v25.16b, v23.16b
        stp     x19, x20, [sp, #0]
        stp     x21, x22, [sp, #16]
        ldr     q25, [x1, #864]
        stp     x23, x24, [sp, #32]
        stp     x25, x26, [sp, #48]
        bit     v6.16b, v25.16b, v23.16b
        mul     x27, x2, x10
        umulh   x2, x2, x10
        ldr     q25, [x1, #880]
        mul     x10, x3, x13
        umulh   x3, x3, x13
        bit     v7.16b, v25.16b, v23.16b
        subs    x10, x27, x10
        sbc     x3, x2, x3
        ldr     q25, [x1, #896]
        mul     x13, x4, x12
        umulh   x4, x4, x12
        bit     v16.16b, v25.16b, v23.16b
        subs    x10, x10, x13
        sbc     x3, x3, x4
        ldr     q25, [x1, #912]
        mul     x4, x5, x11
        umulh   x5, x5, x11
        bit     v17.16b, v25.16b, v23.16b
        subs    x4, x10, x4
        sbc     x3, x3, x5
        ldr     q25, [x1, #928]
        mul     x5, x20, x26
        umulh   x10, x20, x26
        mul     x11, x21, x25
        bit     v18.16b, v25.16b, v23.16b
        umulh   x12, x21, x25
        adds    x5, x5, x11
        ldr     q25, [x1, #944]
        adc     x10, x10, x12
        mul     x11, x22, x24
        bit     v19.16b, v25.16b, v23.16b
        umulh   x12, x22, x24
        adds    x5, x5, x11
        cmhi    v23.2d, v20.2d, v24.2d
        adc     x10, x10, x12
        adds    x4, x4, x5
        add     v24.2d, v24.2d, v22.2d
        adc     x3, x3, x10
        subs    x5, x5, x27
        ldr     q25, [x1, #960]
        sbc     x2, x10, x2
        mul     x10, x19, x23
        bit     v0.16b, v25.16b, v23.16b
        umulh   x11, x19, x23
        adds    x5, x5, x10
        ldr     q25, [x1, #976]
        adc     x2, x2, x11
        mul     x10, x6, x14
        bit     v1.16b, v25.16b, v23.16b
        umulh   x6, x6, x14
        adds    x4, x4, x10
        ldr     q25, [x1, #992]
        adc     x3, x3, x6
        mul     x6, x7, x17
        bit     v2.16b, v25.16b, v23.16b
        umulh   x7, x7, x17
        adds    x5, x5, x6
        ldr     q25, [x1, #1008]
        adc     x2, x2, x7
        mul     x6, x8, x16
        bit     v3.16b, v25.16b, v23.16b
        umulh   x7, x8, x16
        adds    x5, x5, x6
        ldr     q25, [x1, #1024]
        adc     x2, x2, x7
        mul     x6, x9, x15
        bit     v4.16b, v25.16b, v23.16b
        umulh   x7, x9, x15
        adds    x5, x5, x6
        ldr     q25, [x1, #1040]
        adc     x2, x2, x7
        and     x6, x4, #0xffffffffffffff
        bit     v5.16b, v25.16b, v23.16b
        extr    x3, x3, x4, #56
        and     x4, x5, #0xffffffffffffff
        ldr     q25, [x1, #1056]
        extr    x2, x2, x5, #56
        ldp     x5, x7, [x0, #64]
        bit     v6.16b, v25.16b, v23.16b
        ldp     x8, x9, [x0, #320]
        mul     x10, x5, x9
        ldr     q25, [x1, #1072]
        umulh   x5, x5, x9
        mul     x9, x7, x8
        bit     v7.16b, v25.16b, v23.16b
        umulh   x7, x7, x8
        adds    x8, x10, x9
        ldr     q25, [x1, #1088]
        adc     x5, x5, x7
        ldp     x7, x9, [x0, #80]
        bit     v16.16b, v25.16b, v23.16b
        ldp     x10, x11, [x0, #336]
        mul     x12, x7, x11
        ldr     q25, [x1, #1104]
        umulh   x7, x7, x11
        subs    x11, x8, x12
        sbc     x7, x5, x7
        bit     v17.16b, v25.16b, v23.16b
        mul     x12, x9, x10
        umulh   x9, x9, x10
        ldr     q25, [x1, #1120]
        subs    x10, x11, x12
        sbc     x7, x7, x9
        bit     v18.16b, v25.16b, v23.16b
        ldp     x9, x11, [sp, #16]
        ldp     x12, x13, [sp, #48]
        ldr     q25, [x1, #1136]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        bit     v19.16b, v25.16b, v23.16b
        mul     x13, x11, x12
        umulh   x11, x11, x12
        cmhi    v23.2d, v20.2d, v24.2d
        adds    x12, x14, x13
        adc     x9, x9, x11
        add     v24.2d, v24.2d, v22.2d
        adds    x10, x10, x12
        adc     x7, x7, x9
        ldr     q25, [x1, #1152]
        subs    x8, x12, x8
        sbc     x5, x9, x5
        bit     v0.16b, v25.16b, v23.16b
        ldp     x9, x11, [sp, #0]
        ldp     x12, x13, [sp, #32]
        ldr     q25, [x1, #1168]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        bit     v1.16b, v25.16b, v23.16b
        adds    x8, x8, x14
        adc     x5, x5, x9
        ldr     q25, [x1, #1184]
        mul     x9, x11, x12
        umulh   x11, x11, x12
        bit     v2.16b, v25.16b, v23.16b
        adds    x8, x8, x9
        adc     x5, x5, x11
        ldr     q25, [x1, #1200]
        ldp     x9, x11, [x0, #96]
        ldp     x12, x13, [x0, #352]
        bit     v3.16b, v25.16b, v23.16b
        mul     x14, x9, x13
        umulh   x9, x9, x13
        ldr     q25, [x1, #1216]
        adds    x10, x10, x14
        adc     x7, x7, x9
        bit     v4.16b, v25.16b, v23.16b
        mul     x9, x11, x12
        umulh   x11, x11, x12
        ldr     q25, [x1, #1232]
        adds    x9, x10, x9
        adc     x7, x7, x11
        bit     v5.16b, v25.16b, v23.16b
        ldp     x10, x11, [x0, #112]
        ldp     x12, x13, [x0, #368]
        ldr     q25, [x1, #1248]
        mul     x14, x10, x13
        umulh   x10, x10, x13
        bit     v6.16b, v25.16b, v23.16b
        adds    x8, x8, x14
        adc     x5, x5, x10
        ldr     q25, [x1, #1264]
        mul     x10, x11, x12
        umulh   x11, x11, x12
        bit     v7.16b, v25.16b, v23.16b
        adds    x8, x8, x10
        adc     x5, x5, x11
        ldr     q25, [x1, #1280]
        adds    x3, x9, x3
        adc     x7, x7, xzr
        and     x9, x3, #0xffffffffffffff
        bit     v16.16b, v25.16b, v23.16b
        extr    x3, x7, x3, #56
        adds    x2, x8, x2
        ldr     q25, [x1, #1296]
        adc     x5, x5, xzr
        and     x7, x2, #0xffffffffffffff
        bit     v17.16b, v25.16b, v23.16b
        extr    x2, x5, x2, #56
        ldp     x5, x8, [x0, #64]
        ldr     q25, [x1, #1312]
        ldp     x10, x11, [x0, #336]
        ldp     x12, x13, [x0, #320]
        bit     v18.16b, v25.16b, v23.16b
        ldp     x14, x15, [x0, #80]
        mul     x16, x5, x10
        ldr     q25, [x1, #1328]
        umulh   x5, x5, x10
        mul     x10, x8, x13
        bit     v19.16b, v25.16b, v23.16b
        umulh   x8, x8, x13
        adds    x10, x16, x10
        cmhi    v23.2d, v20.2d, v24.2d
        adc     x5, x5, x8
        mul     x8, x14, x12
        add     v24.2d, v24.2d, v22.2d
        umulh   x12, x14, x12
        adds    x8, x10, x8
        ldr     q25, [x1, #1344]
        adc     x5, x5, x12
        mul     x10, x15, x11
        bit     v0.16b, v25.16b, v23.16b
        umulh   x11, x15, x11
        subs    x10, x8, x10
        ldr     q25, [x1, #1360]
        sbc     x11, x5, x11
        ldp     x12, x13, [sp, #16]
        bit     v1.16b, v25.16b, v23.16b
        ldp     x14, x15, [sp, #48]
        mul     x16, x13, x15
        ldr     q25, [x1, #1376]
        umulh   x13, x13, x15
        adds    x10, x10, x16
        bit     v2.16b, v25.16b, v23.16b
        adc     x11, x11, x13
        subs    x8, x16, x8
        ldr     q25, [x1, #1392]
        sbc     x5, x13, x5
        ldp     x13, x15, [sp, #0]
        bit     v3.16b, v25.16b, v23.16b
        ldp     x16, x17, [sp, #32]
        mul     x19, x13, x14
        ldr     q25, [x1, #1408]
        umulh   x13, x13, x14
        adds    x8, x8, x19
        bit     v4.16b, v25.16b, v23.16b
        adc     x5, x5, x13
        mul     x13, x15, x17
        ldr     q25, [x1, #1424]
        umulh   x14, x15, x17
        adds    x8, x8, x13
        bit     v5.16b, v25.16b, v23.16b
        adc     x5, x5, x14
        mul     x13, x12, x16
        ldr     q25, [x1, #1440]
        umulh   x12, x12, x16
        adds    x8, x8, x13
        bit     v6.16b, v25.16b, v23.16b
        adc     x5, x5, x12
        ldp     x12, x13, [x0, #96]
        ldr     q25, [x1, #1456]
        ldp     x14, x15, [x0, #368]
        ldp     x16, x17, [x0, #352]
        bit     v7.16b, v25.16b, v23.16b
        ldp     x19, x20, [x0, #112]
        mul     x21, x12, x14
        umulh   x12, x12, x14
        ldr     q25, [x1, #1472]
        adds    x10, x10, x21
        adc     x11, x11, x12
        bit     v16.16b, v25.16b, v23.16b
        mul     x12, x13, x17
        umulh   x13, x13, x17
        ldr     q25, [x1, #1488]
        adds    x10, x10, x12
        adc     x11, x11, x13
        bit     v17.16b, v25.16b, v23.16b
        mul     x12, x19, x16
        umulh   x13, x19, x16
        ldr     q25, [x1, #1504]
        adds    x10, x10, x12
        adc     x11, x11, x13
        bit     v18.16b, v25.16b, v23.16b
        mul     x12, x20, x15
        umulh   x13, x20, x15
        ldr     q25, [x1, #1520]
        adds    x8, x8, x12
        adc     x5, x5, x13
        bit     v19.16b, v25.16b, v23.16b
        adds    x3, x10, x3
        adc     x10, x11, xzr
        cmhi    v23.2d, v20.2d, v24.2d
        and     x11, x3, #0xffffffffffffff
        extr    x3, x10, x3, #56
        add     v24.2d, v24.2d, v22.2d
        adds    x2, x8, x2
        adc     x5, x5, xzr
        ldr     q25, [x1, #1536]
        and     x8, x2, #0xffffffffffffff
        extr    x2, x5, x2, #56
        bit     v0.16b, v25.16b, v23.16b
        ldp     x5, x10, [x0, #64]
        ldp     x12, x13, [x0, #336]
        ldr     q25, [x1, #1552]
        ldp     x14, x15, [x0, #80]
        ldp     x16, x17, [x0, #320]
        bit     v1.16b, v25.16b, v23.16b
        mul     x19, x5, x13
        umulh   x5, x5, x13
        ldr     q25, [x1, #1568]
        mul     x13, x10, x12
        umulh   x10, x10, x12
        bit     v2.16b, v25.16b, v23.16b
        adds    x12, x19, x13
        adc     x5, x5, x10
        ldr     q25, [x1, #1584]
        mul     x10, x14, x17
        umulh   x13, x14, x17
        bit     v3.16b, v25.16b, v23.16b
        adds    x10, x12, x10
        adc     x5, x5, x13
        ldr     q25, [x1, #1600]
        mul     x12, x15, x16
        umulh   x13, x15, x16
        bit     v4.16b, v25.16b, v23.16b
        adds    x10, x10, x12
        adc     x5, x5, x13
        ldr     q25, [x1, #1616]
        ldp     x12, x13, [sp, #0]
        ldp     x14, x15, [sp, #48]
        bit     v5.16b, v25.16b, v23.16b
        ldp     x16, x17, [sp, #16]
        ldp     x19, x20, [sp, #32]
        ldr     q25, [x1, #1632]
        mul     x21, x12, x15
        umulh   x12, x12, x15
        bit     v6.16b, v25.16b, v23.16b
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x21, x15
        ldr     q25, [x1, #1648]
        adc     x12, x12, x13
        mul     x13, x16, x20
        bit     v7.16b, v25.16b, v23.16b
        umulh   x15, x16, x20
        adds    x13, x14, x13
        ldr     q25, [x1, #1664]
        adc     x12, x12, x15
        mul     x14, x17, x19
        bit     v16.16b, v25.16b, v23.16b
        umulh   x15, x17, x19
        adds    x13, x13, x14
        ldr     q25, [x1, #1680]
        adc     x12, x12, x15
        subs    x13, x13, x10
        bit     v17.16b, v25.16b, v23.16b
        sbc     x12, x12, x5
        ldp     x14, x15, [x0, #96]
        ldr     q25, [x1, #1696]
        ldp     x16, x17, [x0, #368]
        ldp     x19, x20, [x0, #112]
        bit     v18.16b, v25.16b, v23.16b
        ldp     x21, x22, [x0, #352]
        mul     x23, x14, x17
        ldr     q25, [x1, #1712]
        umulh   x14, x14, x17
        adds    x10, x10, x23
        bit     v19.16b, v25.16b, v23.16b
        adc     x5, x5, x14
        mul     x14, x15, x16
        cmhi    v23.2d, v20.2d, v24.2d
        umulh   x15, x15, x16
        adds    x10, x10, x14
        add     v24.2d, v24.2d, v22.2d
        adc     x5, x5, x15
        mul     x14, x19, x22
        ldr     q25, [x1, #1728]
        umulh   x15, x19, x22
        adds    x10, x10, x14
        bit     v0.16b, v25.16b, v23.16b
        adc     x5, x5, x15
        mul     x14, x20, x21
        ldr     q25, [x1, #1744]
        umulh   x15, x20, x21
        adds    x10, x10, x14
        bit     v1.16b, v25.16b, v23.16b
        adc     x5, x5, x15
        adds    x3, x10, x3
        ldr     q25, [x1, #1760]
        adc     x5, x5, xzr
        and     x10, x3, #0xffffffffffffff
        bit     v2.16b, v25.16b, v23.16b
        extr    x3, x5, x3, #56
        stp     x11, x10, [sp, #208]
        ldr     q25, [x1, #1776]
        adds    x2, x13, x2
        adc     x5, x12, xzr
        bit     v3.16b, v25.16b, v23.16b
        and     x10, x2, #0xffffffffffffff
        extr    x2, x5, x2, #56
        ldr     q25, [x1, #1792]
        stp     x8, x10, [sp, #240]
        add     x3, x4, x3
        bit     v4.16b, v25.16b, v23.16b
        add     x3, x3, x2
        add     x2, x6, x2
        ldr     q25, [x1, #1808]
        and     x4, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        bit     v5.16b, v25.16b, v23.16b
        add     x3, x7, x3
        and     x5, x2, #0xffffffffffffff
        lsr     x2, x2, #56
        ldr     q25, [x1, #1824]
        add     x2, x9, x2
        stp     x5, x2, [sp, #192]
        bit     v6.16b, v25.16b, v23.16b
        stp     x4, x3, [sp, #224]
        ldp     x2, x3, [x0, #192]
        ldr     q25, [x1, #1840]
        ldp     x4, x5, [x0, #208]
        ldp     x6, x7, [x0, #224]
        bit     v7.16b, v25.16b, v23.16b
        ldp     x8, x9, [x0, #240]
        ldp     x10, x11, [x0, #384]
        ldr     q25, [x1, #1856]
        ldp     x12, x13, [x0, #400]
        ldp     x14, x15, [x0, #416]
        bit     v16.16b, v25.16b, v23.16b
        ldp     x16, x17, [x0, #432]
        add     x19, x2, x6
        ldr     q25, [x1, #1872]
        add     x20, x3, x7
        add     x21, x4, x8
        bit     v17.16b, v25.16b, v23.16b
        add     x22, x5, x9
        add     x23, x10, x14
        ldr     q25, [x1, #1888]
        add     x24, x11, x15
        add     x25, x12, x16
        bit     v18.16b, v25.16b, v23.16b
        add     x26, x13, x17
        stp     x19, x20, [sp, #0]
        ldr     q25, [x1, #1904]
        stp     x21, x22, [sp, #16]
        stp     x23, x24, [sp, #32]
        bit     v19.16b, v25.16b, v23.16b
        stp     x25, x26, [sp, #48]
        mul     x27, x2, x10
        cmhi    v23.2d, v20.2d, v24.2d
        umulh   x2, x2, x10
        mul     x10, x3, x13
        add     v24.2d, v24.2d, v22.2d
        umulh   x3, x3, x13
        subs    x10, x27, x10
        ldr     q25, [x1, #1920]
        sbc     x3, x2, x3
        mul     x13, x4, x12
        bit     v0.16b, v25.16b, v23.16b
        umulh   x4, x4, x12
        subs    x10, x10, x13
        ldr     q25, [x1, #1936]
        sbc     x3, x3, x4
        mul     x4, x5, x11
        bit     v1.16b, v25.16b, v23.16b
        umulh   x5, x5, x11
        subs    x4, x10, x4
        ldr     q25, [x1, #1952]
        sbc     x3, x3, x5
        mul     x5, x20, x26
        bit     v2.16b, v25.16b, v23.16b
        umulh   x10, x20, x26
        mul     x11, x21, x25
        ldr     q25, [x1, #1968]
        umulh   x12, x21, x25
        adds    x5, x5, x11
        bit     v3.16b, v25.16b, v23.16b
        adc     x10, x10, x12
        mul     x11, x22, x24
        ldr     q25, [x1, #1984]
        umulh   x12, x22, x24
        adds    x5, x5, x11
        bit     v4.16b, v25.16b, v23.16b
        adc     x10, x10, x12
        adds    x4, x4, x5
        adc     x3, x3, x10
        ldr     q25, [x1, #2000]
        subs    x5, x5, x27
        sbc     x2, x10, x2
        bit     v5.16b, v25.16b, v23.16b
        mul     x10, x19, x23
        umulh   x11, x19, x23
        ldr     q25, [x1, #2016]
        adds    x5, x5, x10
        adc     x2, x2, x11
        bit     v6.16b, v25.16b, v23.16b
        mul     x10, x6, x14
        umulh   x6, x6, x14
        ldr     q25, [x1, #2032]
        adds    x4, x4, x10
        adc     x3, x3, x6
        bit     v7.16b, v25.16b, v23.16b
        mul     x6, x7, x17
        umulh   x7, x7, x17
        ldr     q25, [x1, #2048]
        adds    x5, x5, x6
        adc     x2, x2, x7
        bit     v16.16b, v25.16b, v23.16b
        mul     x6, x8, x16
        umulh   x7, x8, x16
        ldr     q25, [x1, #2064]
        adds    x5, x5, x6
        adc     x2, x2, x7
        bit     v17.16b, v25.16b, v23.16b
        mul     x6, x9, x15
        umulh   x7, x9, x15
        ldr     q25, [x1, #2080]
        adds    x5, x5, x6
        adc     x2, x2, x7
        bit     v18.16b, v25.16b, v23.16b
        and     x6, x4, #0xffffffffffffff
        extr    x3, x3, x4, #56
        ldr     q25, [x1, #2096]
        and     x4, x5, #0xffffffffffffff
        extr    x2, x2, x5, #56
        bit     v19.16b, v25.16b, v23.16b
        ldp     x5, x7, [x0, #192]
        ldp     x8, x9, [x0, #384]
        cmhi    v23.2d, v20.2d, v24.2d
        mul     x10, x5, x9
        umulh   x5, x5, x9
        add     v24.2d, v24.2d, v22.2d
        mul     x9, x7, x8
        umulh   x7, x7, x8
        ldr     q25, [x1, #2112]
        adds    x8, x10, x9
        adc     x5, x5, x7
        bit     v0.16b, v25.16b, v23.16b
        ldp     x7, x9, [x0, #208]
        ldp     x10, x11, [x0, #400]
        ldr     q25, [x1, #2128]
        mul     x12, x7, x11
        umulh   x7, x7, x11
        bit     v1.16b, v25.16b, v23.16b
        subs    x11, x8, x12
        sbc     x7, x5, x7
        ldr     q25, [x1, #2144]
        mul     x12, x9, x10
        umulh   x9, x9, x10
        bit     v2.16b, v25.16b, v23.16b
        subs    x10, x11, x12
        sbc     x7, x7, x9
        ldr     q25, [x1, #2160]
        ldp     x9, x11, [sp, #16]
        ldp     x12, x13, [sp, #48]
        bit     v3.16b, v25.16b, v23.16b
        mul     x14, x9, x13
        umulh   x9, x9, x13
        mul     x13, x11, x12
        ldr     q25, [x1, #2176]
        umulh   x11, x11, x12
        adds    x12, x14, x13
        bit     v4.16b, v25.16b, v23.16b
        adc     x9, x9, x11
        adds    x10, x10, x12
        ldr     q25, [x1, #2192]
        adc     x7, x7, x9
        subs    x8, x12, x8
        bit     v5.16b, v25.16b, v23.16b
        sbc     x5, x9, x5
        ldp     x9, x11, [sp, #0]
        ldr     q25, [x1, #2208]
        ldp     x12, x13, [sp, #32]
        mul     x14, x9, x13
        bit     v6.16b, v25.16b, v23.16b
        umulh   x9, x9, x13
        adds    x8, x8, x14
        ldr     q25, [x1, #2224]
        adc     x5, x5, x9
        mul     x9, x11, x12
        bit     v7.16b, v25.16b, v23.16b
        umulh   x11, x11, x12
        adds    x8, x8, x9
        ldr     q25, [x1, #2240]
        adc     x5, x5, x11
        ldp     x9, x11, [x0, #224]
        bit     v16.16b, v25.16b, v23.16b
        ldp     x12, x13, [x0, #416]
        mul     x14, x9, x13
        ldr     q25, [x1, #2256]
        umulh   x9, x9, x13
        adds    x10, x10, x14
        bit     v17.16b, v25.16b, v23.16b
        adc     x7, x7, x9
        mul     x9, x11, x12
        ldr     q25, [x1, #2272]
        umulh   x11, x11, x12
        adds    x9, x10, x9
        bit     v18.16b, v25.16b, v23.16b
        adc     x7, x7, x11
        ldp     x10, x11, [x0, #240]
        ldr     q25, [x1, #2288]
        ldp     x12, x13, [x0, #432]
        mul     x14, x10, x13
        bit     v19.16b, v25.16b, v23.16b
        umulh   x10, x10, x13
        adds    x8, x8, x14
        cmhi    v23.2d, v20.2d, v24.2d
        adc     x5, x5, x10
        mul     x10, x11, x12
        add     v24.2d, v24.2d, v22.2d
        umulh   x11, x11, x12
        adds    x8, x8, x10
        ldr     q25, [x1, #2304]
        adc     x5, x5, x11
        adds    x3, x9, x3
        bit     v0.16b, v25.16b, v23.16b
        adc     x7, x7, xzr
        and     x9, x3, #0xffffffffffffff
        ldr     q25, [x1, #2320]
        extr    x3, x7, x3, #56
        adds    x2, x8, x2
        bit     v1.16b, v25.16b, v23.16b
        adc     x5, x5, xzr
        and     x7, x2, #0xffffffffffffff
        ldr     q25, [x1, #2336]
        extr    x2, x5, x2, #56
        ldp     x5, x8, [x0, #192]
        bit     v2.16b, v25.16b, v23.16b
        ldp     x10, x11, [x0, #400]
        ldp     x12, x13, [x0, #384]
        ldp     x14, x15, [x0, #208]
        ldr     q25, [x1, #2352]
        mul     x16, x5, x10
        umulh   x5, x5, x10
        bit     v3.16b, v25.16b, v23.16b
        mul     x10, x8, x13
        umulh   x8, x8, x13
        ldr     q25, [x1, #2368]
        adds    x10, x16, x10
        adc     x5, x5, x8
        bit     v4.16b, v25.16b, v23.16b
        mul     x8, x14, x12
        umulh   x12, x14, x12
        ldr     q25, [x1, #2384]
        adds    x8, x10, x8
        adc     x5, x5, x12
        bit     v5.16b, v25.16b, v23.16b
        mul     x10, x15, x11
        umulh   x11, x15, x11
        ldr     q25, [x1, #2400]
        subs    x10, x8, x10
        sbc     x11, x5, x11
        bit     v6.16b, v25.16b, v23.16b
        ldp     x12, x13, [sp, #16]
        ldp     x14, x15, [sp, #48]
        ldr     q25, [x1, #2416]
        mul     x16, x13, x15
        umulh   x13, x13, x15
        bit     v7.16b, v25.16b, v23.16b
        adds    x10, x10, x16
        adc     x11, x11, x13
        ldr     q25, [x1, #2432]
        subs    x8, x16, x8
        sbc     x5, x13, x5
        bit     v16.16b, v25.16b, v23.16b
        ldp     x13, x15, [sp, #0]
        ldp     x16, x17, [sp, #32]
        ldr     q25, [x1, #2448]
        mul     x19, x13, x14
        umulh   x13, x13, x14
        bit     v17.16b, v25.16b, v23.16b
        adds    x8, x8, x19
        adc     x5, x5, x13
        ldr     q25, [x1, #2464]
        mul     x13, x15, x17
        umulh   x14, x15, x17
        bit     v18.16b, v25.16b, v23.16b
        adds    x8, x8, x13
        adc     x5, x5, x14
        ldr     q25, [x1, #2480]
        mul     x13, x12, x16
        umulh   x12, x12, x16
        bit     v19.16b, v25.16b, v23.16b
        adds    x8, x8, x13
        adc     x5, x5, x12
        cmhi    v23.2d, v20.2d, v24.2d
        ldp     x12, x13, [x0, #224]
        ldp     x14, x15, [x0, #432]
        add     v24.2d, v24.2d, v22.2d
        ldp     x16, x17, [x0, #416]
        ldp     x19, x20, [x0, #240]
        ldr     q25, [x1, #2496]
        mul     x21, x12, x14
        umulh   x12, x12, x14
        bit     v0.16b, v25.16b, v23.16b
        adds    x10, x10, x21
        adc     x11, x11, x12
        ldr     q25, [x1, #2512]
        mul     x12, x13, x17
        umulh   x13, x13, x17
        bit     v1.16b, v25.16b, v23.16b
        adds    x10, x10, x12
        adc     x11, x11, x13
        ldr     q25, [x1, #2528]
        mul     x12, x19, x16
        umulh   x13, x19, x16
        adds    x10, x10, x12
        bit     v2.16b, v25.16b, v23.16b
        adc     x11, x11, x13
        mul     x12, x20, x15
        ldr     q25, [x1, #2544]
        umulh   x13, x20, x15
        adds    x8, x8, x12
        bit     v3.16b, v25.16b, v23.16b
        adc     x5, x5, x13
        adds    x3, x10, x3
        ldr     q25, [x1, #2560]
        adc     x10, x11, xzr
        and     x11, x3, #0xffffffffffffff
        bit     v4.16b, v25.16b, v23.16b
        extr    x3, x10, x3, #56
        adds    x2, x8, x2
        ldr     q25, [x1, #2576]
        adc     x5, x5, xzr
        and     x8, x2, #0xffffffffffffff
        bit     v5.16b, v25.16b, v23.16b
        extr    x2, x5, x2, #56
        ldp     x5, x10, [x0, #192]
        ldr     q25, [x1, #2592]
        ldp     x12, x13, [x0, #400]
        ldp     x14, x15, [x0, #208]
        bit     v6.16b, v25.16b, v23.16b
        ldp     x16, x17, [x0, #384]
        mul     x19, x5, x13
        ldr     q25, [x1, #2608]
        umulh   x5, x5, x13
        mul     x13, x10, x12
        bit     v7.16b, v25.16b, v23.16b
        umulh   x10, x10, x12
        adds    x12, x19, x13
        ldr     q25, [x1, #2624]
        adc     x5, x5, x10
        mul     x10, x14, x17
        bit     v16.16b, v25.16b, v23.16b
        umulh   x13, x14, x17
        adds    x10, x12, x10
        ldr     q25, [x1, #2640]
        adc     x5, x5, x13
        mul     x12, x15, x16
        bit     v17.16b, v25.16b, v23.16b
        umulh   x13, x15, x16
        adds    x10, x10, x12
        ldr     q25, [x1, #2656]
        adc     x5, x5, x13
        ldp     x12, x13, [sp, #0]
        bit     v18.16b, v25.16b, v23.16b
        ldp     x14, x15, [sp, #48]
        ldp     x16, x17, [sp, #16]
        ldr     q25, [x1, #2672]
        ldp     x19, x20, [sp, #32]
        mul     x21, x12, x15
        bit     v19.16b, v25.16b, v23.16b
        umulh   x12, x12, x15
        mul     x15, x13, x14
        cmhi    v23.2d, v20.2d, v24.2d
        umulh   x13, x13, x14
        adds    x14, x21, x15
        add     v24.2d, v24.2d, v22.2d
        adc     x12, x12, x13
        mul     x13, x16, x20
        ldr     q25, [x1, #2688]
        umulh   x15, x16, x20
        adds    x13, x14, x13
        bit     v0.16b, v25.16b, v23.16b
        adc     x12, x12, x15
        mul     x14, x17, x19
        ldr     q25, [x1, #2704]
        umulh   x15, x17, x19
        adds    x13, x13, x14
        adc     x12, x12, x15
        bit     v1.16b, v25.16b, v23.16b
        subs    x13, x13, x10
        sbc     x12, x12, x5
        ldr     q25, [x1, #2720]
        ldp     x14, x15, [x0, #224]
        ldp     x16, x17, [x0, #432]
        bit     v2.16b, v25.16b, v23.16b
        ldp     x19, x20, [x0, #240]
        ldp     x21, x22, [x0, #416]
        ldr     q25, [x1, #2736]
        mul     x23, x14, x17
        umulh   x14, x14, x17
        bit     v3.16b, v25.16b, v23.16b
        adds    x10, x10, x23
        adc     x5, x5, x14
        ldr     q25, [x1, #2752]
        mul     x14, x15, x16
        umulh   x15, x15, x16
        bit     v4.16b, v25.16b, v23.16b
        adds    x10, x10, x14
        adc     x5, x5, x15
        ldr     q25, [x1, #2768]
        mul     x14, x19, x22
        umulh   x15, x19, x22
        bit     v5.16b, v25.16b, v23.16b
        adds    x10, x10, x14
        adc     x5, x5, x15
        ldr     q25, [x1, #2784]
        mul     x14, x20, x21
        umulh   x15, x20, x21
        bit     v6.16b, v25.16b, v23.16b
        adds    x10, x10, x14
        adc     x5, x5, x15
        ldr     q25, [x1, #2800]
        adds    x3, x10, x3
        adc     x5, x5, xzr
        bit     v7.16b, v25.16b, v23.16b
        and     x10, x3, #0xffffffffffffff
        extr    x3, x5, x3, #56
        ldr     q25, [x1, #2816]
        stp     x11, x10, [sp, #272]
        adds    x2, x13, x2
        bit     v16.16b, v25.16b, v23.16b
        adc     x5, x12, xzr
        and     x10, x2, #0xffffffffffffff
        ldr     q25, [x1, #2832]
        extr    x2, x5, x2, #56
        stp     x8, x10, [sp, #304]
        bit     v17.16b, v25.16b, v23.16b
        add     x3, x4, x3
        add     x3, x3, x2
        ldr     q25, [x1, #2848]
        add     x2, x6, x2
        and     x4, x3, #0xffffffffffffff
        bit     v18.16b, v25.16b, v23.16b
        lsr     x3, x3, #56
        add     x3, x7, x3
        ldr     q25, [x1, #2864]
        and     x5, x2, #0xffffffffffffff
        lsr     x2, x2, #56
        bit     v19.16b, v25.16b, v23.16b
        add     x2, x9, x2
        stp     x5, x2, [sp, #256]
        cmhi    v23.2d, v20.2d, v24.2d
        stp     x4, x3, [sp, #288]
        ldp     x2, x3, [sp, #320]
        add     v24.2d, v24.2d, v22.2d
        ldp     x4, x5, [sp, #336]
        ldp     x6, x7, [sp, #352]
        ldr     q25, [x1, #2880]
        ldp     x8, x9, [sp, #368]
        ldp     x10, x11, [sp, #384]
        ldp     x12, x13, [sp, #400]
        bit     v0.16b, v25.16b, v23.16b
        ldp     x14, x15, [sp, #416]
        ldp     x16, x17, [sp, #432]
        ldr     q25, [x1, #2896]
        add     x19, x2, x6
        add     x20, x3, x7
        bit     v1.16b, v25.16b, v23.16b
        add     x21, x4, x8
        add     x22, x5, x9
        ldr     q25, [x1, #2912]
        add     x23, x10, x14
        add     x24, x11, x15
        bit     v2.16b, v25.16b, v23.16b
        add     x25, x12, x16
        add     x26, x13, x17
        ldr     q25, [x1, #2928]
        stp     x19, x20, [sp, #0]
        stp     x21, x22, [sp, #16]
        bit     v3.16b, v25.16b, v23.16b
        stp     x23, x24, [sp, #32]
        stp     x25, x26, [sp, #48]
        ldr     q25, [x1, #2944]
        mul     x27, x2, x10
        umulh   x2, x2, x10
        bit     v4.16b, v25.16b, v23.16b
        mul     x10, x3, x13
        umulh   x3, x3, x13
        ldr     q25, [x1, #2960]
        subs    x10, x27, x10
        sbc     x3, x2, x3
        bit     v5.16b, v25.16b, v23.16b
        mul     x13, x4, x12
        umulh   x4, x4, x12
        ldr     q25, [x1, #2976]
        subs    x10, x10, x13
        sbc     x3, x3, x4
        bit     v6.16b, v25.16b, v23.16b
        mul     x4, x5, x11
        umulh   x5, x5, x11
        ldr     q25, [x1, #2992]
        subs    x4, x10, x4
        sbc     x3, x3, x5
        bit     v7.16b, v25.16b, v23.16b
        mul     x5, x20, x26
        umulh   x10, x20, x26
        ldr     q25, [x1, #3008]
        mul     x11, x21, x25
        umulh   x12, x21, x25
        bit     v16.16b, v25.16b, v23.16b
        adds    x5, x5, x11
        adc     x10, x10, x12
        ldr     q25, [x1, #3024]
        mul     x11, x22, x24
        umulh   x12, x22, x24
        bit     v17.16b, v25.16b, v23.16b
        adds    x5, x5, x11
        adc     x10, x10, x12
        ldr     q25, [x1, #3040]
        adds    x4, x4, x5
        adc     x3, x3, x10
        bit     v18.16b, v25.16b, v23.16b
        subs    x5, x5, x27
        sbc     x2, x10, x2
        ldr     q25, [x1, #3056]
        mul     x10, x19, x23
        umulh   x11, x19, x23
        bit     v19.16b, v25.16b, v23.16b
        adds    x5, x5, x10
        adc     x2, x2, x11
        cmhi    v23.2d, v20.2d, v24.2d
        mul     x10, x6, x14
        umulh   x6, x6, x14
        adds    x4, x4, x10
        add     v24.2d, v24.2d, v22.2d
        adc     x3, x3, x6
        mul     x6, x7, x17
        ldr     q25, [x1, #3072]
        umulh   x7, x7, x17
        adds    x5, x5, x6
        bit     v0.16b, v25.16b, v23.16b
        adc     x2, x2, x7
        mul     x6, x8, x16
        ldr     q25, [x1, #3088]
        umulh   x7, x8, x16
        adds    x5, x5, x6
        bit     v1.16b, v25.16b, v23.16b
        adc     x2, x2, x7
        mul     x6, x9, x15
        ldr     q25, [x1, #3104]
        umulh   x7, x9, x15
        adds    x5, x5, x6
        bit     v2.16b, v25.16b, v23.16b
        adc     x2, x2, x7
        and     x6, x4, #0xffffffffffffff
        ldr     q25, [x1, #3120]
        extr    x3, x3, x4, #56
        and     x4, x5, #0xffffffffffffff
        bit     v3.16b, v25.16b, v23.16b
        extr    x2, x2, x5, #56
        ldp     x5, x7, [sp, #320]
        ldr     q25, [x1, #3136]
        ldp     x8, x9, [sp, #384]
        mul     x10, x5, x9
        bit     v4.16b, v25.16b, v23.16b
        umulh   x5, x5, x9
        mul     x9, x7, x8
        ldr     q25, [x1, #3152]
        umulh   x7, x7, x8
        adds    x8, x10, x9
        bit     v5.16b, v25.16b, v23.16b
        adc     x5, x5, x7
        ldp     x7, x9, [sp, #336]
        ldr     q25, [x1, #3168]
        ldp     x10, x11, [sp, #400]
        mul     x12, x7, x11
        bit     v6.16b, v25.16b, v23.16b
        umulh   x7, x7, x11
        subs    x11, x8, x12
        ldr     q25, [x1, #3184]
        sbc     x7, x5, x7
        mul     x12, x9, x10
        bit     v7.16b, v25.16b, v23.16b
        umulh   x9, x9, x10
        subs    x10, x11, x12
        ldr     q25, [x1, #3200]
        sbc     x7, x7, x9
        ldp     x9, x11, [sp, #16]
        bit     v16.16b, v25.16b, v23.16b
        ldp     x12, x13, [sp, #48]
        mul     x14, x9, x13
        ldr     q25, [x1, #3216]
        umulh   x9, x9, x13
        mul     x13, x11, x12
        bit     v17.16b, v25.16b, v23.16b
        umulh   x11, x11, x12
        adds    x12, x14, x13
        ldr     q25, [x1, #3232]
        adc     x9, x9, x11
        adds    x10, x10, x12
        bit     v18.16b, v25.16b, v23.16b
        adc     x7, x7, x9
        subs    x8, x12, x8
        ldr     q25, [x1, #3248]
        sbc     x5, x9, x5
        ldp     x9, x11, [sp, #0]
        ldp     x12, x13, [sp, #32]
        bit     v19.16b, v25.16b, v23.16b
        mul     x14, x9, x13
        umulh   x9, x9, x13
        cmhi    v23.2d, v20.2d, v24.2d
        adds    x8, x8, x14
        adc     x5, x5, x9
        add     v24.2d, v24.2d, v22.2d
        mul     x9, x11, x12
        umulh   x11, x11, x12
        ldr     q25, [x1, #3264]
        adds    x8, x8, x9
        adc     x5, x5, x11
        bit     v0.16b, v25.16b, v23.16b
        ldp     x9, x11, [sp, #352]
        ldp     x12, x13, [sp, #416]
        ldr     q25, [x1, #3280]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        bit     v1.16b, v25.16b, v23.16b
        adds    x10, x10, x14
        adc     x7, x7, x9
        ldr     q25, [x1, #3296]
        mul     x9, x11, x12
        umulh   x11, x11, x12
        bit     v2.16b, v25.16b, v23.16b
        adds    x9, x10, x9
        adc     x7, x7, x11
        ldr     q25, [x1, #3312]
        ldp     x10, x11, [sp, #368]
        ldp     x12, x13, [sp, #432]
        bit     v3.16b, v25.16b, v23.16b
        mul     x14, x10, x13
        umulh   x10, x10, x13
        ldr     q25, [x1, #3328]
        adds    x8, x8, x14
        adc     x5, x5, x10
        bit     v4.16b, v25.16b, v23.16b
        mul     x10, x11, x12
        umulh   x11, x11, x12
        ldr     q25, [x1, #3344]
        adds    x8, x8, x10
        adc     x5, x5, x11
        bit     v5.16b, v25.16b, v23.16b
        adds    x3, x9, x3
        adc     x7, x7, xzr
        ldr     q25, [x1, #3360]
        and     x9, x3, #0xffffffffffffff
        extr    x3, x7, x3, #56
        bit     v6.16b, v25.16b, v23.16b
        adds    x2, x8, x2
        adc     x5, x5, xzr
        ldr     q25, [x1, #3376]
        and     x7, x2, #0xffffffffffffff
        extr    x2, x5, x2, #56
        bit     v7.16b, v25.16b, v23.16b
        ldp     x5, x8, [sp, #320]
        ldp     x10, x11, [sp, #400]
        ldr     q25, [x1, #3392]
        ldp     x12, x13, [sp, #384]
        ldp     x14, x15, [sp, #336]
        bit     v16.16b, v25.16b, v23.16b
        mul     x16, x5, x10
        umulh   x5, x5, x10
        ldr     q25, [x1, #3408]
        mul     x10, x8, x13
        umulh   x8, x8, x13
        bit     v17.16b, v25.16b, v23.16b
        adds    x10, x16, x10
        adc     x5, x5, x8
        ldr     q25, [x1, #3424]
        mul     x8, x14, x12
        umulh   x12, x14, x12
        adds    x8, x10, x8
        bit     v18.16b, v25.16b, v23.16b
        adc     x5, x5, x12
        mul     x10, x15, x11
        ldr     q25, [x1, #3440]
        umulh   x11, x15, x11
        subs    x10, x8, x10
        bit     v19.16b, v25.16b, v23.16b
        sbc     x11, x5, x11
        ldp     x12, x13, [sp, #16]
        cmhi    v23.2d, v20.2d, v24.2d
        ldp     x14, x15, [sp, #48]
        mul     x16, x13, x15
        add     v24.2d, v24.2d, v22.2d
        umulh   x13, x13, x15
        adds    x10, x10, x16
        ldr     q25, [x1, #3456]
        adc     x11, x11, x13
        subs    x8, x16, x8
        bit     v0.16b, v25.16b, v23.16b
        sbc     x5, x13, x5
        ldp     x13, x15, [sp, #0]
        ldr     q25, [x1, #3472]
        ldp     x16, x17, [sp, #32]
        mul     x19, x13, x14
        bit     v1.16b, v25.16b, v23.16b
        umulh   x13, x13, x14
        adds    x8, x8, x19
        ldr     q25, [x1, #3488]
        adc     x5, x5, x13
        mul     x13, x15, x17
        bit     v2.16b, v25.16b, v23.16b
        umulh   x14, x15, x17
        adds    x8, x8, x13
        ldr     q25, [x1, #3504]
        adc     x5, x5, x14
        mul     x13, x12, x16
        bit     v3.16b, v25.16b, v23.16b
        umulh   x12, x12, x16
        adds    x8, x8, x13
        ldr     q25, [x1, #3520]
        adc     x5, x5, x12
        ldp     x12, x13, [sp, #352]
        bit     v4.16b, v25.16b, v23.16b
        ldp     x14, x15, [sp, #432]
        ldp     x16, x17, [sp, #416]
        ldr     q25, [x1, #3536]
        ldp     x19, x20, [sp, #368]
        mul     x21, x12, x14
        bit     v5.16b, v25.16b, v23.16b
        umulh   x12, x12, x14
        adds    x10, x10, x21
        ldr     q25, [x1, #3552]
        adc     x11, x11, x12
        mul     x12, x13, x17
        bit     v6.16b, v25.16b, v23.16b
        umulh   x13, x13, x17
        adds    x10, x10, x12
        ldr     q25, [x1, #3568]
        adc     x11, x11, x13
        mul     x12, x19, x16
        bit     v7.16b, v25.16b, v23.16b
        umulh   x13, x19, x16
        adds    x10, x10, x12
        ldr     q25, [x1, #3584]
        adc     x11, x11, x13
        mul     x12, x20, x15
        bit     v16.16b, v25.16b, v23.16b
        umulh   x13, x20, x15
        adds    x8, x8, x12
        ldr     q25, [x1, #3600]
        adc     x5, x5, x13
        adds    x3, x10, x3
        bit     v17.16b, v25.16b, v23.16b
        adc     x10, x11, xzr
        and     x11, x3, #0xffffffffffffff
        extr    x3, x10, x3, #56
        ldr     q25, [x1, #3616]
        adds    x2, x8, x2
        adc     x5, x5, xzr
        bit     v18.16b, v25.16b, v23.16b
        and     x8, x2, #0xffffffffffffff
        extr    x2, x5, x2, #56
        ldr     q25, [x1, #3632]
        ldp     x5, x10, [sp, #320]
        ldp     x12, x13, [sp, #400]
        bit     v19.16b, v25.16b, v23.16b
        ldp     x14, x15, [sp, #336]
        ldp     x16, x17, [sp, #384]
        cmhi    v23.2d, v20.2d, v24.2d
        mul     x19, x5, x13
        umulh   x5, x5, x13
        add     v24.2d, v24.2d, v22.2d
        mul     x13, x10, x12
        umulh   x10, x10, x12
        ldr     q25, [x1, #3648]
        adds    x12, x19, x13
        adc     x5, x5, x10
        bit     v0.16b, v25.16b, v23.16b
        mul     x10, x14, x17
        umulh   x13, x14, x17
        ldr     q25, [x1, #3664]
        adds    x10, x12, x10
        adc     x5, x5, x13
        bit     v1.16b, v25.16b, v23.16b
        mul     x12, x15, x16
        umulh   x13, x15, x16
        ldr     q25, [x1, #3680]
        adds    x10, x10, x12
        adc     x5, x5, x13
        bit     v2.16b, v25.16b, v23.16b
        ldp     x12, x13, [sp, #0]
        ldp     x14, x15, [sp, #48]
        ldr     q25, [x1, #3696]
        ldp     x16, x17, [sp, #16]
        ldp     x19, x20, [sp, #32]
        bit     v3.16b, v25.16b, v23.16b
        mul     x21, x12, x15
        umulh   x12, x12, x15
        ldr     q25, [x1, #3712]
        mul     x15, x13, x14
        umulh   x13, x13, x14
        bit     v4.16b, v25.16b, v23.16b
        adds    x14, x21, x15
        adc     x12, x12, x13
        ldr     q25, [x1, #3728]
        mul     x13, x16, x20
        umulh   x15, x16, x20
        bit     v5.16b, v25.16b, v23.16b
        adds    x13, x14, x13
        adc     x12, x12, x15
        ldr     q25, [x1, #3744]
        mul     x14, x17, x19
        umulh   x15, x17, x19
        bit     v6.16b, v25.16b, v23.16b
        adds    x13, x13, x14
        adc     x12, x12, x15
        ldr     q25, [x1, #3760]
        subs    x13, x13, x10
        sbc     x12, x12, x5
        bit     v7.16b, v25.16b, v23.16b
        ldp     x14, x15, [sp, #352]
        ldp     x16, x17, [sp, #432]
        ldr     q25, [x1, #3776]
        ldp     x19, x20, [sp, #368]
        ldp     x21, x22, [sp, #416]
        bit     v16.16b, v25.16b, v23.16b
        mul     x23, x14, x17
        umulh   x14, x14, x17
        adds    x10, x10, x23
        ldr     q25, [x1, #3792]
        adc     x5, x5, x14
        mul     x14, x15, x16
        bit     v17.16b, v25.16b, v23.16b
        umulh   x15, x15, x16
        adds    x10, x10, x14
        ldr     q25, [x1, #3808]
        adc     x5, x5, x15
        mul     x14, x19, x22
        bit     v18.16b, v25.16b, v23.16b
        umulh   x15, x19, x22
        adds    x10, x10, x14
        ldr     q25, [x1, #3824]
        adc     x5, x5, x15
        mul     x14, x20, x21
        bit     v19.16b, v25.16b, v23.16b
        umulh   x15, x20, x21
        adds    x10, x10, x14
        cmhi    v23.2d, v20.2d, v24.2d
        adc     x5, x5, x15
        adds    x3, x10, x3
        add     v24.2d, v24.2d, v22.2d
        adc     x5, x5, xzr
        and     x10, x3, #0xffffffffffffff
        ldr     q25, [x1, #3840]
        extr    x3, x5, x3, #56
        stp     x11, x10, [sp, #464]
        bit     v0.16b, v25.16b, v23.16b
        adds    x2, x13, x2
        adc     x5, x12, xzr
        ldr     q25, [x1, #3856]
        and     x10, x2, #0xffffffffffffff
        extr    x2, x5, x2, #56
        bit     v1.16b, v25.16b, v23.16b
        stp     x8, x10, [sp, #496]
        add     x3, x4, x3
        ldr     q25, [x1, #3872]
        add     x3, x3, x2
        add     x2, x6, x2
        bit     v2.16b, v25.16b, v23.16b
        and     x4, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        ldr     q25, [x1, #3888]
        add     x3, x7, x3
        and     x5, x2, #0xffffffffffffff
        bit     v3.16b, v25.16b, v23.16b
        lsr     x2, x2, #56
        add     x2, x9, x2
        ldr     q25, [x1, #3904]
        stp     x5, x2, [sp, #448]
        stp     x4, x3, [sp, #480]
        bit     v4.16b, v25.16b, v23.16b
        mov     x2, #0x1fffffffffffffe
        mov     x3, #0x1fffffffffffffc
        ldr     q25, [x1, #3920]
        ldp     x4, x5, [x0, #128]
        ldp     x6, x7, [sp, #256]
        bit     v5.16b, v25.16b, v23.16b
        add     x8, x4, x2
        sub     x8, x8, x6
        ldr     q25, [x1, #3936]
        add     x4, x4, x6
        add     x6, x5, x2
        bit     v6.16b, v25.16b, v23.16b
        sub     x6, x6, x7
        add     x5, x5, x7
        ldr     q25, [x1, #3952]
        stp     x8, x6, [sp, #320]
        stp     x4, x5, [sp, #384]
        bit     v7.16b, v25.16b, v23.16b
        ldp     x4, x5, [x0, #144]
        ldp     x6, x7, [sp, #272]
        add     x8, x4, x2
        ldr     q25, [x1, #3968]
        sub     x8, x8, x6
        add     x4, x4, x6
        bit     v16.16b, v25.16b, v23.16b
        add     x6, x5, x2
        sub     x6, x6, x7
        ldr     q25, [x1, #3984]
        add     x5, x5, x7
        stp     x8, x6, [sp, #336]
        bit     v17.16b, v25.16b, v23.16b
        stp     x4, x5, [sp, #400]
        ldp     x4, x5, [x0, #160]
        ldr     q25, [x1, #4000]
        ldp     x6, x7, [sp, #288]
        add     x8, x4, x3
        bit     v18.16b, v25.16b, v23.16b
        sub     x8, x8, x6
        add     x4, x4, x6
        ldr     q25, [x1, #4016]
        add     x6, x5, x2
        sub     x6, x6, x7
        bit     v19.16b, v25.16b, v23.16b
        add     x5, x5, x7
        stp     x8, x6, [sp, #352]
        cmhi    v23.2d, v20.2d, v24.2d
        stp     x4, x5, [sp, #416]
        ldp     x4, x5, [x0, #176]
        add     v24.2d, v24.2d, v22.2d
        ldp     x6, x7, [sp, #304]
        add     x8, x4, x2
        ldr     q25, [x1, #4032]
        sub     x8, x8, x6
        add     x4, x4, x6
        bit     v0.16b, v25.16b, v23.16b
        add     x6, x5, x2
        sub     x6, x6, x7
        ldr     q25, [x1, #4048]
        add     x5, x5, x7
        stp     x8, x6, [sp, #368]
        bit     v1.16b, v25.16b, v23.16b
        stp     x4, x5, [sp, #432]
        ldp     x4, x5, [sp, #192]
        ldr     q25, [x1, #4064]
        ldp     x6, x7, [sp, #128]
        add     x4, x4, x2
        bit     v2.16b, v25.16b, v23.16b
        sub     x4, x4, x6
        add     x5, x5, x2
        ldr     q25, [x1, #4080]
        sub     x5, x5, x7
        stp     x4, x5, [x0, #448]
        bit     v3.16b, v25.16b, v23.16b
        ldp     x4, x5, [sp, #208]
        ldp     x6, x7, [sp, #144]
        ldr     q25, [x1, #4096]
        add     x4, x4, x2
        sub     x4, x4, x6
        bit     v4.16b, v25.16b, v23.16b
        add     x5, x5, x2
        sub     x5, x5, x7
        ldr     q25, [x1, #4112]
        stp     x4, x5, [x0, #464]
        ldp     x4, x5, [sp, #224]
        bit     v5.16b, v25.16b, v23.16b
        ldp     x6, x7, [sp, #160]
        add     x3, x4, x3
        ldr     q25, [x1, #4128]
        sub     x3, x3, x6
        add     x4, x5, x2
        bit     v6.16b, v25.16b, v23.16b
        sub     x4, x4, x7
        stp     x3, x4, [x0, #480]
        ldp     x3, x4, [sp, #240]
        ldr     q25, [x1, #4144]
        ldp     x5, x6, [sp, #176]
        add     x3, x3, x2
        bit     v7.16b, v25.16b, v23.16b
        sub     x3, x3, x5
        add     x2, x4, x2
        ldr     q25, [x1, #4160]
        sub     x2, x2, x6
        stp     x3, x2, [x0, #496]
        bit     v16.16b, v25.16b, v23.16b
        movz    x2, #0xfffd, lsl #0
        movk    x2, #0xffff, lsl #16
        movk    x2, #0xffff, lsl #32
        movk    x2, #0x2ff, lsl #48
        movz    x3, #0xfffa, lsl #0
        movk    x3, #0xffff, lsl #16
        movk    x3, #0xffff, lsl #32
        movk    x3, #0x2ff, lsl #48
        ldr     q25, [x1, #4176]
        ldp     x4, x5, [sp, #448]
        ldp     x6, x7, [sp, #128]
        bit     v17.16b, v25.16b, v23.16b
        ldp     x8, x9, [sp, #192]
        add     x4, x4, x2
        ldr     q25, [x1, #4192]
        sub     x4, x4, x6
        sub     x4, x4, x8
        bit     v18.16b, v25.16b, v23.16b
        and     x6, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        ldr     q25, [x1, #4208]
        add     x5, x5, x2
        sub     x5, x5, x7
        bit     v19.16b, v25.16b, v23.16b
        sub     x5, x5, x9
        add     x4, x5, x4
        cmhi    v23.2d, v20.2d, v24.2d
        and     x5, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     v24.2d, v24.2d, v22.2d
        ldp     x7, x8, [sp, #464]
        ldp     x9, x10, [sp, #144]
        ldr     q25, [x1, #4224]
        ldp     x11, x12, [sp, #208]
        add     x7, x7, x2
        bit     v0.16b, v25.16b, v23.16b
        sub     x7, x7, x9
        sub     x7, x7, x11
        ldr     q25, [x1, #4240]
        add     x4, x7, x4
        and     x7, x4, #0xffffffffffffff
        bit     v1.16b, v25.16b, v23.16b
        lsr     x4, x4, #56
        add     x8, x8, x2
        ldr     q25, [x1, #4256]
        sub     x8, x8, x10
        sub     x8, x8, x12
        bit     v2.16b, v25.16b, v23.16b
        add     x4, x8, x4
        and     x8, x4, #0xffffffffffffff
        ldr     q25, [x1, #4272]
        lsr     x4, x4, #56
        stp     x7, x8, [sp, #272]
        bit     v3.16b, v25.16b, v23.16b
        ldp     x7, x8, [sp, #480]
        ldp     x9, x10, [sp, #160]
        ldr     q25, [x1, #4288]
        ldp     x11, x12, [sp, #224]
        add     x3, x7, x3
        bit     v4.16b, v25.16b, v23.16b
        sub     x3, x3, x9
        sub     x3, x3, x11
        ldr     q25, [x1, #4304]
        add     x3, x3, x4
        and     x4, x3, #0xffffffffffffff
        bit     v5.16b, v25.16b, v23.16b
        lsr     x3, x3, #56
        add     x7, x8, x2
        sub     x7, x7, x10
        ldr     q25, [x1, #4320]
        sub     x7, x7, x12
        add     x3, x7, x3
        bit     v6.16b, v25.16b, v23.16b
        and     x7, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        ldr     q25, [x1, #4336]
        ldp     x8, x9, [sp, #496]
        ldp     x10, x11, [sp, #176]
        bit     v7.16b, v25.16b, v23.16b
        ldp     x12, x13, [sp, #240]
        add     x8, x8, x2
        ldr     q25, [x1, #4352]
        sub     x8, x8, x10
        sub     x8, x8, x12
        bit     v16.16b, v25.16b, v23.16b
        add     x3, x8, x3
        and     x8, x3, #0xffffffffffffff
        ldr     q25, [x1, #4368]
        lsr     x3, x3, #56
        add     x2, x9, x2
        bit     v17.16b, v25.16b, v23.16b
        sub     x2, x2, x11
        sub     x2, x2, x13
        ldr     q25, [x1, #4384]
        add     x2, x2, x3
        and     x3, x2, #0xffffffffffffff
        bit     v18.16b, v25.16b, v23.16b
        lsr     x2, x2, #56
        stp     x8, x3, [sp, #304]
        ldr     q25, [x1, #4400]
        add     x3, x6, x2
        stp     x3, x5, [sp, #256]
        bit     v19.16b, v25.16b, v23.16b
        add     x2, x4, x2
        stp     x2, x7, [sp, #288]
        cmhi    v23.2d, v20.2d, v24.2d
        ldp     x2, x3, [sp, #256]
        ldp     x4, x5, [sp, #272]
        add     v24.2d, v24.2d, v22.2d
        ldp     x6, x7, [sp, #288]
        ldp     x8, x9, [sp, #304]
        ldr     q25, [x1, #4416]
        ldp     x10, x11, [sp, #320]
        ldp     x12, x13, [sp, #336]
        bit     v0.16b, v25.16b, v23.16b
        ldp     x14, x15, [sp, #352]
        ldp     x16, x17, [sp, #368]
        ldr     q25, [x1, #4432]
        add     x19, x2, x6
        add     x20, x3, x7
        bit     v1.16b, v25.16b, v23.16b
        add     x21, x4, x8
        add     x22, x5, x9
        ldr     q25, [x1, #4448]
        add     x23, x10, x14
        add     x24, x11, x15
        bit     v2.16b, v25.16b, v23.16b
        add     x25, x12, x16
        add     x26, x13, x17
        ldr     q25, [x1, #4464]
        stp     x19, x20, [sp, #0]
        stp     x21, x22, [sp, #16]
        bit     v3.16b, v25.16b, v23.16b
        stp     x23, x24, [sp, #32]
        stp     x25, x26, [sp, #48]
        ldr     q25, [x1, #4480]
        mul     x27, x2, x10
        umulh   x2, x2, x10
        bit     v4.16b, v25.16b, v23.16b
        mul     x10, x3, x13
        umulh   x3, x3, x13
        subs    x10, x27, x10
        ldr     q25, [x1, #4496]
        sbc     x3, x2, x3
        mul     x13, x4, x12
        bit     v5.16b, v25.16b, v23.16b
        umulh   x4, x4, x12
        subs    x10, x10, x13
        ldr     q25, [x1, #4512]
        sbc     x3, x3, x4
        mul     x4, x5, x11
        bit     v6.16b, v25.16b, v23.16b
        umulh   x5, x5, x11
        subs    x4, x10, x4
        ldr     q25, [x1, #4528]
        sbc     x3, x3, x5
        mul     x5, x20, x26
        bit     v7.16b, v25.16b, v23.16b
        umulh   x10, x20, x26
        mul     x11, x21, x25
        ldr     q25, [x1, #4544]
        umulh   x12, x21, x25
        adds    x5, x5, x11
        bit     v16.16b, v25.16b, v23.16b
        adc     x10, x10, x12
        mul     x11, x22, x24
        ldr     q25, [x1, #4560]
        umulh   x12, x22, x24
        adds    x5, x5, x11
        bit     v17.16b, v25.16b, v23.16b
        adc     x10, x10, x12
        adds    x4, x4, x5
        ldr     q25, [x1, #4576]
        adc     x3, x3, x10
        subs    x5, x5, x27
        bit     v18.16b, v25.16b, v23.16b
        sbc     x2, x10, x2
        mul     x10, x19, x23
        ldr     q25, [x1, #4592]
        umulh   x11, x19, x23
        adds    x5, x5, x10
        bit     v19.16b, v25.16b, v23.16b
        adc     x2, x2, x11
        mul     x10, x6, x14
        cmhi    v23.2d, v20.2d, v24.2d
        umulh   x6, x6, x14
        adds    x4, x4, x10
        add     v24.2d, v24.2d, v22.2d
        adc     x3, x3, x6
        mul     x6, x7, x17
        ldr     q25, [x1, #4608]
        umulh   x7, x7, x17
        adds    x5, x5, x6
        bit     v0.16b, v25.16b, v23.16b
        adc     x2, x2, x7
        mul     x6, x8, x16
        ldr     q25, [x1, #4624]
        umulh   x7, x8, x16
        adds    x5, x5, x6
        bit     v1.16b, v25.16b, v23.16b
        adc     x2, x2, x7
        mul     x6, x9, x15
        ldr     q25, [x1, #4640]
        umulh   x7, x9, x15
        adds    x5, x5, x6
        bit     v2.16b, v25.16b, v23.16b
        adc     x2, x2, x7
        and     x6, x4, #0xffffffffffffff
        ldr     q25, [x1, #4656]
        extr    x3, x3, x4, #56
        and     x4, x5, #0xffffffffffffff
        bit     v3.16b, v25.16b, v23.16b
        extr    x2, x2, x5, #56
        ldp     x5, x7, [sp, #256]
        ldr     q25, [x1, #4672]
        ldp     x8, x9, [sp, #320]
        mul     x10, x5, x9
        umulh   x5, x5, x9
        bit     v4.16b, v25.16b, v23.16b
        mul     x9, x7, x8
        umulh   x7, x7, x8
        ldr     q25, [x1, #4688]
        adds    x8, x10, x9
        adc     x5, x5, x7
        bit     v5.16b, v25.16b, v23.16b
        ldp     x7, x9, [sp, #272]
        ldp     x10, x11, [sp, #336]
        ldr     q25, [x1, #4704]
        mul     x12, x7, x11
        umulh   x7, x7, x11
        bit     v6.16b, v25.16b, v23.16b
        subs    x11, x8, x12
        sbc     x7, x5, x7
        ldr     q25, [x1, #4720]
        mul     x12, x9, x10
        umulh   x9, x9, x10
        bit     v7.16b, v25.16b, v23.16b
        subs    x10, x11, x12
        sbc     x7, x7, x9
        ldr     q25, [x1, #4736]
        ldp     x9, x11, [sp, #16]
        ldp     x12, x13, [sp, #48]
        bit     v16.16b, v25.16b, v23.16b
        mul     x14, x9, x13
        umulh   x9, x9, x13
        ldr     q25, [x1, #4752]
        mul     x13, x11, x12
        umulh   x11, x11, x12
        bit     v17.16b, v25.16b, v23.16b
        adds    x12, x14, x13
        adc     x9, x9, x11
        ldr     q25, [x1, #4768]
        adds    x10, x10, x12
        adc     x7, x7, x9
        bit     v18.16b, v25.16b, v23.16b
        subs    x8, x12, x8
        sbc     x5, x9, x5
        ldr     q25, [x1, #4784]
        ldp     x9, x11, [sp, #0]
        ldp     x12, x13, [sp, #32]
        bit     v19.16b, v25.16b, v23.16b
        mul     x14, x9, x13
        umulh   x9, x9, x13
        cmhi    v23.2d, v20.2d, v24.2d
        adds    x8, x8, x14
        adc     x5, x5, x9
        add     v24.2d, v24.2d, v22.2d
        mul     x9, x11, x12
        umulh   x11, x11, x12
        ldr     q25, [x1, #4800]
        adds    x8, x8, x9
        adc     x5, x5, x11
        bit     v0.16b, v25.16b, v23.16b
        ldp     x9, x11, [sp, #288]
        ldp     x12, x13, [sp, #352]
        ldr     q25, [x1, #4816]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        bit     v1.16b, v25.16b, v23.16b
        adds    x10, x10, x14
        adc     x7, x7, x9
        ldr     q25, [x1, #4832]
        mul     x9, x11, x12
        umulh   x11, x11, x12
        bit     v2.16b, v25.16b, v23.16b
        adds    x9, x10, x9
        adc     x7, x7, x11
        ldr     q25, [x1, #4848]
        ldp     x10, x11, [sp, #304]
        ldp     x12, x13, [sp, #368]
        mul     x14, x10, x13
        bit     v3.16b, v25.16b, v23.16b
        umulh   x10, x10, x13
        adds    x8, x8, x14
        ldr     q25, [x1, #4864]
        adc     x5, x5, x10
        mul     x10, x11, x12
        bit     v4.16b, v25.16b, v23.16b
        umulh   x11, x11, x12
        adds    x8, x8, x10
        ldr     q25, [x1, #4880]
        adc     x5, x5, x11
        adds    x3, x9, x3
        bit     v5.16b, v25.16b, v23.16b
        adc     x7, x7, xzr
        and     x9, x3, #0xffffffffffffff
        ldr     q25, [x1, #4896]
        extr    x3, x7, x3, #56
        adds    x2, x8, x2
        bit     v6.16b, v25.16b, v23.16b
        adc     x5, x5, xzr
        and     x7, x2, #0xffffffffffffff
        ldr     q25, [x1, #4912]
        extr    x2, x5, x2, #56
        ldp     x5, x8, [sp, #256]
        bit     v7.16b, v25.16b, v23.16b
        ldp     x10, x11, [sp, #336]
        ldp     x12, x13, [sp, #320]
        ldr     q25, [x1, #4928]
        ldp     x14, x15, [sp, #272]
        mul     x16, x5, x10
        bit     v16.16b, v25.16b, v23.16b
        umulh   x5, x5, x10
        mul     x10, x8, x13
        ldr     q25, [x1, #4944]
        umulh   x8, x8, x13
        adds    x10, x16, x10
        bit     v17.16b, v25.16b, v23.16b
        adc     x5, x5, x8
        mul     x8, x14, x12
        ldr     q25, [x1, #4960]
        umulh   x12, x14, x12
        adds    x8, x10, x8
        bit     v18.16b, v25.16b, v23.16b
        adc     x5, x5, x12
        mul     x10, x15, x11
        ldr     q25, [x1, #4976]
        umulh   x11, x15, x11
        subs    x10, x8, x10
        bit     v19.16b, v25.16b, v23.16b
        sbc     x11, x5, x11
        ldp     x12, x13, [sp, #16]
        cmhi    v23.2d, v20.2d, v24.2d
        ldp     x14, x15, [sp, #48]
        mul     x16, x13, x15
        add     v24.2d, v24.2d, v22.2d
        umulh   x13, x13, x15
        adds    x10, x10, x16
        ldr     q25, [x1, #4992]
        adc     x11, x11, x13
        subs    x8, x16, x8
        bit     v0.16b, v25.16b, v23.16b
        sbc     x5, x13, x5
        ldp     x13, x15, [sp, #0]
        ldr     q25, [x1, #5008]
        ldp     x16, x17, [sp, #32]
        mul     x19, x13, x14
        bit     v1.16b, v25.16b, v23.16b
        umulh   x13, x13, x14
        adds    x8, x8, x19
        ldr     q25, [x1, #5024]
        adc     x5, x5, x13
        mul     x13, x15, x17
        umulh   x14, x15, x17
        bit     v2.16b, v25.16b, v23.16b
        adds    x8, x8, x13
        adc     x5, x5, x14
        ldr     q25, [x1, #5040]
        mul     x13, x12, x16
        umulh   x12, x12, x16
        bit     v3.16b, v25.16b, v23.16b
        adds    x8, x8, x13
        adc     x5, x5, x12
        ldr     q25, [x1, #5056]
        ldp     x12, x13, [sp, #288]
        ldp     x14, x15, [sp, #368]
        bit     v4.16b, v25.16b, v23.16b
        ldp     x16, x17, [sp, #352]
        ldp     x19, x20, [sp, #304]
        ldr     q25, [x1, #5072]
        mul     x21, x12, x14
        umulh   x12, x12, x14
        bit     v5.16b, v25.16b, v23.16b
        adds    x10, x10, x21
        adc     x11, x11, x12
        ldr     q25, [x1, #5088]
        mul     x12, x13, x17
        umulh   x13, x13, x17
        bit     v6.16b, v25.16b, v23.16b
        adds    x10, x10, x12
        adc     x11, x11, x13
        ldr     q25, [x1, #5104]
        mul     x12, x19, x16
        umulh   x13, x19, x16
        bit     v7.16b, v25.16b, v23.16b
        adds    x10, x10, x12
        adc     x11, x11, x13
        ldr     q25, [x1, #5120]
        mul     x12, x20, x15
        umulh   x13, x20, x15
        bit     v16.16b, v25.16b, v23.16b
        adds    x8, x8, x12
        adc     x5, x5, x13
        ldr     q25, [x1, #5136]
        adds    x3, x10, x3
        adc     x10, x11, xzr
        bit     v17.16b, v25.16b, v23.16b
        and     x11, x3, #0xffffffffffffff
        extr    x3, x10, x3, #56
        ldr     q25, [x1, #5152]
        adds    x2, x8, x2
        adc     x5, x5, xzr
        bit     v18.16b, v25.16b, v23.16b
        and     x8, x2, #0xffffffffffffff
        extr    x2, x5, x2, #56
        ldr     q25, [x1, #5168]
        ldp     x5, x10, [sp, #256]
        ldp     x12, x13, [sp, #336]
        bit     v19.16b, v25.16b, v23.16b
        ldp     x14, x15, [sp, #272]
        ldp     x16, x17, [sp, #320]
        cmhi    v23.2d, v20.2d, v24.2d
        mul     x19, x5, x13
        umulh   x5, x5, x13
        add     v24.2d, v24.2d, v22.2d
        mul     x13, x10, x12
        umulh   x10, x10, x12
        ldr     q25, [x1, #5184]
        adds    x12, x19, x13
        adc     x5, x5, x10
        bit     v0.16b, v25.16b, v23.16b
        mul     x10, x14, x17
        umulh   x13, x14, x17
        ldr     q25, [x1, #5200]
        adds    x10, x12, x10
        adc     x5, x5, x13
        mul     x12, x15, x16
        bit     v1.16b, v25.16b, v23.16b
        umulh   x13, x15, x16
        adds    x10, x10, x12
        ldr     q25, [x1, #5216]
        adc     x5, x5, x13
        ldp     x12, x13, [sp, #0]
        bit     v2.16b, v25.16b, v23.16b
        ldp     x14, x15, [sp, #48]
        ldp     x16, x17, [sp, #16]
        ldr     q25, [x1, #5232]
        ldp     x19, x20, [sp, #32]
        mul     x21, x12, x15
        bit     v3.16b, v25.16b, v23.16b
        umulh   x12, x12, x15
        mul     x15, x13, x14
        ldr     q25, [x1, #5248]
        umulh   x13, x13, x14
        adds    x14, x21, x15
        bit     v4.16b, v25.16b, v23.16b
        adc     x12, x12, x13
        mul     x13, x16, x20
        ldr     q25, [x1, #5264]
        umulh   x15, x16, x20
        adds    x13, x14, x13
        bit     v5.16b, v25.16b, v23.16b
        adc     x12, x12, x15
        mul     x14, x17, x19
        ldr     q25, [x1, #5280]
        umulh   x15, x17, x19
        adds    x13, x13, x14
        bit     v6.16b, v25.16b, v23.16b
        adc     x12, x12, x15
        subs    x13, x13, x10
        ldr     q25, [x1, #5296]
        sbc     x12, x12, x5
        ldp     x14, x15, [sp, #288]
        bit     v7.16b, v25.16b, v23.16b
        ldp     x16, x17, [sp, #368]
        ldp     x19, x20, [sp, #304]
        ldr     q25, [x1, #5312]
        ldp     x21, x22, [sp, #352]
        mul     x23, x14, x17
        bit     v16.16b, v25.16b, v23.16b
        umulh   x14, x14, x17
        adds    x10, x10, x23
        ldr     q25, [x1, #5328]
        adc     x5, x5, x14
        mul     x14, x15, x16
        bit     v17.16b, v25.16b, v23.16b
        umulh   x15, x15, x16
        adds    x10, x10, x14
        ldr     q25, [x1, #5344]
        adc     x5, x5, x15
        mul     x14, x19, x22
        bit     v18.16b, v25.16b, v23.16b
        umulh   x15, x19, x22
        adds    x10, x10, x14
        ldr     q25, [x1, #5360]
        adc     x5, x5, x15
        mul     x14, x20, x21
        bit     v19.16b, v25.16b, v23.16b
        umulh   x15, x20, x21
        adds    x10, x10, x14
        cmhi    v23.2d, v20.2d, v24.2d
        adc     x5, x5, x15
        adds    x3, x10, x3
        add     v24.2d, v24.2d, v22.2d
        adc     x5, x5, xzr
        and     x10, x3, #0xffffffffffffff
        ldr     q25, [x1, #5376]
        extr    x3, x5, x3, #56
        stp     x11, x10, [x0, #16]
        adds    x2, x13, x2
        bit     v0.16b, v25.16b, v23.16b
        adc     x5, x12, xzr
        and     x10, x2, #0xffffffffffffff
        ldr     q25, [x1, #5392]
        extr    x2, x5, x2, #56
        stp     x8, x10, [x0, #48]
        bit     v1.16b, v25.16b, v23.16b
        add     x3, x4, x3
        add     x3, x3, x2
        ldr     q25, [x1, #5408]
        add     x2, x6, x2
        and     x4, x3, #0xffffffffffffff
        bit     v2.16b, v25.16b, v23.16b
        lsr     x3, x3, #56
        add     x3, x7, x3
        ldr     q25, [x1, #5424]
        and     x5, x2, #0xffffffffffffff
        lsr     x2, x2, #56
        bit     v3.16b, v25.16b, v23.16b
        add     x2, x9, x2
        stp     x5, x2, [x0]
        ldr     q25, [x1, #5440]
        stp     x4, x3, [x0, #32]
        ldp     x2, x3, [sp, #384]
        bit     v4.16b, v25.16b, v23.16b
        ldp     x4, x5, [sp, #400]
        ldp     x6, x7, [sp, #416]
        ldr     q25, [x1, #5456]
        ldp     x8, x9, [sp, #432]
        ldp     x10, x11, [x0, #448]
        bit     v5.16b, v25.16b, v23.16b
        ldp     x12, x13, [x0, #464]
        ldp     x14, x15, [x0, #480]
        ldr     q25, [x1, #5472]
        ldp     x16, x17, [x0, #496]
        add     x19, x2, x6
        bit     v6.16b, v25.16b, v23.16b
        add     x20, x3, x7
        add     x21, x4, x8
        ldr     q25, [x1, #5488]
        add     x22, x5, x9
        add     x23, x10, x14
        bit     v7.16b, v25.16b, v23.16b
        add     x24, x11, x15
        add     x25, x12, x16
        ldr     q25, [x1, #5504]
        add     x26, x13, x17
        stp     x19, x20, [sp, #0]
        bit     v16.16b, v25.16b, v23.16b
        stp     x21, x22, [sp, #16]
        stp     x23, x24, [sp, #32]
        ldr     q25, [x1, #5520]
        stp     x25, x26, [sp, #48]
        mul     x27, x2, x10
        bit     v17.16b, v25.16b, v23.16b
        umulh   x2, x2, x10
        mul     x10, x3, x13
        ldr     q25, [x1, #5536]
        umulh   x3, x3, x13
        subs    x10, x27, x10
        bit     v18.16b, v25.16b, v23.16b
        sbc     x3, x2, x3
        mul     x13, x4, x12
        ldr     q25, [x1, #5552]
        umulh   x4, x4, x12
        subs    x10, x10, x13
        bit     v19.16b, v25.16b, v23.16b
        sbc     x3, x3, x4
        mul     x4, x5, x11
        cmhi    v23.2d, v20.2d, v24.2d
        umulh   x5, x5, x11
        subs    x4, x10, x4
        sbc     x3, x3, x5
        add     v24.2d, v24.2d, v22.2d
        mul     x5, x20, x26
        umulh   x10, x20, x26
        ldr     q25, [x1, #5568]
        mul     x11, x21, x25
        umulh   x12, x21, x25
        bit     v0.16b, v25.16b, v23.16b
        adds    x5, x5, x11
        adc     x10, x10, x12
        ldr     q25, [x1, #5584]
        mul     x11, x22, x24
        umulh   x12, x22, x24
        bit     v1.16b, v25.16b, v23.16b
        adds    x5, x5, x11
        adc     x10, x10, x12
        ldr     q25, [x1, #5600]
        adds    x4, x4, x5
        adc     x3, x3, x10
        bit     v2.16b, v25.16b, v23.16b
        subs    x5, x5, x27
        sbc     x2, x10, x2
        ldr     q25, [x1, #5616]
        mul     x10, x19, x23
        umulh   x11, x19, x23
        bit     v3.16b, v25.16b, v23.16b
        adds    x5, x5, x10
        adc     x2, x2, x11
        ldr     q25, [x1, #5632]
        mul     x10, x6, x14
        umulh   x6, x6, x14
        bit     v4.16b, v25.16b, v23.16b
        adds    x4, x4, x10
        adc     x3, x3, x6
        ldr     q25, [x1, #5648]
        mul     x6, x7, x17
        umulh   x7, x7, x17
        bit     v5.16b, v25.16b, v23.16b
        adds    x5, x5, x6
        adc     x2, x2, x7
        ldr     q25, [x1, #5664]
        mul     x6, x8, x16
        umulh   x7, x8, x16
        bit     v6.16b, v25.16b, v23.16b
        adds    x5, x5, x6
        adc     x2, x2, x7
        ldr     q25, [x1, #5680]
        mul     x6, x9, x15
        umulh   x7, x9, x15
        bit     v7.16b, v25.16b, v23.16b
        adds    x5, x5, x6
        adc     x2, x2, x7
        ldr     q25, [x1, #5696]
        and     x6, x4, #0xffffffffffffff
        extr    x3, x3, x4, #56
        bit     v16.16b, v25.16b, v23.16b
        and     x4, x5, #0xffffffffffffff
        extr    x2, x2, x5, #56
        ldr     q25, [x1, #5712]
        ldp     x5, x7, [sp, #384]
        ldp     x8, x9, [x0, #448]
        bit     v17.16b, v25.16b, v23.16b
        mul     x10, x5, x9
        umulh   x5, x5, x9
        ldr     q25, [x1, #5728]
        mul     x9, x7, x8
        umulh   x7, x7, x8
        bit     v18.16b, v25.16b, v23.16b
        adds    x8, x10, x9
        adc     x5, x5, x7
        ldr     q25, [x1, #5744]
        ldp     x7, x9, [sp, #400]
        ldp     x10, x11, [x0, #464]
        mul     x12, x7, x11
        bit     v19.16b, v25.16b, v23.16b
        umulh   x7, x7, x11
        subs    x11, x8, x12
        cmhi    v23.2d, v20.2d, v24.2d
        sbc     x7, x5, x7
        mul     x12, x9, x10
        add     v22.2d, v24.2d, v22.2d
        umulh   x9, x9, x10
        subs    x10, x11, x12
        ldr     q24, [x1, #5760]
        sbc     x7, x7, x9
        ldp     x9, x11, [sp, #16]
        bit     v0.16b, v24.16b, v23.16b
        ldp     x12, x13, [sp, #48]
        mul     x14, x9, x13
        ldr     q24, [x1, #5776]
        umulh   x9, x9, x13
        mul     x13, x11, x12
        bit     v1.16b, v24.16b, v23.16b
        umulh   x11, x11, x12
        adds    x12, x14, x13
        ldr     q24, [x1, #5792]
        adc     x9, x9, x11
        adds    x10, x10, x12
        bit     v2.16b, v24.16b, v23.16b
        adc     x7, x7, x9
        subs    x8, x12, x8
        ldr     q24, [x1, #5808]
        sbc     x5, x9, x5
        ldp     x9, x11, [sp, #0]
        bit     v3.16b, v24.16b, v23.16b
        ldp     x12, x13, [sp, #32]
        mul     x14, x9, x13
        ldr     q24, [x1, #5824]
        umulh   x9, x9, x13
        adds    x8, x8, x14
        bit     v4.16b, v24.16b, v23.16b
        adc     x5, x5, x9
        mul     x9, x11, x12
        ldr     q24, [x1, #5840]
        umulh   x11, x11, x12
        adds    x8, x8, x9
        bit     v5.16b, v24.16b, v23.16b
        adc     x5, x5, x11
        ldp     x9, x11, [sp, #416]
        ldr     q24, [x1, #5856]
        ldp     x12, x13, [x0, #480]
        mul     x14, x9, x13
        bit     v6.16b, v24.16b, v23.16b
        umulh   x9, x9, x13
        adds    x10, x10, x14
        ldr     q24, [x1, #5872]
        adc     x7, x7, x9
        mul     x9, x11, x12
        bit     v7.16b, v24.16b, v23.16b
        umulh   x11, x11, x12
        adds    x9, x10, x9
        ldr     q24, [x1, #5888]
        adc     x7, x7, x11
        ldp     x10, x11, [sp, #432]
        bit     v16.16b, v24.16b, v23.16b
        ldp     x12, x13, [x0, #496]
        mul     x14, x10, x13
        ldr     q24, [x1, #5904]
        umulh   x10, x10, x13
        adds    x8, x8, x14
        bit     v17.16b, v24.16b, v23.16b
        adc     x5, x5, x10
        mul     x10, x11, x12
        ldr     q24, [x1, #5920]
        umulh   x11, x11, x12
        adds    x8, x8, x10
        bit     v18.16b, v24.16b, v23.16b
        adc     x5, x5, x11
        adds    x3, x9, x3
        adc     x7, x7, xzr
        ldr     q24, [x1, #5936]
        and     x9, x3, #0xffffffffffffff
        extr    x3, x7, x3, #56
        bit     v19.16b, v24.16b, v23.16b
        adds    x2, x8, x2
        adc     x5, x5, xzr
        cmhi    v20.2d, v20.2d, v22.2d
        and     x7, x2, #0xffffffffffffff
        extr    x2, x5, x2, #56
        ldr     q22, [x1, #5952]
        ldp     x5, x8, [sp, #384]
        ldp     x10, x11, [x0, #464]
        bit     v0.16b, v22.16b, v20.16b
        ldp     x12, x13, [x0, #448]
        ldp     x14, x15, [sp, #400]
        ldr     q22, [x1, #5968]
        mul     x16, x5, x10
        umulh   x5, x5, x10
        bit     v1.16b, v22.16b, v20.16b
        mul     x10, x8, x13
        umulh   x8, x8, x13
        ldr     q22, [x1, #5984]
        adds    x10, x16, x10
        adc     x5, x5, x8
        bit     v2.16b, v22.16b, v20.16b
        mul     x8, x14, x12
        umulh   x12, x14, x12
        ldr     q22, [x1, #6000]
        adds    x8, x10, x8
        adc     x5, x5, x12
        bit     v3.16b, v22.16b, v20.16b
        mul     x10, x15, x11
        umulh   x11, x15, x11
        ldr     q22, [x1, #6016]
        subs    x10, x8, x10
        sbc     x11, x5, x11
        bit     v4.16b, v22.16b, v20.16b
        ldp     x12, x13, [sp, #16]
        ldp     x14, x15, [sp, #48]
        ldr     q22, [x1, #6032]
        mul     x16, x13, x15
        umulh   x13, x13, x15
        bit     v5.16b, v22.16b, v20.16b
        adds    x10, x10, x16
        adc     x11, x11, x13
        ldr     q22, [x1, #6048]
        subs    x8, x16, x8
        sbc     x5, x13, x5
        bit     v6.16b, v22.16b, v20.16b
        ldp     x13, x15, [sp, #0]
        ldp     x16, x17, [sp, #32]
        ldr     q22, [x1, #6064]
        mul     x19, x13, x14
        umulh   x13, x13, x14
        bit     v7.16b, v22.16b, v20.16b
        adds    x8, x8, x19
        adc     x5, x5, x13
        ldr     q22, [x1, #6080]
        mul     x13, x15, x17
        umulh   x14, x15, x17
        bit     v16.16b, v22.16b, v20.16b
        adds    x8, x8, x13
        adc     x5, x5, x14
        ldr     q22, [x1, #6096]
        mul     x13, x12, x16
        umulh   x12, x12, x16
        bit     v17.16b, v22.16b, v20.16b
        adds    x8, x8, x13
        adc     x5, x5, x12
        ldr     q22, [x1, #6112]
        ldp     x12, x13, [sp, #416]
        ldp     x14, x15, [x0, #496]
        ldp     x16, x17, [x0, #480]
        bit     v18.16b, v22.16b, v20.16b
        ldp     x19, x20, [sp, #432]
        mul     x21, x12, x14
        ldr     q22, [x1, #6128]
        umulh   x12, x12, x14
        adds    x10, x10, x21
        bit     v19.16b, v22.16b, v20.16b
        adc     x11, x11, x12
        mul     x12, x13, x17
        mov     x14, #0x1fffffffffffffe
        umulh   x13, x13, x17
        adds    x10, x10, x12
        mov     x12, #0x1fffffffffffffc
        adc     x11, x11, x13
        mul     x13, x19, x16
        dup     v20.2d, x14
        umulh   x16, x19, x16
        adds    x10, x10, x13
        dup     v22.2d, x14
        adc     x11, x11, x16
        mul     x13, x20, x15
        mov     v22.d[0], x12
        umulh   x12, x20, x15
        adds    x8, x8, x13
        sub     v23.2d, v20.2d, v0.2d
        adc     x5, x5, x12
        adds    x3, x10, x3
        bit     v0.16b, v23.16b, v21.16b
        adc     x10, x11, xzr
        and     x11, x3, #0xffffffffffffff
        sub     v23.2d, v20.2d, v1.2d
        extr    x3, x10, x3, #56
        adds    x2, x8, x2
        bit     v1.16b, v23.16b, v21.16b
        adc     x5, x5, xzr
        and     x8, x2, #0xffffffffffffff
        sub     v23.2d, v22.2d, v2.2d
        extr    x2, x5, x2, #56
        ldp     x5, x10, [sp, #384]
        bit     v2.16b, v23.16b, v21.16b
        ldp     x12, x13, [x0, #464]
        ldp     x14, x15, [sp, #400]
        sub     v23.2d, v20.2d, v3.2d
        ldp     x16, x17, [x0, #448]
        mul     x19, x5, x13
        bit     v3.16b, v23.16b, v21.16b
        umulh   x5, x5, x13
        mul     x13, x10, x12
        sub     v23.2d, v20.2d, v16.2d
        umulh   x10, x10, x12
        adds    x12, x19, x13
        bit     v16.16b, v23.16b, v21.16b
        adc     x5, x5, x10
        mul     x10, x14, x17
        sub     v23.2d, v20.2d, v17.2d
        umulh   x13, x14, x17
        adds    x10, x12, x10
        bit     v17.16b, v23.16b, v21.16b
        adc     x5, x5, x13
        mul     x12, x15, x16
        sub     v22.2d, v22.2d, v18.2d
        umulh   x13, x15, x16
        adds    x10, x10, x12
        bit     v18.16b, v22.16b, v21.16b
        adc     x5, x5, x13
        ldp     x12, x13, [sp, #0]
        sub     v20.2d, v20.2d, v19.2d
        ldp     x14, x15, [sp, #48]
        ldp     x16, x17, [sp, #16]
        bit     v19.16b, v20.16b, v21.16b
        ldp     x19, x20, [sp, #32]
        mul     x21, x12, x15
        umulh   x12, x12, x15
        stp     q0, q1, [x0, #256]
        mul     x15, x13, x14
        umulh   x13, x13, x14
        stp     q2, q3, [x0, #288]
        adds    x14, x21, x15
        adc     x12, x12, x13
        stp     q4, q5, [x0, #320]
        mul     x13, x16, x20
        umulh   x15, x16, x20
        stp     q6, q7, [x0, #352]
        adds    x13, x14, x13
        adc     x12, x12, x15
        stp     q16, q17, [x0, #384]
        mul     x14, x17, x19
        umulh   x15, x17, x19
        stp     q18, q19, [x0, #416]
        adds    x13, x13, x14
        adc     x12, x12, x15
        subs    x13, x13, x10
        sbc     x12, x12, x5
        ldp     x14, x15, [sp, #416]
        ldp     x16, x17, [x0, #496]
        ldp     x19, x20, [sp, #432]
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
        stp     x11, x10, [x0, #80]
        adds    x2, x13, x2
        adc     x5, x12, xzr
        and     x10, x2, #0xffffffffffffff
        extr    x2, x5, x2, #56
        stp     x8, x10, [x0, #112]
        add     x3, x4, x3
        add     x3, x3, x2
        add     x2, x6, x2
        and     x4, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        add     x3, x7, x3
        and     x5, x2, #0xffffffffffffff
        lsr     x2, x2, #56
        add     x2, x9, x2
        stp     x5, x2, [x0, #64]
        stp     x4, x3, [x0, #96]
        ldp     x2, x3, [sp, #320]
        ldp     x4, x5, [sp, #336]
        ldp     x6, x7, [sp, #352]
        ldp     x8, x9, [sp, #368]
        ldp     x10, x11, [sp, #384]
        ldp     x12, x13, [sp, #400]
        ldp     x14, x15, [sp, #416]
        ldp     x16, x17, [sp, #432]
        add     x19, x2, x6
        add     x20, x3, x7
        add     x21, x4, x8
        add     x22, x5, x9
        add     x23, x10, x14
        add     x24, x11, x15
        add     x25, x12, x16
        add     x26, x13, x17
        stp     x19, x20, [sp, #0]
        stp     x21, x22, [sp, #16]
        stp     x23, x24, [sp, #32]
        stp     x25, x26, [sp, #48]
        mul     x27, x2, x10
        umulh   x2, x2, x10
        mul     x10, x3, x13
        umulh   x3, x3, x13
        subs    x10, x27, x10
        sbc     x3, x2, x3
        mul     x13, x4, x12
        umulh   x4, x4, x12
        subs    x10, x10, x13
        sbc     x3, x3, x4
        mul     x4, x5, x11
        umulh   x5, x5, x11
        subs    x4, x10, x4
        sbc     x3, x3, x5
        mul     x5, x20, x26
        umulh   x10, x20, x26
        mul     x11, x21, x25
        umulh   x12, x21, x25
        adds    x5, x5, x11
        adc     x10, x10, x12
        mul     x11, x22, x24
        umulh   x12, x22, x24
        adds    x5, x5, x11
        adc     x10, x10, x12
        adds    x4, x4, x5
        adc     x3, x3, x10
        subs    x5, x5, x27
        sbc     x2, x10, x2
        mul     x10, x19, x23
        umulh   x11, x19, x23
        adds    x5, x5, x10
        adc     x2, x2, x11
        mul     x10, x6, x14
        umulh   x6, x6, x14
        adds    x4, x4, x10
        adc     x3, x3, x6
        mul     x6, x7, x17
        umulh   x7, x7, x17
        adds    x5, x5, x6
        adc     x2, x2, x7
        mul     x6, x8, x16
        umulh   x7, x8, x16
        adds    x5, x5, x6
        adc     x2, x2, x7
        mul     x6, x9, x15
        umulh   x7, x9, x15
        adds    x5, x5, x6
        adc     x2, x2, x7
        and     x6, x4, #0xffffffffffffff
        extr    x3, x3, x4, #56
        and     x4, x5, #0xffffffffffffff
        extr    x2, x2, x5, #56
        ldp     x5, x7, [sp, #320]
        ldp     x8, x9, [sp, #384]
        mul     x10, x5, x9
        umulh   x5, x5, x9
        mul     x9, x7, x8
        umulh   x7, x7, x8
        adds    x8, x10, x9
        adc     x5, x5, x7
        ldp     x7, x9, [sp, #336]
        ldp     x10, x11, [sp, #400]
        mul     x12, x7, x11
        umulh   x7, x7, x11
        subs    x11, x8, x12
        sbc     x7, x5, x7
        mul     x12, x9, x10
        umulh   x9, x9, x10
        subs    x10, x11, x12
        sbc     x7, x7, x9
        ldp     x9, x11, [sp, #16]
        ldp     x12, x13, [sp, #48]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        mul     x13, x11, x12
        umulh   x11, x11, x12
        adds    x12, x14, x13
        adc     x9, x9, x11
        adds    x10, x10, x12
        adc     x7, x7, x9
        subs    x8, x12, x8
        sbc     x5, x9, x5
        ldp     x9, x11, [sp, #0]
        ldp     x12, x13, [sp, #32]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        adds    x8, x8, x14
        adc     x5, x5, x9
        mul     x9, x11, x12
        umulh   x11, x11, x12
        adds    x8, x8, x9
        adc     x5, x5, x11
        ldp     x9, x11, [sp, #352]
        ldp     x12, x13, [sp, #416]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        adds    x10, x10, x14
        adc     x7, x7, x9
        mul     x9, x11, x12
        umulh   x11, x11, x12
        adds    x9, x10, x9
        adc     x7, x7, x11
        ldp     x10, x11, [sp, #368]
        ldp     x12, x13, [sp, #432]
        mul     x14, x10, x13
        umulh   x10, x10, x13
        adds    x8, x8, x14
        adc     x5, x5, x10
        mul     x10, x11, x12
        umulh   x11, x11, x12
        adds    x8, x8, x10
        adc     x5, x5, x11
        adds    x3, x9, x3
        adc     x7, x7, xzr
        and     x9, x3, #0xffffffffffffff
        extr    x3, x7, x3, #56
        adds    x2, x8, x2
        adc     x5, x5, xzr
        and     x7, x2, #0xffffffffffffff
        extr    x2, x5, x2, #56
        ldp     x5, x8, [sp, #320]
        ldp     x10, x11, [sp, #400]
        ldp     x12, x13, [sp, #384]
        ldp     x14, x15, [sp, #336]
        mul     x16, x5, x10
        umulh   x5, x5, x10
        mul     x10, x8, x13
        umulh   x8, x8, x13
        adds    x10, x16, x10
        adc     x5, x5, x8
        mul     x8, x14, x12
        umulh   x12, x14, x12
        adds    x8, x10, x8
        adc     x5, x5, x12
        mul     x10, x15, x11
        umulh   x11, x15, x11
        subs    x10, x8, x10
        sbc     x11, x5, x11
        ldp     x12, x13, [sp, #16]
        ldp     x14, x15, [sp, #48]
        mul     x16, x13, x15
        umulh   x13, x13, x15
        adds    x10, x10, x16
        adc     x11, x11, x13
        subs    x8, x16, x8
        sbc     x5, x13, x5
        ldp     x13, x15, [sp, #0]
        ldp     x16, x17, [sp, #32]
        mul     x19, x13, x14
        umulh   x13, x13, x14
        adds    x8, x8, x19
        adc     x5, x5, x13
        mul     x13, x15, x17
        umulh   x14, x15, x17
        adds    x8, x8, x13
        adc     x5, x5, x14
        mul     x13, x12, x16
        umulh   x12, x12, x16
        adds    x8, x8, x13
        adc     x5, x5, x12
        ldp     x12, x13, [sp, #352]
        ldp     x14, x15, [sp, #432]
        ldp     x16, x17, [sp, #416]
        ldp     x19, x20, [sp, #368]
        mul     x21, x12, x14
        umulh   x12, x12, x14
        adds    x10, x10, x21
        adc     x11, x11, x12
        mul     x12, x13, x17
        umulh   x13, x13, x17
        adds    x10, x10, x12
        adc     x11, x11, x13
        mul     x12, x19, x16
        umulh   x13, x19, x16
        adds    x10, x10, x12
        adc     x11, x11, x13
        mul     x12, x20, x15
        umulh   x13, x20, x15
        adds    x8, x8, x12
        adc     x5, x5, x13
        adds    x3, x10, x3
        adc     x10, x11, xzr
        and     x11, x3, #0xffffffffffffff
        extr    x3, x10, x3, #56
        adds    x2, x8, x2
        adc     x5, x5, xzr
        and     x8, x2, #0xffffffffffffff
        extr    x2, x5, x2, #56
        ldp     x5, x10, [sp, #320]
        ldp     x12, x13, [sp, #400]
        ldp     x14, x15, [sp, #336]
        ldp     x16, x17, [sp, #384]
        mul     x19, x5, x13
        umulh   x5, x5, x13
        mul     x13, x10, x12
        umulh   x10, x10, x12
        adds    x12, x19, x13
        adc     x5, x5, x10
        mul     x10, x14, x17
        umulh   x13, x14, x17
        adds    x10, x12, x10
        adc     x5, x5, x13
        mul     x12, x15, x16
        umulh   x13, x15, x16
        adds    x10, x10, x12
        adc     x5, x5, x13
        ldp     x12, x13, [sp, #0]
        ldp     x14, x15, [sp, #48]
        ldp     x16, x17, [sp, #16]
        ldp     x19, x20, [sp, #32]
        mul     x21, x12, x15
        umulh   x12, x12, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x21, x15
        adc     x12, x12, x13
        mul     x13, x16, x20
        umulh   x15, x16, x20
        adds    x13, x14, x13
        adc     x12, x12, x15
        mul     x14, x17, x19
        umulh   x15, x17, x19
        adds    x13, x13, x14
        adc     x12, x12, x15
        subs    x13, x13, x10
        sbc     x12, x12, x5
        ldp     x14, x15, [sp, #352]
        ldp     x16, x17, [sp, #432]
        ldp     x19, x20, [sp, #368]
        ldp     x21, x22, [sp, #416]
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
        stp     x11, x10, [x0, #144]
        adds    x2, x13, x2
        adc     x5, x12, xzr
        and     x10, x2, #0xffffffffffffff
        extr    x2, x5, x2, #56
        stp     x8, x10, [x0, #176]
        add     x3, x4, x3
        add     x3, x3, x2
        add     x2, x6, x2
        and     x4, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        add     x3, x7, x3
        and     x5, x2, #0xffffffffffffff
        lsr     x2, x2, #56
        add     x2, x9, x2
        stp     x5, x2, [x0, #128]
        stp     x4, x3, [x0, #160]
        ldp     x2, x3, [sp, #256]
        ldp     x4, x5, [sp, #272]
        ldp     x6, x7, [sp, #288]
        ldp     x8, x9, [sp, #304]
        ldp     x10, x11, [x0, #448]
        ldp     x12, x13, [x0, #464]
        ldp     x14, x15, [x0, #480]
        ldp     x16, x17, [x0, #496]
        add     x19, x2, x6
        add     x20, x3, x7
        add     x21, x4, x8
        add     x22, x5, x9
        add     x23, x10, x14
        add     x24, x11, x15
        add     x25, x12, x16
        add     x26, x13, x17
        stp     x19, x20, [sp, #0]
        stp     x21, x22, [sp, #16]
        stp     x23, x24, [sp, #32]
        stp     x25, x26, [sp, #48]
        mul     x27, x2, x10
        umulh   x2, x2, x10
        mul     x10, x3, x13
        umulh   x3, x3, x13
        subs    x10, x27, x10
        sbc     x3, x2, x3
        mul     x13, x4, x12
        umulh   x4, x4, x12
        subs    x10, x10, x13
        sbc     x3, x3, x4
        mul     x4, x5, x11
        umulh   x5, x5, x11
        subs    x4, x10, x4
        sbc     x3, x3, x5
        mul     x5, x20, x26
        umulh   x10, x20, x26
        mul     x11, x21, x25
        umulh   x12, x21, x25
        adds    x5, x5, x11
        adc     x10, x10, x12
        mul     x11, x22, x24
        umulh   x12, x22, x24
        adds    x5, x5, x11
        adc     x10, x10, x12
        adds    x4, x4, x5
        adc     x3, x3, x10
        subs    x5, x5, x27
        sbc     x2, x10, x2
        mul     x10, x19, x23
        umulh   x11, x19, x23
        adds    x5, x5, x10
        adc     x2, x2, x11
        mul     x10, x6, x14
        umulh   x6, x6, x14
        adds    x4, x4, x10
        adc     x3, x3, x6
        mul     x6, x7, x17
        umulh   x7, x7, x17
        adds    x5, x5, x6
        adc     x2, x2, x7
        mul     x6, x8, x16
        umulh   x7, x8, x16
        adds    x5, x5, x6
        adc     x2, x2, x7
        mul     x6, x9, x15
        umulh   x7, x9, x15
        adds    x5, x5, x6
        adc     x2, x2, x7
        and     x6, x4, #0xffffffffffffff
        extr    x3, x3, x4, #56
        and     x4, x5, #0xffffffffffffff
        extr    x2, x2, x5, #56
        ldp     x5, x7, [sp, #256]
        ldp     x8, x9, [x0, #448]
        mul     x10, x5, x9
        umulh   x5, x5, x9
        mul     x9, x7, x8
        umulh   x7, x7, x8
        adds    x8, x10, x9
        adc     x5, x5, x7
        ldp     x7, x9, [sp, #272]
        ldp     x10, x11, [x0, #464]
        mul     x12, x7, x11
        umulh   x7, x7, x11
        subs    x11, x8, x12
        sbc     x7, x5, x7
        mul     x12, x9, x10
        umulh   x9, x9, x10
        subs    x10, x11, x12
        sbc     x7, x7, x9
        ldp     x9, x11, [sp, #16]
        ldp     x12, x13, [sp, #48]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        mul     x13, x11, x12
        umulh   x11, x11, x12
        adds    x12, x14, x13
        adc     x9, x9, x11
        adds    x10, x10, x12
        adc     x7, x7, x9
        subs    x8, x12, x8
        sbc     x5, x9, x5
        ldp     x9, x11, [sp, #0]
        ldp     x12, x13, [sp, #32]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        adds    x8, x8, x14
        adc     x5, x5, x9
        mul     x9, x11, x12
        umulh   x11, x11, x12
        adds    x8, x8, x9
        adc     x5, x5, x11
        ldp     x9, x11, [sp, #288]
        ldp     x12, x13, [x0, #480]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        adds    x10, x10, x14
        adc     x7, x7, x9
        mul     x9, x11, x12
        umulh   x11, x11, x12
        adds    x9, x10, x9
        adc     x7, x7, x11
        ldp     x10, x11, [sp, #304]
        ldp     x12, x13, [x0, #496]
        mul     x14, x10, x13
        umulh   x10, x10, x13
        adds    x8, x8, x14
        adc     x5, x5, x10
        mul     x10, x11, x12
        umulh   x11, x11, x12
        adds    x8, x8, x10
        adc     x5, x5, x11
        adds    x3, x9, x3
        adc     x7, x7, xzr
        and     x9, x3, #0xffffffffffffff
        extr    x3, x7, x3, #56
        adds    x2, x8, x2
        adc     x5, x5, xzr
        and     x7, x2, #0xffffffffffffff
        extr    x2, x5, x2, #56
        ldp     x5, x8, [sp, #256]
        ldp     x10, x11, [x0, #464]
        ldp     x12, x13, [x0, #448]
        ldp     x14, x15, [sp, #272]
        mul     x16, x5, x10
        umulh   x5, x5, x10
        mul     x10, x8, x13
        umulh   x8, x8, x13
        adds    x10, x16, x10
        adc     x5, x5, x8
        mul     x8, x14, x12
        umulh   x12, x14, x12
        adds    x8, x10, x8
        adc     x5, x5, x12
        mul     x10, x15, x11
        umulh   x11, x15, x11
        subs    x10, x8, x10
        sbc     x11, x5, x11
        ldp     x12, x13, [sp, #16]
        ldp     x14, x15, [sp, #48]
        mul     x16, x13, x15
        umulh   x13, x13, x15
        adds    x10, x10, x16
        adc     x11, x11, x13
        subs    x8, x16, x8
        sbc     x5, x13, x5
        ldp     x13, x15, [sp, #0]
        ldp     x16, x17, [sp, #32]
        mul     x19, x13, x14
        umulh   x13, x13, x14
        adds    x8, x8, x19
        adc     x5, x5, x13
        mul     x13, x15, x17
        umulh   x14, x15, x17
        adds    x8, x8, x13
        adc     x5, x5, x14
        mul     x13, x12, x16
        umulh   x12, x12, x16
        adds    x8, x8, x13
        adc     x5, x5, x12
        ldp     x12, x13, [sp, #288]
        ldp     x14, x15, [x0, #496]
        ldp     x16, x17, [x0, #480]
        ldp     x19, x20, [sp, #304]
        mul     x21, x12, x14
        umulh   x12, x12, x14
        adds    x10, x10, x21
        adc     x11, x11, x12
        mul     x12, x13, x17
        umulh   x13, x13, x17
        adds    x10, x10, x12
        adc     x11, x11, x13
        mul     x12, x19, x16
        umulh   x13, x19, x16
        adds    x10, x10, x12
        adc     x11, x11, x13
        mul     x12, x20, x15
        umulh   x13, x20, x15
        adds    x8, x8, x12
        adc     x5, x5, x13
        adds    x3, x10, x3
        adc     x10, x11, xzr
        and     x11, x3, #0xffffffffffffff
        extr    x3, x10, x3, #56
        adds    x2, x8, x2
        adc     x5, x5, xzr
        and     x8, x2, #0xffffffffffffff
        extr    x2, x5, x2, #56
        ldp     x5, x10, [sp, #256]
        ldp     x12, x13, [x0, #464]
        ldp     x14, x15, [sp, #272]
        ldp     x16, x17, [x0, #448]
        mul     x19, x5, x13
        umulh   x5, x5, x13
        mul     x13, x10, x12
        umulh   x10, x10, x12
        adds    x12, x19, x13
        adc     x5, x5, x10
        mul     x10, x14, x17
        umulh   x13, x14, x17
        adds    x10, x12, x10
        adc     x5, x5, x13
        mul     x12, x15, x16
        umulh   x13, x15, x16
        adds    x10, x10, x12
        adc     x5, x5, x13
        ldp     x12, x13, [sp, #0]
        ldp     x14, x15, [sp, #48]
        ldp     x16, x17, [sp, #16]
        ldp     x19, x20, [sp, #32]
        mul     x21, x12, x15
        umulh   x12, x12, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x21, x15
        adc     x12, x12, x13
        mul     x13, x16, x20
        umulh   x15, x16, x20
        adds    x13, x14, x13
        adc     x12, x12, x15
        mul     x14, x17, x19
        umulh   x15, x17, x19
        adds    x13, x13, x14
        adc     x12, x12, x15
        subs    x13, x13, x10
        sbc     x12, x12, x5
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

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmulbase_alt_madd_scan)

// Local subroutine: the doubling of the accumulator X, Y, Z (projective)
// of the point block at x0, giving X, Y, Z, T in extended coordinates.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmulbase_alt_dbl)

Ledwards448_scalarmulbase_alt_dbl:
        CFI_START
        ldp     x1, x2, [x0]
        ldp     x3, x4, [x0, #64]
        add     x1, x1, x3
        add     x2, x2, x4
        stp     x1, x2, [sp, #320]
        ldp     x1, x2, [x0, #16]
        ldp     x3, x4, [x0, #80]
        add     x1, x1, x3
        add     x2, x2, x4
        stp     x1, x2, [sp, #336]
        ldp     x1, x2, [x0, #32]
        ldp     x3, x4, [x0, #96]
        add     x1, x1, x3
        add     x2, x2, x4
        stp     x1, x2, [sp, #352]
        ldp     x1, x2, [x0, #48]
        ldp     x3, x4, [x0, #112]
        add     x1, x1, x3
        add     x2, x2, x4
        stp     x1, x2, [sp, #368]
        ldp     x1, x2, [x0]
        ldp     x3, x4, [x0, #16]
        ldp     x5, x6, [x0, #32]
        ldp     x7, x8, [x0, #48]
        add     x9, x1, x5
        add     x10, x2, x6
        add     x11, x3, x7
        add     x12, x4, x8
        lsl     x13, x1, #1
        lsl     x14, x2, #1
        lsl     x15, x3, #1
        lsl     x4, x4, #1
        lsl     x16, x5, #1
        lsl     x17, x6, #1
        lsl     x19, x7, #1
        lsl     x8, x8, #1
        lsl     x20, x9, #1
        lsl     x21, x10, #1
        lsl     x22, x11, #1
        lsl     x23, x12, #1
        stp     x9, x10, [sp, #0]
        stp     x11, x12, [sp, #16]
        stp     x20, x21, [sp, #32]
        stp     x22, x23, [sp, #48]
        stp     x13, x14, [sp, #64]
        stp     x15, x4, [sp, #80]
        stp     x16, x17, [sp, #96]
        stp     x19, x8, [sp, #112]
        mul     x12, x1, x1
        umulh   x1, x1, x1
        mul     x13, x2, x4
        umulh   x2, x2, x4
        subs    x4, x12, x13
        sbc     x2, x1, x2
        mul     x13, x3, x3
        umulh   x3, x3, x3
        subs    x4, x4, x13
        sbc     x2, x2, x3
        mul     x3, x10, x23
        umulh   x10, x10, x23
        mul     x13, x11, x11
        umulh   x11, x11, x11
        adds    x3, x3, x13
        adc     x10, x10, x11
        adds    x4, x4, x3
        adc     x2, x2, x10
        subs    x3, x3, x12
        sbc     x1, x10, x1
        mul     x10, x9, x9
        umulh   x9, x9, x9
        adds    x3, x3, x10
        adc     x1, x1, x9
        mul     x9, x5, x5
        umulh   x5, x5, x5
        adds    x4, x4, x9
        adc     x2, x2, x5
        mul     x5, x6, x8
        umulh   x6, x6, x8
        adds    x3, x3, x5
        adc     x1, x1, x6
        mul     x5, x7, x7
        umulh   x6, x7, x7
        adds    x3, x3, x5
        adc     x1, x1, x6
        and     x5, x4, #0xffffffffffffff
        extr    x2, x2, x4, #56
        and     x4, x3, #0xffffffffffffff
        extr    x1, x1, x3, #56
        ldp     x3, x6, [x0]
        ldp     x6, x7, [sp, #64]
        mul     x6, x3, x7
        umulh   x3, x3, x7
        ldp     x7, x8, [x0, #16]
        ldp     x8, x9, [sp, #80]
        mul     x8, x7, x9
        umulh   x7, x7, x9
        subs    x8, x6, x8
        sbc     x7, x3, x7
        ldp     x9, x10, [sp, #16]
        ldp     x10, x11, [sp, #48]
        mul     x10, x9, x11
        umulh   x9, x9, x11
        adds    x8, x8, x10
        adc     x7, x7, x9
        subs    x6, x10, x6
        sbc     x3, x9, x3
        ldp     x9, x10, [sp, #0]
        ldp     x10, x11, [sp, #32]
        mul     x10, x9, x11
        umulh   x9, x9, x11
        adds    x6, x6, x10
        adc     x3, x3, x9
        ldp     x9, x10, [x0, #32]
        ldp     x10, x11, [sp, #96]
        mul     x10, x9, x11
        umulh   x9, x9, x11
        adds    x8, x8, x10
        adc     x7, x7, x9
        ldp     x9, x10, [x0, #48]
        ldp     x10, x11, [sp, #112]
        mul     x10, x9, x11
        umulh   x9, x9, x11
        adds    x6, x6, x10
        adc     x3, x3, x9
        adds    x2, x8, x2
        adc     x7, x7, xzr
        and     x8, x2, #0xffffffffffffff
        extr    x2, x7, x2, #56
        adds    x1, x6, x1
        adc     x3, x3, xzr
        and     x6, x1, #0xffffffffffffff
        extr    x1, x3, x1, #56
        ldp     x3, x7, [x0]
        ldp     x9, x10, [sp, #80]
        mul     x10, x3, x9
        umulh   x3, x3, x9
        mul     x9, x7, x7
        umulh   x7, x7, x7
        adds    x9, x10, x9
        adc     x3, x3, x7
        ldp     x7, x10, [x0, #16]
        mul     x7, x10, x10
        umulh   x10, x10, x10
        subs    x7, x9, x7
        sbc     x10, x3, x10
        ldp     x11, x12, [sp, #16]
        mul     x11, x12, x12
        umulh   x12, x12, x12
        adds    x7, x7, x11
        adc     x10, x10, x12
        subs    x9, x11, x9
        sbc     x3, x12, x3
        ldp     x11, x12, [sp, #0]
        ldp     x13, x14, [sp, #48]
        mul     x14, x11, x13
        umulh   x11, x11, x13
        adds    x9, x9, x14
        adc     x3, x3, x11
        mul     x11, x12, x12
        umulh   x12, x12, x12
        adds    x9, x9, x11
        adc     x3, x3, x12
        ldp     x11, x12, [x0, #32]
        ldp     x13, x14, [sp, #112]
        mul     x14, x11, x13
        umulh   x11, x11, x13
        adds    x7, x7, x14
        adc     x10, x10, x11
        mul     x11, x12, x12
        umulh   x12, x12, x12
        adds    x7, x7, x11
        adc     x10, x10, x12
        ldp     x11, x12, [x0, #48]
        mul     x11, x12, x12
        umulh   x12, x12, x12
        adds    x9, x9, x11
        adc     x3, x3, x12
        adds    x2, x7, x2
        adc     x7, x10, xzr
        and     x10, x2, #0xffffffffffffff
        extr    x2, x7, x2, #56
        adds    x1, x9, x1
        adc     x3, x3, xzr
        and     x7, x1, #0xffffffffffffff
        extr    x1, x3, x1, #56
        ldp     x3, x9, [x0]
        ldp     x11, x12, [sp, #80]
        mul     x13, x3, x12
        umulh   x3, x3, x12
        mul     x12, x9, x11
        umulh   x9, x9, x11
        adds    x11, x13, x12
        adc     x3, x3, x9
        ldp     x9, x12, [sp, #0]
        ldp     x13, x14, [sp, #48]
        mul     x15, x9, x14
        umulh   x9, x9, x14
        mul     x14, x12, x13
        umulh   x12, x12, x13
        adds    x13, x15, x14
        adc     x9, x9, x12
        subs    x12, x13, x11
        sbc     x9, x9, x3
        ldp     x13, x14, [x0, #32]
        ldp     x15, x16, [sp, #112]
        mul     x17, x13, x16
        umulh   x13, x13, x16
        adds    x11, x11, x17
        adc     x3, x3, x13
        mul     x13, x14, x15
        umulh   x14, x14, x15
        adds    x11, x11, x13
        adc     x3, x3, x14
        adds    x2, x11, x2
        adc     x3, x3, xzr
        and     x11, x2, #0xffffffffffffff
        extr    x2, x3, x2, #56
        stp     x10, x11, [sp, #144]
        adds    x1, x12, x1
        adc     x3, x9, xzr
        and     x9, x1, #0xffffffffffffff
        extr    x1, x3, x1, #56
        stp     x7, x9, [sp, #176]
        add     x2, x4, x2
        add     x2, x2, x1
        add     x1, x5, x1
        and     x3, x2, #0xffffffffffffff
        lsr     x2, x2, #56
        add     x2, x6, x2
        and     x4, x1, #0xffffffffffffff
        lsr     x1, x1, #56
        add     x1, x8, x1
        stp     x4, x1, [sp, #128]
        stp     x3, x2, [sp, #160]
        ldp     x1, x2, [x0, #64]
        ldp     x3, x4, [x0, #80]
        ldp     x5, x6, [x0, #96]
        ldp     x7, x8, [x0, #112]
        add     x9, x1, x5
        add     x10, x2, x6
        add     x11, x3, x7
        add     x12, x4, x8
        lsl     x13, x1, #1
        lsl     x14, x2, #1
        lsl     x15, x3, #1
        lsl     x4, x4, #1
        lsl     x16, x5, #1
        lsl     x17, x6, #1
        lsl     x19, x7, #1
        lsl     x8, x8, #1
        lsl     x20, x9, #1
        lsl     x21, x10, #1
        lsl     x22, x11, #1
        lsl     x23, x12, #1
        stp     x9, x10, [sp, #0]
        stp     x11, x12, [sp, #16]
        stp     x20, x21, [sp, #32]
        stp     x22, x23, [sp, #48]
        stp     x13, x14, [sp, #64]
        stp     x15, x4, [sp, #80]
        stp     x16, x17, [sp, #96]
        stp     x19, x8, [sp, #112]
        mul     x12, x1, x1
        umulh   x1, x1, x1
        mul     x13, x2, x4
        umulh   x2, x2, x4
        subs    x4, x12, x13
        sbc     x2, x1, x2
        mul     x13, x3, x3
        umulh   x3, x3, x3
        subs    x4, x4, x13
        sbc     x2, x2, x3
        mul     x3, x10, x23
        umulh   x10, x10, x23
        mul     x13, x11, x11
        umulh   x11, x11, x11
        adds    x3, x3, x13
        adc     x10, x10, x11
        adds    x4, x4, x3
        adc     x2, x2, x10
        subs    x3, x3, x12
        sbc     x1, x10, x1
        mul     x10, x9, x9
        umulh   x9, x9, x9
        adds    x3, x3, x10
        adc     x1, x1, x9
        mul     x9, x5, x5
        umulh   x5, x5, x5
        adds    x4, x4, x9
        adc     x2, x2, x5
        mul     x5, x6, x8
        umulh   x6, x6, x8
        adds    x3, x3, x5
        adc     x1, x1, x6
        mul     x5, x7, x7
        umulh   x6, x7, x7
        adds    x3, x3, x5
        adc     x1, x1, x6
        and     x5, x4, #0xffffffffffffff
        extr    x2, x2, x4, #56
        and     x4, x3, #0xffffffffffffff
        extr    x1, x1, x3, #56
        ldp     x3, x6, [x0, #64]
        ldp     x6, x7, [sp, #64]
        mul     x6, x3, x7
        umulh   x3, x3, x7
        ldp     x7, x8, [x0, #80]
        ldp     x8, x9, [sp, #80]
        mul     x8, x7, x9
        umulh   x7, x7, x9
        subs    x8, x6, x8
        sbc     x7, x3, x7
        ldp     x9, x10, [sp, #16]
        ldp     x10, x11, [sp, #48]
        mul     x10, x9, x11
        umulh   x9, x9, x11
        adds    x8, x8, x10
        adc     x7, x7, x9
        subs    x6, x10, x6
        sbc     x3, x9, x3
        ldp     x9, x10, [sp, #0]
        ldp     x10, x11, [sp, #32]
        mul     x10, x9, x11
        umulh   x9, x9, x11
        adds    x6, x6, x10
        adc     x3, x3, x9
        ldp     x9, x10, [x0, #96]
        ldp     x10, x11, [sp, #96]
        mul     x10, x9, x11
        umulh   x9, x9, x11
        adds    x8, x8, x10
        adc     x7, x7, x9
        ldp     x9, x10, [x0, #112]
        ldp     x10, x11, [sp, #112]
        mul     x10, x9, x11
        umulh   x9, x9, x11
        adds    x6, x6, x10
        adc     x3, x3, x9
        adds    x2, x8, x2
        adc     x7, x7, xzr
        and     x8, x2, #0xffffffffffffff
        extr    x2, x7, x2, #56
        adds    x1, x6, x1
        adc     x3, x3, xzr
        and     x6, x1, #0xffffffffffffff
        extr    x1, x3, x1, #56
        ldp     x3, x7, [x0, #64]
        ldp     x9, x10, [sp, #80]
        mul     x10, x3, x9
        umulh   x3, x3, x9
        mul     x9, x7, x7
        umulh   x7, x7, x7
        adds    x9, x10, x9
        adc     x3, x3, x7
        ldp     x7, x10, [x0, #80]
        mul     x7, x10, x10
        umulh   x10, x10, x10
        subs    x7, x9, x7
        sbc     x10, x3, x10
        ldp     x11, x12, [sp, #16]
        mul     x11, x12, x12
        umulh   x12, x12, x12
        adds    x7, x7, x11
        adc     x10, x10, x12
        subs    x9, x11, x9
        sbc     x3, x12, x3
        ldp     x11, x12, [sp, #0]
        ldp     x13, x14, [sp, #48]
        mul     x14, x11, x13
        umulh   x11, x11, x13
        adds    x9, x9, x14
        adc     x3, x3, x11
        mul     x11, x12, x12
        umulh   x12, x12, x12
        adds    x9, x9, x11
        adc     x3, x3, x12
        ldp     x11, x12, [x0, #96]
        ldp     x13, x14, [sp, #112]
        mul     x14, x11, x13
        umulh   x11, x11, x13
        adds    x7, x7, x14
        adc     x10, x10, x11
        mul     x11, x12, x12
        umulh   x12, x12, x12
        adds    x7, x7, x11
        adc     x10, x10, x12
        ldp     x11, x12, [x0, #112]
        mul     x11, x12, x12
        umulh   x12, x12, x12
        adds    x9, x9, x11
        adc     x3, x3, x12
        adds    x2, x7, x2
        adc     x7, x10, xzr
        and     x10, x2, #0xffffffffffffff
        extr    x2, x7, x2, #56
        adds    x1, x9, x1
        adc     x3, x3, xzr
        and     x7, x1, #0xffffffffffffff
        extr    x1, x3, x1, #56
        ldp     x3, x9, [x0, #64]
        ldp     x11, x12, [sp, #80]
        mul     x13, x3, x12
        umulh   x3, x3, x12
        mul     x12, x9, x11
        umulh   x9, x9, x11
        adds    x11, x13, x12
        adc     x3, x3, x9
        ldp     x9, x12, [sp, #0]
        ldp     x13, x14, [sp, #48]
        mul     x15, x9, x14
        umulh   x9, x9, x14
        mul     x14, x12, x13
        umulh   x12, x12, x13
        adds    x13, x15, x14
        adc     x9, x9, x12
        subs    x12, x13, x11
        sbc     x9, x9, x3
        ldp     x13, x14, [x0, #96]
        ldp     x15, x16, [sp, #112]
        mul     x17, x13, x16
        umulh   x13, x13, x16
        adds    x11, x11, x17
        adc     x3, x3, x13
        mul     x13, x14, x15
        umulh   x14, x14, x15
        adds    x11, x11, x13
        adc     x3, x3, x14
        adds    x2, x11, x2
        adc     x3, x3, xzr
        and     x11, x2, #0xffffffffffffff
        extr    x2, x3, x2, #56
        stp     x10, x11, [sp, #208]
        adds    x1, x12, x1
        adc     x3, x9, xzr
        and     x9, x1, #0xffffffffffffff
        extr    x1, x3, x1, #56
        stp     x7, x9, [sp, #240]
        add     x2, x4, x2
        add     x2, x2, x1
        add     x1, x5, x1
        and     x3, x2, #0xffffffffffffff
        lsr     x2, x2, #56
        add     x2, x6, x2
        and     x4, x1, #0xffffffffffffff
        lsr     x1, x1, #56
        add     x1, x8, x1
        stp     x4, x1, [sp, #192]
        stp     x3, x2, [sp, #224]
        ldp     x1, x2, [x0, #128]
        ldp     x3, x4, [x0, #144]
        ldp     x5, x6, [x0, #160]
        ldp     x7, x8, [x0, #176]
        add     x9, x1, x5
        add     x10, x2, x6
        add     x11, x3, x7
        add     x12, x4, x8
        lsl     x13, x1, #1
        lsl     x14, x2, #1
        lsl     x15, x3, #1
        lsl     x4, x4, #1
        lsl     x16, x5, #1
        lsl     x17, x6, #1
        lsl     x19, x7, #1
        lsl     x8, x8, #1
        lsl     x20, x9, #1
        lsl     x21, x10, #1
        lsl     x22, x11, #1
        lsl     x23, x12, #1
        stp     x9, x10, [sp, #0]
        stp     x11, x12, [sp, #16]
        stp     x20, x21, [sp, #32]
        stp     x22, x23, [sp, #48]
        stp     x13, x14, [sp, #64]
        stp     x15, x4, [sp, #80]
        stp     x16, x17, [sp, #96]
        stp     x19, x8, [sp, #112]
        mul     x12, x1, x1
        umulh   x1, x1, x1
        mul     x13, x2, x4
        umulh   x2, x2, x4
        subs    x4, x12, x13
        sbc     x2, x1, x2
        mul     x13, x3, x3
        umulh   x3, x3, x3
        subs    x4, x4, x13
        sbc     x2, x2, x3
        mul     x3, x10, x23
        umulh   x10, x10, x23
        mul     x13, x11, x11
        umulh   x11, x11, x11
        adds    x3, x3, x13
        adc     x10, x10, x11
        adds    x4, x4, x3
        adc     x2, x2, x10
        subs    x3, x3, x12
        sbc     x1, x10, x1
        mul     x10, x9, x9
        umulh   x9, x9, x9
        adds    x3, x3, x10
        adc     x1, x1, x9
        mul     x9, x5, x5
        umulh   x5, x5, x5
        adds    x4, x4, x9
        adc     x2, x2, x5
        mul     x5, x6, x8
        umulh   x6, x6, x8
        adds    x3, x3, x5
        adc     x1, x1, x6
        mul     x5, x7, x7
        umulh   x6, x7, x7
        adds    x3, x3, x5
        adc     x1, x1, x6
        and     x5, x4, #0xffffffffffffff
        extr    x2, x2, x4, #56
        and     x4, x3, #0xffffffffffffff
        extr    x1, x1, x3, #56
        ldp     x3, x6, [x0, #128]
        ldp     x6, x7, [sp, #64]
        mul     x6, x3, x7
        umulh   x3, x3, x7
        ldp     x7, x8, [x0, #144]
        ldp     x8, x9, [sp, #80]
        mul     x8, x7, x9
        umulh   x7, x7, x9
        subs    x8, x6, x8
        sbc     x7, x3, x7
        ldp     x9, x10, [sp, #16]
        ldp     x10, x11, [sp, #48]
        mul     x10, x9, x11
        umulh   x9, x9, x11
        adds    x8, x8, x10
        adc     x7, x7, x9
        subs    x6, x10, x6
        sbc     x3, x9, x3
        ldp     x9, x10, [sp, #0]
        ldp     x10, x11, [sp, #32]
        mul     x10, x9, x11
        umulh   x9, x9, x11
        adds    x6, x6, x10
        adc     x3, x3, x9
        ldp     x9, x10, [x0, #160]
        ldp     x10, x11, [sp, #96]
        mul     x10, x9, x11
        umulh   x9, x9, x11
        adds    x8, x8, x10
        adc     x7, x7, x9
        ldp     x9, x10, [x0, #176]
        ldp     x10, x11, [sp, #112]
        mul     x10, x9, x11
        umulh   x9, x9, x11
        adds    x6, x6, x10
        adc     x3, x3, x9
        adds    x2, x8, x2
        adc     x7, x7, xzr
        and     x8, x2, #0xffffffffffffff
        extr    x2, x7, x2, #56
        adds    x1, x6, x1
        adc     x3, x3, xzr
        and     x6, x1, #0xffffffffffffff
        extr    x1, x3, x1, #56
        ldp     x3, x7, [x0, #128]
        ldp     x9, x10, [sp, #80]
        mul     x10, x3, x9
        umulh   x3, x3, x9
        mul     x9, x7, x7
        umulh   x7, x7, x7
        adds    x9, x10, x9
        adc     x3, x3, x7
        ldp     x7, x10, [x0, #144]
        mul     x7, x10, x10
        umulh   x10, x10, x10
        subs    x7, x9, x7
        sbc     x10, x3, x10
        ldp     x11, x12, [sp, #16]
        mul     x11, x12, x12
        umulh   x12, x12, x12
        adds    x7, x7, x11
        adc     x10, x10, x12
        subs    x9, x11, x9
        sbc     x3, x12, x3
        ldp     x11, x12, [sp, #0]
        ldp     x13, x14, [sp, #48]
        mul     x14, x11, x13
        umulh   x11, x11, x13
        adds    x9, x9, x14
        adc     x3, x3, x11
        mul     x11, x12, x12
        umulh   x12, x12, x12
        adds    x9, x9, x11
        adc     x3, x3, x12
        ldp     x11, x12, [x0, #160]
        ldp     x13, x14, [sp, #112]
        mul     x14, x11, x13
        umulh   x11, x11, x13
        adds    x7, x7, x14
        adc     x10, x10, x11
        mul     x11, x12, x12
        umulh   x12, x12, x12
        adds    x7, x7, x11
        adc     x10, x10, x12
        ldp     x11, x12, [x0, #176]
        mul     x11, x12, x12
        umulh   x12, x12, x12
        adds    x9, x9, x11
        adc     x3, x3, x12
        adds    x2, x7, x2
        adc     x7, x10, xzr
        and     x10, x2, #0xffffffffffffff
        extr    x2, x7, x2, #56
        adds    x1, x9, x1
        adc     x3, x3, xzr
        and     x7, x1, #0xffffffffffffff
        extr    x1, x3, x1, #56
        ldp     x3, x9, [x0, #128]
        ldp     x11, x12, [sp, #80]
        mul     x13, x3, x12
        umulh   x3, x3, x12
        mul     x12, x9, x11
        umulh   x9, x9, x11
        adds    x11, x13, x12
        adc     x3, x3, x9
        ldp     x9, x12, [sp, #0]
        ldp     x13, x14, [sp, #48]
        mul     x15, x9, x14
        umulh   x9, x9, x14
        mul     x14, x12, x13
        umulh   x12, x12, x13
        adds    x13, x15, x14
        adc     x9, x9, x12
        subs    x12, x13, x11
        sbc     x9, x9, x3
        ldp     x13, x14, [x0, #160]
        ldp     x15, x16, [sp, #112]
        mul     x17, x13, x16
        umulh   x13, x13, x16
        adds    x11, x11, x17
        adc     x3, x3, x13
        mul     x13, x14, x15
        umulh   x14, x14, x15
        adds    x11, x11, x13
        adc     x3, x3, x14
        adds    x2, x11, x2
        adc     x3, x3, xzr
        and     x11, x2, #0xffffffffffffff
        extr    x2, x3, x2, #56
        stp     x10, x11, [sp, #272]
        adds    x1, x12, x1
        adc     x3, x9, xzr
        and     x9, x1, #0xffffffffffffff
        extr    x1, x3, x1, #56
        stp     x7, x9, [sp, #304]
        add     x2, x4, x2
        add     x2, x2, x1
        add     x1, x5, x1
        and     x3, x2, #0xffffffffffffff
        lsr     x2, x2, #56
        add     x2, x6, x2
        and     x4, x1, #0xffffffffffffff
        lsr     x1, x1, #56
        add     x1, x8, x1
        stp     x4, x1, [sp, #256]
        stp     x3, x2, [sp, #288]
        ldp     x1, x2, [sp, #320]
        ldp     x3, x4, [sp, #336]
        ldp     x5, x6, [sp, #352]
        ldp     x7, x8, [sp, #368]
        add     x9, x1, x5
        add     x10, x2, x6
        add     x11, x3, x7
        add     x12, x4, x8
        lsl     x13, x1, #1
        lsl     x14, x2, #1
        lsl     x15, x3, #1
        lsl     x4, x4, #1
        lsl     x16, x5, #1
        lsl     x17, x6, #1
        lsl     x19, x7, #1
        lsl     x8, x8, #1
        lsl     x20, x9, #1
        lsl     x21, x10, #1
        lsl     x22, x11, #1
        lsl     x23, x12, #1
        stp     x9, x10, [sp, #0]
        stp     x11, x12, [sp, #16]
        stp     x20, x21, [sp, #32]
        stp     x22, x23, [sp, #48]
        stp     x13, x14, [sp, #64]
        stp     x15, x4, [sp, #80]
        stp     x16, x17, [sp, #96]
        stp     x19, x8, [sp, #112]
        mul     x12, x1, x1
        umulh   x1, x1, x1
        mul     x13, x2, x4
        umulh   x2, x2, x4
        subs    x4, x12, x13
        sbc     x2, x1, x2
        mul     x13, x3, x3
        umulh   x3, x3, x3
        subs    x4, x4, x13
        sbc     x2, x2, x3
        mul     x3, x10, x23
        umulh   x10, x10, x23
        mul     x13, x11, x11
        umulh   x11, x11, x11
        adds    x3, x3, x13
        adc     x10, x10, x11
        adds    x4, x4, x3
        adc     x2, x2, x10
        subs    x3, x3, x12
        sbc     x1, x10, x1
        mul     x10, x9, x9
        umulh   x9, x9, x9
        adds    x3, x3, x10
        adc     x1, x1, x9
        mul     x9, x5, x5
        umulh   x5, x5, x5
        adds    x4, x4, x9
        adc     x2, x2, x5
        mul     x5, x6, x8
        umulh   x6, x6, x8
        adds    x3, x3, x5
        adc     x1, x1, x6
        mul     x5, x7, x7
        umulh   x6, x7, x7
        adds    x3, x3, x5
        adc     x1, x1, x6
        and     x5, x4, #0xffffffffffffff
        extr    x2, x2, x4, #56
        and     x4, x3, #0xffffffffffffff
        extr    x1, x1, x3, #56
        ldp     x3, x6, [sp, #320]
        ldp     x6, x7, [sp, #64]
        mul     x6, x3, x7
        umulh   x3, x3, x7
        ldp     x7, x8, [sp, #336]
        ldp     x8, x9, [sp, #80]
        mul     x8, x7, x9
        umulh   x7, x7, x9
        subs    x8, x6, x8
        sbc     x7, x3, x7
        ldp     x9, x10, [sp, #16]
        ldp     x10, x11, [sp, #48]
        mul     x10, x9, x11
        umulh   x9, x9, x11
        adds    x8, x8, x10
        adc     x7, x7, x9
        subs    x6, x10, x6
        sbc     x3, x9, x3
        ldp     x9, x10, [sp, #0]
        ldp     x10, x11, [sp, #32]
        mul     x10, x9, x11
        umulh   x9, x9, x11
        adds    x6, x6, x10
        adc     x3, x3, x9
        ldp     x9, x10, [sp, #352]
        ldp     x10, x11, [sp, #96]
        mul     x10, x9, x11
        umulh   x9, x9, x11
        adds    x8, x8, x10
        adc     x7, x7, x9
        ldp     x9, x10, [sp, #368]
        ldp     x10, x11, [sp, #112]
        mul     x10, x9, x11
        umulh   x9, x9, x11
        adds    x6, x6, x10
        adc     x3, x3, x9
        adds    x2, x8, x2
        adc     x7, x7, xzr
        and     x8, x2, #0xffffffffffffff
        extr    x2, x7, x2, #56
        adds    x1, x6, x1
        adc     x3, x3, xzr
        and     x6, x1, #0xffffffffffffff
        extr    x1, x3, x1, #56
        ldp     x3, x7, [sp, #320]
        ldp     x9, x10, [sp, #80]
        mul     x10, x3, x9
        umulh   x3, x3, x9
        mul     x9, x7, x7
        umulh   x7, x7, x7
        adds    x9, x10, x9
        adc     x3, x3, x7
        ldp     x7, x10, [sp, #336]
        mul     x7, x10, x10
        umulh   x10, x10, x10
        subs    x7, x9, x7
        sbc     x10, x3, x10
        ldp     x11, x12, [sp, #16]
        mul     x11, x12, x12
        umulh   x12, x12, x12
        adds    x7, x7, x11
        adc     x10, x10, x12
        subs    x9, x11, x9
        sbc     x3, x12, x3
        ldp     x11, x12, [sp, #0]
        ldp     x13, x14, [sp, #48]
        mul     x14, x11, x13
        umulh   x11, x11, x13
        adds    x9, x9, x14
        adc     x3, x3, x11
        mul     x11, x12, x12
        umulh   x12, x12, x12
        adds    x9, x9, x11
        adc     x3, x3, x12
        ldp     x11, x12, [sp, #352]
        ldp     x13, x14, [sp, #112]
        mul     x14, x11, x13
        umulh   x11, x11, x13
        adds    x7, x7, x14
        adc     x10, x10, x11
        mul     x11, x12, x12
        umulh   x12, x12, x12
        adds    x7, x7, x11
        adc     x10, x10, x12
        ldp     x11, x12, [sp, #368]
        mul     x11, x12, x12
        umulh   x12, x12, x12
        adds    x9, x9, x11
        adc     x3, x3, x12
        adds    x2, x7, x2
        adc     x7, x10, xzr
        and     x10, x2, #0xffffffffffffff
        extr    x2, x7, x2, #56
        adds    x1, x9, x1
        adc     x3, x3, xzr
        and     x7, x1, #0xffffffffffffff
        extr    x1, x3, x1, #56
        ldp     x3, x9, [sp, #320]
        ldp     x11, x12, [sp, #80]
        mul     x13, x3, x12
        umulh   x3, x3, x12
        mul     x12, x9, x11
        umulh   x9, x9, x11
        adds    x11, x13, x12
        adc     x3, x3, x9
        ldp     x9, x12, [sp, #0]
        ldp     x13, x14, [sp, #48]
        mul     x15, x9, x14
        umulh   x9, x9, x14
        mul     x14, x12, x13
        umulh   x12, x12, x13
        adds    x13, x15, x14
        adc     x9, x9, x12
        subs    x12, x13, x11
        sbc     x9, x9, x3
        ldp     x13, x14, [sp, #352]
        ldp     x15, x16, [sp, #112]
        mul     x17, x13, x16
        umulh   x13, x13, x16
        adds    x11, x11, x17
        adc     x3, x3, x13
        mul     x13, x14, x15
        umulh   x14, x14, x15
        adds    x11, x11, x13
        adc     x3, x3, x14
        adds    x2, x11, x2
        adc     x3, x3, xzr
        and     x11, x2, #0xffffffffffffff
        extr    x2, x3, x2, #56
        stp     x10, x11, [sp, #400]
        adds    x1, x12, x1
        adc     x3, x9, xzr
        and     x9, x1, #0xffffffffffffff
        extr    x1, x3, x1, #56
        stp     x7, x9, [sp, #432]
        add     x2, x4, x2
        add     x2, x2, x1
        add     x1, x5, x1
        and     x3, x2, #0xffffffffffffff
        lsr     x2, x2, #56
        add     x2, x6, x2
        and     x4, x1, #0xffffffffffffff
        lsr     x1, x1, #56
        add     x1, x8, x1
        stp     x4, x1, [sp, #384]
        stp     x3, x2, [sp, #416]
        mov     x1, #0x1fffffffffffffe
        mov     x2, #0x1fffffffffffffc
        ldp     x3, x4, [sp, #128]
        ldp     x5, x6, [sp, #192]
        add     x7, x3, x5
        add     x5, x5, x1
        sub     x3, x5, x3
        add     x5, x4, x6
        add     x6, x6, x1
        sub     x4, x6, x4
        stp     x7, x5, [sp, #320]
        stp     x3, x4, [sp, #448]
        ldp     x3, x4, [sp, #144]
        ldp     x5, x6, [sp, #208]
        add     x7, x3, x5
        add     x5, x5, x1
        sub     x3, x5, x3
        add     x5, x4, x6
        add     x6, x6, x1
        sub     x4, x6, x4
        stp     x7, x5, [sp, #336]
        stp     x3, x4, [sp, #464]
        ldp     x3, x4, [sp, #160]
        ldp     x5, x6, [sp, #224]
        add     x7, x3, x5
        add     x2, x5, x2
        sub     x2, x2, x3
        add     x3, x4, x6
        add     x5, x6, x1
        sub     x4, x5, x4
        stp     x7, x3, [sp, #352]
        stp     x2, x4, [sp, #480]
        ldp     x2, x3, [sp, #176]
        ldp     x4, x5, [sp, #240]
        add     x6, x2, x4
        add     x4, x4, x1
        sub     x2, x4, x2
        add     x4, x3, x5
        add     x1, x5, x1
        sub     x1, x1, x3
        stp     x6, x4, [sp, #368]
        stp     x2, x1, [sp, #496]
        movz    x1, #0xfffd, lsl #0
        movk    x1, #0xffff, lsl #16
        movk    x1, #0xffff, lsl #32
        movk    x1, #0x2ff, lsl #48
        movz    x2, #0xfffa, lsl #0
        movk    x2, #0xffff, lsl #16
        movk    x2, #0xffff, lsl #32
        movk    x2, #0x2ff, lsl #48
        ldp     x3, x4, [sp, #384]
        ldp     x5, x6, [sp, #128]
        ldp     x7, x8, [sp, #192]
        add     x3, x3, x1
        sub     x3, x3, x5
        sub     x3, x3, x7
        and     x5, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        add     x4, x4, x1
        sub     x4, x4, x6
        sub     x4, x4, x8
        add     x3, x4, x3
        and     x4, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        ldp     x6, x7, [sp, #400]
        ldp     x8, x9, [sp, #144]
        ldp     x10, x11, [sp, #208]
        add     x6, x6, x1
        sub     x6, x6, x8
        sub     x6, x6, x10
        add     x3, x6, x3
        and     x6, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        add     x7, x7, x1
        sub     x7, x7, x9
        sub     x7, x7, x11
        add     x3, x7, x3
        and     x7, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        stp     x6, x7, [x0, #464]
        ldp     x6, x7, [sp, #416]
        ldp     x8, x9, [sp, #160]
        ldp     x10, x11, [sp, #224]
        add     x6, x6, x2
        sub     x6, x6, x8
        sub     x6, x6, x10
        add     x3, x6, x3
        and     x6, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        add     x7, x7, x1
        sub     x7, x7, x9
        sub     x7, x7, x11
        add     x3, x7, x3
        and     x7, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        ldp     x8, x9, [sp, #432]
        ldp     x10, x11, [sp, #176]
        ldp     x12, x13, [sp, #240]
        add     x8, x8, x1
        sub     x8, x8, x10
        sub     x8, x8, x12
        add     x3, x8, x3
        and     x8, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        add     x9, x9, x1
        sub     x9, x9, x11
        sub     x9, x9, x13
        add     x3, x9, x3
        and     x9, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        stp     x8, x9, [x0, #496]
        add     x5, x5, x3
        stp     x5, x4, [x0, #448]
        add     x3, x6, x3
        stp     x3, x7, [x0, #480]
        ldp     x3, x4, [sp, #256]
        ldp     x5, x6, [sp, #128]
        ldp     x7, x8, [sp, #192]
        add     x3, x3, x3
        add     x3, x3, x1
        sub     x3, x3, x5
        sub     x3, x3, x7
        and     x5, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        add     x4, x4, x4
        add     x4, x4, x1
        sub     x4, x4, x6
        sub     x4, x4, x8
        add     x3, x4, x3
        and     x4, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        ldp     x6, x7, [sp, #272]
        ldp     x8, x9, [sp, #144]
        ldp     x10, x11, [sp, #208]
        add     x6, x6, x6
        add     x6, x6, x1
        sub     x6, x6, x8
        sub     x6, x6, x10
        add     x3, x6, x3
        and     x6, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        add     x7, x7, x7
        add     x7, x7, x1
        sub     x7, x7, x9
        sub     x7, x7, x11
        add     x3, x7, x3
        and     x7, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        stp     x6, x7, [sp, #400]
        ldp     x6, x7, [sp, #288]
        ldp     x8, x9, [sp, #160]
        ldp     x10, x11, [sp, #224]
        add     x6, x6, x6
        add     x2, x6, x2
        sub     x2, x2, x8
        sub     x2, x2, x10
        add     x2, x2, x3
        and     x3, x2, #0xffffffffffffff
        lsr     x2, x2, #56
        add     x6, x7, x7
        add     x6, x6, x1
        sub     x6, x6, x9
        sub     x6, x6, x11
        add     x2, x6, x2
        and     x6, x2, #0xffffffffffffff
        lsr     x2, x2, #56
        ldp     x7, x8, [sp, #304]
        ldp     x9, x10, [sp, #176]
        ldp     x11, x12, [sp, #240]
        add     x7, x7, x7
        add     x7, x7, x1
        sub     x7, x7, x9
        sub     x7, x7, x11
        add     x2, x7, x2
        and     x7, x2, #0xffffffffffffff
        lsr     x2, x2, #56
        add     x8, x8, x8
        add     x1, x8, x1
        sub     x1, x1, x10
        sub     x1, x1, x12
        add     x1, x1, x2
        and     x2, x1, #0xffffffffffffff
        lsr     x1, x1, #56
        stp     x7, x2, [sp, #432]
        add     x2, x5, x1
        stp     x2, x4, [sp, #384]
        add     x1, x3, x1
        stp     x1, x6, [sp, #416]
        ldp     x1, x2, [x0, #448]
        ldp     x3, x4, [x0, #464]
        ldp     x5, x6, [x0, #480]
        ldp     x7, x8, [x0, #496]
        ldp     x9, x10, [sp, #384]
        ldp     x11, x12, [sp, #400]
        ldp     x13, x14, [sp, #416]
        ldp     x15, x16, [sp, #432]
        add     x17, x1, x5
        add     x19, x2, x6
        add     x20, x3, x7
        add     x21, x4, x8
        add     x22, x9, x13
        add     x23, x10, x14
        add     x24, x11, x15
        add     x25, x12, x16
        stp     x17, x19, [sp, #0]
        stp     x20, x21, [sp, #16]
        stp     x22, x23, [sp, #32]
        stp     x24, x25, [sp, #48]
        mul     x26, x1, x9
        umulh   x1, x1, x9
        mul     x9, x2, x12
        umulh   x2, x2, x12
        subs    x9, x26, x9
        sbc     x2, x1, x2
        mul     x12, x3, x11
        umulh   x3, x3, x11
        subs    x9, x9, x12
        sbc     x2, x2, x3
        mul     x3, x4, x10
        umulh   x4, x4, x10
        subs    x3, x9, x3
        sbc     x2, x2, x4
        mul     x4, x19, x25
        umulh   x9, x19, x25
        mul     x10, x20, x24
        umulh   x11, x20, x24
        adds    x4, x4, x10
        adc     x9, x9, x11
        mul     x10, x21, x23
        umulh   x11, x21, x23
        adds    x4, x4, x10
        adc     x9, x9, x11
        adds    x3, x3, x4
        adc     x2, x2, x9
        subs    x4, x4, x26
        sbc     x1, x9, x1
        mul     x9, x17, x22
        umulh   x10, x17, x22
        adds    x4, x4, x9
        adc     x1, x1, x10
        mul     x9, x5, x13
        umulh   x5, x5, x13
        adds    x3, x3, x9
        adc     x2, x2, x5
        mul     x5, x6, x16
        umulh   x6, x6, x16
        adds    x4, x4, x5
        adc     x1, x1, x6
        mul     x5, x7, x15
        umulh   x6, x7, x15
        adds    x4, x4, x5
        adc     x1, x1, x6
        mul     x5, x8, x14
        umulh   x6, x8, x14
        adds    x4, x4, x5
        adc     x1, x1, x6
        and     x5, x3, #0xffffffffffffff
        extr    x2, x2, x3, #56
        and     x3, x4, #0xffffffffffffff
        extr    x1, x1, x4, #56
        ldp     x4, x6, [x0, #448]
        ldp     x7, x8, [sp, #384]
        mul     x9, x4, x8
        umulh   x4, x4, x8
        mul     x8, x6, x7
        umulh   x6, x6, x7
        adds    x7, x9, x8
        adc     x4, x4, x6
        ldp     x6, x8, [x0, #464]
        ldp     x9, x10, [sp, #400]
        mul     x11, x6, x10
        umulh   x6, x6, x10
        subs    x10, x7, x11
        sbc     x6, x4, x6
        mul     x11, x8, x9
        umulh   x8, x8, x9
        subs    x9, x10, x11
        sbc     x6, x6, x8
        ldp     x8, x10, [sp, #16]
        ldp     x11, x12, [sp, #48]
        mul     x13, x8, x12
        umulh   x8, x8, x12
        mul     x12, x10, x11
        umulh   x10, x10, x11
        adds    x11, x13, x12
        adc     x8, x8, x10
        adds    x9, x9, x11
        adc     x6, x6, x8
        subs    x7, x11, x7
        sbc     x4, x8, x4
        ldp     x8, x10, [sp, #0]
        ldp     x11, x12, [sp, #32]
        mul     x13, x8, x12
        umulh   x8, x8, x12
        adds    x7, x7, x13
        adc     x4, x4, x8
        mul     x8, x10, x11
        umulh   x10, x10, x11
        adds    x7, x7, x8
        adc     x4, x4, x10
        ldp     x8, x10, [x0, #480]
        ldp     x11, x12, [sp, #416]
        mul     x13, x8, x12
        umulh   x8, x8, x12
        adds    x9, x9, x13
        adc     x6, x6, x8
        mul     x8, x10, x11
        umulh   x10, x10, x11
        adds    x8, x9, x8
        adc     x6, x6, x10
        ldp     x9, x10, [x0, #496]
        ldp     x11, x12, [sp, #432]
        mul     x13, x9, x12
        umulh   x9, x9, x12
        adds    x7, x7, x13
        adc     x4, x4, x9
        mul     x9, x10, x11
        umulh   x10, x10, x11
        adds    x7, x7, x9
        adc     x4, x4, x10
        adds    x2, x8, x2
        adc     x6, x6, xzr
        and     x8, x2, #0xffffffffffffff
        extr    x2, x6, x2, #56
        adds    x1, x7, x1
        adc     x4, x4, xzr
        and     x6, x1, #0xffffffffffffff
        extr    x1, x4, x1, #56
        ldp     x4, x7, [x0, #448]
        ldp     x9, x10, [sp, #400]
        ldp     x11, x12, [sp, #384]
        ldp     x13, x14, [x0, #464]
        mul     x15, x4, x9
        umulh   x4, x4, x9
        mul     x9, x7, x12
        umulh   x7, x7, x12
        adds    x9, x15, x9
        adc     x4, x4, x7
        mul     x7, x13, x11
        umulh   x11, x13, x11
        adds    x7, x9, x7
        adc     x4, x4, x11
        mul     x9, x14, x10
        umulh   x10, x14, x10
        subs    x9, x7, x9
        sbc     x10, x4, x10
        ldp     x11, x12, [sp, #16]
        ldp     x13, x14, [sp, #48]
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x9, x9, x15
        adc     x10, x10, x12
        subs    x7, x15, x7
        sbc     x4, x12, x4
        ldp     x12, x14, [sp, #0]
        ldp     x15, x16, [sp, #32]
        mul     x17, x12, x13
        umulh   x12, x12, x13
        adds    x7, x7, x17
        adc     x4, x4, x12
        mul     x12, x14, x16
        umulh   x13, x14, x16
        adds    x7, x7, x12
        adc     x4, x4, x13
        mul     x12, x11, x15
        umulh   x11, x11, x15
        adds    x7, x7, x12
        adc     x4, x4, x11
        ldp     x11, x12, [x0, #480]
        ldp     x13, x14, [sp, #432]
        ldp     x15, x16, [sp, #416]
        ldp     x17, x19, [x0, #496]
        mul     x20, x11, x13
        umulh   x11, x11, x13
        adds    x9, x9, x20
        adc     x10, x10, x11
        mul     x11, x12, x16
        umulh   x12, x12, x16
        adds    x9, x9, x11
        adc     x10, x10, x12
        mul     x11, x17, x15
        umulh   x12, x17, x15
        adds    x9, x9, x11
        adc     x10, x10, x12
        mul     x11, x19, x14
        umulh   x12, x19, x14
        adds    x7, x7, x11
        adc     x4, x4, x12
        adds    x2, x9, x2
        adc     x9, x10, xzr
        and     x10, x2, #0xffffffffffffff
        extr    x2, x9, x2, #56
        adds    x1, x7, x1
        adc     x4, x4, xzr
        and     x7, x1, #0xffffffffffffff
        extr    x1, x4, x1, #56
        ldp     x4, x9, [x0, #448]
        ldp     x11, x12, [sp, #400]
        ldp     x13, x14, [x0, #464]
        ldp     x15, x16, [sp, #384]
        mul     x17, x4, x12
        umulh   x4, x4, x12
        mul     x12, x9, x11
        umulh   x9, x9, x11
        adds    x11, x17, x12
        adc     x4, x4, x9
        mul     x9, x13, x16
        umulh   x12, x13, x16
        adds    x9, x11, x9
        adc     x4, x4, x12
        mul     x11, x14, x15
        umulh   x12, x14, x15
        adds    x9, x9, x11
        adc     x4, x4, x12
        ldp     x11, x12, [sp, #0]
        ldp     x13, x14, [sp, #48]
        ldp     x15, x16, [sp, #16]
        ldp     x17, x19, [sp, #32]
        mul     x20, x11, x14
        umulh   x11, x11, x14
        mul     x14, x12, x13
        umulh   x12, x12, x13
        adds    x13, x20, x14
        adc     x11, x11, x12
        mul     x12, x15, x19
        umulh   x14, x15, x19
        adds    x12, x13, x12
        adc     x11, x11, x14
        mul     x13, x16, x17
        umulh   x14, x16, x17
        adds    x12, x12, x13
        adc     x11, x11, x14
        subs    x12, x12, x9
        sbc     x11, x11, x4
        ldp     x13, x14, [x0, #480]
        ldp     x15, x16, [sp, #432]
        ldp     x17, x19, [x0, #496]
        ldp     x20, x21, [sp, #416]
        mul     x22, x13, x16
        umulh   x13, x13, x16
        adds    x9, x9, x22
        adc     x4, x4, x13
        mul     x13, x14, x15
        umulh   x14, x14, x15
        adds    x9, x9, x13
        adc     x4, x4, x14
        mul     x13, x17, x21
        umulh   x14, x17, x21
        adds    x9, x9, x13
        adc     x4, x4, x14
        mul     x13, x19, x20
        umulh   x14, x19, x20
        adds    x9, x9, x13
        adc     x4, x4, x14
        adds    x2, x9, x2
        adc     x4, x4, xzr
        and     x9, x2, #0xffffffffffffff
        extr    x2, x4, x2, #56
        stp     x10, x9, [x0, #16]
        adds    x1, x12, x1
        adc     x4, x11, xzr
        and     x9, x1, #0xffffffffffffff
        extr    x1, x4, x1, #56
        stp     x7, x9, [x0, #48]
        add     x2, x3, x2
        add     x2, x2, x1
        add     x1, x5, x1
        and     x3, x2, #0xffffffffffffff
        lsr     x2, x2, #56
        add     x2, x6, x2
        and     x4, x1, #0xffffffffffffff
        lsr     x1, x1, #56
        add     x1, x8, x1
        stp     x4, x1, [x0]
        stp     x3, x2, [x0, #32]
        ldp     x1, x2, [sp, #320]
        ldp     x3, x4, [sp, #336]
        ldp     x5, x6, [sp, #352]
        ldp     x7, x8, [sp, #368]
        ldp     x9, x10, [sp, #448]
        ldp     x11, x12, [sp, #464]
        ldp     x13, x14, [sp, #480]
        ldp     x15, x16, [sp, #496]
        add     x17, x1, x5
        add     x19, x2, x6
        add     x20, x3, x7
        add     x21, x4, x8
        add     x22, x9, x13
        add     x23, x10, x14
        add     x24, x11, x15
        add     x25, x12, x16
        stp     x17, x19, [sp, #0]
        stp     x20, x21, [sp, #16]
        stp     x22, x23, [sp, #32]
        stp     x24, x25, [sp, #48]
        mul     x26, x1, x9
        umulh   x1, x1, x9
        mul     x9, x2, x12
        umulh   x2, x2, x12
        subs    x9, x26, x9
        sbc     x2, x1, x2
        mul     x12, x3, x11
        umulh   x3, x3, x11
        subs    x9, x9, x12
        sbc     x2, x2, x3
        mul     x3, x4, x10
        umulh   x4, x4, x10
        subs    x3, x9, x3
        sbc     x2, x2, x4
        mul     x4, x19, x25
        umulh   x9, x19, x25
        mul     x10, x20, x24
        umulh   x11, x20, x24
        adds    x4, x4, x10
        adc     x9, x9, x11
        mul     x10, x21, x23
        umulh   x11, x21, x23
        adds    x4, x4, x10
        adc     x9, x9, x11
        adds    x3, x3, x4
        adc     x2, x2, x9
        subs    x4, x4, x26
        sbc     x1, x9, x1
        mul     x9, x17, x22
        umulh   x10, x17, x22
        adds    x4, x4, x9
        adc     x1, x1, x10
        mul     x9, x5, x13
        umulh   x5, x5, x13
        adds    x3, x3, x9
        adc     x2, x2, x5
        mul     x5, x6, x16
        umulh   x6, x6, x16
        adds    x4, x4, x5
        adc     x1, x1, x6
        mul     x5, x7, x15
        umulh   x6, x7, x15
        adds    x4, x4, x5
        adc     x1, x1, x6
        mul     x5, x8, x14
        umulh   x6, x8, x14
        adds    x4, x4, x5
        adc     x1, x1, x6
        and     x5, x3, #0xffffffffffffff
        extr    x2, x2, x3, #56
        and     x3, x4, #0xffffffffffffff
        extr    x1, x1, x4, #56
        ldp     x4, x6, [sp, #320]
        ldp     x7, x8, [sp, #448]
        mul     x9, x4, x8
        umulh   x4, x4, x8
        mul     x8, x6, x7
        umulh   x6, x6, x7
        adds    x7, x9, x8
        adc     x4, x4, x6
        ldp     x6, x8, [sp, #336]
        ldp     x9, x10, [sp, #464]
        mul     x11, x6, x10
        umulh   x6, x6, x10
        subs    x10, x7, x11
        sbc     x6, x4, x6
        mul     x11, x8, x9
        umulh   x8, x8, x9
        subs    x9, x10, x11
        sbc     x6, x6, x8
        ldp     x8, x10, [sp, #16]
        ldp     x11, x12, [sp, #48]
        mul     x13, x8, x12
        umulh   x8, x8, x12
        mul     x12, x10, x11
        umulh   x10, x10, x11
        adds    x11, x13, x12
        adc     x8, x8, x10
        adds    x9, x9, x11
        adc     x6, x6, x8
        subs    x7, x11, x7
        sbc     x4, x8, x4
        ldp     x8, x10, [sp, #0]
        ldp     x11, x12, [sp, #32]
        mul     x13, x8, x12
        umulh   x8, x8, x12
        adds    x7, x7, x13
        adc     x4, x4, x8
        mul     x8, x10, x11
        umulh   x10, x10, x11
        adds    x7, x7, x8
        adc     x4, x4, x10
        ldp     x8, x10, [sp, #352]
        ldp     x11, x12, [sp, #480]
        mul     x13, x8, x12
        umulh   x8, x8, x12
        adds    x9, x9, x13
        adc     x6, x6, x8
        mul     x8, x10, x11
        umulh   x10, x10, x11
        adds    x8, x9, x8
        adc     x6, x6, x10
        ldp     x9, x10, [sp, #368]
        ldp     x11, x12, [sp, #496]
        mul     x13, x9, x12
        umulh   x9, x9, x12
        adds    x7, x7, x13
        adc     x4, x4, x9
        mul     x9, x10, x11
        umulh   x10, x10, x11
        adds    x7, x7, x9
        adc     x4, x4, x10
        adds    x2, x8, x2
        adc     x6, x6, xzr
        and     x8, x2, #0xffffffffffffff
        extr    x2, x6, x2, #56
        adds    x1, x7, x1
        adc     x4, x4, xzr
        and     x6, x1, #0xffffffffffffff
        extr    x1, x4, x1, #56
        ldp     x4, x7, [sp, #320]
        ldp     x9, x10, [sp, #464]
        ldp     x11, x12, [sp, #448]
        ldp     x13, x14, [sp, #336]
        mul     x15, x4, x9
        umulh   x4, x4, x9
        mul     x9, x7, x12
        umulh   x7, x7, x12
        adds    x9, x15, x9
        adc     x4, x4, x7
        mul     x7, x13, x11
        umulh   x11, x13, x11
        adds    x7, x9, x7
        adc     x4, x4, x11
        mul     x9, x14, x10
        umulh   x10, x14, x10
        subs    x9, x7, x9
        sbc     x10, x4, x10
        ldp     x11, x12, [sp, #16]
        ldp     x13, x14, [sp, #48]
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x9, x9, x15
        adc     x10, x10, x12
        subs    x7, x15, x7
        sbc     x4, x12, x4
        ldp     x12, x14, [sp, #0]
        ldp     x15, x16, [sp, #32]
        mul     x17, x12, x13
        umulh   x12, x12, x13
        adds    x7, x7, x17
        adc     x4, x4, x12
        mul     x12, x14, x16
        umulh   x13, x14, x16
        adds    x7, x7, x12
        adc     x4, x4, x13
        mul     x12, x11, x15
        umulh   x11, x11, x15
        adds    x7, x7, x12
        adc     x4, x4, x11
        ldp     x11, x12, [sp, #352]
        ldp     x13, x14, [sp, #496]
        ldp     x15, x16, [sp, #480]
        ldp     x17, x19, [sp, #368]
        mul     x20, x11, x13
        umulh   x11, x11, x13
        adds    x9, x9, x20
        adc     x10, x10, x11
        mul     x11, x12, x16
        umulh   x12, x12, x16
        adds    x9, x9, x11
        adc     x10, x10, x12
        mul     x11, x17, x15
        umulh   x12, x17, x15
        adds    x9, x9, x11
        adc     x10, x10, x12
        mul     x11, x19, x14
        umulh   x12, x19, x14
        adds    x7, x7, x11
        adc     x4, x4, x12
        adds    x2, x9, x2
        adc     x9, x10, xzr
        and     x10, x2, #0xffffffffffffff
        extr    x2, x9, x2, #56
        adds    x1, x7, x1
        adc     x4, x4, xzr
        and     x7, x1, #0xffffffffffffff
        extr    x1, x4, x1, #56
        ldp     x4, x9, [sp, #320]
        ldp     x11, x12, [sp, #464]
        ldp     x13, x14, [sp, #336]
        ldp     x15, x16, [sp, #448]
        mul     x17, x4, x12
        umulh   x4, x4, x12
        mul     x12, x9, x11
        umulh   x9, x9, x11
        adds    x11, x17, x12
        adc     x4, x4, x9
        mul     x9, x13, x16
        umulh   x12, x13, x16
        adds    x9, x11, x9
        adc     x4, x4, x12
        mul     x11, x14, x15
        umulh   x12, x14, x15
        adds    x9, x9, x11
        adc     x4, x4, x12
        ldp     x11, x12, [sp, #0]
        ldp     x13, x14, [sp, #48]
        ldp     x15, x16, [sp, #16]
        ldp     x17, x19, [sp, #32]
        mul     x20, x11, x14
        umulh   x11, x11, x14
        mul     x14, x12, x13
        umulh   x12, x12, x13
        adds    x13, x20, x14
        adc     x11, x11, x12
        mul     x12, x15, x19
        umulh   x14, x15, x19
        adds    x12, x13, x12
        adc     x11, x11, x14
        mul     x13, x16, x17
        umulh   x14, x16, x17
        adds    x12, x12, x13
        adc     x11, x11, x14
        subs    x12, x12, x9
        sbc     x11, x11, x4
        ldp     x13, x14, [sp, #352]
        ldp     x15, x16, [sp, #496]
        ldp     x17, x19, [sp, #368]
        ldp     x20, x21, [sp, #480]
        mul     x22, x13, x16
        umulh   x13, x13, x16
        adds    x9, x9, x22
        adc     x4, x4, x13
        mul     x13, x14, x15
        umulh   x14, x14, x15
        adds    x9, x9, x13
        adc     x4, x4, x14
        mul     x13, x17, x21
        umulh   x14, x17, x21
        adds    x9, x9, x13
        adc     x4, x4, x14
        mul     x13, x19, x20
        umulh   x14, x19, x20
        adds    x9, x9, x13
        adc     x4, x4, x14
        adds    x2, x9, x2
        adc     x4, x4, xzr
        and     x9, x2, #0xffffffffffffff
        extr    x2, x4, x2, #56
        stp     x10, x9, [x0, #80]
        adds    x1, x12, x1
        adc     x4, x11, xzr
        and     x9, x1, #0xffffffffffffff
        extr    x1, x4, x1, #56
        stp     x7, x9, [x0, #112]
        add     x2, x3, x2
        add     x2, x2, x1
        add     x1, x5, x1
        and     x3, x2, #0xffffffffffffff
        lsr     x2, x2, #56
        add     x2, x6, x2
        and     x4, x1, #0xffffffffffffff
        lsr     x1, x1, #56
        add     x1, x8, x1
        stp     x4, x1, [x0, #64]
        stp     x3, x2, [x0, #96]
        ldp     x1, x2, [sp, #320]
        ldp     x3, x4, [sp, #336]
        ldp     x5, x6, [sp, #352]
        ldp     x7, x8, [sp, #368]
        ldp     x9, x10, [sp, #384]
        ldp     x11, x12, [sp, #400]
        ldp     x13, x14, [sp, #416]
        ldp     x15, x16, [sp, #432]
        add     x17, x1, x5
        add     x19, x2, x6
        add     x20, x3, x7
        add     x21, x4, x8
        add     x22, x9, x13
        add     x23, x10, x14
        add     x24, x11, x15
        add     x25, x12, x16
        stp     x17, x19, [sp, #0]
        stp     x20, x21, [sp, #16]
        stp     x22, x23, [sp, #32]
        stp     x24, x25, [sp, #48]
        mul     x26, x1, x9
        umulh   x1, x1, x9
        mul     x9, x2, x12
        umulh   x2, x2, x12
        subs    x9, x26, x9
        sbc     x2, x1, x2
        mul     x12, x3, x11
        umulh   x3, x3, x11
        subs    x9, x9, x12
        sbc     x2, x2, x3
        mul     x3, x4, x10
        umulh   x4, x4, x10
        subs    x3, x9, x3
        sbc     x2, x2, x4
        mul     x4, x19, x25
        umulh   x9, x19, x25
        mul     x10, x20, x24
        umulh   x11, x20, x24
        adds    x4, x4, x10
        adc     x9, x9, x11
        mul     x10, x21, x23
        umulh   x11, x21, x23
        adds    x4, x4, x10
        adc     x9, x9, x11
        adds    x3, x3, x4
        adc     x2, x2, x9
        subs    x4, x4, x26
        sbc     x1, x9, x1
        mul     x9, x17, x22
        umulh   x10, x17, x22
        adds    x4, x4, x9
        adc     x1, x1, x10
        mul     x9, x5, x13
        umulh   x5, x5, x13
        adds    x3, x3, x9
        adc     x2, x2, x5
        mul     x5, x6, x16
        umulh   x6, x6, x16
        adds    x4, x4, x5
        adc     x1, x1, x6
        mul     x5, x7, x15
        umulh   x6, x7, x15
        adds    x4, x4, x5
        adc     x1, x1, x6
        mul     x5, x8, x14
        umulh   x6, x8, x14
        adds    x4, x4, x5
        adc     x1, x1, x6
        and     x5, x3, #0xffffffffffffff
        extr    x2, x2, x3, #56
        and     x3, x4, #0xffffffffffffff
        extr    x1, x1, x4, #56
        ldp     x4, x6, [sp, #320]
        ldp     x7, x8, [sp, #384]
        mul     x9, x4, x8
        umulh   x4, x4, x8
        mul     x8, x6, x7
        umulh   x6, x6, x7
        adds    x7, x9, x8
        adc     x4, x4, x6
        ldp     x6, x8, [sp, #336]
        ldp     x9, x10, [sp, #400]
        mul     x11, x6, x10
        umulh   x6, x6, x10
        subs    x10, x7, x11
        sbc     x6, x4, x6
        mul     x11, x8, x9
        umulh   x8, x8, x9
        subs    x9, x10, x11
        sbc     x6, x6, x8
        ldp     x8, x10, [sp, #16]
        ldp     x11, x12, [sp, #48]
        mul     x13, x8, x12
        umulh   x8, x8, x12
        mul     x12, x10, x11
        umulh   x10, x10, x11
        adds    x11, x13, x12
        adc     x8, x8, x10
        adds    x9, x9, x11
        adc     x6, x6, x8
        subs    x7, x11, x7
        sbc     x4, x8, x4
        ldp     x8, x10, [sp, #0]
        ldp     x11, x12, [sp, #32]
        mul     x13, x8, x12
        umulh   x8, x8, x12
        adds    x7, x7, x13
        adc     x4, x4, x8
        mul     x8, x10, x11
        umulh   x10, x10, x11
        adds    x7, x7, x8
        adc     x4, x4, x10
        ldp     x8, x10, [sp, #352]
        ldp     x11, x12, [sp, #416]
        mul     x13, x8, x12
        umulh   x8, x8, x12
        adds    x9, x9, x13
        adc     x6, x6, x8
        mul     x8, x10, x11
        umulh   x10, x10, x11
        adds    x8, x9, x8
        adc     x6, x6, x10
        ldp     x9, x10, [sp, #368]
        ldp     x11, x12, [sp, #432]
        mul     x13, x9, x12
        umulh   x9, x9, x12
        adds    x7, x7, x13
        adc     x4, x4, x9
        mul     x9, x10, x11
        umulh   x10, x10, x11
        adds    x7, x7, x9
        adc     x4, x4, x10
        adds    x2, x8, x2
        adc     x6, x6, xzr
        and     x8, x2, #0xffffffffffffff
        extr    x2, x6, x2, #56
        adds    x1, x7, x1
        adc     x4, x4, xzr
        and     x6, x1, #0xffffffffffffff
        extr    x1, x4, x1, #56
        ldp     x4, x7, [sp, #320]
        ldp     x9, x10, [sp, #400]
        ldp     x11, x12, [sp, #384]
        ldp     x13, x14, [sp, #336]
        mul     x15, x4, x9
        umulh   x4, x4, x9
        mul     x9, x7, x12
        umulh   x7, x7, x12
        adds    x9, x15, x9
        adc     x4, x4, x7
        mul     x7, x13, x11
        umulh   x11, x13, x11
        adds    x7, x9, x7
        adc     x4, x4, x11
        mul     x9, x14, x10
        umulh   x10, x14, x10
        subs    x9, x7, x9
        sbc     x10, x4, x10
        ldp     x11, x12, [sp, #16]
        ldp     x13, x14, [sp, #48]
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x9, x9, x15
        adc     x10, x10, x12
        subs    x7, x15, x7
        sbc     x4, x12, x4
        ldp     x12, x14, [sp, #0]
        ldp     x15, x16, [sp, #32]
        mul     x17, x12, x13
        umulh   x12, x12, x13
        adds    x7, x7, x17
        adc     x4, x4, x12
        mul     x12, x14, x16
        umulh   x13, x14, x16
        adds    x7, x7, x12
        adc     x4, x4, x13
        mul     x12, x11, x15
        umulh   x11, x11, x15
        adds    x7, x7, x12
        adc     x4, x4, x11
        ldp     x11, x12, [sp, #352]
        ldp     x13, x14, [sp, #432]
        ldp     x15, x16, [sp, #416]
        ldp     x17, x19, [sp, #368]
        mul     x20, x11, x13
        umulh   x11, x11, x13
        adds    x9, x9, x20
        adc     x10, x10, x11
        mul     x11, x12, x16
        umulh   x12, x12, x16
        adds    x9, x9, x11
        adc     x10, x10, x12
        mul     x11, x17, x15
        umulh   x12, x17, x15
        adds    x9, x9, x11
        adc     x10, x10, x12
        mul     x11, x19, x14
        umulh   x12, x19, x14
        adds    x7, x7, x11
        adc     x4, x4, x12
        adds    x2, x9, x2
        adc     x9, x10, xzr
        and     x10, x2, #0xffffffffffffff
        extr    x2, x9, x2, #56
        adds    x1, x7, x1
        adc     x4, x4, xzr
        and     x7, x1, #0xffffffffffffff
        extr    x1, x4, x1, #56
        ldp     x4, x9, [sp, #320]
        ldp     x11, x12, [sp, #400]
        ldp     x13, x14, [sp, #336]
        ldp     x15, x16, [sp, #384]
        mul     x17, x4, x12
        umulh   x4, x4, x12
        mul     x12, x9, x11
        umulh   x9, x9, x11
        adds    x11, x17, x12
        adc     x4, x4, x9
        mul     x9, x13, x16
        umulh   x12, x13, x16
        adds    x9, x11, x9
        adc     x4, x4, x12
        mul     x11, x14, x15
        umulh   x12, x14, x15
        adds    x9, x9, x11
        adc     x4, x4, x12
        ldp     x11, x12, [sp, #0]
        ldp     x13, x14, [sp, #48]
        ldp     x15, x16, [sp, #16]
        ldp     x17, x19, [sp, #32]
        mul     x20, x11, x14
        umulh   x11, x11, x14
        mul     x14, x12, x13
        umulh   x12, x12, x13
        adds    x13, x20, x14
        adc     x11, x11, x12
        mul     x12, x15, x19
        umulh   x14, x15, x19
        adds    x12, x13, x12
        adc     x11, x11, x14
        mul     x13, x16, x17
        umulh   x14, x16, x17
        adds    x12, x12, x13
        adc     x11, x11, x14
        subs    x12, x12, x9
        sbc     x11, x11, x4
        ldp     x13, x14, [sp, #352]
        ldp     x15, x16, [sp, #432]
        ldp     x17, x19, [sp, #368]
        ldp     x20, x21, [sp, #416]
        mul     x22, x13, x16
        umulh   x13, x13, x16
        adds    x9, x9, x22
        adc     x4, x4, x13
        mul     x13, x14, x15
        umulh   x14, x14, x15
        adds    x9, x9, x13
        adc     x4, x4, x14
        mul     x13, x17, x21
        umulh   x14, x17, x21
        adds    x9, x9, x13
        adc     x4, x4, x14
        mul     x13, x19, x20
        umulh   x14, x19, x20
        adds    x9, x9, x13
        adc     x4, x4, x14
        adds    x2, x9, x2
        adc     x4, x4, xzr
        and     x9, x2, #0xffffffffffffff
        extr    x2, x4, x2, #56
        stp     x10, x9, [x0, #144]
        adds    x1, x12, x1
        adc     x4, x11, xzr
        and     x9, x1, #0xffffffffffffff
        extr    x1, x4, x1, #56
        stp     x7, x9, [x0, #176]
        add     x2, x3, x2
        add     x2, x2, x1
        add     x1, x5, x1
        and     x3, x2, #0xffffffffffffff
        lsr     x2, x2, #56
        add     x2, x6, x2
        and     x4, x1, #0xffffffffffffff
        lsr     x1, x1, #56
        add     x1, x8, x1
        stp     x4, x1, [x0, #128]
        stp     x3, x2, [x0, #160]
        ldp     x1, x2, [x0, #448]
        ldp     x3, x4, [x0, #464]
        ldp     x5, x6, [x0, #480]
        ldp     x7, x8, [x0, #496]
        ldp     x9, x10, [sp, #448]
        ldp     x11, x12, [sp, #464]
        ldp     x13, x14, [sp, #480]
        ldp     x15, x16, [sp, #496]
        add     x17, x1, x5
        add     x19, x2, x6
        add     x20, x3, x7
        add     x21, x4, x8
        add     x22, x9, x13
        add     x23, x10, x14
        add     x24, x11, x15
        add     x25, x12, x16
        stp     x17, x19, [sp, #0]
        stp     x20, x21, [sp, #16]
        stp     x22, x23, [sp, #32]
        stp     x24, x25, [sp, #48]
        mul     x26, x1, x9
        umulh   x1, x1, x9
        mul     x9, x2, x12
        umulh   x2, x2, x12
        subs    x9, x26, x9
        sbc     x2, x1, x2
        mul     x12, x3, x11
        umulh   x3, x3, x11
        subs    x9, x9, x12
        sbc     x2, x2, x3
        mul     x3, x4, x10
        umulh   x4, x4, x10
        subs    x3, x9, x3
        sbc     x2, x2, x4
        mul     x4, x19, x25
        umulh   x9, x19, x25
        mul     x10, x20, x24
        umulh   x11, x20, x24
        adds    x4, x4, x10
        adc     x9, x9, x11
        mul     x10, x21, x23
        umulh   x11, x21, x23
        adds    x4, x4, x10
        adc     x9, x9, x11
        adds    x3, x3, x4
        adc     x2, x2, x9
        subs    x4, x4, x26
        sbc     x1, x9, x1
        mul     x9, x17, x22
        umulh   x10, x17, x22
        adds    x4, x4, x9
        adc     x1, x1, x10
        mul     x9, x5, x13
        umulh   x5, x5, x13
        adds    x3, x3, x9
        adc     x2, x2, x5
        mul     x5, x6, x16
        umulh   x6, x6, x16
        adds    x4, x4, x5
        adc     x1, x1, x6
        mul     x5, x7, x15
        umulh   x6, x7, x15
        adds    x4, x4, x5
        adc     x1, x1, x6
        mul     x5, x8, x14
        umulh   x6, x8, x14
        adds    x4, x4, x5
        adc     x1, x1, x6
        and     x5, x3, #0xffffffffffffff
        extr    x2, x2, x3, #56
        and     x3, x4, #0xffffffffffffff
        extr    x1, x1, x4, #56
        ldp     x4, x6, [x0, #448]
        ldp     x7, x8, [sp, #448]
        mul     x9, x4, x8
        umulh   x4, x4, x8
        mul     x8, x6, x7
        umulh   x6, x6, x7
        adds    x7, x9, x8
        adc     x4, x4, x6
        ldp     x6, x8, [x0, #464]
        ldp     x9, x10, [sp, #464]
        mul     x11, x6, x10
        umulh   x6, x6, x10
        subs    x10, x7, x11
        sbc     x6, x4, x6
        mul     x11, x8, x9
        umulh   x8, x8, x9
        subs    x9, x10, x11
        sbc     x6, x6, x8
        ldp     x8, x10, [sp, #16]
        ldp     x11, x12, [sp, #48]
        mul     x13, x8, x12
        umulh   x8, x8, x12
        mul     x12, x10, x11
        umulh   x10, x10, x11
        adds    x11, x13, x12
        adc     x8, x8, x10
        adds    x9, x9, x11
        adc     x6, x6, x8
        subs    x7, x11, x7
        sbc     x4, x8, x4
        ldp     x8, x10, [sp, #0]
        ldp     x11, x12, [sp, #32]
        mul     x13, x8, x12
        umulh   x8, x8, x12
        adds    x7, x7, x13
        adc     x4, x4, x8
        mul     x8, x10, x11
        umulh   x10, x10, x11
        adds    x7, x7, x8
        adc     x4, x4, x10
        ldp     x8, x10, [x0, #480]
        ldp     x11, x12, [sp, #480]
        mul     x13, x8, x12
        umulh   x8, x8, x12
        adds    x9, x9, x13
        adc     x6, x6, x8
        mul     x8, x10, x11
        umulh   x10, x10, x11
        adds    x8, x9, x8
        adc     x6, x6, x10
        ldp     x9, x10, [x0, #496]
        ldp     x11, x12, [sp, #496]
        mul     x13, x9, x12
        umulh   x9, x9, x12
        adds    x7, x7, x13
        adc     x4, x4, x9
        mul     x9, x10, x11
        umulh   x10, x10, x11
        adds    x7, x7, x9
        adc     x4, x4, x10
        adds    x2, x8, x2
        adc     x6, x6, xzr
        and     x8, x2, #0xffffffffffffff
        extr    x2, x6, x2, #56
        adds    x1, x7, x1
        adc     x4, x4, xzr
        and     x6, x1, #0xffffffffffffff
        extr    x1, x4, x1, #56
        ldp     x4, x7, [x0, #448]
        ldp     x9, x10, [sp, #464]
        ldp     x11, x12, [sp, #448]
        ldp     x13, x14, [x0, #464]
        mul     x15, x4, x9
        umulh   x4, x4, x9
        mul     x9, x7, x12
        umulh   x7, x7, x12
        adds    x9, x15, x9
        adc     x4, x4, x7
        mul     x7, x13, x11
        umulh   x11, x13, x11
        adds    x7, x9, x7
        adc     x4, x4, x11
        mul     x9, x14, x10
        umulh   x10, x14, x10
        subs    x9, x7, x9
        sbc     x10, x4, x10
        ldp     x11, x12, [sp, #16]
        ldp     x13, x14, [sp, #48]
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x9, x9, x15
        adc     x10, x10, x12
        subs    x7, x15, x7
        sbc     x4, x12, x4
        ldp     x12, x14, [sp, #0]
        ldp     x15, x16, [sp, #32]
        mul     x17, x12, x13
        umulh   x12, x12, x13
        adds    x7, x7, x17
        adc     x4, x4, x12
        mul     x12, x14, x16
        umulh   x13, x14, x16
        adds    x7, x7, x12
        adc     x4, x4, x13
        mul     x12, x11, x15
        umulh   x11, x11, x15
        adds    x7, x7, x12
        adc     x4, x4, x11
        ldp     x11, x12, [x0, #480]
        ldp     x13, x14, [sp, #496]
        ldp     x15, x16, [sp, #480]
        ldp     x17, x19, [x0, #496]
        mul     x20, x11, x13
        umulh   x11, x11, x13
        adds    x9, x9, x20
        adc     x10, x10, x11
        mul     x11, x12, x16
        umulh   x12, x12, x16
        adds    x9, x9, x11
        adc     x10, x10, x12
        mul     x11, x17, x15
        umulh   x12, x17, x15
        adds    x9, x9, x11
        adc     x10, x10, x12
        mul     x11, x19, x14
        umulh   x12, x19, x14
        adds    x7, x7, x11
        adc     x4, x4, x12
        adds    x2, x9, x2
        adc     x9, x10, xzr
        and     x10, x2, #0xffffffffffffff
        extr    x2, x9, x2, #56
        adds    x1, x7, x1
        adc     x4, x4, xzr
        and     x7, x1, #0xffffffffffffff
        extr    x1, x4, x1, #56
        ldp     x4, x9, [x0, #448]
        ldp     x11, x12, [sp, #464]
        ldp     x13, x14, [x0, #464]
        ldp     x15, x16, [sp, #448]
        mul     x17, x4, x12
        umulh   x4, x4, x12
        mul     x12, x9, x11
        umulh   x9, x9, x11
        adds    x11, x17, x12
        adc     x4, x4, x9
        mul     x9, x13, x16
        umulh   x12, x13, x16
        adds    x9, x11, x9
        adc     x4, x4, x12
        mul     x11, x14, x15
        umulh   x12, x14, x15
        adds    x9, x9, x11
        adc     x4, x4, x12
        ldp     x11, x12, [sp, #0]
        ldp     x13, x14, [sp, #48]
        ldp     x15, x16, [sp, #16]
        ldp     x17, x19, [sp, #32]
        mul     x20, x11, x14
        umulh   x11, x11, x14
        mul     x14, x12, x13
        umulh   x12, x12, x13
        adds    x13, x20, x14
        adc     x11, x11, x12
        mul     x12, x15, x19
        umulh   x14, x15, x19
        adds    x12, x13, x12
        adc     x11, x11, x14
        mul     x13, x16, x17
        umulh   x14, x16, x17
        adds    x12, x12, x13
        adc     x11, x11, x14
        subs    x12, x12, x9
        sbc     x11, x11, x4
        ldp     x13, x14, [x0, #480]
        ldp     x15, x16, [sp, #496]
        ldp     x17, x19, [x0, #496]
        ldp     x20, x21, [sp, #480]
        mul     x22, x13, x16
        umulh   x13, x13, x16
        adds    x9, x9, x22
        adc     x4, x4, x13
        mul     x13, x14, x15
        umulh   x14, x14, x15
        adds    x9, x9, x13
        adc     x4, x4, x14
        mul     x13, x17, x21
        umulh   x14, x17, x21
        adds    x9, x9, x13
        adc     x4, x4, x14
        mul     x13, x19, x20
        umulh   x14, x19, x20
        adds    x9, x9, x13
        adc     x4, x4, x14
        adds    x2, x9, x2
        adc     x4, x4, xzr
        and     x9, x2, #0xffffffffffffff
        extr    x2, x4, x2, #56
        stp     x10, x9, [x0, #208]
        adds    x1, x12, x1
        adc     x4, x11, xzr
        and     x9, x1, #0xffffffffffffff
        extr    x1, x4, x1, #56
        stp     x7, x9, [x0, #240]
        add     x2, x3, x2
        add     x2, x2, x1
        add     x1, x5, x1
        and     x3, x2, #0xffffffffffffff
        lsr     x2, x2, #56
        add     x2, x6, x2
        and     x4, x1, #0xffffffffffffff
        lsr     x1, x1, #56
        add     x1, x8, x1
        stp     x4, x1, [x0, #192]
        stp     x3, x2, [x0, #224]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmulbase_alt_dbl)

// Local copy of bignum_inv_p448, identical to arm/curve448/bignum_inv_p448.S

#undef N
#undef NSPACE
#undef amontred
#undef car0
#undef car1
#undef d
#undef divstep59
#undef f
#undef g
#undef i
#undef m00
#undef m01
#undef m10
#undef m11
#undef reg0
#undef reg1
#undef reg2
#undef reg3
#undef reg4
#undef res
#undef s00
#undef s01
#undef s10
#undef s11
#undef u
#undef v
#undef x
#undef z

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmulbase_alt_bignum_inv_p448)

// Size in bytes of a 64-bit word

#define N 8

// Used for the return pointer

#define res x20

// Loop counter and d = 2 * delta value for divstep

#define i x21
#define d x22

// Registers used for matrix element magnitudes and signs

#define m00 x10
#define m01 x11
#define m10 x12
#define m11 x13
#define s00 x14
#define s01 x15
#define s10 x16
#define s11 x17

// Initial carries for combinations

#define car0 x9
#define car1 x19

// Input and output, plain registers treated according to pattern

#define reg0 x0, #0
#define reg1 x1, #0
#define reg2 x2, #0
#define reg3 x3, #0
#define reg4 x4, #0

#define x x1, #0
#define z x0, #0

// Pointer-offset pairs for temporaries on stack
// The u and v variables are 7 words each as expected, but the f and g
// variables are 8 words each -- they need to have at least one extra
// word for a sign word. The u and v variables also have an extra 8th
// word, used for the unreduced intermediate value in the update.

#define f sp, #0
#define g sp, #(8*N)
#define u sp, #(16*N)
#define v sp, #(24*N)

// Total size to reserve on the stack

#define NSPACE 32*N

// ---------------------------------------------------------------------------
// Core signed Montgomery reduction macro. Takes input t in
// [d7;d6;d5;d4;d3;d2;d1;d0], a signed 8-word value with |t| <= 2^508, and
// returns a 7-word unsigned r' in [d7;d6;d5;d4;d3;d2;d1] with
// 2^64 * r' == t (mod p_448), using t2, t1 and t0 as temporaries. Since
// p_448 == -1 (mod 2^64) the Montgomery multiplier is just w = d0, and
// r = (t + w * p_448) / 2^64 = (t div 2^64) + w * (2^384 - 2^160) with
// -2^444 <= r < 2^448 + 2^444. Hence h = r div 2^448 is in {-1,0,1}
// and the final r' = r - h * p_448 satisfies 0 <= r' < 2^448.
// ---------------------------------------------------------------------------

#define amontred(d7,d6,d5,d4,d3,d2,d1,d0, t2,t1,t0)                        \
/* Sign-extend the top 7 words [d7;...;d1] of t to 8 words using t0 */     \
        asr     t0, d7, #63 __LF                                       \
/* Subtract w * 2^160 and add w * 2^384, where w = d0 */                   \
        lsr     t1, d0, #32 __LF                                       \
        subs    d3, d3, d0, lsl #32 __LF                               \
        sbcs    d4, d4, t1 __LF                                        \
        sbcs    d5, d5, xzr __LF                                       \
        sbcs    d6, d6, xzr __LF                                       \
        sbcs    d7, d7, xzr __LF                                       \
        sbc     t0, t0, xzr __LF                                       \
        adds    d7, d7, d0 __LF                                        \
        adc     t0, t0, xzr __LF                                       \
/* Now [t0;d7;...;d1] = r and t0 = h, so subtract h * p_448, */            \
/* i.e. add h * (2^224 + 1) sign-extended to 448 bits.       */            \
        asr     t1, t0, #63 __LF                                       \
        add     t2, t1, t0, lsl #32 __LF                               \
        adds    d1, d1, t0 __LF                                        \
        adcs    d2, d2, t1 __LF                                        \
        adcs    d3, d3, t1 __LF                                        \
        adcs    d4, d4, t2 __LF                                        \
        adcs    d5, d5, t1 __LF                                        \
        adcs    d6, d6, t1 __LF                                        \
        adc     d7, d7, t1

// Very similar to a subroutine call to the s2n-bignum word_divstep59.
// But different in register usage and returning the final matrix in
// registers as follows
//
// [ m00  m01]
// [ m10  m11]

#define divstep59()                                                     \
        and     x4, x2, #0xfffff __LF                                      \
        orr     x4, x4, #0xfffffe0000000000 __LF                           \
        and     x5, x3, #0xfffff __LF                                      \
        orr     x5, x5, #0xc000000000000000 __LF                           \
        tst     x5, #0x1 __LF                                              \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        asr     x5, x5, #1 __LF                                            \
        add     x8, x4, #0x100, lsl #12 __LF                               \
        sbfx    x8, x8, #21, #21 __LF                                      \
        mov     x11, #0x100000 __LF                                        \
        add     x11, x11, x11, lsl #21 __LF                                \
        add     x9, x4, x11 __LF                                           \
        asr     x9, x9, #42 __LF                                           \
        add     x10, x5, #0x100, lsl #12 __LF                              \
        sbfx    x10, x10, #21, #21 __LF                                    \
        add     x11, x5, x11 __LF                                          \
        asr     x11, x11, #42 __LF                                         \
        mul     x6, x8, x2 __LF                                            \
        mul     x7, x9, x3 __LF                                            \
        mul     x2, x10, x2 __LF                                           \
        mul     x3, x11, x3 __LF                                           \
        add     x4, x6, x7 __LF                                            \
        add     x5, x2, x3 __LF                                            \
        asr     x2, x4, #20 __LF                                           \
        asr     x3, x5, #20 __LF                                           \
        and     x4, x2, #0xfffff __LF                                      \
        orr     x4, x4, #0xfffffe0000000000 __LF                           \
        and     x5, x3, #0xfffff __LF                                      \
        orr     x5, x5, #0xc000000000000000 __LF                           \
        tst     x5, #0x1 __LF                                              \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        asr     x5, x5, #1 __LF                                            \
        add     x12, x4, #0x100, lsl #12 __LF                              \
        sbfx    x12, x12, #21, #21 __LF                                    \
        mov     x15, #0x100000 __LF                                        \
        add     x15, x15, x15, lsl #21 __LF                                \
        add     x13, x4, x15 __LF                                          \
        asr     x13, x13, #42 __LF                                         \
        add     x14, x5, #0x100, lsl #12 __LF                              \
        sbfx    x14, x14, #21, #21 __LF                                    \
        add     x15, x5, x15 __LF                                          \
        asr     x15, x15, #42 __LF                                         \
        mul     x6, x12, x2 __LF                                           \
        mul     x7, x13, x3 __LF                                           \
        mul     x2, x14, x2 __LF                                           \
        mul     x3, x15, x3 __LF                                           \
        add     x4, x6, x7 __LF                                            \
        add     x5, x2, x3 __LF                                            \
        asr     x2, x4, #20 __LF                                           \
        asr     x3, x5, #20 __LF                                           \
        and     x4, x2, #0xfffff __LF                                      \
        orr     x4, x4, #0xfffffe0000000000 __LF                           \
        and     x5, x3, #0xfffff __LF                                      \
        orr     x5, x5, #0xc000000000000000 __LF                           \
        tst     x5, #0x1 __LF                                              \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        mul     x2, x12, x8 __LF                                           \
        mul     x3, x12, x9 __LF                                           \
        mul     x6, x14, x8 __LF                                           \
        mul     x7, x14, x9 __LF                                           \
        madd    x8, x13, x10, x2 __LF                                      \
        madd    x9, x13, x11, x3 __LF                                      \
        madd    x16, x15, x10, x6 __LF                                     \
        madd    x17, x15, x11, x7 __LF                                     \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        tst     x5, #0x2 __LF                                              \
        asr     x5, x5, #1 __LF                                            \
        csel    x6, x4, xzr, ne __LF                                       \
        ccmp    x1, xzr, #0x8, ne __LF                                     \
        cneg    x1, x1, ge __LF                                            \
        cneg    x6, x6, ge __LF                                            \
        csel    x4, x5, x4, ge __LF                                        \
        add     x5, x5, x6 __LF                                            \
        add     x1, x1, #0x2 __LF                                          \
        asr     x5, x5, #1 __LF                                            \
        add     x12, x4, #0x100, lsl #12 __LF                              \
        sbfx    x12, x12, #22, #21 __LF                                    \
        mov     x15, #0x100000 __LF                                        \
        add     x15, x15, x15, lsl #21 __LF                                \
        add     x13, x4, x15 __LF                                          \
        asr     x13, x13, #43 __LF                                         \
        add     x14, x5, #0x100, lsl #12 __LF                              \
        sbfx    x14, x14, #22, #21 __LF                                    \
        add     x15, x5, x15 __LF                                          \
        asr     x15, x15, #43 __LF                                         \
        mneg    x2, x12, x8 __LF                                           \
        mneg    x3, x12, x9 __LF                                           \
        mneg    x4, x14, x8 __LF                                           \
        mneg    x5, x14, x9 __LF                                           \
        msub    m00, x13, x16, x2 __LF                                     \
        msub    m01, x13, x17, x3 __LF                                     \
        msub    m10, x15, x16, x4 __LF                                     \
        msub    m11, x15, x17, x5

Ledwards448_scalarmulbase_alt_bignum_inv_p448:
        CFI_START

// Save registers and make room for temporaries

        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x22)
        CFI_PUSH2(x23,x24)
        CFI_DEC_SP(NSPACE)

// Save the return pointer for the end so we can overwrite x0 later

        mov     res, x0

// Copy the prime and input into the main f and g variables respectively.
// Make sure x is reduced so that g <= f as assumed in the bound proof.

        mov     x10, #0xffffffffffffffff
        mov     x11, #0xfffffffeffffffff
        stp     x10, x10, [f]
        stp     x10, x11, [f+2*N]
        stp     x10, x10, [f+4*N]
        stp     x10, xzr, [f+6*N]

        ldp     x2, x3, [x1]
        subs    x12, x2, x10
        sbcs    x13, x3, x10
        ldp     x4, x5, [x1, #(2*N)]
        sbcs    x14, x4, x10
        sbcs    x15, x5, x11
        ldp     x6, x7, [x1, #(4*N)]
        sbcs    x16, x6, x10
        sbcs    x17, x7, x10
        ldr     x8, [x1, #(6*N)]
        sbcs    x9, x8, x10

        csel    x2, x2, x12, cc
        csel    x3, x3, x13, cc
        csel    x4, x4, x14, cc
        csel    x5, x5, x15, cc
        csel    x6, x6, x16, cc
        csel    x7, x7, x17, cc
        csel    x8, x8, x9, cc

        stp     x2, x3, [g]
        stp     x4, x5, [g+2*N]
        stp     x6, x7, [g+4*N]
        stp     x8, xzr, [g+6*N]

// Also maintain reduced < 2^448 vector [u,v] such that
// [f,g] == x * 2^{5*i-90} * [u,v] (mod p_448)
// starting with [p_448,x] == x * 2^{5*0-90} * [0,2^90] (mod p_448)
// The weird-looking 5*i modifications come in because we are doing
// 64-bit word-sized Montgomery reductions at each stage, which is
// 5 bits more than the 59-bit requirement to keep things stable.
//
// Based on the standard divstep bound, for inputs <= 2^b we need at least
// n >= (9437 * b + 1) / 4096. Since b is 448, that means 1033 iterations.
// Since we package divstep in multiples of 59 bits, we do 18 blocks of 59
// making *1062* total.

        stp     xzr, xzr, [u]
        stp     xzr, xzr, [u+2*N]
        stp     xzr, xzr, [u+4*N]
        str     xzr, [u+6*N]

        mov     x10, #0x4000000
        stp     xzr, x10, [v]
        stp     xzr, xzr, [v+2*N]
        stp     xzr, xzr, [v+4*N]
        str     xzr, [v+6*N]

// Start of main loop. We jump into the middle so that the divstep
// portion is common to the special eighteenth iteration after a uniform
// first 17.

        mov     i, #18
        mov     d, #1
        b       Ledwards448_scalarmulbase_alt_inv_midloop

Ledwards448_scalarmulbase_alt_inv_loop:

// Separate the matrix elements into sign-magnitude pairs

        cmp     m00, xzr
        csetm   s00, mi
        cneg    m00, m00, mi

        cmp     m01, xzr
        csetm   s01, mi
        cneg    m01, m01, mi

        cmp     m10, xzr
        csetm   s10, mi
        cneg    m10, m10, mi

        cmp     m11, xzr
        csetm   s11, mi
        cneg    m11, m11, mi

// Adjust the initial values to allow for complement instead of negation
// This initial offset is the same for [f,g] and [u,v] compositions.
// Save it in stable registers for the [u,v] part and do [f,g] first.

        and     x0, m00, s00
        and     x1, m01, s01
        add     car0, x0, x1

        and     x0, m10, s10
        and     x1, m11, s11
        add     car1, x0, x1

// Now the computation of the updated f and g values. This maintains a
// 2-word carry between stages so we can conveniently insert the shift
// right by 59 before storing back, and not overwrite digits we need
// again of the old f and g values.
//
// Digit 0 of [f,g]

        ldr     x7, [f]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x4, car0, x0
        adc     x2, xzr, x1
        ldr     x8, [g]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x4, x4, x0
        adc     x2, x2, x1

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x5, car1, x0
        adc     x3, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x5, x5, x0
        adc     x3, x3, x1

// Digit 1 of [f,g]

        ldr     x7, [f+N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x2, x2, x0
        adc     x6, xzr, x1
        ldr     x8, [g+N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x2, x2, x0
        adc     x6, x6, x1
        extr    x4, x2, x4, #59
        str     x4, [f]

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x3, x3, x0
        adc     x4, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x3, x3, x0
        adc     x4, x4, x1
        extr    x5, x3, x5, #59
        str     x5, [g]

// Digit 2 of [f,g]

        ldr     x7, [f+2*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x6, x6, x0
        adc     x5, xzr, x1
        ldr     x8, [g+2*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x6, x6, x0
        adc     x5, x5, x1
        extr    x2, x6, x2, #59
        str     x2, [f+N]

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x4, x4, x0
        adc     x2, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x4, x4, x0
        adc     x2, x2, x1
        extr    x3, x4, x3, #59
        str     x3, [g+N]

// Digit 3 of [f,g]

        ldr     x7, [f+3*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x5, x5, x0
        adc     x3, xzr, x1
        ldr     x8, [g+3*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x5, x5, x0
        adc     x3, x3, x1
        extr    x6, x5, x6, #59
        str     x6, [f+2*N]

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x2, x2, x0
        adc     x6, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x2, x2, x0
        adc     x6, x6, x1
        extr    x4, x2, x4, #59
        str     x4, [g+2*N]

// Digit 4 of [f,g]

        ldr     x7, [f+4*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x3, x3, x0
        adc     x4, xzr, x1
        ldr     x8, [g+4*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x3, x3, x0
        adc     x4, x4, x1
        extr    x5, x3, x5, #59
        str     x5, [f+3*N]

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x6, x6, x0
        adc     x5, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x6, x6, x0
        adc     x5, x5, x1
        extr    x2, x6, x2, #59
        str     x2, [g+3*N]

// Digit 5 of [f,g]

        ldr     x7, [f+5*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x4, x4, x0
        adc     x2, xzr, x1
        ldr     x8, [g+5*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x4, x4, x0
        adc     x2, x2, x1
        extr    x3, x4, x3, #59
        str     x3, [f+4*N]

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x5, x5, x0
        adc     x3, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x5, x5, x0
        adc     x3, x3, x1
        extr    x6, x5, x6, #59
        str     x6, [g+4*N]

// Digits 6 and 7 of [f,g]

        ldr     x7, [f+6*N]
        eor     x1, x7, s00
        ldr     x23, [f+7*N]
        eor     x6, x23, s00
        and     x6, x6, m00
        neg     x6, x6
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x2, x2, x0
        adc     x6, x6, x1
        ldr     x8, [g+6*N]
        eor     x1, x8, s01
        ldr     x24, [g+7*N]
        eor     x0, x24, s01
        and     x0, x0, m01
        sub     x6, x6, x0
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x2, x2, x0
        adc     x6, x6, x1
        extr    x4, x2, x4, #59
        str     x4, [f+5*N]
        extr    x2, x6, x2, #59
        str     x2, [f+6*N]
        asr     x6, x6, #59
        str     x6, [f+7*N]

        eor     x1, x7, s10
        eor     x4, x23, s10
        and     x4, x4, m10
        neg     x4, x4
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x3, x3, x0
        adc     x4, x4, x1
        eor     x1, x8, s11
        eor     x0, x24, s11
        and     x0, x0, m11
        sub     x4, x4, x0
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x3, x3, x0
        adc     x4, x4, x1
        extr    x5, x3, x5, #59
        str     x5, [g+5*N]
        extr    x3, x4, x3, #59
        str     x3, [g+6*N]
        asr     x4, x4, #59
        str     x4, [g+7*N]

// Now the computation of the updated u and v values and their
// Montgomery reductions. A very similar accumulation except that
// the top words of u and v are unsigned and we don't shift.
//
// Digit 0 of [u,v]

        ldr     x7, [u]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x4, car0, x0
        adc     x2, xzr, x1
        ldr     x8, [v]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x4, x4, x0
        str     x4, [u]
        adc     x2, x2, x1

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x5, car1, x0
        adc     x3, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x5, x5, x0
        str     x5, [v]
        adc     x3, x3, x1

// Digit 1 of [u,v]

        ldr     x7, [u+N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x2, x2, x0
        adc     x6, xzr, x1
        ldr     x8, [v+N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x2, x2, x0
        str     x2, [u+N]
        adc     x6, x6, x1

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x3, x3, x0
        adc     x4, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x3, x3, x0
        str     x3, [v+N]
        adc     x4, x4, x1

// Digit 2 of [u,v]

        ldr     x7, [u+2*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x6, x6, x0
        adc     x5, xzr, x1
        ldr     x8, [v+2*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x6, x6, x0
        str     x6, [u+2*N]
        adc     x5, x5, x1

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x4, x4, x0
        adc     x2, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x4, x4, x0
        str     x4, [v+2*N]
        adc     x2, x2, x1

// Digit 3 of [u,v]

        ldr     x7, [u+3*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x5, x5, x0
        adc     x3, xzr, x1
        ldr     x8, [v+3*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x5, x5, x0
        str     x5, [u+3*N]
        adc     x3, x3, x1

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x2, x2, x0
        adc     x6, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x2, x2, x0
        str     x2, [v+3*N]
        adc     x6, x6, x1

// Digit 4 of [u,v]

        ldr     x7, [u+4*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x3, x3, x0
        adc     x4, xzr, x1
        ldr     x8, [v+4*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x3, x3, x0
        str     x3, [u+4*N]
        adc     x4, x4, x1

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x6, x6, x0
        adc     x5, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x6, x6, x0
        str     x6, [v+4*N]
        adc     x5, x5, x1

// Digit 5 of [u,v]

        ldr     x7, [u+5*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x4, x4, x0
        adc     x2, xzr, x1
        ldr     x8, [v+5*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x4, x4, x0
        str     x4, [u+5*N]
        adc     x2, x2, x1

        eor     x1, x7, s10
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x5, x5, x0
        adc     x3, xzr, x1
        eor     x1, x8, s11
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x5, x5, x0
        str     x5, [v+5*N]
        adc     x3, x3, x1

// Digits 6 and 7 of [u,v] (top is unsigned)

        ldr     x7, [u+6*N]
        eor     x1, x7, s00
        and     x6, s00, m00
        neg     x6, x6
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x2, x2, x0
        adc     x6, x6, x1
        ldr     x8, [v+6*N]
        eor     x1, x8, s01
        and     x0, s01, m01
        sub     x6, x6, x0
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x2, x2, x0
        str     x2, [u+6*N]
        adc     x6, x6, x1
        str     x6, [u+7*N]

        eor     x1, x7, s10
        and     x4, s10, m10
        neg     x4, x4
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x3, x3, x0
        adc     x4, x4, x1
        eor     x1, x8, s11
        and     x0, s11, m11
        sub     x4, x4, x0
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x3, x3, x0
        str     x3, [v+6*N]
        adc     x4, x4, x1
        str     x4, [v+7*N]

// Montgomery reduction of u

        ldp     x0, x1, [u]
        ldp     x2, x3, [u+16]
        ldp     x4, x5, [u+32]
        ldp     x6, x7, [u+48]
        amontred(x7,x6,x5,x4,x3,x2,x1,x0, x10,x9,x8)
        stp     x1, x2, [u]
        stp     x3, x4, [u+16]
        stp     x5, x6, [u+32]
        str     x7, [u+48]

// Montgomery reduction of v

        ldp     x0, x1, [v]
        ldp     x2, x3, [v+16]
        ldp     x4, x5, [v+32]
        ldp     x6, x7, [v+48]
        amontred(x7,x6,x5,x4,x3,x2,x1,x0, x10,x9,x8)
        stp     x1, x2, [v]
        stp     x3, x4, [v+16]
        stp     x5, x6, [v+32]
        str     x7, [v+48]

Ledwards448_scalarmulbase_alt_inv_midloop:

        mov     x1, d
        ldr     x2, [f]
        ldr     x3, [g]
        divstep59()
        mov     d, x1

// Next iteration

        subs    i, i, #1
        bne     Ledwards448_scalarmulbase_alt_inv_loop

// The 18th and last iteration does not need anything except the
// u value and the sign of f; the latter can be obtained from the
// lowest word of f. So it's done differently from the main loop.
// Find the sign of the new f. For this we just need one digit
// since we know (for in-scope cases) that f is either +1 or -1.
// We don't explicitly shift right by 59 either, but looking at
// bit 63 (or any bit >= 60) of the unshifted result is enough
// to distinguish -1 from +1; this is then made into a mask.

        ldr     x0, [f]
        ldr     x1, [g]
        mul     x0, x0, m00
        madd    x1, x1, m01, x0
        asr     x0, x1, #63

// Now separate out the matrix into sign-magnitude pairs
// and adjust each one based on the sign of f.
//
// Note that at this point we expect |f|=1 and we got its
// sign above, so then since [f,0] == x * [u,v] (mod p_448)
// we want to flip the sign of u according to that of f.

        cmp     m00, xzr
        csetm   s00, mi
        cneg    m00, m00, mi
        eor     s00, s00, x0

        cmp     m01, xzr
        csetm   s01, mi
        cneg    m01, m01, mi
        eor     s01, s01, x0

        cmp     m10, xzr
        csetm   s10, mi
        cneg    m10, m10, mi
        eor     s10, s10, x0

        cmp     m11, xzr
        csetm   s11, mi
        cneg    m11, m11, mi
        eor     s11, s11, x0

// Adjust the initial value to allow for complement instead of negation

        and     x0, m00, s00
        and     x1, m01, s01
        add     car0, x0, x1

// Digit 0 of [u]

        ldr     x7, [u]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x4, car0, x0
        adc     x2, xzr, x1
        ldr     x8, [v]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x4, x4, x0
        str     x4, [u]
        adc     x2, x2, x1

// Digit 1 of [u]

        ldr     x7, [u+N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x2, x2, x0
        adc     x6, xzr, x1
        ldr     x8, [v+N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x2, x2, x0
        str     x2, [u+N]
        adc     x6, x6, x1

// Digit 2 of [u]

        ldr     x7, [u+2*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x6, x6, x0
        adc     x5, xzr, x1
        ldr     x8, [v+2*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x6, x6, x0
        str     x6, [u+2*N]
        adc     x5, x5, x1

// Digit 3 of [u]

        ldr     x7, [u+3*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x5, x5, x0
        adc     x3, xzr, x1
        ldr     x8, [v+3*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x5, x5, x0
        str     x5, [u+3*N]
        adc     x3, x3, x1

// Digit 4 of [u]

        ldr     x7, [u+4*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x3, x3, x0
        adc     x4, xzr, x1
        ldr     x8, [v+4*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x3, x3, x0
        str     x3, [u+4*N]
        adc     x4, x4, x1

// Digit 5 of [u]

        ldr     x7, [u+5*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x4, x4, x0
        adc     x2, xzr, x1
        ldr     x8, [v+5*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x4, x4, x0
        str     x4, [u+5*N]
        adc     x2, x2, x1

// Digits 6 and 7 of [u] (top is unsigned)

        ldr     x7, [u+6*N]
        eor     x1, x7, s00
        and     x6, s00, m00
        neg     x6, x6
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x2, x2, x0
        adc     x6, x6, x1
        ldr     x8, [v+6*N]
        eor     x1, x8, s01
        and     x0, s01, m01
        sub     x6, x6, x0
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x2, x2, x0
        str     x2, [u+6*N]
        adc     x6, x6, x1
        str     x6, [u+7*N]

// Montgomery reduction of u. This needs to be strict not "almost"
// so it is followed by an optional subtraction of p_448

        ldp     x10, x0, [u]
        ldp     x1, x2, [u+16]
        ldp     x3, x4, [u+32]
        ldp     x5, x6, [u+48]
        amontred(x6,x5,x4,x3,x2,x1,x0,x10, x9,x8,x7)

        mov     x10, #0xffffffffffffffff
        mov     x11, #0xfffffffeffffffff
        subs    x12, x0, x10
        sbcs    x13, x1, x10
        sbcs    x14, x2, x10
        sbcs    x15, x3, x11
        sbcs    x16, x4, x10
        sbcs    x17, x5, x10
        sbcs    x9, x6, x10

        csel    x0, x0, x12, cc
        csel    x1, x1, x13, cc
        csel    x2, x2, x14, cc
        csel    x3, x3, x15, cc
        csel    x4, x4, x16, cc
        csel    x5, x5, x17, cc
        csel    x6, x6, x9, cc

// Store it back to the final output

        stp     x0, x1, [res]
        stp     x2, x3, [res, #16]
        stp     x4, x5, [res, #32]
        str     x6, [res, #48]

// Restore stack and registers

        CFI_INC_SP(NSPACE)
        CFI_POP2(x23,x24)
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

// The precomputed table: for each block m = 4, ..., 0 a window of 32
// entries (x,y,d*x*y), x, y the affine coordinates of a multiple of the
// basepoint, each in radix 2^56 (8 words, limbs < 2^56).

        .balign 64
S2N_BN_SYMBOL(edwards448_scalarmulbase_alt_table):
        .quad   0x001cef82ab278756, 0x005574844bdd3baf, 0x00aef867565dd90f, 0x00f4d78365084dd8
        .quad   0x0002131f6dac9dfb, 0x008e1cece96bf11f, 0x0053639a9ebcef6a, 0x00831b9d3d96be36
        .quad   0x0047c66e8609567f, 0x007b251c767205da, 0x004a5272f1dea7e4, 0x00a2d833bdef07fc
        .quad   0x0048958a579b0771, 0x00db1abb8efdb169, 0x00370d3e16aa00b6, 0x002520fa58501971
        .quad   0x00afd992e367659c, 0x00a28cd98894d5b7, 0x008384f5c0c87283, 0x00fcee449efd24e4
        .quad   0x009581af6cff4c06, 0x00ae509d729add77, 0x00a7867095769209, 0x008cc34abb12db47
        .quad   0x00aae41cecc7a5f3, 0x003b08f9941b3cf3, 0x002d8cf98db41414, 0x00117e06c9a19a05
        .quad   0x00da85452db43dc5, 0x00f9bca3b90c9885, 0x00953f435e53e584, 0x000eb4c592914acc
        .quad   0x0087bb1b641df135, 0x00faa8507000e0d4, 0x00b0c09c62f3b3a7, 0x00d530073b53aea1
        .quad   0x00052d06d0ba42aa, 0x0040c2abb50e2194, 0x00c4a7ac8ab03edf, 0x00612a0113c08766
        .quad   0x00eff3dd56d9d077, 0x0085a00e9a7ce9ad, 0x00d34eb417db5a0e, 0x00c9f4140a300124
        .quad   0x00c5b3ea339afabf, 0x00c383583bc57d4a, 0x0071b695d7d834c7, 0x00d3ab333d355803
        .quad   0x00f2c3b162dbd356, 0x003793707abe7278, 0x005a389fde35676f, 0x00ab470a6ae51797
        .quad   0x00cc5be50261e07d, 0x0018ec427d8b348c, 0x004ed797e1ec4c1c, 0x00b157f8bfe1c1e8
        .quad   0x0027dd588d38619c, 0x001e017c6a20c629, 0x00b2e706ecf2452f, 0x00c8bca3bf165d4b
        .quad   0x008b31d9a87dc8d9, 0x0033e5851cd7ba4f, 0x0041741afca148bb, 0x00411f7679a196b5
        .quad   0x00e8b871e5d7dffa, 0x0044b942f7cabaad, 0x00bf58ba8c9f8c8b, 0x00410165a0061d44
        .quad   0x00e0c0891872b124, 0x00f979f660e937fb, 0x00b5d6e3928841be, 0x00f16960ddfc7f75
        .quad   0x005dbd6cecf9ce4e, 0x00b4589da4f913db, 0x0079dbc294aec693, 0x000a51bc0b13f179
        .quad   0x0052a7361f240174, 0x002c7fd0a2f377f4, 0x007810b1cfc31441, 0x00e6ab2b60fe06f5
        .quad   0x00fa526d43d11cc5, 0x0020489b3fad9992, 0x002a68eb8d276e09, 0x0059c30f8e3109a8
        .quad   0x00e4b014318bbb83, 0x009e883a258d7625, 0x000182f111331ded, 0x00a86de196e97e73
        .quad   0x00b3128ad5fa2dd5, 0x006b721409aa317c, 0x004e209ef7898db9, 0x00a7bcabc307a373
        .quad   0x00ffd34a6502d50e, 0x0089f4de0b449c25, 0x00bdac7ab0d0bb1f, 0x000d4f17b0cccb14
        .quad   0x00bcfd1924818be3, 0x0054475132f37d81, 0x00d382511cfa7fdc, 0x004f5a3196c720a6
        .quad   0x0071ddae0251304c, 0x005e51f8386313cc, 0x006ee1b0de18342b, 0x0055772a3a03e436
        .quad   0x008a617e3cd92c89, 0x00da16aa777300a2, 0x0039ee5f78da0e53, 0x00f2b5a7d9333c11
        .quad   0x00a1d354f71a3ff7, 0x005ea116c78b48a4, 0x00556aca423fbe13, 0x00f8688641ec0d9f
        .quad   0x00c4c8824e6ee660, 0x00e61616648a4fc8, 0x00ed293d7b451a77, 0x0060a40ed3a980fb
        .quad   0x0048c59a288b9fa2, 0x001ea5a16d5e3c7b, 0x00a0d8b4f40d47f5, 0x008fa28be4647da2
        .quad   0x0006dadf41337fd0, 0x00eafa0b4a1fb179, 0x001ba2377288151a, 0x00ebc6b55ad61b11
        .quad   0x009302d20b677a94, 0x00414b635523782d, 0x0021c1b7272c71b0, 0x00a41311db29b1f1
        .quad   0x0047411adbb0550f, 0x008013b48a4860df, 0x00d7bc9ac95bb96d, 0x00b7cc14b31729a6
        .quad   0x00e56e6793ee76d4, 0x00030c5baf9fe1d6, 0x004a22dea68a402a, 0x00806666e5446476
        .quad   0x00d3be3f73151eaa, 0x000b431b6a2f2d16, 0x00555702aa4367f6, 0x0090e6489f6911b8
        .quad   0x001b288ad8d9a506, 0x00361db7beaaa298, 0x00b8e27ab483a5f3, 0x0073ec0277907e08
        .quad   0x0098480f90b8b693, 0x00834a8c1f60eb61, 0x007f6e09cf9934ae, 0x00be8aa623a8d08e
        .quad   0x00243f8ef5bbfec0, 0x008c90474055c8d3, 0x0020f2f93df8d0a8, 0x007a185e81e586e6
        .quad   0x008c91c05149cd5b, 0x00790fba6b541106, 0x0074fa96b680f13a, 0x0069817c8a458f3f
        .quad   0x00b4c5b4ee5daca1, 0x0010d559c76e438f, 0x00244e857d155069, 0x001a935d23ef56d4
        .quad   0x00d6029f3a8e9457, 0x00ff15703b49db9e, 0x00da7d0d3eaed33e, 0x0044b04bb8a02b03
        .quad   0x007cd0819d3d27cd, 0x00bff8508966e4eb, 0x008e400d8250bebe, 0x00796de39a9c2d5d
        .quad   0x0051793d50d26ff2, 0x00920da03860f0ad, 0x0076ac6b0846b9c4, 0x00dca2b3c86f4bee
        .quad   0x00ebae1bad6f9096, 0x00954f9a87438a58, 0x0032dc7067432bf9, 0x00755eece9853838
        .quad   0x00bbd8194f2c23d5, 0x0047e976807edddb, 0x00e478674b71f154, 0x00eab10736080614
        .quad   0x0061d6b0be6caf57, 0x007e014b97ad9584, 0x00443538abc3f7ab, 0x00ad61edaf18175f
        .quad   0x00dce3336f574b0e, 0x0048cd8049da87b5, 0x00003b1e9d71743d, 0x00044c0c0abb3ce7
        .quad   0x00c530d30087e494, 0x007717afc486f2cc, 0x00890dccb70a36e0, 0x006e429328fd7c29
        .quad   0x008c3841056093a1, 0x00d997f24068f980, 0x00268cab6a017f7e, 0x00e0ebaf0a6563f3
        .quad   0x00410c2b74031cb8, 0x00139c7e3771a09f, 0x00113b0358b4485e, 0x001a004a054a6d0d
        .quad   0x0080a64d089cfff3, 0x00e0d90f92e388e3, 0x00582902620e2dc4, 0x0080da550e0aa7d1
        .quad   0x006b14c7a56be7a0, 0x0079b2b89c7ef9c4, 0x0061105e8f2f7b17, 0x007786a08410ed51
        .quad   0x002e5e9503ed88aa, 0x008a51c3e070ff51, 0x00eaf8bc0f3ac418, 0x00ef30d4fac51657
        .quad   0x00e7836c2575680f, 0x00b7cd8e4e99549b, 0x00448a6a3cc3c12e, 0x00ac63752f618e3f
        .quad   0x00724f15267ac389, 0x00eae81ebb4353a9, 0x00a17e3ae6fa31ea, 0x00de184067722977
        .quad   0x00ad2ac384836f27, 0x009a5ffe7d5f4a3e, 0x00f757b83b43239f, 0x0025969484175a6f
        .quad   0x00138df9e66fa4ab, 0x00650ba86a7b8c6c, 0x00907ba35a85a799, 0x00d412f63df10ae7
        .quad   0x002093eaaebc88a5, 0x00145927cb822d34, 0x00eb4c123917bb82, 0x00901022579fae75
        .quad   0x0061ac5cdbd21f58, 0x00642a27dfceb718, 0x006161ff71adcc0d, 0x00d4f8833a7bfe41
        .quad   0x00b39541159748df, 0x00925e3ac4d174de, 0x008139eb93e019d3, 0x00ef7adc60d8c11d
        .quad   0x00f66dfc9939bcda, 0x0055f09831610036, 0x000272769b2d1378, 0x0098987cf745be47
        .quad   0x00f4df60eb9cfb44, 0x00b571592622eb17, 0x00fa31d019a5d966, 0x00d5d93a70f6c5b5
        .quad   0x002ecee48314eaa3, 0x000a24587e6b3187, 0x00aaefa9b030fcd6, 0x00920a989d02678c
        .quad   0x0086e7545fef6cdc, 0x0049de3ec510b38d, 0x00460dbdda2f79c7, 0x002aa5bf956fee5d
        .quad   0x004fd15013dc1f69, 0x001633fd31635da1, 0x0005e97e2178567d, 0x001aa8cf070f33eb
        .quad   0x00730bfd6364d980, 0x000d102c444485a2, 0x000ec94e525e0fe8, 0x0029c34c4a4ade2d
        .quad   0x008dc03169630c38, 0x00d7cfb876fae527, 0x009a950e80581378, 0x0005e7c40932340e
        .quad   0x00f69a4a055bd102, 0x00d5afb4e8570d87, 0x007047aa847819d4, 0x009f10d76f2b39ce
        .quad   0x00b790631c4a5bb3, 0x00e93e8da0a9219b, 0x00aaccaa190a1bb4, 0x000edb5924fe8e5b
        .quad   0x00c4659a3c2c762e, 0x00c5f4cbce80cfc3, 0x00ddaf419cef0279, 0x00f493550f217632
        .quad   0x00a968a2be9e442f, 0x001c71254848e098, 0x00de573b7c0f3894, 0x003916cd3c5fcf9a
        .quad   0x0036af29aa212cdc, 0x001262781022ae29, 0x006b8d8faac86462, 0x0048b37ecc32aea2
        .quad   0x003ec2d1b87d2a99, 0x0057b3345cc3dc0a, 0x00ef1d8239af9675, 0x00e90eb5120d43b6
        .quad   0x001c05f175fe9566, 0x001922cc4fa31e70, 0x00e0c5322ea71433, 0x005048475ff15c4b
        .quad   0x006e7be40453c9d9, 0x00652220b4fbf419, 0x00894e905e91258e, 0x0030071657545c7e
        .quad   0x0048c6179d9cc0d0, 0x00eed09888719c64, 0x00782335a61d4fed, 0x00b09c9d1ad7b619
        .quad   0x00360b2a34fddce9, 0x00d61dc57afb2ce0, 0x00ada374d0c103e0, 0x00380802377fcff5
        .quad   0x0040cb7246e93381, 0x008f383178e3d92c, 0x00acde9536a8b590, 0x00d646702e7d902b
        .quad   0x00c2fc59c46b1829, 0x0040fa8aebadf0c8, 0x00e41867274875ac, 0x0025a0126959b57c
        .quad   0x003ae0fcd0099eb3, 0x00abf8075ab764df, 0x00cf1ccc3100bac0, 0x004f4eca80262947
        .quad   0x00d3a030d86127d7, 0x0058b6ed97bfacd7, 0x00fd617c88a616d7, 0x0086e3b09ddc04ad
        .quad   0x00940c5bc7b26e09, 0x00c73f00a2cfc8f0, 0x000e084673a145bf, 0x00f1cc607bd3d72f
        .quad   0x000551f9618ee5f1, 0x00412b941ca8d158, 0x0053430d5faf435e, 0x00bfdba3e5720f0f
        .quad   0x006e6b2626131b96, 0x002cd7643c341677, 0x00c86fd51d2c5d7d, 0x00b5312a1c67d241
        .quad   0x0035f2cf25694ab9, 0x00e09b31de154216, 0x0006799f8f62d27d, 0x001091510d8befdf
        .quad   0x007f36ae2db8c3cf, 0x00f71a574a28b2d7, 0x00cc34a7da153549, 0x00f0d573de831140
        .quad   0x00de91556b0bb21f, 0x00d35b8010d2db1a, 0x007811fd336010ed, 0x00445f98c8ab233b
        .quad   0x004a9551a15c6552, 0x003bbe0760aa2e71, 0x00703c5d6c6c0221, 0x00a5c9b3f01b1b0e
        .quad   0x00d162d878ab93e2, 0x00f345055edf5c44, 0x00c4001c8dc5b0b0, 0x003e4f67f34a6cf6
        .quad   0x0031c1053fec5200, 0x00953b3bd1722f87, 0x0002eded1e213b3c, 0x00ab43d1b581f8ff
        .quad   0x00763fccba857192, 0x000d4d48d84334d9, 0x000acd16e2e618fe, 0x00f3ba4507ccaabf
        .quad   0x00719a9039ac022d, 0x00a67cbb7f00c6f2, 0x0045a97d3f1e4310, 0x00bb2929fb545ba7
        .quad   0x00ca1f840f234f63, 0x00c64e3316a3c1c3, 0x007409c8d134d28a, 0x006b3b96be9d32aa
        .quad   0x00c383dbb7b16fe9, 0x00e0cfbd4c453ae3, 0x008fe99d8eacffaf, 0x000a58a41a2acc47
        .quad   0x009df7547b058f95, 0x0026242767973286, 0x00c6a0453432ca81, 0x00defa77f667039e
        .quad   0x009c44a884839683, 0x00d256f15dbf3142, 0x0047901eda1b0650, 0x00838a1db5ab9530
        .quad   0x00e57283d26f6948, 0x00490236d656d168, 0x00a5735cc5a3e138, 0x008fde42641c57e6
        .quad   0x00be1af1b467e624, 0x00f75c5cbc515e3d, 0x009d4f777da66bee, 0x009710ef6b9e01df
        .quad   0x00cc98be2e793990, 0x00731a4fa2e70e1e, 0x006955652ec20c88, 0x0003c1297d7ceb92
        .quad   0x00efb52c9d42ccb4, 0x0086fb79b1c0071f, 0x0067289b7995166c, 0x00e8f0177311a080
        .quad   0x0005073c07ab1b16, 0x00c15dfcdd27cc44, 0x00733bfac9b1a4a1, 0x00725da83a1d1b62
        .quad   0x00e4241c601816e9, 0x005639c350c7ed57, 0x00e6654ef59c0056, 0x00eb92e5e80a78be
        .quad   0x00431a4cc2787e67, 0x004d8ae79ef22e0f, 0x008cff3514389fad, 0x00ed1daaa37859ea
        .quad   0x004e1f287aebba4a, 0x00c88b551b67052b, 0x00ed5e0c2faad7cf, 0x00b071f40b5ac6fe
        .quad   0x00753c28637109cc, 0x0059c1ffd5e21723, 0x00dfa8ddefa1466e, 0x007796e484f9adf9
        .quad   0x00dfeb169d0e2a48, 0x003fba2d07357f1b, 0x0024fcccf288fae4, 0x003d0505dc9f90b1
        .quad   0x007c96ede01f3f12, 0x0017afb910070675, 0x00c02ed0aadfa717, 0x0077b30de4bebf9a
        .quad   0x00f655e99abfc1d4, 0x00a4a75e18be3d37, 0x00a0a7ad87149a53, 0x0037e7e7aec79fbf
        .quad   0x004950dc69fa2b13, 0x00a7948ad477767c, 0x009bbca7fd4cc5e9, 0x00958b1866e4d13a
        .quad   0x009f77c2fa921af7, 0x0035116bde14222f, 0x0067b81183e1476d, 0x005c7610941ddbe7
        .quad   0x00ad65ee798615c3, 0x001df6e5781daf7b, 0x00aad2d2222c0a87, 0x0023b88f77be4206
        .quad   0x00c6f52041c04d0c, 0x00fbab500826ebd4, 0x00fdf9dba2ea1aca, 0x009923ebd04b67a3
        .quad   0x00c1498dae3e8839, 0x00431cf56fd0f352, 0x0074d4e98025ca99, 0x00be7e5afd32857a
        .quad   0x00c3c88b87997397, 0x00882d4c39f9c1af, 0x006648ff856a8e2e, 0x001490d36c8ea87b
        .quad   0x007d4490afffdb50, 0x002063615e8d2f15, 0x0008257f12da0f29, 0x0085dd53d2653f9a
        .quad   0x0014140e721f9359, 0x000f07e7339e7c2e, 0x007f9219886459cb, 0x00bc19c624ccb721
        .quad   0x00756d5714470d02, 0x00567dfb42c78055, 0x0082c59f7ddbac81, 0x007a27891e0f4c83
        .quad   0x00f6853969a55189, 0x00cddf1c1746da9c, 0x00427b48f669de5c, 0x00a89780cbc806f1
        .quad   0x00cb560704f776fc, 0x00d415e117b29c45, 0x00ba124b09ce1526, 0x0000a020987d8b98
        .quad   0x0022d1da8f5628f7, 0x0001398b13eb6fe2, 0x00fa102e6a39299b, 0x00a8a69c99707c3d
        .quad   0x003b5e0d297cc070, 0x009bc04699e8f41e, 0x00290f81f814c403, 0x0057bc79887daa69
        .quad   0x00f268cbe0f8a657, 0x0093693285ca6976, 0x0004bd05940fd2ef, 0x00850f5eb2e661d6
        .quad   0x007fbab47895c524, 0x00fcec6b170cdc76, 0x00d6e2b514e182ca, 0x003797d94a8db7f9
        .quad   0x001134419b6309d9, 0x005ba20369c5dc6f, 0x00da4a00d32a1657, 0x0013c85f50927e39
        .quad   0x003188b3304d6f7c, 0x00bc48fbe5bc97b5, 0x005d67bf542b1626, 0x006306a3b7fb306f
        .quad   0x003b045ca749c744, 0x0030548441545019, 0x0036e6ec1212d396, 0x000e3cf6eda2590f
        .quad   0x000d945ad71fa6b8, 0x00a13424b3b3c319, 0x0039332a4afe858c, 0x008f49ef9afdb0f9
        .quad   0x00890375f0a33df7, 0x0096eca3e456f4fb, 0x007a1f512a7955c3, 0x00b892b19a6fe7c8
        .quad   0x00729cff5f922456, 0x004fc8ad8c9c1916, 0x003a7f96876f5e6a, 0x0003f38631f27db8
        .quad   0x00145670df22892a, 0x004149a87a530b74, 0x0065afacc3455b32, 0x009bc6f2b73c2132
        .quad   0x008f5c83b38bdc55, 0x000710d20ba82933, 0x0069f236e9a411a6, 0x002c56161766bbe3
        .quad   0x00961289747abf56, 0x00037d86a7f90aae, 0x0086e88782c45728, 0x00875192eb62baa3
        .quad   0x0067c67fd58c4c5b, 0x00ae61c06edb1213, 0x0097eb33c683b001, 0x00ca283afd4c2dc3
        .quad   0x00c931276ce20362, 0x00125975e584c8ff, 0x007df489e3de29b6, 0x00b2662a79aa9064
        .quad   0x00e98a3f4406b611, 0x00906316a602bb41, 0x0060229838f4d4e5, 0x002739ea36c941ea
        .quad   0x009c3cb997668cc7, 0x008ea3298255e22e, 0x00a2cc19cce6635f, 0x009f18c758e2e4c9
        .quad   0x00df1c4a4c8b129d, 0x0096917e8c21d1ab, 0x001aac9d35ba2609, 0x0005279cb3947424
        .quad   0x00874af09e72eee6, 0x00e666b744af6cb3, 0x0088b82e3dfac7ca, 0x00349fc7187a3043
        .quad   0x00d4e81ac91dcdc4, 0x002c9739eef2d424, 0x00b298f270a5455e, 0x00b77958b8d535aa
        .quad   0x00a13cbe8c38f08a, 0x0058a6012174f3b7, 0x0076b0023dbfafc6, 0x009c70517e721b8d
        .quad   0x0017c3a131517efe, 0x00b92ac72f4de4ec, 0x00059476e43ace91, 0x00e8b9618bf31766
        .quad   0x009bc82d4f1802c8, 0x00460933c679fa04, 0x009c7f45b1a13a83, 0x003c9af66bca0bbe
        .quad   0x00eb68c7158042c2, 0x008e5e88e8de11c6, 0x0084612f799570d6, 0x001865c3dd74cfe9
        .quad   0x001f00255065f5de, 0x0087493837df9bdc, 0x008422cccabe91b7, 0x00285d96622577de
        .quad   0x0031bacdeacb9e47, 0x00ad77f6c72bb84e, 0x00ee63bcb54ca12c, 0x003f2aa58dc068e1
        .quad   0x004f5fc0202af623, 0x008c98a9ca68bb12, 0x00d7790ea1dc2beb, 0x001ad38a01bda224
        .quad   0x00d4e2b697c33ebc, 0x00440d83c37b346f, 0x000f538cfc5d35d2, 0x004722931b9e001e
        .quad   0x00cc8dae252dc5ef, 0x002d5838a8b4908d, 0x0005375a36ba160b, 0x0048eb9f174a2e07
        .quad   0x00c69b89cea5f685, 0x002e2bb7e6fd2ae3, 0x00df2ddc585a5cbf, 0x00ecff9b01634488
        .quad   0x00110bde0fffbecc, 0x00b477e7b5733ed5, 0x005f483351ce8132, 0x00fa2d98494e4fb0
        .quad   0x006e6e71c52b26e5, 0x004e2ba885956f29, 0x00ebd011fb68f7af, 0x003925bbb3315f54
        .quad   0x0038b864894fa563, 0x003f6f2916ee1031, 0x009795f43152def8, 0x0020ac4722e43ff7
        .quad   0x0025f5a0f404269d, 0x00d463c3933cf735, 0x0042dc4935e69e42, 0x00339df5719e1f08
        .quad   0x00a9aea9db08cbc6, 0x00513f3a4449d829, 0x0075e6bf6454f87c, 0x005d34480e3a3336
        .quad   0x006b2d800ef4697f, 0x005d53ab444cdba9, 0x002db33e8c49d674, 0x0087908c44188e63
        .quad   0x008046f5d545346c, 0x00ae5d798ec45b8e, 0x007931cf3d459ce2, 0x009cc6f021a4012e
        .quad   0x00277f327e2462eb, 0x00cbff7bf12a3d0a, 0x0058a82cf3fe8f03, 0x00b529dfd671dc76
        .quad   0x00f749474c4b37ab, 0x00496245c881019d, 0x001cb43d264ab9b4, 0x009d6b71c5e5d3aa
        .quad   0x00c776e92969f205, 0x00335d14a5326643, 0x002b02c152c344d3, 0x00c24775e0df71ed
        .quad   0x00278540bb431234, 0x00aa56269275a6c3, 0x00ccb7d94dee18bb, 0x00348e156d93a0ae
        .quad   0x00ba13eb172bb118, 0x0019f61553957ec9, 0x001b01d078c9340a, 0x00b48822d6359b14
        .quad   0x00e2265c7d01dc7d, 0x0087bd65b3a29c41, 0x00dfd200db53fda7, 0x00fc95e3e243e5a7
        .quad   0x002493d1def4bc7a, 0x00dca0a64349ad13, 0x00a79ec0aa0a07be, 0x0049f20abda57cdf
        .quad   0x0074cee34a146c27, 0x007c0ec2b22a11f1, 0x00d197e2b587b282, 0x009c2d3882db21db
        .quad   0x00fa928e4cc2dae8, 0x0071c62b4c5ff11d, 0x006e7fe5c194dba1, 0x00bc3cdbd0741379
        .quad   0x0021635d3fd86240, 0x00ea56af9343bdaf, 0x00f9016883d4e5ac, 0x004a2ab5309b3067
        .quad   0x00dfbf24c627012d, 0x00d751af8e8b1e9f, 0x008c2530a0336e2d, 0x0070aea70f50b724
        .quad   0x0034c51194e61898, 0x00f6e263724705aa, 0x0015cb6d08e634c5, 0x0044e207c0840fa8
        .quad   0x0050ac7ed7adcf63, 0x00eda3b5beae8ae3, 0x00b002f0679667ed, 0x0072e0f197768fa7
        .quad   0x00a3fb94c359e442, 0x0058bbdaea3b46d0, 0x003a85c6bd11dc8b, 0x00bd5facb82d9716
        .quad   0x0026bf2f38bcb84a, 0x0030e949886e3cbb, 0x001e14fb671334b7, 0x005f9eff7dc1e034
        .quad   0x000ee9154cea0767, 0x006621c86dda6589, 0x0015bb81999a658b, 0x00953a2d26dfec47
        .quad   0x005b6751c63dda88, 0x00eb6dfadb77c637, 0x00b1a127cb0abbb0, 0x00b91869b5bef9b0
        .quad   0x00e5f7ee198226f3, 0x00ba0f62b400784b, 0x006b83f81d4aa946, 0x00a4bfdf45d4b62d
        .quad   0x00ccb74b34d0dc66, 0x00ee66cc39fbb17d, 0x006e249c0371489e, 0x0045d5d74437d44b
        .quad   0x000cdb7de4688058, 0x00dcb04c59641d29, 0x0083831ac599eb11, 0x004cb7352c9838d5
        .quad   0x00bf1c125997a12e, 0x0027b4a8c2f789f8, 0x00150285a16512bb, 0x00ef02c933f693f4
        .quad   0x000d4552677fef7a, 0x004bd3b8ef20b62e, 0x00bee6a1363124b6, 0x0088dd9a6ec6f940
        .quad   0x00c0ce785d6071b4, 0x005ffb136fe2a307, 0x00daf3c05233fec4, 0x00a9dacd19dc5b2b
        .quad   0x0031408a25f0150a, 0x003be940266cd5fd, 0x0042fee64eb61f1b, 0x00c9fbf00a1f0364
        .quad   0x00f2cbdec703eec8, 0x002144df1ef4f42c, 0x001bc4c1f1800c7d, 0x002c3f30741b6a39
        .quad   0x003977a90fbc4ad9, 0x00d2117ad53df931, 0x0086fd0e42d6c347, 0x0061aaee1fec7193
        .quad   0x009ff5fcb14ceeb5, 0x0036273c0941a7e8, 0x00b46ec0b4565ab9, 0x00276a324c5ecefb
        .quad   0x00e9fdc121c8d551, 0x0045c7128cdd687f, 0x000cd760c1a87d11, 0x000a94948e68e3d0
        .quad   0x00938064920a7be0, 0x00b62617c2946684, 0x000f1927b5c6364c, 0x00049802d8658bca
        .quad   0x00ea06fe80227bb3, 0x00f6b9b0628a79f5, 0x00132c415318dff4, 0x0021bb0795a7ea42
        .quad   0x00c610d11193f24f, 0x00d444e863618ff4, 0x002e2b8b026cc9eb, 0x00d46063d880a833
        .quad   0x0059e8666d44444e, 0x009df0ba24b0f794, 0x0036084b67b7785e, 0x0037d294954ed32f
        .quad   0x0055df6cb65240f4, 0x003702713e21aaf2, 0x00ed092d2025e48e, 0x00d32f33af60bd4b
        .quad   0x00c3808842ade95a, 0x0063bbb7d3d8bbeb, 0x00c44cee59b466e8, 0x00a475996c20a92a
        .quad   0x00e24c9f398d6b79, 0x00759bf3112b80f2, 0x00485e3f78b10a13, 0x001fba828cbd3a4a
        .quad   0x002cd4c54bd17369, 0x00a501b5944cf22e, 0x00d92bde321274ab, 0x0070355ff27d19ad
        .quad   0x007f2c0a441a07b0, 0x00f7d2ddea9a78ee, 0x00322b44fc7ccb3f, 0x00a97e7048dda949
        .quad   0x0077ac81f99073d3, 0x00a8ae778066ff77, 0x00cba14ad9dc95bb, 0x000b0fc341775e07
        .quad   0x00fdb83206d11159, 0x000514f57eafe1dc, 0x00b3357d66e620a5, 0x008eda8b92776c51
        .quad   0x007cfe53428fe3ee, 0x0088649fbd87fde8, 0x00ae5c0a26f2be6c, 0x003e5536bf8f7379
        .quad   0x00bbb293a625229c, 0x00933b8fd454bf3f, 0x00b3a82734890b3f, 0x00249823d4664755
        .quad   0x00d9527cf6ab555a, 0x00bc9a8721d506a7, 0x00446d836ed93046, 0x0045209cdf21b32b
        .quad   0x00c74c50795bb1c2, 0x002d0cab06801846, 0x0075a71b5a17757e, 0x009045dd7ada8ec3
        .quad   0x007669aec7b823a8, 0x00894948f8cc2889, 0x00ff561a100d2c48, 0x00b3a119ffea768b
        .quad   0x007a430fade8c055, 0x0052844b783413c8, 0x007cdc50f4fb3b3c, 0x007542c6504bb9b9
        .quad   0x000c18fd138ce613, 0x0090c66ef3c53e41, 0x00d60f462cb7308a, 0x003029636fec26d5
        .quad   0x00c7bf938128e4c5, 0x00cfc1c7a9f28625, 0x004989ba6d20b465, 0x00159e8cfd6c7b43
        .quad   0x00b38924ad703100, 0x000288daae43e209, 0x0033a54d943bc2fb, 0x001fda38b7af97f8
        .quad   0x000dacd308842b1c, 0x00a6e7c58f879cc0, 0x006c7e748e0b6fe2, 0x005c0055b547dc4c
        .quad   0x0000caa154c17d50, 0x004ca01c128a3c97, 0x004c6a23a6243157, 0x00b259b72eeede9c
        .quad   0x00acca3c7a92fc08, 0x003c24a3b4df1bf7, 0x006fa7666bf1843b, 0x00b9912a8170e18d
        .quad   0x00893c86737de954, 0x0025e932bf7460a9, 0x00a7726b2f3365cf, 0x005454e35307db6b
        .quad   0x00fe1feff3e2e47e, 0x0019eb473e8bb60e, 0x00836f9ba1c303da, 0x0063fb8a9a4287b1
        .quad   0x00ed3a2f5d8db9d5, 0x00f87c75855c440e, 0x00dffe528af13068, 0x008be8b6e955f4f2
        .quad   0x007a3f7dda33fceb, 0x00b3a1b19c724d35, 0x00bd170324d1f911, 0x004b3daccf7edc1c
        .quad   0x007a4670ba5eba39, 0x0029055f3988788a, 0x00f1ff2fb15d69b5, 0x00373c76167620cc
        .quad   0x005e272f9d9d2b17, 0x000222c22808ab0e, 0x00fffee7269bc25a, 0x00f6c177bb0b71cf
        .quad   0x0004e71782b8a11a, 0x005563cd51b9fbb1, 0x00f1208bed3540b7, 0x002c2c3d67a02897
        .quad   0x00706e639d92176d, 0x00269b0270c29c92, 0x00cc06f4fa686ecf, 0x00aa191662cd2df7
        .quad   0x0081b950f7e9da83, 0x0002c7d85a60e9d0, 0x00031e597857a590, 0x00fb3ad31d93e5b8
        .quad   0x002919be05458d80, 0x0093dcb49c006ccb, 0x006399735604530a, 0x001d20c4cd2ca88f
        .quad   0x003015b5b65671d2, 0x00976d671302b361, 0x007570e6e8a64ba6, 0x00aff2cb1ffa689e
        .quad   0x00f96dde0b6bcf14, 0x002ba35b19bfb24d, 0x00104a8765fe90c8, 0x00f075e5fa4efeb4
        .quad   0x0016c843e9579424, 0x00c9580c9d9e26b9, 0x001ff9b61e60c9cc, 0x00a751bb57634ac7
        .quad   0x00124169c3eb4c96, 0x005ae6a3b7f6ada0, 0x001762ecebb8fe53, 0x00a7d5eb7815ad44
        .quad   0x0052700fa21cff19, 0x00942300387241fc, 0x000172d1296fed18, 0x003cd5dfa2d8dc05
        .quad   0x0082197f2c691a44, 0x00b0feb852c42851, 0x009f5b02fde57c46, 0x0080d58dac1e7a65
        .quad   0x00a3ad59c73331a8, 0x00de1ec00149ccac, 0x005bfbdb3348c609, 0x00ac0bb21eb139ab
        .quad   0x00531e1365e7f51b, 0x0014bbca45355f23, 0x00eca70cff17cc47, 0x009c756cfe8f07c1
        .quad   0x005106d9f249baa2, 0x00287a22dfcbfd28, 0x005051293bcb70e0, 0x00b5608bea8c1d89
        .quad   0x005cb6a04fc509fc, 0x008580e79826d73b, 0x002100cad4af6ed9, 0x00913e971b3dbcba
        .quad   0x0078eca6dc6ff36b, 0x00965b6964e52d94, 0x008c7a2e8a60b7eb, 0x0016c2a5c944201a
        .quad   0x00de893616b39a8f, 0x002576d9226273c5, 0x006dd9734ff9ddd9, 0x0033418674ca0bca
        .quad   0x00d29b2ad35b2e00, 0x0055d56c5b674f84, 0x002753dc9592dc00, 0x007a1599fc8c03fd
        .quad   0x006ef86d725383eb, 0x0023b19711ba8042, 0x00e140579791d9c9, 0x00a751dca1182deb
        .quad   0x00cc3c8490f6d123, 0x00e7535c1d142064, 0x0056e8b87ab4a36c, 0x0079a2fd6718c40b
        .quad   0x00699532594c7833, 0x00beae035f8f352b, 0x00bbc631692bc523, 0x00ff7378a9277886
        .quad   0x00d58cacb9324311, 0x00f293d6eaed77fd, 0x00a488a88201b933, 0x0061056de774106f
        .quad   0x0018c511d3df51c6, 0x004504496f5d299a, 0x00c006dd8a8e8c9d, 0x008e9075042064bb
        .quad   0x00b064590eab7f2f, 0x00341263bd871f69, 0x00f3745b13cc1b0f, 0x00c8dfe91f4e91f8
        .quad   0x00bb191e44915b21, 0x00509bc267f5fb04, 0x006284ffa4ade246, 0x00341f3387601ffa
        .quad   0x00b38fae330d098a, 0x000babf1da8246b8, 0x00c25dd53a2aa2e6, 0x0089d455452ac9c5
        .quad   0x00d9c70413c29541, 0x00fb4e2ddcd2ff1a, 0x00aeee002b8ed325, 0x00527800bd3a0375
        .quad   0x0054e77123ceeedb, 0x00d7906e1c818726, 0x001d05e74ee01142, 0x000156119e956b65
        .quad   0x0021ccdfef16d9b6, 0x00f9959741efe9bb, 0x00a31f8ccd28b1ae, 0x00d90be2fd46ef8e
        .quad   0x00515410416b9ab7, 0x00451dc8abcbc863, 0x009d09b7d804a9f5, 0x00ed730261b858df
        .quad   0x0038ee0866d56bcc, 0x002224e501967054, 0x00ea97dc9c17ff68, 0x00fc9236167df996
        .quad   0x0032066f37cb56db, 0x00de17de5366d7b4, 0x0033b5825a1f8d5d, 0x00988a481863b644
        .quad   0x00981d9020327718, 0x00b9788312f92ba7, 0x009370f0fe8b35a1, 0x00e73ea5fd3990f0
        .quad   0x0083b639d19d392b, 0x00f44960ac82db70, 0x0086bc2a7598cdcc, 0x0001522cbe2c4065
        .quad   0x008288852d18c5e4, 0x007e4455603f554e, 0x0029bbbc33926d14, 0x00bde65f0d02d750
        .quad   0x006318e8e73c044e, 0x00c83edc2c80d3bc, 0x0033372e236313fa, 0x002b7adea5612cf9
        .quad   0x00fbeeb2e16fb4a8, 0x00d776aace8f99af, 0x004418af73de47d0, 0x00cfdfaaf43cdee1
        .quad   0x007a365ff40fecad, 0x001d63792f56a9ff, 0x0078d280d6f41f58, 0x00a377737d4e5f81
        .quad   0x009bd0b12466a252, 0x00947f63c0afe31a, 0x009a2a6d194c9e88, 0x0090bc8c323f72a6
        .quad   0x004cb3ab654b58ec, 0x0058c7f6ea2abf9e, 0x00779263594e7d04, 0x00bf916ca1660056
        .quad   0x00b0cc71ebb1c153, 0x001ecc81374bfc30, 0x007a8d8b9d6d521c, 0x00ae15b559862935
        .quad   0x00b01705a1572550, 0x007e21b464ca13f7, 0x00bb456e6792b9ab, 0x00bbb4bae7c2153b
        .quad   0x00f0357d77723f0e, 0x0002f99d82624a30, 0x00820167225b9aba, 0x00d6f6ca1fc0a3a9
        .quad   0x00b5eb976f4b2d33, 0x00a29be3dde0f7ce, 0x00ed11bc5cb37c78, 0x00ff5701ac32c562
        .quad   0x00a13bc1be3f2d6f, 0x00d310a8d8ae0d80, 0x009f0eee612a72db, 0x007fe39ae4837db9
        .quad   0x00e388726f59f37c, 0x00e50b0171a8ed8d, 0x008e9db5f8784bb3, 0x003d499940ad07f5
        .quad   0x009aa6f593c1e9da, 0x00243f0fbf2a58eb, 0x00705d005b28990a, 0x00518bbd4aab1cc6
        .quad   0x00ae895fa07fc25e, 0x00d8dfe80f478aaf, 0x0080c35dcf1abe82, 0x005480922e8fc67e
        .quad   0x00cd5fec1260138c, 0x0061a6ad09d5da03, 0x008a8d9a12eb4702, 0x00c093e7f63cd8e4
        .quad   0x00c05959f025400f, 0x009b208265bfd8ba, 0x00176055166824f1, 0x00f868630c2b1109
        .quad   0x003ec7058ac464c2, 0x002325badbbee2fa, 0x00d17b369be65d4f, 0x00e2fc9ebc848d19
        .quad   0x0079af0499fd16b4, 0x003c935ccc48fab0, 0x0039c7edc7fe7db8, 0x00e236938193636c
        .quad   0x002d3fa5424dd422, 0x0060732551aa8a6d, 0x008926cc02250439, 0x00229644cbaf8072
        .quad   0x009b07e3d1eefd9e, 0x005e4c5e1609d8fb, 0x000391e92d2299b3, 0x0099db5dce67fa12
        .quad   0x00dcab456f3256e1, 0x0071b9d0620c45a0, 0x0084941406af1ea1, 0x00dc9aba5e9a5d56
        .quad   0x00780dc6935817b5, 0x008649f1653a049a, 0x00745d519031da34, 0x00d40ab00ca50982
        .quad   0x006b7dee1c0e5347, 0x00933b0e998878b9, 0x00196a6283c5a969, 0x00aaea04dc989f18
        .quad   0x0076ef319cbf6ffa, 0x009d2140afaed746, 0x00cd650802db2d26, 0x00e0ca39bbd0f631
        .quad   0x0095d5d385d464d0, 0x00dd6b497eb484e1, 0x00c4fd52be72d3b2, 0x00e9f884811c1dba
        .quad   0x00e423bd5ed19854, 0x00f38bac994464e1, 0x00e5685af21bebdd, 0x00663a6878d89007
        .quad   0x00a069195e9995bd, 0x00130e14c8b368ff, 0x006648bb85379753, 0x00e90227034b9c86
        .quad   0x00154fb71637f053, 0x008df61dd4089b11, 0x008a37e946f90cbe, 0x005d4946aeb7a0e9
        .quad   0x004c0156295336f4, 0x0070d6eaa1211048, 0x003f9886dd5bf57d, 0x00182fb0396b27e0
        .quad   0x009a6935efe352ec, 0x001da10f3f611d5b, 0x00686fe0da01b32e, 0x002fa279090b90e3
        .quad   0x00296f0ed859bff4, 0x00b56f5923900371, 0x007608a25a142bbb, 0x00daacc72e767eb8
        .quad   0x00226e4ee442ec66, 0x00f4ecdd188a4d2f, 0x00c238f8e8d8c1e1, 0x00a47ed6ed81eba9
        .quad   0x005be8cfda8d6ed2, 0x00fdb3fa55724a9a, 0x00cec7e79ff12ac1, 0x003f19905a39aa42
        .quad   0x00d2b69c75538fb2, 0x00e99a2824f076f1, 0x00b1e767df592df1, 0x00db1682cc28968c
        .quad   0x00c025fc1835b748, 0x00da2cf16650e686, 0x006ba1e89ef73a16, 0x0014df84633bfc62
        .quad   0x0063d2ff975b3d30, 0x00a6470eabe95240, 0x005b8c8bb28c3858, 0x006ae8bff23b7a90
        .quad   0x005bb4429ea112c3, 0x0044bcbc44a789df, 0x00e4cfd8e6aeab48, 0x00e6e9d1cc91168f
        .quad   0x00af467f380a7a6e, 0x0035a3bdadf02b1e, 0x008018b14dea82c8, 0x0019c7485fd212bd
        .quad   0x0017fc9f7086228e, 0x00e7424d23a34702, 0x0071020816eedde6, 0x00abf5b9d9f1e5a5
        .quad   0x0066ef662d6aa27b, 0x00a18792ecea2921, 0x0042d19744575975, 0x0086fdc397c00447
        .quad   0x00c11bbaba13b7c3, 0x004686b84cef80c1, 0x00e69defda5a3026, 0x00ed9f90b25c4124
        .quad   0x00c88b3154c5093f, 0x00f89e0617dd43df, 0x006caef743703475, 0x0077f915daeb49c2
        .quad   0x00682e8cdbfdbcdd, 0x000f8a130174ad0b, 0x0099bcf50e2d36cd, 0x0066b0358aa13d9f
        .quad   0x0056c526760bfe16, 0x007c243038b59c40, 0x002fde8853f1514a, 0x00cf0459c2794661
        .quad   0x0028ab3b8cb0f29e, 0x00ebe2c4e95189ab, 0x008070f264f9959b, 0x00e4fa645f4b0f62
        .quad   0x003b3a144de69a71, 0x00d04d4644dc9038, 0x00befe78089db6b7, 0x00188a30af84c283
        .quad   0x0038992da81790af, 0x0049b09a10a1cfe8, 0x0078f13f1dc454c4, 0x00314959a8a07182
        .quad   0x0030eb03b6836bb3, 0x0066d5831262748a, 0x00cd10328adc6137, 0x00c81b524cd154c1
        .quad   0x00acc4fd6ce55f5c, 0x008e17e19d443e88, 0x005f650d030579c9, 0x006995187fd375b3
        .quad   0x00605d0cc34ce535, 0x00ab9cb8a98377d0, 0x005330fe919f1bc4, 0x0099d848228ddf7d
        .quad   0x0047ba2b6fa8e7a9, 0x0073a761a31249bd, 0x000c44c4230da025, 0x009d8c61facd7536
        .quad   0x00322ceade50f4a5, 0x001fb8e07105d905, 0x00430a27e7443cb5, 0x00df02bb18f0efba
        .quad   0x00bed1231e96d7e8, 0x0016b11a314311ba, 0x007627e9c2ee4120, 0x0014b8b12069e3b2
        .quad   0x000e710ad9038259, 0x0044e43cf02a832d, 0x004d18a23f0c86f2, 0x0084f3ee27924b13
        .quad   0x00b9b7b68026e58e, 0x00871a2cfc5e9de2, 0x009dd85c3dd2c511, 0x00b42723d7a57067
        .quad   0x0041f40557eb7202, 0x0020a5205a718235, 0x006a5e4c278fac74, 0x0017ec962e9b40c6
        .quad   0x00751691c4b53b4b, 0x00d76a545bdd298c, 0x003a8a1d7f99284a, 0x003254b3ece626e6
        .quad   0x00b6003e72348287, 0x00f2a8c7b9fd9acb, 0x00e5d2ecd634c729, 0x00ca01434a3452ec
        .quad   0x00e392022d1d8a38, 0x00c0477666467985, 0x00cf0f71ad28cc17, 0x00794c022a5c6eee
        .quad   0x0072e61d5688d138, 0x0007e657fbae0f94, 0x0086e6c6cf7b63e7, 0x0001df114f0c6c6c
        .quad   0x0019a427c846a5e9, 0x00446505dacd1575, 0x00f35e53431c4e13, 0x005636849d1564fa
        .quad   0x0063dbe86b3ec434, 0x008e1fc281317709, 0x00675440edc7b75b, 0x001447fbf043305f
        .quad   0x00f31fbff343a39a, 0x0037ad9aeb70d731, 0x00b721accd71a7f1, 0x000cdecab4c7acd8
        .quad   0x006ded0de79e971c, 0x004e1114ceaf02e6, 0x0022d61207f6686d, 0x00a84a2e861713eb
        .quad   0x00249192749b1c68, 0x004adf2d0e9b56c9, 0x0042c259c4b45d3e, 0x0021d136b5006c15
        .quad   0x00f61f199054548f, 0x00ac57708929ab9b, 0x000e61736680e953, 0x001614bfb8e5d1ff
        .quad   0x00220d7bae6569cf, 0x004848cc45259838, 0x00845ae6a50ab0fd, 0x0001e962bc2e39a3
        .quad   0x0012e972f7ff8ad4, 0x007258c9b778eb08, 0x00cd733d375eccd3, 0x001ef51bbc0d5750
        .quad   0x00a9005363e87128, 0x00b678ef8ba7ec1f, 0x0027c35585a1d2a1, 0x00c46bdf9a3aa55a
        .quad   0x00fdcab674257a88, 0x005dcb88379479b2, 0x0054e4e3dafdf720, 0x00b7428826edba63
        .quad   0x00a30994d92700cb, 0x004cdbc20551c1e7, 0x00f8ebbd77268ef0, 0x008855fe28a47911
        .quad   0x00cfdde7bec86265, 0x00cf1a344534f588, 0x00d3309532fa7e9a, 0x00a1927c657c09b5
        .quad   0x0041a4735856a490, 0x00dce99537e467ad, 0x00c68b31971e29fd, 0x00d7127c5ba127de
        .quad   0x009a29ea31dd27d0, 0x001b75de33992c5b, 0x00fcaa8d962c6066, 0x00066936b5c6c3cb
        .quad   0x00438f0c59147658, 0x003396c528fa9d88, 0x006342485500a624, 0x00c5de94e3f324d0
        .quad   0x007b5867ae7f827c, 0x00edd174f689e2de, 0x00fac7f1852d40a4, 0x00a49ad4c8adcbc8
        .quad   0x00485a5b86805cfb, 0x00207e73b7c59033, 0x00657038574c238f, 0x0012956261c7f27b
        .quad   0x003359f5422049e1, 0x008b86d7f21acad4, 0x0088e76fe1ba219a, 0x00c1c251d359dfcf
        .quad   0x008eae3116b2b078, 0x00353b712143b5c4, 0x0066651a3c548cf4, 0x0033959e0552f0c4
        .quad   0x0028f06ea8cc0f6b, 0x004fd4b12e25438b, 0x0019dd1db6907add, 0x0060fa5a5b9481e8
        .quad   0x005b9ea224897ad7, 0x0016b0e09012c45e, 0x007b2aa65d3c5b7b, 0x00f7b8e4ca369664
        .quad   0x00c659796a2a944c, 0x0057dfcab44b6b7a, 0x00e6b2935a541856, 0x00f83aefbb02cf89
        .quad   0x00cc0ed769f160bc, 0x006b16601444148e, 0x001764a8ee2d449c, 0x0084a6ad05195309
        .quad   0x00e0430edacf8a0c, 0x00fc7cbe5b85039c, 0x0036cef87032898a, 0x007cd5ccd3aab47b
        .quad   0x00282ae27ae27f7d, 0x00bead393684b0aa, 0x00d729a74211f691, 0x007ce50ac5a94178
        .quad   0x003de8753445ce3d, 0x009faf1608864259, 0x00e48abac212188a, 0x0041f6add29d65d5
        .quad   0x009f75de03fe484b, 0x0017d118e8f1d114, 0x007aba4ee9e31463, 0x0068e99b3dee93c9
        .quad   0x0005901302e09bbe, 0x003c8843f85e562d, 0x00c939b0de892e6e, 0x0081d72d93bc77d2
        .quad   0x00e5462fdfc4b3ce, 0x008c52f422b3e1f3, 0x00fbc2124fdcd981, 0x00ee6b51a64d5d2e
        .quad   0x00fff1a900d1e784, 0x0012fcf8453a72eb, 0x00a138288c83268a, 0x003f2b0d39053e24
        .quad   0x008452840c981cd3, 0x0089524823866395, 0x00478aef6cb6a8b5, 0x0037116791c473dc
        .quad   0x00e0e98ad7fd29d5, 0x0018e4f3ccfd2fc7, 0x00ffb7b32ef79e61, 0x00febaf68c08c7d5
        .quad   0x00a344eadd3bbeb4, 0x00b0c9c8d90a8307, 0x000ac86d3ce1f776, 0x00850a35202c3761
        .quad   0x00454e2ec99781aa, 0x005070d4917ece87, 0x007ea6008b746bca, 0x00790128014e1da3
        .quad   0x00a9ce1d31063b27, 0x002ca18b51796887, 0x00643ea86d5895ee, 0x00a031e14959e64b
        .quad   0x007d148b06440720, 0x006e9aaafc2900af, 0x006dfbb7b08f2d6e, 0x0025234acbf67f96
        .quad   0x00adf83a73cc601a, 0x009260e3338091cc, 0x0070faaeabc2d218, 0x00981fd31e6a9f29
        .quad   0x00908a47d57f49f8, 0x00c1ef97ac24df03, 0x0075ed606236998d, 0x00a07f57baf6994b
        .quad   0x00d68afef0b09db1, 0x009b14b7cb924397, 0x00ca1b743c21028a, 0x002a9f1ba187b0fb
        .quad   0x00905809b0c87727, 0x0014ea71740b8f39, 0x009300d27fabf180, 0x00437dc7a0e7c482
        .quad   0x00a49c9a91407f85, 0x009c15c6cc3bf8d7, 0x00e7a09db14712a1, 0x00d51cd1eab88bfc
        .quad   0x00a6c1386873bcce, 0x00898e3b38d71388, 0x008390e7d5dfa0c1, 0x001a5a803499cee0
        .quad   0x00290255b477f597, 0x00d82d5236ac75cd, 0x00ef90d30220c147, 0x00caf62dafaf41e0
        .quad   0x0091cc832470f6b4, 0x00f7412127341131, 0x007b38a01317ca9e, 0x007e4656943e9842
        .quad   0x006f83fc98c58218, 0x007c3bc787f3bc40, 0x00d394d3252131d2, 0x00c9577d7c828b1e
        .quad   0x00f3dd55ffcc9ae2, 0x004965a608e250a2, 0x00a0edf8ce659972, 0x003d9ce815f400a7
        .quad   0x005f65672930f42f, 0x0005ed5176b6992c, 0x00d09daa1d692f80, 0x009908a36b115d74
        .quad   0x0002c8800d7c5ea2, 0x00bc108eb1b5c0b3, 0x005aba7dff7fa04b, 0x006baa476a0c6f2c
        .quad   0x00cf5c6189ce3528, 0x00a229e6d6aa1d48, 0x0074fe9cdb8f2cae, 0x00f6be3293bc7e70
        .quad   0x00dc486372acb87b, 0x00e77385a3cf30f1, 0x0002e60b9cc23c5d, 0x00336b6389b1b2c8
        .quad   0x00be49bbcd72b748, 0x00e47cc6d6389501, 0x00ace575044484d8, 0x003825c111dc307f
        .quad   0x002483c7c12badc2, 0x00fb2a21fedf24f2, 0x0051a6b29034b473, 0x006982d55bf35e8c
        .quad   0x0080b3d627c741e5, 0x00e4220662f2764d, 0x00d34cd204d95f0d, 0x0013a8f6419fc6b4
        .quad   0x000bff093068b3ab, 0x0071f5a02549e96a, 0x004bbd967e0f6858, 0x00ff7115bd07b2fc
        .quad   0x0016361462c3bcb7, 0x00ebee9cdb987a5c, 0x00228c57dca320b9, 0x00f2cf550b1a0d9c
        .quad   0x001295b4546279b5, 0x00d2c4f3552475ff, 0x00f78d8722b5cabe, 0x0020573f8cc02266
        .quad   0x00a06efba2c40467, 0x00bc0609f1189908, 0x0000e6fb5298fe98, 0x008330bc71b417c0
        .quad   0x00e35b87f7092114, 0x00fa6a991c925d38, 0x00934fc9f8d77806, 0x00fe4fc35219fb7f
        .quad   0x001261df80db2565, 0x00f1a477e62a14f7, 0x006ef457942537b7, 0x00c3ec435754da0f
        .quad   0x00193909ed11020b, 0x00d9dfe3160eaaaa, 0x007ebd797fe8648d, 0x008a220f84a8f538
        .quad   0x00d6b38caf4b7afe, 0x00415f51d7324b02, 0x00305c3db2d4589e, 0x00799e7731ee6d7e
        .quad   0x00b3c9a0ecbe341e, 0x007ca20e2ffd79ed, 0x00df70612a671db6, 0x000fd136e54af70c
        .quad   0x00c0909cc4949fd6, 0x0079d9825d441980, 0x0088e90d77ba2b51, 0x00bd5139f4182d48
        .quad   0x00077ecbfe602d6d, 0x001b8e194ab28efb, 0x00dceb927c89a689, 0x0064bf09479f3bfc
        .quad   0x00a6734116f472ae, 0x004eba6a6406e76e, 0x004f32b7043da4e0, 0x00c27c609f449e37
        .quad   0x0076fe7fbb83467e, 0x0004f3293c513e4a, 0x00c007188bb94cdc, 0x00dc566c62a3152e
        .quad   0x00501de9f689d456, 0x00a6de876490562d, 0x0022aef4e9e328ce, 0x00d5281d14b8e3cb
        .quad   0x005fac9cc11579fc, 0x00038c1af83f2e14, 0x00dfa11c0f5644d6, 0x002bfa3ec571b937
        .quad   0x006d01952891d371, 0x0024f909c442a6b0, 0x00e09ce8b0374e9d, 0x00270506cd6b4077
        .quad   0x00647822fec1b2e0, 0x00c2611c191a414c, 0x001f7d48d6b8718e, 0x004e64eeb9e6af4d
        .quad   0x00fcec2e6617df62, 0x00f96690f3c399e1, 0x00fce519e27ebccb, 0x005083caf10d97f2
        .quad   0x00eade74c1994b50, 0x00c2662f500d31df, 0x00963520fdb7d275, 0x009c83172447b923
        .quad   0x0012f21fd1af7bbb, 0x00cb85e615ecf9d4, 0x000d034e9f1ed548, 0x007271e90eba8f19
        .quad   0x0028ca50e3398a8f, 0x003c91709dbee119, 0x0013af15d6c86c38, 0x006ff0f0fb073d06
        .quad   0x0022751f766095ca, 0x002bd4bd4a2ce9d2, 0x00c7f85b623360b3, 0x004b790c2fc6e05e
        .quad   0x00b88a7e4510561c, 0x004eace679951b5b, 0x00a73f42cb622018, 0x00aa0c7ff6c39fa5
        .quad   0x00a5cba93b2b719e, 0x000ee863c441b31d, 0x004ce1ca23b52dac, 0x00c38bf48cfab3df
        .quad   0x003646cb7f8be6fd, 0x001e4faffeea064f, 0x00dc79fa36ac893d, 0x00ee3b3a48d270ad
        .quad   0x009e6048547ae412, 0x004a758608312dea, 0x00f8995c67f3651d, 0x0060f5e31dd4c51c
        .quad   0x00905de8fa11247f, 0x002227e6efe0890b, 0x004533001d750f20, 0x00252bca1e7e3944
        .quad   0x0000565d34d8a816, 0x005b34dd082d11f0, 0x0038ced86a551181, 0x008bc73678621fe7
        .quad   0x00d9e7c802ec6e90, 0x007d7705cd46251f, 0x00ebc645fd6ada77, 0x00400defb6f39279
        .quad   0x006eba01c2ca094c, 0x001bc6a03cf1aa14, 0x0060827ba1ce1444, 0x0045329af8658760
        .quad   0x00505df700b9a795, 0x002ff35c356d8bb7, 0x0081ce9f1c55abba, 0x00ba4ccc7490e588
        .quad   0x0009daf2b9cb73b5, 0x00f95cead89df9ae, 0x0021878bf8e0ad2f, 0x00e23a920f708dce
        .quad   0x006f63777e816872, 0x00aecc205148b730, 0x0074c7e588e48c43, 0x00ba7388020493dd
        .quad   0x00867aafa65112b8, 0x00bb3d0fcaa58486, 0x004987a31761704e, 0x00fb717cd3124df7
        .quad   0x005550310947dd84, 0x00d2f536208645c7, 0x00e0dab0f9ed8a33, 0x00b5b5f4cb46d6b1
        .quad   0x004cbd6e0e89c177, 0x00565a6b40625079, 0x00bb91c2b5a600c6, 0x00bc303e686a4c1f
        .quad   0x0060fbbb90d0cb27, 0x004c4975a4db5658, 0x002d9d64db756a4a, 0x00ead1ccff0076d1
        .quad   0x003aa556643db505, 0x0089e8da67ba29c0, 0x00235ecbda41f35c, 0x00e32fb59e1b8461
        .quad   0x00ef4c7b63eed2c6, 0x0028dd1d549d8f1b, 0x00c6ec947b927049, 0x00a38d8338fb79b7
        .quad   0x00cb2d8d5fe92c64, 0x00a45115e2bea862, 0x003191bea677db15, 0x00df7d470ca26d58
        .quad   0x007bc7bbd447ae83, 0x00133150fbc03350, 0x004fb7fdcb16ad04, 0x005bee93b69fbab5
        .quad   0x00bb5df42fe19a0b, 0x00e467ac45559001, 0x00d69254f9e2323f, 0x00957212ca5bf3df
        .quad   0x00126fd1e7efc9af, 0x00e0d3dcb04e3823, 0x007c2be68deb2556, 0x00ce890d0a5e6c6e
        .quad   0x003fd42b45cfd9ba, 0x0054ff43142cbbce, 0x00173d85c223ecee, 0x007275b3ffd61a86
        .quad   0x00ab5083cd51ecb6, 0x00de3cfde207319d, 0x00e46c218909151e, 0x007b5131ffbb09c7
        .quad   0x00da43bb5eb7353f, 0x002b77f7660f3ccb, 0x0086559bd9f80afe, 0x00c6f050a7df35e0
        .quad   0x00cecf7f385f11e0, 0x002ef8e6e1a3c355, 0x00bab71616968e23, 0x00e69bcd7ec7f370
        .quad   0x003d95114411029b, 0x002f48312a79212c, 0x00077f878d686e0b, 0x0060ef95a6fbeeb2
        .quad   0x00c294cdf5080db7, 0x00d378d7721bc199, 0x00dc5a3f2786a4b1, 0x005679df3be0261f
        .quad   0x0044c22afcbd5ed9, 0x00301b40f07b7524, 0x00efc526b165b86f, 0x00b19d39cfc24446
        .quad   0x00e85029cf27d178, 0x00275f5fc310ce5b, 0x00acf3a9fc551a2b, 0x00d2ba6d2d04722e
        .quad   0x00f704d383d42303, 0x000d57b5b5856553, 0x007193f125ef24bf, 0x00877a96454f9cac
        .quad   0x006801aac92e545c, 0x00a8890907cf42d6, 0x00fc2d205f1dbec0, 0x00e8755fa7a8c87a
        .quad   0x009751c4face2bde, 0x0055a7a8fa90ca39, 0x00be092e236bb3a7, 0x00ee5771d2c4da81
        .quad   0x000ed100b8b08d54, 0x0019f711d06cbffa, 0x00111cbc2214af86, 0x0081a5da75fda0ad
        .quad   0x00b56a59bee83706, 0x00e98b6d4fdc75e9, 0x006a20ff59cd7150, 0x00855aefebc29546
        .quad   0x00735b95a4e44649, 0x00a2014fe7bceb58, 0x001c6901bf88457b, 0x00d1215e333fe193
        .quad   0x0097e71206616053, 0x00bcd07ca0495c28, 0x00ca7c8ba40ed4f6, 0x00373e4256e5f51a
        .quad   0x003937cee644b97e, 0x00dc098ea1e73535, 0x00739088a170cd9c, 0x000b72e7178113f8
        .quad   0x003d8790ed334d19, 0x00e1aaf12a9b955e, 0x007e8d844d8daecb, 0x00ca9ba30f3aa5d0
        .quad   0x002462359878d272, 0x00bd2bbd07c9b1cb, 0x00478266a09b0a24, 0x0005a5b61188b5f9
        .quad   0x0041bf6a0b06f43b, 0x0037800bc0263393, 0x00cd8ce6b1467449, 0x002ca26673a5b86a
        .quad   0x00501f1dd367a34f, 0x0061aec05fdab014, 0x00aaa7453655e65d, 0x00e6859063cd1386
        .quad   0x0022e9f9f8ab8935, 0x00a7bc5988295133, 0x009c2185732353ee, 0x00724dfc9fff3101
        .quad   0x00591c836e3949e1, 0x0087f85ddbe41ca0, 0x005fb727dbb1c48c, 0x000cd0e95bf267d2
        .quad   0x00ca9ee542ff1025, 0x00c6dd4dd228e625, 0x00526b0c01b3ea8b, 0x0017276f501f7d17
        .quad   0x00613a36620fe837, 0x00c31492ce5f5d3d, 0x00786fce939255a4, 0x0011e7aa8d8da9d8
        .quad   0x0029ad7d65980e2a, 0x00fc19d891742b3e, 0x0086399e14f22f23, 0x0085621eec612f58
        .quad   0x0093edcd87c72dce, 0x0084b24539ce395d, 0x0027d067cc1f4d2e, 0x0006df42bbc8e1a7
        .quad   0x00faefdbb2b10b7d, 0x001d1916be3bb82d, 0x0022443b7c391a5b, 0x00ef1413303297f2
        .quad   0x00234bcd17050f3d, 0x00dc63ef17a70139, 0x00beb93109e5c740, 0x003dd664e04b49fc
        .quad   0x0069ebe0f7a23db8, 0x0058a3ae60496b24, 0x00e52c5ab6e7895a, 0x00cec7449f2f90c4
        .quad   0x0073740d1fc30c91, 0x00150e5fd97fa5cd, 0x00a4d8db33ccaea4, 0x00e199b5cd313244
        .quad   0x00362c9fa8313547, 0x00966b33e912f1ee, 0x00017a77deda82e7, 0x00d38b8822cbc683
        .quad   0x005e8fd4d1e5dbc0, 0x00e5f93c668025df, 0x00767ea650f31ea3, 0x00bf0c992bd52fe3
        .quad   0x00a4810f9f21147a, 0x00a244d224988667, 0x00aebff8ff8e8552, 0x00413dac10dd7577
        .quad   0x0024e8e7b27ef69e, 0x007b863b619c4797, 0x007e3c8546c7c118, 0x00a71c368453a6bd
        .quad   0x00ae7f0729b30589, 0x00ef518fab57043c, 0x00e14edc86588fee, 0x0098fbd7f9875a08
        .quad   0x00aabcef052a77e0, 0x0084d6c547924486, 0x005040a3ce42b78f, 0x000cac41e2dc2d4e
        .quad   0x0051fcc9ecfe9411, 0x008f056bb846c378, 0x00736e6c85c55883, 0x00196a6735e41b6f
        .quad   0x008a2b34f10987e9, 0x0045972f07295bff, 0x002e36015d74c500, 0x000b70ef6cacfb8e
        .quad   0x00c268dbd61b0fe3, 0x00cb34444a4021c5, 0x00b7ad7f8548043a, 0x0070922ca7988202
        .quad   0x00aaf5f035929439, 0x00958b64e9149f54, 0x009bbf87ef9e89fb, 0x004cfa7bd915a111
        .quad   0x0082ee04ab070656, 0x00c0b47245133bb4, 0x00c23935215de469, 0x00aa43931bc204f8
        .quad   0x00d35c3b971f6898, 0x003d0f0fa62cc4a7, 0x00b9cd2192ccf519, 0x009a2af5ddcd4d6e
        .quad   0x00408bc0e47a506c, 0x00309c885f6985a7, 0x001a28cf4f51d0c9, 0x00f91f6d7e917710
        .quad   0x00630a552e05ff82, 0x00a25782b39b2d4b, 0x00552bd0037dbe8d, 0x005598a2a3fba8b9
        .quad   0x00f8353e07dd61f8, 0x00ea688b03c28de4, 0x002c68cf6a868c45, 0x0002c27f4af38d7f
        .quad   0x00c09d24bbc5afd8, 0x008f7c299fe03577, 0x00996574231f8d63, 0x0087c83fa5e0211c
        .quad   0x003515b0a0400f03, 0x000c9960dfddf899, 0x00af58b77a7171c4, 0x00a08441ffdabc66
        .quad   0x003711d5a983c3a0, 0x00a94f1df68eb2f7, 0x00197e43aa216e12, 0x00f2a774b929c4b2
        .quad   0x0089163de90d6382, 0x00c42c8a06d48886, 0x00c8c931ee5d1366, 0x000ebc2610e39674
        .quad   0x00079ac9b150d4c1, 0x003962e561665014, 0x00a68c8d7eb862bd, 0x0022e2616601733f
        .quad   0x00dac8b92de818fe, 0x0055f6980edf863e, 0x0016090dbf8e81d6, 0x0078698409916108
        .quad   0x00569eb30dceb9e1, 0x00694149afc9ebd0, 0x00ae6441d83a6ef8, 0x00b423ba3ff5da91
        .quad   0x000bb5653c1677f8, 0x000c814940c6b7f8, 0x00120e7e06eb7ea5, 0x006650502b7af857
        .quad   0x001ea64007fb7ee2, 0x0052721aa2e157fe, 0x00b55ff128c1a463, 0x0023b7d5db76fc3b
        .quad   0x00f919d6cab75aff, 0x00ebb413a3ee74c2, 0x00127378a3eae58e, 0x00eab6cd9c0241e7
        .quad   0x002b413637f70482, 0x00e159f7444898d5, 0x009c949fee5acc1e, 0x00402c142ca7d26a
        .quad   0x000a47fe92295c66, 0x006702c2f5c18fc9, 0x00618d0e9efb7d52, 0x003707728a1ab6fe
        .quad   0x001f7b92d756b892, 0x0036e8295d1071a8, 0x0040d925488fef54, 0x00762b90905ca6be
        .quad   0x003aee53e6b61ec7, 0x002973c23365d430, 0x0008605d999176c4, 0x00461b621524549a
        .quad   0x0082ccd3cbb08047, 0x0090614826ec881a, 0x008e7c81ce891e90, 0x0029dce759f6f453
        .quad   0x006b19ccb97e6bd5, 0x00f90e02b8d688b6, 0x00360676d16cdbca, 0x00fcd9bc2d81ebee
        .quad   0x006b7db9b6410ef8, 0x00cbaccff63af4d7, 0x00f84b947d030673, 0x00aa193d8efe2bc4
        .quad   0x006789ad4e1afc24, 0x000b0819d39a2af9, 0x003591e8d61b384b, 0x00d01b1c5dd8118c
        .quad   0x00dd623da420e8d8, 0x003d58bc4af00745, 0x0049c3374ba7671e, 0x0032a81830402294
        .quad   0x006b9860230d7026, 0x00e68f60e682e8f6, 0x00cb7af46fb68136, 0x00bedbc4eb8c1f2e
        .quad   0x00f17778190dc38d, 0x00e18406895a2d7e, 0x000dbbaf1a12cf6b, 0x00335547f90468e7
        .quad   0x00fc8183b48c858f, 0x000a305140879ce0, 0x005fb0df15128015, 0x0082b40ca8f5a265
        .quad   0x004576d61c27ea5f, 0x00b5d2140949da57, 0x00ba509d325ba4d6, 0x00f7de3e9c84c386
        .quad   0x008f428ca051ea96, 0x001203aa08bcf974, 0x006d663b9f465d00, 0x00205b7085c6662b
        .quad   0x009809c10de6822e, 0x0093d269d370b8b4, 0x0091a9e7d924d4eb, 0x000884c40e33a4e6
        .quad   0x003d51fc44f305f4, 0x00098e12996508c7, 0x00bcfd68641a8f7c, 0x00026734ae4a37be
        .quad   0x009581500bf5cd9f, 0x006caa37ae45f3cc, 0x00d540a0a03b4093, 0x0021c9eec8ab6f0e
        .quad   0x00d6c6c49764b644, 0x00d5b82d12053aff, 0x002d8f10b27dcc24, 0x00249c573ae22961
        .quad   0x00dc5ec1c85a8f96, 0x00d33593e8a97692, 0x009caebc91a6e111, 0x0048af7ff818326d
        .quad   0x0086df2f1bf5e0ae, 0x00c62488ea4f19a0, 0x001d2efa86f1a4c2, 0x00ce819491538c03
        .quad   0x00a613776a2c196f, 0x000586eca9451616, 0x00aa550de5829ec0, 0x002ee4d2201b00cc
        .quad   0x00e62c657c8bc320, 0x00e1f6f7166e802f, 0x00a9e2ea7f8ac793, 0x0056330136d292d1
        .quad   0x004eaf1c9e7d1611, 0x009c001afbbc872a, 0x008f687d3031a8da, 0x0028238bc9d974ca
        .quad   0x006ad11f10541dd2, 0x008f12b2db85e2d8, 0x0098ba18189953d0, 0x00411f434c0a2cd4
        .quad   0x000bc7f795ddf53d, 0x00a70219d9f55cac, 0x00c44b498978b8b7, 0x001c0e72a15464e0
        .quad   0x009bc0a0ee89f40c, 0x006149d619649d64, 0x0081b2bf523c2ffe, 0x0038f3a4d0068883
        .quad   0x005a0d20f4ec3a12, 0x00dba7c023c1dffa, 0x00a17163105d098f, 0x00c9505e6f76bb6c
        .quad   0x0088fc2feff9abbf, 0x004f6928629d8aa0, 0x001370b3e4912215, 0x005984b92261e6b7
        .quad   0x00f9d20c602366f4, 0x003d9db268ebea47, 0x000f3debb3d90e6b, 0x00b1555e040a9849
        .quad   0x00baf674730dd6b5, 0x00bbb2f2893921e9, 0x00c7145d53b5c600, 0x0039da04d697c6fe
        .quad   0x00c91027f07cd970, 0x00f9dba97581e7bd, 0x005b7756bb4f3c32, 0x004a58259366f1b4
        .quad   0x00997175eb4053c7, 0x009e3fad8a0bb877, 0x00e7ae12e2e1a127, 0x007b61beef2ab17e
        .quad   0x009804c4b9ad5511, 0x004aacb2bd2e7c7b, 0x0033b6f3536ad21c, 0x005f1e05ab160eda
        .quad   0x001bfb5ede2192ca, 0x00ead07d109be6d6, 0x00ac0077e877f55d, 0x00143ddb5642b9f3
        .quad   0x00c40fcd498998d2, 0x0098b2db94df5ad6, 0x00bbc855a2ec84b0, 0x00d1a33cfe408940
        .quad   0x007c715c2625c29b, 0x003f0d01377dacd4, 0x00b6b3e2774de9c9, 0x009808ef4728a5a6
        .quad   0x00879e9c453e5fea, 0x00ddd3b87ec5b2cd, 0x0053d23f430d7426, 0x00c1d20020f706a6
        .quad   0x008216ab995d788b, 0x00527ace8243665a, 0x001e93e0c7ccd701, 0x00c2697f32644533
        .quad   0x0000c19eb53fb9f4, 0x0014fdf2caa83ebe, 0x000282283a230a16, 0x00bda26d55a904b7
        .quad   0x0008e6eb6f4c87f6, 0x008e4dfee72bc239, 0x005da8b7eafedd58, 0x00ef9e968f92c19b
        .quad   0x00676cc486d8d7f1, 0x00f2dc9e1c1b46b1, 0x0015ec628c174e7e, 0x0033844a3a86c4b9
        .quad   0x00b5adf508460971, 0x00166178461d0bba, 0x00e76f2ca750bc85, 0x001c657e5a392a81
        .quad   0x00503b70ec0ff91e, 0x00ab5799cae207a1, 0x00f83eaf70da537b, 0x008eedd1abf16df3
        .quad   0x00c4aa84e89fb025, 0x005da59e446762a6, 0x0067080f86ea7d5e, 0x0020fb8f2d210c80
        .quad   0x002e77a778eda870, 0x00156c635795df34, 0x000da3f8b59e92f1, 0x002a04f6609c5b35
        .quad   0x004867744e98e2c2, 0x00f74fe1c407e0a2, 0x00c599dc0f1b9d49, 0x00c6540a687ecc65
        .quad   0x006e9a779bcc56e0, 0x003c2dcab27bfd79, 0x00c0bc06de83fae9, 0x00fb01437e6f94e0
        .quad   0x004ea5caa0de7718, 0x00fc74a79e72f30f, 0x00d65a6ed508fe6a, 0x0043f30a6dcebe81
        .quad   0x0074edc71ce51e7f, 0x00eef33bb188b2a9, 0x00a8d7fd97632b23, 0x00be033262033d5d
        .quad   0x0088171d69bd5163, 0x00e045f7195a3246, 0x00d3ff46a71bfcb7, 0x0051dd262db165d5
        .quad   0x006d69f30bad52d2, 0x008b3cf058861b23, 0x0082de9b0529a0b0, 0x008f4b1b161cc3c5
        .quad   0x00ceed1296eb1654, 0x005abbff19f62126, 0x0039f4787af8fdab, 0x00d443bd8d2d3b4e
        .quad   0x00bfd1277723a728, 0x003aa79632b8a455, 0x00a37cacfc1813d3, 0x00e2ba465b094d2f
        .quad   0x000383941dafc6b8, 0x00a2a90f88130469, 0x0040314a50211d64, 0x00352b7e72dc2563
        .quad   0x00c9d037890fe571, 0x00a1fe2a45e17a21, 0x008bf11c2fce0b33, 0x001e487ea36fce08
        .quad   0x00f7d00773ef4301, 0x003f4e329814e500, 0x00968081cdaa9532, 0x0000750fc55d08e9
        .quad   0x00ab4063b6fe69de, 0x00bf3704678717de, 0x006729802d87fffd, 0x000ff0c8ba97cd4a
        .quad   0x00a8970a19c4409c, 0x00a81c68fb149b88, 0x00ed3400c1eed13e, 0x004a70772bb508b6
        .quad   0x00ab5466f63a5960, 0x00effb1cdc7bed9b, 0x00be619d13408eba, 0x005ed4696e15f35d
        .quad   0x0066c3e1f62e412a, 0x0092a03a01bc30d0, 0x004a51f1fc55cfbb, 0x00e99a6205fbc131
        .quad   0x005caf114c583e78, 0x00e9440e312b4d19, 0x0086d431e8e26d5d, 0x001c825b3c9f1fe9
        .quad   0x002c5415445037bd, 0x00af9ec4e21797d3, 0x00392a020c98dccb, 0x0078a80ac1786a70
        .quad   0x009bf242c8f9a192, 0x00d347df7907a478, 0x0025344f06677ebc, 0x000809a32e62be73
        .quad   0x0055626626622cb8, 0x0028bd5b3fb084e4, 0x00c366747374d5b7, 0x0017c5d45b5bf756
        .quad   0x002613f274a85a3b, 0x00cea0162a1ccc12, 0x003f549f56c61066, 0x007d9846000e26fc
        .quad   0x00ce626ae99e2ef0, 0x00de052cbebc5ace, 0x00131f607fa68008, 0x0004d6c8f757ed96
        .quad   0x00d8cd598b3dc066, 0x00cc50fd06f338cb, 0x00d08f1bda832963, 0x00d315c9c238c53e
        .quad   0x0071a63082ba2082, 0x00336c07681dce6a, 0x004474bee07cbed0, 0x009f763804fec941
        .quad   0x001f2b0b08e51fcc, 0x009a864ec74420f9, 0x0094779eab6c3f98, 0x0074b9d3311583be
        .quad   0x003aa6e2ebffc9db, 0x0090f461a2b8ec25, 0x00e4a7687cada0a9, 0x00cab9ea928d03b7
        .quad   0x00038b2aa89bb4cd, 0x007e905b02612b96, 0x0022523a62c00c97, 0x00a1e215b39b622e
        .quad   0x003c1aba4c294594, 0x000efb8deada3dd0, 0x00928d4c555f2dd7, 0x0060390537b8f752
        .quad   0x00ba577174cdc7e6, 0x00cb5eb8500b91c0, 0x00bb4f6f63b408d3, 0x00a349819fcae4be
        .quad   0x00d6b44b217c398b, 0x0084340e187dccb7, 0x004ba6c2174a7286, 0x0019e823b07e20ed
        .quad   0x004bee34dd85d790, 0x005052732f2ffea7, 0x00ba8bef011f0646, 0x00ddf7a21381657a
        .quad   0x007f5aca381e1661, 0x004fb5fc332aea19, 0x005e7af828aa3c5d, 0x00f87c7ee5638213
        .quad   0x000d334556a9350d, 0x006c4fcf1e822929, 0x0024306a4953bf35, 0x00c86d104e5e6300
        .quad   0x00a62c68c9a551c7, 0x00ff78c1ea53df07, 0x00eec7cdc8e9fc2b, 0x000ebef6225db42c
        .quad   0x00e3d325aae7c419, 0x0018018f77e01483, 0x00eea5f7daee8561, 0x006c1abc58a7672c
        .quad   0x0056c65805053be0, 0x00c64d95c7938db9, 0x00c966a9ea0bc6fc, 0x005b81a986c3977d
        .quad   0x00bdc4d7400b77a3, 0x00c6825284954d3b, 0x00056cfe0edd0da1, 0x005ed238ed10cc06
        .quad   0x002e9e118df34173, 0x004c5dee6439c4eb, 0x00cead51845941b0, 0x008376bacdd2d269
        .quad   0x0095a7fea7aed1e5, 0x002fe24985e2ba76, 0x0096df5c20cb4d65, 0x00114cc1e2f814ff
        .quad   0x00a75725c3b74068, 0x00542c94c3c7e80d, 0x003c9c057b95bf48, 0x009af9c17ff5a2ba
        .quad   0x006aee6e0716f0c7, 0x002627e83de55ed3, 0x00c9be221e51f2d5, 0x006bd200d71ed12a
        .quad   0x0090dd6b8bb44971, 0x00f3e28c8c13d652, 0x000ddbb3156de0e4, 0x0099c7039f9fb363
        .quad   0x00469bd0d1f37a7e, 0x00e8c81b59acafe6, 0x0025f72b20896339, 0x00200303b0dcbe7c
        .quad   0x006eb5881ccc217a, 0x001cb4dd99eb3a08, 0x00619f99e8dda0d3, 0x002405d0880dd836
        .quad   0x003df71ca7a4bd8a, 0x00970e7a472f6c84, 0x0014bb3601156d5e, 0x0064ef618ff1a330
        .quad   0x00a766904f2deee5, 0x00c3d9dbc317cea1, 0x003eec37549c99fd, 0x0026f82c91cf265d
        .quad   0x00973752a9fccf39, 0x000ad5b5bfb7b7cf, 0x00a2c28ef91cf264, 0x003b5cab4c69ea9d
        .quad   0x007448be3cf2ca12, 0x0078367d4b7599f7, 0x000cda2da7c68271, 0x00f4d00e4aa187b2
        .quad   0x00dddbbe6c47c11e, 0x003ed43c74e17d44, 0x007585b09e59a9e4, 0x0003c9fb2faf538e
        .quad   0x0019817a1068f7a7, 0x0026ef702fd6cc2d, 0x00ab8fe15029dd2a, 0x00754d2dbe6c912b
        .quad   0x0038868fda99718e, 0x009c215913dc06d8, 0x00f2267ceada647a, 0x000c5960324600ec
        .quad   0x00988454a24a23c1, 0x003d85e5454f85f8, 0x008c37e99ccb89b3, 0x00e8ecaca243c263
        .quad   0x00f803b2c8afc651, 0x00ebe52862240d74, 0x001fbd6084da9540, 0x001b77d6dd88e1ad
        .quad   0x00ffe7eabdaced33, 0x0028fa82ce2d9e60, 0x001c4e3e0076d12b, 0x00b96ed5eee63e89
        .quad   0x003357ba341faabe, 0x00cc3e777740b89a, 0x0020c174d2124c86, 0x00d57e03a2bd6619
        .quad   0x005032ec030055ef, 0x00c38cd9bd068d5d, 0x0061e078258db2a1, 0x009df67fd6cf276b
        .quad   0x00208cfc93c2748e, 0x0017464040db3d31, 0x00f1c200e1f70beb, 0x004a4f8e05730d27
        .quad   0x0038f0322b5ee85f, 0x008e577a44f2f0b5, 0x003f01ce6a23729d, 0x00b822126030c50f
        .quad   0x00aa9b3ae0b68a7d, 0x00e3329cd9ace160, 0x00d322328231168a, 0x007d38c7e8c34cd7
        .quad   0x00917ff1c62e6b5e, 0x0045af94b7d9abc2, 0x00525695e1fe1fce, 0x00841288a8bff1e0
        .quad   0x00a08ef79cc56dca, 0x00e4b14db10d51e4, 0x0073c45c3bd60752, 0x004b92a833483f7a
        .quad   0x006e33061b810430, 0x00f0520d38313ba1, 0x00b6cd0557225694, 0x0035f923fcc99add
        .quad   0x00d92f65a138f3e8, 0x0038dee0fa9e3651, 0x00aaccf5afc6541f, 0x001e39c2877d5d86
        .quad   0x00112d5abc82e4bd, 0x00b4baa039691113, 0x00dded9542033bf2, 0x00209fa994f82fe8
        .quad   0x00677e21dff99aa1, 0x00f259e29ac7295f, 0x00f48cb5c3093e26, 0x003de87e05e493db
        .quad   0x00c73cb86bff5a4b, 0x00fbcf768e6b6782, 0x006d45434c2a0c0e, 0x00d2aa86a281fbff
        .quad   0x00a7751fb399bee3, 0x00497ecd5c6a250c, 0x001252e89e080c36, 0x00323d25be2ab0ca
        .quad   0x000016b121bc2f1e, 0x00bbf7fea66d0991, 0x006e4d5505f7100b, 0x0069383c673696a9
        .quad   0x00210d62464c6634, 0x008f60dd380c7b63, 0x0084f50259b8cb28, 0x00c8afd27c747fac
        .quad   0x0074c4a7f28a6fa5, 0x00375d5f7d0c5c50, 0x005bb5de51ef7a4d, 0x00553a113c58315e
        .quad   0x00dc6baee6fda177, 0x000115b55c6abf76, 0x00094c450b3a85ef, 0x00a6547f3f09eada
        .quad   0x00e59e96b3205351, 0x00bd1b97457f243a, 0x00d3939ba58176a4, 0x001a98f51a3ec7a7
        .quad   0x001d8322e34f70d8, 0x0027211ea5cc7a5c, 0x00de998faa7a1b0b, 0x0005d468f10d2989
        .quad   0x000fba67300349a2, 0x000bd7b0b3fd5d2c, 0x008f18215f7d82ee, 0x00c606302710f405
        .quad   0x00de51614752676d, 0x00a645d9015be4ec, 0x007cb0dd9d2148c5, 0x00204d51d2fb8ae3
        .quad   0x00f6838f2ea0c254, 0x0014a0e697ac67ae, 0x002077d09171e8fe, 0x00f7b64bb6b19967
        .quad   0x007f5cae79ae4792, 0x00d34d365cc9f47c, 0x00965db8e0ce6312, 0x004b31b279c558bb
        .quad   0x00c37c5338cae33c, 0x001118329b35da27, 0x0078d6e51ce90299, 0x00bd6dfffa33c53c
        .quad   0x00637d2f6f9e8763, 0x001e0b8b72216a54, 0x0027e9e1361ba6d7, 0x00a90ac1f4baae81
        .quad   0x0012f8dc8870e2b8, 0x00b1562aeb5c1b2b, 0x00b2777712cd5f20, 0x0039a1aa9905c1df
        .quad   0x00422405966d290e, 0x001f007f9cd05fa7, 0x00bbdc71956c2b44, 0x009800f136a1cff8
        .quad   0x004d5bb52ca676f8, 0x004cd4f9a36f967b, 0x00ad69f8c41d5756, 0x005e88b843b7a54e
        .quad   0x004499a46d641328, 0x00016cb2082812f3, 0x00528e4ebab31b73, 0x009f3c57738c26f9
        .quad   0x00dcafca3c7177d1, 0x002860d0ea3bf3aa, 0x005c9e9bb2b9be28, 0x00be1ac320d25c89
        .quad   0x0035e59b390fc003, 0x00b21fb270f5f948, 0x0018167de26a1a84, 0x0068d184544d66c0
        .quad   0x00a1fd4be8369061, 0x00079dfbb9024a71, 0x00959ba2ab16e747, 0x00b50ef3d57b621e
        .quad   0x005b59f2987ff6bd, 0x0021623b63b538ee, 0x00ca0056a10dae6b, 0x003aa1121a69015d
        .quad   0x00b91a27ed06799e, 0x006ad6f68bfb75b3, 0x00f301db677142e6, 0x00b8d207ff7ff23f
        .quad   0x0050e7d2a8be2b50, 0x009b97e713cc2629, 0x009e43db476aec92, 0x00090def68082e62
        .quad   0x008e317ef4db9d2f, 0x00b10a2199169503, 0x0069e53e39b88a55, 0x008143e56cf5a0e8
        .quad   0x0073754901b29ef7, 0x00db1522f38513c2, 0x009437f76948e37d, 0x0041c4d08a55c5a7
        .quad   0x0099ab8787a37b9a, 0x009907487183fb84, 0x00f2ccb8627a2599, 0x0080d257c231ad1e
        .quad   0x001ab3e357ba0ae3, 0x009fd42b38ea3fb2, 0x00d70b0c9ed14ef9, 0x00e7748df1a22e18
        .quad   0x00d6bb8744092baa, 0x0038154b685d2db2, 0x003e2f7c21a0c24e, 0x00cedce209d4c9cc
        .quad   0x00d99a67c307acfc, 0x00bc864b0714a75e, 0x00a8220651b8f3cd, 0x0092effc65323bf5
        .quad   0x0016cdd4b4f19549, 0x00f404da9337d60b, 0x00bfac92a7b594ca, 0x00f835d9be8b3f20
        .quad   0x00cddcad7812f292, 0x001ff9babf6aa61b, 0x007a3f6164fb7372, 0x00567b29b1cc136a
        .quad   0x00c459706a62d586, 0x00530eaae698318f, 0x009790192704906e, 0x00ad7d267d7e69ee
        .quad   0x000483838aaab912, 0x008a6e3d93b84cff, 0x00ecd22181489c2e, 0x00d4fc1d557c70f5
        .quad   0x00c60bf6001a45f0, 0x00beedd11508f033, 0x0029ed9fd315225e, 0x00e8f1f774fb883d
        .quad   0x00d7567d1892eb2a, 0x0079f7d2d645d89d, 0x0060bc78059394c9, 0x00e680a98039fb00
        .quad   0x0062d0ff49c83527, 0x0008589fa0fa0e81, 0x008759361163e79c, 0x000b4bec96b28444
        .quad   0x003fab99223faf2a, 0x00ad57d3b45706c4, 0x0078b3079350500e, 0x00ec67d86e727a13
        .quad   0x008893fea0a727fe, 0x00b83bdc032e62db, 0x005088387bb542fe, 0x0086b8c0a2a6304d
        .quad   0x003df03bc78382ef, 0x000369e356e9e509, 0x00df12b0ee7bf197, 0x00a1790f8a0d4923
        .quad   0x00c9dbcbe52ddda5, 0x0073055c5cb32526, 0x00ab2fbbd08a2798, 0x0002683179028fab
        .quad   0x005db49d986990ff, 0x000cd29207dc5348, 0x004b576129a758e3, 0x00bec6021eef7673
        .quad   0x0089d3734dcc49b2, 0x007af11771ce5f7b, 0x00efb7ca9fb2cee6, 0x0078e76fc874b723
        .quad   0x0056c289fdec7624, 0x000c7215488e6a4e, 0x0030b0ffba8b5ff2, 0x0065ec88819c4cbc
        .quad   0x00e32b9253feeb05, 0x00e0ac6b5d6890aa, 0x0066188f82b9e7b3, 0x006d4279abc16d03
        .quad   0x00f96897b4731697, 0x0001c52488578696, 0x00b7804c09b7a9cf, 0x009690de3a13830e
        .quad   0x00e8005980ba8daf, 0x002e1e6bbd86a668, 0x00599edc43615cac, 0x00e03a70e55013cd
        .quad   0x009d91f17304680f, 0x008630698cd850ca, 0x00af52765c3ed49c, 0x004b937c1b7d6f89
        .quad   0x0042c046bd2e1dfa, 0x007af7662f203bb1, 0x0096e7f61603fdfe, 0x00fbcad7473e74cc
        .quad   0x008de5cd6f7e9a2c, 0x00d3fc2a96756c63, 0x0064948c5e20e8d5, 0x00c3c614bf6d0f09
        .quad   0x0049b642f88ea97e, 0x00589bb05731a966, 0x00db3b1afce11882, 0x006a929406c5a478
        .quad   0x0042449d3ff57cfb, 0x003c5d645e17f1a3, 0x00ad52159a88ef7a, 0x002b561d25ed0c02
        .quad   0x00925f7541794c7d, 0x003119e297aea03b, 0x00758b28bd9cce35, 0x00a7c32fdaef86c9
        .quad   0x006477dd2f5f65b6, 0x00a5c5a85e605a38, 0x00fcbe8ed1888eb2, 0x008e9794a933f510
        .quad   0x0033e640307f1c38, 0x008b52842709919b, 0x00383d4bbc34bf5f, 0x0039d799857c003c
        .quad   0x00e827f80f971bc2, 0x00b3e7689226b97f, 0x0077789685b54fee, 0x00cf15714194754e
        .quad   0x00188501cac325b6, 0x0034fd58deb1c800, 0x0006b4806acb15b9, 0x00e802476b0c3076
        .quad   0x0047068962b5158d, 0x0089012790ce9ead, 0x007eb2d2643ade86, 0x00f3835d435eb7ca
        .quad   0x00333b7e574edf6e, 0x00df54b1d59ddc37, 0x00bd9d43db840f3b, 0x00b03bcf09f8aeaf
        .quad   0x00bf52e1b38e2e8e, 0x00589a3f04baa34c, 0x0061a670b83b04c1, 0x000380b3a7d3d8ad
        .quad   0x0013b2d40a077fe3, 0x008138cd9053e7c6, 0x00829147f3b0b6c0, 0x00a911a78f8d3fb4
        .quad   0x00131bb66e13d8ab, 0x005ae29e62e3b8f2, 0x001f26202713136f, 0x00e8e782e588f915
        .quad   0x0036ad7a403d2d86, 0x0086c9710800b9cb, 0x00668d34dd59f78f, 0x00828613f15ec47e
        .quad   0x00125e18b0eb14d8, 0x00ce7e5c589f71d1, 0x00e44fd30bcf3e13, 0x00958c8b84dbf9af
        .quad   0x000474d8fd78069f, 0x00d1859f470e168b, 0x003b28f7e023f235, 0x00a233232573d1cb
        .quad   0x000d5f9008b3dca6, 0x00f00712d17eaed2, 0x003960aef5100771, 0x004378bdc84c932c
        .quad   0x00c140a426900f73, 0x00a043031fb2cf03, 0x0033f715cbfea808, 0x00878be69cabdd5f
        .quad   0x0089ebff780dc9a7, 0x00df225ac2757590, 0x00934839bf53fa84, 0x0023eedda00c1d95
        .quad   0x006600d4e6844c7c, 0x00eda75de1cfa414, 0x00e583d6da6f7526, 0x00a140e65f9325f0
        .quad   0x0013e096e39bf2df, 0x00050a0c45a77fdc, 0x00c675c6f41502a6, 0x00e7914444baf967
        .quad   0x005ead06efcc03cf, 0x0056d1ba8fefc170, 0x00abc3dadbcab87c, 0x00312b19ba49f039
        .quad   0x000b92ad26134ce8, 0x007e6d4b6b658a4c, 0x004bbfdf5a1cb545, 0x0004ed27c7598cf2
        .quad   0x006d20c65717416c, 0x00607e9d1a4ddf44, 0x00cf352b592fe841, 0x00079bdac9482b94
        .quad   0x00761897b4f88666, 0x007b5204fd5d22eb, 0x00ae887d5ce70d56, 0x0023d602ef16e180
        .quad   0x00687cbad9d3909f, 0x00e3f73ac95e7f22, 0x005c60778d96d6b2, 0x00c8453c41d276aa
        .quad   0x00db092526f49596, 0x0082f948042a2620, 0x00b99816b8ca7ca0, 0x007443f69c0554e3
        .quad   0x00c1c3d32debb301, 0x006a6e3da1839a67, 0x00c7765dd5723c64, 0x0006669648d1a8d3
        .quad   0x0069334e4fa2d22d, 0x00e166efdb781c9a, 0x008e981cbc4bbcbd, 0x005153d1fe9c0f12
        .quad   0x002ecf21af3ec1b7, 0x00b6d88d772e7058, 0x00c47ae2e7771b30, 0x00fb3ba62497a269
        .quad   0x00983a60a9421844, 0x00176e9711ef515d, 0x0079f71c96850d28, 0x00e5066d4255b3b1
        .quad   0x004d88636744e400, 0x00d32dcc3da31401, 0x00430f7c90f79fc8, 0x00b4b41d01cf9af2
        .quad   0x00cc1d99841fcbd0, 0x0091bc8eeced7eef, 0x00764984e9aa006e, 0x00127a7ae5f160cd
        .quad   0x0019a9f012cf3bf6, 0x00a148f0c6dd201b, 0x00d04870ba858c10, 0x009bf9621fa1bb10
        .quad   0x0078324f7ea101b1, 0x00558b9988c93f79, 0x0077cd29bff248a6, 0x00822b14ea57c80c
        .quad   0x00a167911bf51519, 0x00ba303f4f6465f6, 0x003cffad57396ff9, 0x00859744510f3ba4
        .quad   0x0021e9f5625a9cfc, 0x0017b1881ba63022, 0x0057eb0ea2445049, 0x00ade8d2e0109339
        .quad   0x0097e17a2adf606f, 0x00b0994967e28325, 0x003701bedbecf402, 0x00da03a6f94f22a8
        .quad   0x00cc58ef78c67baa, 0x006cae5ca0f24297, 0x002c1fd99978eb9d, 0x0061610c91ee2e92
        .quad   0x00a352bba4139014, 0x00f232692f8520cd, 0x00a5f807e0437bc2, 0x002c9a4c0da96b00
        .quad   0x00dcb2857a39d2a0, 0x0075dff85aa09f94, 0x00d2f17057695f4b, 0x007f03720bc9be71
        .quad   0x0042001b2404edb8, 0x00a2380169638c32, 0x004033260639ed79, 0x004022ec8977154d
        .quad   0x00e551e5e73df63e, 0x0035cc31a8a23e02, 0x0043a9cf0983013e, 0x002ba05d568ef07a
        .quad   0x001bdf2bb94037b3, 0x00d8e4f12288b520, 0x002cd8b973bb1294, 0x00b76543b47d872b
        .quad   0x00960e5be6f72de9, 0x00be08e776eabd5d, 0x00dfb0180603fc9a, 0x0011699e3bbb786c
        .quad   0x00e6c1b5a297303a, 0x00c96b0f9da365ac, 0x000ef40bec268be2, 0x00b09a44648a2927
        .quad   0x00e5dc34130e8f6b, 0x00c34ea16517da2d, 0x00572ae2d33f38b6, 0x00cbd46184ff14d7
        .quad   0x00fb0dda8c72cecd, 0x00ee4e3f93cd992f, 0x00f9cc0d1da6ea4e, 0x0098d9685dc9aaaf
        .quad   0x00c53ce591bc52de, 0x005a56f26d4fd7b5, 0x001a40a8889509c5, 0x0029fd51e24ed2d5
        .quad   0x00ee7c6f8441491b, 0x00ff2b54141853a8, 0x0029f18421f18b55, 0x00f6addc1fdae10b
        .quad   0x00b608c5bdb1abe5, 0x00c545614def6dbf, 0x004dc61b6e7a222a, 0x00bf836abe4ae200
        .quad   0x0043addd1e38a11a, 0x00ecf815c0f48fbe, 0x00b2c84066cf613e, 0x008611524abae4a1
        .quad   0x003bf1edcd5e47b9, 0x007c5f3ad3041e23, 0x008020ab7c64f60f, 0x00c7f693af6be36d
        .quad   0x0035b82857ce9e6b, 0x0060485774864e2a, 0x00b46de4a4fbfc73, 0x00c34ba7f17fa06a
        .quad   0x00177a31442d07f6, 0x00aba32939524186, 0x00e94fb0bf5f136d, 0x00193feda9d85b1f
        .quad   0x00972386c967ffdc, 0x00b8a2f4b79b0547, 0x00b7e04ffeeb3c1c, 0x00623a9076a57c58
        .quad   0x00a04683ac833256, 0x0038f172cb996b3a, 0x00b96cfea5f9f30c, 0x0031c62184464cc3
        .quad   0x0045c726bd2c62f6, 0x00c3c8e7b5f2398f, 0x000a569c3dad0f76, 0x00e195402611485b
        .quad   0x00b365de517eaf50, 0x007b666d29fb50f8, 0x00b2ad67c9e12481, 0x00704fc0bad75384
        .quad   0x00812f4af0c0f921, 0x002d31c8ac63f589, 0x00fe421931bdf30b, 0x00459542708c5e2d
        .quad   0x00b1a15333c49eae, 0x00313bef36eb213c, 0x007de19bbe34ff2b, 0x00d9f9d405b56c85
        .quad   0x0096a21108871dfb, 0x00f84b1bbd21c519, 0x0005abcce3ddbfbc, 0x005e29989fe58989
        .quad   0x00c8362452980a54, 0x0087527e87f04db0, 0x005a7528486bc56a, 0x00230d4d7ec27a39
        .quad   0x00cdf510739d4e32, 0x00ac7151e80a78ff, 0x005df96984ffdb39, 0x0059b167901fb775
        .quad   0x00f0d3640fe2bd90, 0x00b13f46b8febc31, 0x00138b8931b5fcd1, 0x0015ca6be950141a
        .quad   0x0091471f734f463e, 0x0055341e68ff5ee3, 0x001d0119b0a976d8, 0x008871324fec5e69
        .quad   0x00f20e89aa9e4dbf, 0x00067f54aa3f3b13, 0x00233a3f0e929ea6, 0x008b9d5be068a943
        .quad   0x008d05fa5f15eaeb, 0x00fa764fbe604231, 0x001521206ec9a6c1, 0x002958687b1abb44
        .quad   0x00f2ea832a8f4e3a, 0x00ecfbedae2d7368, 0x0022f35263f14b6e, 0x00718137ea9c07c3
        .quad   0x00c2cf962afe3452, 0x00cb6a1dfca08941, 0x001a0413f3eeecca, 0x00148eb5d8dde0a3
        .quad   0x00890a06078d3668, 0x004f64492d393fc2, 0x0041b07c26eb9609, 0x00813addb4799c47
        .quad   0x0014905572ff5747, 0x004b2ceab096c980, 0x00be27d46d5b349d, 0x003633a7fa4131bd
        .quad   0x003de9df261e346c, 0x0074ca8f06fb0ccb, 0x001a888450a6556b, 0x00aaaddef2c49ed5
        .quad   0x00ec81c71e643d5b, 0x007328558ac541e2, 0x004b751f70b997aa, 0x002f793bba3e54b9
        .quad   0x00e5489e992c00b6, 0x00762d70772f69c7, 0x004d333b37581e05, 0x00f0c0f56bb4c9ff
        .quad   0x0043abe19ac88e7d, 0x004267f4139168ba, 0x002db2fcad8bc122, 0x002c75273b5eacb5
        .quad   0x00c05eafdf542ac7, 0x00999e0a2ada994c, 0x007d348a025bbc03, 0x002802f7f4b41519
        .quad   0x009505aed87895c3, 0x00f6aeef18523141, 0x00a3353bfd0bd979, 0x00b66706e42d950a
        .quad   0x003f5cb43d291095, 0x0055394f3564076c, 0x00c418e710161e83, 0x00903541308fa970
        .quad   0x002a0cb3cbf286fe, 0x009f48cbf68bebce, 0x00031860cb7ed75a, 0x00bcc65a68cae148
        .quad   0x0056af1082b61ffb, 0x004ac4faa2fd15da, 0x0075121abfe79fa9, 0x00892321493e39ef
        .quad   0x009a16e1cdaacc60, 0x009b791829569f98, 0x007ff417113d9421, 0x001a1f0c28505d21
        .quad   0x0001b37d55c5707f, 0x002fad0ef87366a8, 0x00a31091e9fe6c77, 0x00a04dd03d11f43b
        .quad   0x00ad0b8f7ea0e542, 0x0065b44a0fd9aa19, 0x0044822b3a689677, 0x0053d26d1e161cc1
        .quad   0x002c8af5696e524b, 0x0082c959b8305f18, 0x0007ab538b8b3c57, 0x00c8a364a5556f27
        .quad   0x00bde8415f89459b, 0x00f8890d1329e955, 0x00bceb5cf97fca07, 0x00e9fc4b471b35e5
        .quad   0x007d0196bfb475fe, 0x006d9d1ca4267648, 0x00872e1c03bc69c8, 0x0093f1dc4d245a27
        .quad   0x00b7a0bc37c71f6b, 0x0069000b5c9d4595, 0x006eaf219452676e, 0x00e3473ef2d43458
        .quad   0x0082655a732ae964, 0x001e236d3deabd98, 0x00315518d0abc509, 0x0029b43262fa06d4
        .quad   0x0080926734974542, 0x005c87fb03d2a938, 0x00b355a3de2c7dd8, 0x007034bbd6c146b2
        .quad   0x00a2f429cb588e25, 0x00c55f7130e4d7fd, 0x00ea72d15e152897, 0x00c4f1ed577fffc7
        .quad   0x005170b3de39f5e3, 0x0020dc144a641303, 0x00602b3bc597ccc6, 0x007d1ddf903a7e7a
        .quad   0x00a12c151a16c37e, 0x00e0b6f35933a1f1, 0x00b9d63eeae3399a, 0x0028c2add6e501e9
        .quad   0x004b34bd5428afcb, 0x00ed1f3d58321ae8, 0x00dcfb78891f604c, 0x00385bb76aeb3ee9
        .quad   0x006a9b3cf7dd4e78, 0x00b9bc90d39f5b34, 0x00586415c5a8d235, 0x00b063fcf70ec629
        .quad   0x003023ddc6527d68, 0x00211afdd744b620, 0x00a371bd23537a3e, 0x00d2ea193bace945
        .quad   0x0026b37845a138e9, 0x00cfe22a24dcb0fc, 0x00bd4e915a5ed9e5, 0x002252476cbfe455
        .quad   0x00b66d31ce0dd2dc, 0x00b09fd75a3802e9, 0x008b21fbf440c05e, 0x00cc6b4351bdf93e
        .quad   0x0052597ca0e72d20, 0x00e415d95410d059, 0x007bd986a30d329d, 0x00f9809bc9dfb238
        .quad   0x000c67de5f0e7992, 0x00ff8a62b4b3135b, 0x004bf695489aa300, 0x00ba0d4aacadcf46
        .quad   0x00186ed7b4253ca3, 0x002bc891935b32c1, 0x003dad74ae6eacf9, 0x005cf8f531570a15
        .quad   0x0060609ef3e20de5, 0x00ded69b2b68db80, 0x008222226769ee19, 0x004e5ae00aea05b8
        .quad   0x0068620c7852186c, 0x00d926ed6f696740, 0x003d74541307e724, 0x0016125d32925fb0
        .quad   0x003c7a15275d16be, 0x0092daa1906350cf, 0x00ec40ba7c8de855, 0x003ee17356cc94ad
        .quad   0x00033a8ac328545a, 0x008f397cc2c4b8b5, 0x009801c6c81810a4, 0x00f967324f9986ad
        .quad   0x00f81f7b62a2d402, 0x00e21dcf6f8e3d68, 0x00ca481cb6e922b2, 0x0070e9fc2b1c9106
        .quad   0x00576f9b62026477, 0x00aeb96f890a9cc0, 0x005e3452876e8c38, 0x000ef16c9442713b
        .quad   0x0010ac9333171766, 0x00281162b5174f4c, 0x0079b2c4b92caa8c, 0x006334c11195267c
        .quad   0x00d7de67f84890e2, 0x00897d39f74f85dd, 0x00f23458458fe7cc, 0x0081380b4345f15b
        .quad   0x001ff653e6b2eb09, 0x005aaca2bfb3cb71, 0x00ba6454b7076afa, 0x005c27aa04fb5726
        .quad   0x00089ef6c4175682, 0x0020883d5b399fe2, 0x002d7b72cfd83d05, 0x00b2dbb01a306355
        .quad   0x0056a27864c18ac6, 0x00e2d372370a6161, 0x005714079d2d3dcb, 0x00256497c47f9deb
        .quad   0x00fe18b1dd24ff78, 0x006e3a7371cb2850, 0x00ceb68c826af92b, 0x00fdfaac28470af6
        .quad   0x0065baf28be735f1, 0x002f9c56b2fa1bb9, 0x008817c062628406, 0x00d541a1aee2d5a3
        .quad   0x005dd981976e717a, 0x006db5b6c6dd6c31, 0x00176e6d82a0d0b4, 0x00189696712037f2
        .quad   0x00a624e056128108, 0x00b0ce8ee07498c3, 0x00e5a54ac79c329d, 0x00e7f10ab3f1e4d1
        .quad   0x00d64889e0500793, 0x001b97f3504249d1, 0x00d15961a3eab225, 0x00f3b161aab43dfa
        .quad   0x001eac16b31297b2, 0x00feec8a4365ad68, 0x002e7d47b32347a4, 0x0007c5cc66af32d4
        .quad   0x005bb11c6450710a, 0x00fd1aff313494c6, 0x00d5665ded69c7d2, 0x00c990755284dcbb
        .quad   0x002d2a12e18b9c88, 0x00ca01acff7d146c, 0x00080403666e882e, 0x00cdd657b66e1348
        .quad   0x00f41027090e55a0, 0x007dde98f920c4b4, 0x0035baab72620fc2, 0x00f959199687e1e1
        .quad   0x006fed367e575741, 0x00c80ddc7fe733f7, 0x0082c812e5713923, 0x007bb59de487f884
        .quad   0x00fe1785f8752bc8, 0x0098fb8c711610d2, 0x003a0f63658fee04, 0x001dbb4827efb5e0
        .quad   0x0073b26d8d3660d0, 0x00a2b091083ef37f, 0x0065bd5754731c29, 0x007ad8b041aa1ca0
        .quad   0x006438707562fa7c, 0x00fb39f4710e6d5b, 0x0074b386494c60b2, 0x006f7941bc04026b
        .quad   0x00b10e9e6ab85cb4, 0x009970c84c230ce6, 0x00ad73a60ccb433b, 0x00c5f21e0e949ad8
        .quad   0x00c632a992365281, 0x005b8d82b027f0f0, 0x003514b08667cef2, 0x00d8d7dfab3b899f
        .quad   0x00a12536f1069d99, 0x006b8b2d44dbb996, 0x0043cc0521d3073e, 0x00a5028fbf45fcd9
        .quad   0x00744face411c986, 0x00f81c63cadd16ad, 0x00da6ae132e2c554, 0x0000eb7800d95bb3
        .quad   0x004b1c2c994a51b6, 0x00c91a9ed93c3d93, 0x00e9dfc5da22216b, 0x003527619a50bc0d
        .quad   0x0079ce1d905f9bc7, 0x00cfaecba7cfef2d, 0x007cbc44061b668d, 0x00620b05f25c4af7
        .quad   0x00184cd0a78c829d, 0x0072af97245a1fc1, 0x00b78ad26d1c79fe, 0x003693a1f2192cf6
        .quad   0x009e9e2ab5314587, 0x00bbdd8c0841013c, 0x004a68d0b607cc8e, 0x00d2890c4dd85c46
        .quad   0x0007c90ca00cf87e, 0x004e245828e32440, 0x00dd51b2280c1a95, 0x0028afcfc334aa4b
        .quad   0x00c58288df39c2c4, 0x00334df451f635f6, 0x00f88ed9473436a9, 0x00bd1897372e81bd
        .quad   0x00fcfcc4c57f2c7c, 0x00d0ec315f7683fc, 0x00dd7e70395f309f, 0x00c84a4643d1a184
        .quad   0x008d37ba2b730450, 0x00f941c2ec08df27, 0x00973318a48b9ba1, 0x00ae98ce0b34404c
        .quad   0x00956da679c1c177, 0x00067ece44c6c729, 0x00c63f6740de340d, 0x006827d35ca1f946
        .quad   0x009139c4694e30a3, 0x00828ed0f445d7b8, 0x008564e42e12cdd3, 0x00dab6f8317156bc
        .quad   0x00d1f78ae39e55f1, 0x00d9dffc5ca170d3, 0x00d3c971b6bf2016, 0x00cc6ab27186bc34
        .quad   0x005dddb9e009c42c, 0x00331747bfb07d01, 0x0078aea9f9932549, 0x00a06ceb17506b20
        .quad   0x00520343c572a062, 0x00a32bc8082f6bfa, 0x00f1891d83ee9e3b, 0x00f4b3bd7f720bc2
        .quad   0x00853eec632cfa2b, 0x00d55f5bbc5fcd5c, 0x0056123da0041dd1, 0x00fbf69867a281a7
        .quad   0x00c085bd80e91ac5, 0x00e00ce190ce4f0e, 0x008725616bed0f0b, 0x004289818304ae57
        .quad   0x0067d8304e5e294f, 0x000dc1b4048f9c04, 0x008d2f459e29f481, 0x00cf77f86e863d89
        .quad   0x000b6f540ce90d1a, 0x00dc72058d87d468, 0x009157dd325b3856, 0x00884b31c46fbd0a
        .quad   0x00c3b149fae489bb, 0x00012c56a5964b3b, 0x001e54b72ae461e3, 0x00992d7286a10bbd
        .quad   0x00d9906453d7ebd7, 0x0037cf8ec2d58cc0, 0x00a9834e9432d87e, 0x004248b55c050e52
        .quad   0x00a56016aca8534a, 0x00fe542f7c2cff43, 0x004326a3167f7a5b, 0x0048acce1b635bb3
        .quad   0x00db22212509dd3a, 0x00f856741509cb46, 0x00a365729aea4a34, 0x00d0959ff70c008a
        .quad   0x0003a6009c6ec3d0, 0x00e090fa1238e669, 0x005196b76028d600, 0x00bb660b02ee8655
        .quad   0x00db83bf4855e959, 0x00a0716d71aa029b, 0x00629fdd34504a4c, 0x0039df0dd2f75c3b
        .quad   0x00b9b378acd93d38, 0x0034ccfd5a505c1e, 0x001802c9bf9f28df, 0x00f7a94be8a4c99d
        .quad   0x003082a2de155745, 0x00d339793606490b, 0x00aada9d9853201a, 0x005d6fe726c9e290
        .quad   0x00f7555fe0a7e54e, 0x00633b24d91a468f, 0x00f67903aa6af4a8, 0x008ca9bdef0637a0
        .quad   0x00402c8d033835a8, 0x00a653b2adc32fde, 0x009dbeb2b933f7b4, 0x00f06524ef6de857
        .quad   0x00ab87a4b478fb4e, 0x00d227876a1573c0, 0x00199631f1c9ec64, 0x003df024b15a365d
        .quad   0x00bbcab4b10f78a4, 0x0056a5e7ae0070db, 0x004a8fa4ed370a46, 0x00486ab35e62c370
        .quad   0x009de7add45538ae, 0x00029163775b5814, 0x00393b04cdd64f1f, 0x0055831cb2780486
        .quad   0x00bf365a4d71514e, 0x0016f252c86d0003, 0x001642a5753dd877, 0x00a26d0bcbf988be
        .quad   0x00a34ef2977ae5e6, 0x00427b7d2055cf95, 0x00640e0a3d06ee34, 0x009d9a471a44e042
        .quad   0x008ff53a3bc28fea, 0x00829d87464e75d2, 0x006bf58bbb60fea2, 0x006484bab279e534
        .quad   0x00452dae5eb71b38, 0x0093edb49ceb8444, 0x0029a5f85582e464, 0x0042dab57d3d8489
        .quad   0x00518020b735bd3c, 0x00b9164943fc6ebc, 0x0048c47df7d49e7d, 0x0053bf671ade422f
        .quad   0x001e1ed60b35f381, 0x0041986bdb68259f, 0x00e19f304eb3b9db, 0x00acd0726e9d268b
        .quad   0x00add181bf8dd9d0, 0x00e35dccc7ebd1be, 0x0014b110138adab8, 0x001c0b37b15bf8a6
        .quad   0x00c14c8e30237be3, 0x001e7dc09fece5e5, 0x00b327fd00a91743, 0x00ea2fa2c0bc0db2
        .quad   0x00e5eeac8622bf78, 0x00e37e1a5e0ca596, 0x0049b2fe50a871b6, 0x002fca3460d13086
        .quad   0x008c9aab3df42949, 0x00e0b021d31ea653, 0x008def296472439b, 0x005e2721b8d62fff
        .quad   0x006363c9159ed959, 0x00573e06cbab1bb9, 0x00bdd3bdc023c12d, 0x00a0f83a498163da
        .quad   0x00c74c9aa8d798bf, 0x000aff27b9eabfe3, 0x00874ebdabc434bd, 0x003d524727b83438
        .quad   0x00164c013d04d462, 0x0084bd15c054f726, 0x004c1144d67b3871, 0x007e3ebe41fd74f5
        .quad   0x004d82d383d571c4, 0x0027ff0083a76fa6, 0x005ec43623f47fc4, 0x00b22378b611fa06
        .quad   0x008a4bb6a420407b, 0x0081c9d57f658c5a, 0x00006dd7b1f08b6e, 0x00523e54689bcefc
        .quad   0x006afa6ca717d2f3, 0x0041e59f4260862e, 0x005479ddc56dc4a2, 0x00c4ab48b0f2022f
        .quad   0x00f27b00232eaf53, 0x00bf6edc5f4ec374, 0x0075bb815df2d712, 0x009822592fbf9888
        .quad   0x00145aa4c2774590, 0x00e93c2c902501a2, 0x0024e12e7b9a36db, 0x006c111990a6d691
        .quad   0x00756c0de279af4d, 0x008c54638b757322, 0x00bd63ceb1948786, 0x000557c1c010aeec
        .quad   0x00429f72c11d5d1d, 0x0083db8cea1c2c89, 0x00f43ad214e030f4, 0x00caa96e68000029
        .quad   0x00e2a0da76e07a3a, 0x0008e8f4f6317280, 0x004e022bcebaf6e9, 0x005aeeaa8b2c71ad
        .quad   0x00cb24f67191abbb, 0x005dbe3c7f6bcc15, 0x0012b2d7d00a230c, 0x000acc5948217309
        .quad   0x00abb16cf112b688, 0x00dc94119b41355e, 0x007d899f37670e5a, 0x00d8e2ff50aef133
        .quad   0x0032c683370de90a, 0x003db2a4a04d389d, 0x00ae962dafadb608, 0x00c0bd3d2eac8875
        .quad   0x0031d402fe09bb90, 0x00909111169fcd6e, 0x005a63631190ce54, 0x0070262f929c4d8a
        .quad   0x003e87719814b6ab, 0x00d54e0082eef3a7, 0x00457715ffbe279f, 0x00872ac109d18970
        .quad   0x006a3af200b8157e, 0x00637134588f5a5d, 0x007f7195fff076f9, 0x000066db3057261f
        .quad   0x0079300612fee071, 0x00fd0cf9b1737037, 0x00ceb75ccbddef63, 0x00a19814cf6000c4
        .quad   0x00882a804cd7361c, 0x00d6033d7ddc757d, 0x0043f2ea24391ec5, 0x00c060b051109b1b
        .quad   0x00301eb65da2c564, 0x00de5fcbe5da5eee, 0x00176c23df8782a6, 0x00c1228d99c64260
        .quad   0x006019ac62bcaca7, 0x0081b2cd0b94b00c, 0x00ab20c675aa9735, 0x00f265b4bf048366
        .quad   0x00a09141b966b117, 0x0022fb0958119693, 0x001f8117bc128340, 0x00cc413ff1a2239e
        .quad   0x001394fb9ade98d3, 0x005d6e28bc9a3e69, 0x00f7411b6f7fb1d2, 0x002509377910d824
        .quad   0x00455306f26f0a57, 0x004e6269909fdefc, 0x004cd03b7c695849, 0x00361f5561d3881d
        .quad   0x00059f708b2552fb, 0x00df024b340e6f5c, 0x009f127d2686b79d, 0x00fcbf3d2272127b
        .quad   0x0091fc03cc8ba60a, 0x001294e418492db6, 0x00f595f4d1acc88b, 0x0081ce1e2b204011
        .quad   0x004d241ee61a59f8, 0x007e753963a4fd56, 0x0032eb8f148e76bc, 0x005d8f715e519fa4
        .quad   0x00ee077a67e78fbd, 0x00ec10151faec2c9, 0x0024bdaa1f3a41e6, 0x00412679abd32ed3
        .quad   0x00764caec636ba27, 0x001b0d1dd460a560, 0x00e9af4e15c911d2, 0x006000e1a4d90cc1
        .quad   0x00cb8563a60da9e8, 0x00c72c567e4e4bf8, 0x00f779a3510b636c, 0x0019b4c45130bbdf
        .quad   0x00ff9ea937d1b849, 0x0041994b21d026f7, 0x00b1de89442953cd, 0x004a5ec63c005dd0
        .quad   0x0094b4a2c84cd7fd, 0x0081b0a2f4e1c1aa, 0x003bb4e0dbd11741, 0x005736705cb096ab
        .quad   0x004585c7e8edba83, 0x000f4a94a66311b8, 0x00af8e4b39234494, 0x00c0ee9b223fe897
        .quad   0x00f882d377cc8cd7, 0x003cd26a11dca9d4, 0x006ff64c475434e5, 0x00eefe0d9797a626
        .quad   0x00f07cd7d0b982d8, 0x00a2a8bf978d3ec8, 0x0079bfe77d4d5feb, 0x0078e638521724cd
        .quad   0x00c0d211fe194005, 0x00755cf26a5bf46f, 0x007a8517c4015e2b, 0x002c67baa81e2de5
        .quad   0x0083c22bf2777df6, 0x004a1166cd329dfd, 0x005c58a8c5eda3c0, 0x0001f76dac45e1b0
        .quad   0x0003f8d9cb5d7771, 0x008b461d888810a7, 0x00514a1d43d429a2, 0x00f09550093b52cd
        .quad   0x0078dcff62121888, 0x001a84ff6a5a6dc2, 0x00e1a449b34d9fe0, 0x00c39606d98cc3e9
        .quad   0x00517159d6357a6b, 0x0005a1437297500d, 0x00e42020bd99733b, 0x00d0bf93edbe1b7b
        .quad   0x00cda6478d426206, 0x002cb979e9a6d34f, 0x00c251ef39c8b527, 0x008010626ddcaa78
        .quad   0x00c9189d0c27c4e0, 0x0031cd2f4a788f8a, 0x00d315fa08f24cb0, 0x00dea3bb7da363ae
        .quad   0x0036411ec8451276, 0x00fe20f01112bf9b, 0x00e03c3766fca828, 0x001cdc195f770e67
        .quad   0x0096b384f2e5597f, 0x00485ad898fa60fd, 0x006137593cdaca15, 0x00d89e699e4fdadb
        .quad   0x00ce964d5f2c3664, 0x00bdad4021993ac3, 0x00656630404723a2, 0x000c4d2e2893b8e2
        .quad   0x00e103e5190c41d6, 0x00a516a504ea6aaa, 0x0085bb9d604089a8, 0x00aa764e3126b218
        .quad   0x00f4da76fb9821ea, 0x00b63317139adff7, 0x00f5a1f67f6a6600, 0x00a78e26aa4f1ab7
        .quad   0x00e77ab37d6d4f3c, 0x00222aaa0bb7c3f4, 0x002626d0f94dc56a, 0x008854beb4fb8f68
        .quad   0x00275224a33412af, 0x0027fb7f22f1e91f, 0x002573293c2adb75, 0x000a95785aaeed31
        .quad   0x00f2ca97b9e9df91, 0x00dd83e26c41b1a4, 0x007cbba993f8a801, 0x00c3b07b1696bc08
        .quad   0x00a97cc8d8928462, 0x003f32e6aef66970, 0x00cdf19a05155a9b, 0x0087049f6a80ef25
        .quad   0x0038f96344504a05, 0x005b4294d073d7ab, 0x0071997a6176ff57, 0x003a690831fddf8c
        .quad   0x00d4dd32e99398d3, 0x00918fa7e263c72a, 0x00252f1f5d4f3bfe, 0x001474b260c9b8a4
        .quad   0x0019724f8d0a21c0, 0x004959c43f595bd4, 0x00b278c1bad9a3cf, 0x004503a24239615c
        .quad   0x001f5616d86e4438, 0x001685afa3150b7b, 0x009cdbd134afcfdc, 0x004e990fe78ba81e
        .quad   0x008cdb6c01cf6204, 0x007e4003efce11bb, 0x00d56b27bf787e1d, 0x0037596c8771f84e
        .quad   0x00dbe3cb8488b136, 0x001baa78cd1bd918, 0x0071e2ab943717b6, 0x00a1d6cd6e8c87e6
        .quad   0x00d5fce8c088cec7, 0x00e6ee8ca7ea35cb, 0x00e3e74fceb0a3db, 0x00eb3a986203dc29
        .quad   0x007b95314bed0510, 0x0060aee82cafb82e, 0x008573e30187817d, 0x00049d6cd15fd9b5
        .quad   0x00ed213c1bba5357, 0x00affe76760c30ec, 0x001eef15508a8c50, 0x00ca6cb0e96844c8
        .quad   0x007599b0e22e924e, 0x006944a378ec247d, 0x0080903e120285ba, 0x000f58096e81de96
        .quad   0x0097f95be054a947, 0x0069cdb4f2beba7e, 0x00bcc3ab34a0fd86, 0x00928a7d92bd25c8
        .quad   0x00bf89dd3c6361c0, 0x00911b0e16e73828, 0x005f296b8089657d, 0x00f989dfa6d3b443
        .quad   0x006f426b634fa042, 0x00b6b175045ac7a8, 0x00404908a08f4c59, 0x00e291397c0d007c
        .quad   0x000eb0f3c9d08840, 0x0005b0bc56513b59, 0x002e4d4d9318e3b0, 0x00573ed6bf816cbb
        .quad   0x00c80f78d18aedbb, 0x00d4dc699d3893fa, 0x00970fdd2e824aed, 0x0046366767e7dcb9
        .quad   0x0050663439a867ee, 0x008c3dd26e0c1d65, 0x009068e66d85e60e, 0x00a23f3ff03b2dc9
        .quad   0x00b70f6f00db491f, 0x005e7cd4f251b317, 0x000d89f47da1d2ed, 0x00bab0b221153c8a
        .quad   0x0094f97e6badc274, 0x0002dc62ef371dcd, 0x00dd8d6013c45a63, 0x006e6e9d48ec1b24
        .quad   0x00c72eab4d635719, 0x00809907813e1310, 0x0091e5903704ceae, 0x006f17f07f4e98fb
        .quad   0x002df397399a4135, 0x008941ea6592a426, 0x007f1febf22aecf1, 0x00a84406ec5bc141
        .quad   0x00a0c091f66a0922, 0x00cc74a5b6245fad, 0x00350163a4f4de8a, 0x00161ccf8171b008
        .quad   0x0012e9fe87334db3, 0x0010b824f7268b65, 0x00fdb80caef571bf, 0x0080fe4688b49bdb
        .quad   0x004a4b6673b3e5f9, 0x0014d96cec45bcb9, 0x000f68af044fcde2, 0x0029e12ef17ed764
        .quad   0x00164625a060ca6b, 0x00f88fdff69366a0, 0x00ba62eca3974ca0, 0x0018f9911ebc578d
        .quad   0x00b8c81a68e08d5a, 0x009b52909b2066b9, 0x00cd3d059cfe4d8f, 0x008ab48808490609
        .quad   0x009b7cb04dc0b3fa, 0x00fc73b04c2de3d7, 0x001ab9c5d89ca3a2, 0x008fa2ef7da2373b
        .quad   0x00f8f7904ee94fd4, 0x007ecfe25cae18a0, 0x00b6a4d9658ecb22, 0x00795595037d75ce
        .quad   0x003ebf1464c87edb, 0x00150045254f40af, 0x00331de53081925a, 0x00d5047ca679b3b8
        .quad   0x00db56aeb04c3d06, 0x00514b04166c2698, 0x001cff6b37e28bcb, 0x001bc9599b5cd13b
        .quad   0x00bf327d3bc09ea7, 0x00abf83c7130cd8d, 0x00fcd2ccf6e9c7a9, 0x00ff34213c8cd3a2
        .quad   0x00ae411500e7d8bf, 0x00f427809d0820fc, 0x00893cf1d1e09ac2, 0x00378dcc3e346d6d
        .quad   0x0026e372c8cd2342, 0x00bd77e8a46d20ba, 0x00f4367a4df96f8b, 0x005df6596ab55853
        .quad   0x00d792a4d6b7e521, 0x0016c45d6e13c8d5, 0x0026166859771510, 0x0032804ee98a66ec
        .quad   0x00c45f61e92875eb, 0x007756b84f284efc, 0x002c17c799460c6e, 0x006c52e3b9fce0a9
        .quad   0x009f2397cb898630, 0x006494b91159cfb8, 0x0070921cd0488e01, 0x003d3274de468216
        .quad   0x00f5834076cec343, 0x00827ffb13f66a09, 0x00c65a92457e4a07, 0x006a8ff2c35569ff
        .quad   0x00f027e99f675a0c, 0x00a5cc48cf287aee, 0x0047cae6048ecd19, 0x0035d8aa38f62b75
        .quad   0x00c941d4cd0287ca, 0x00f8fed1d06628ed, 0x004465b096b83aa2, 0x009f4097922fe2e7
        .quad   0x00fd0ea96e1758eb, 0x001c2e6abcf2ee22, 0x00c309e2dc285a2b, 0x00317134b9d747fe
        .quad   0x002a85675412a937, 0x006fb7340d7db852, 0x00f88892507b9019, 0x0067b954b267ef50
        .quad   0x00bed23c0cdbc86b, 0x006395c71058a2f7, 0x0001bde6938071cf, 0x007c3b22577a5b29
        .quad   0x001a0c399336c171, 0x00740bfb1cae5cd5, 0x00e667cd6021610b, 0x0025049e2856d3f3
        .quad   0x0013ef4e76be87d8, 0x00f4a1953d19047b, 0x006ca965745fa8b8, 0x005e53071f517a97
        .quad   0x000f3a0972272f9e, 0x00e323be0c58dd23, 0x0061bde661f11b8d, 0x00dce21f58d9cf7b
        .quad   0x00daf9011d8945df, 0x006f99f9da5707ec, 0x00ba65180e9e267a, 0x00e20861dfda5d65
        .quad   0x009f2e300a844efc, 0x0032c532f4cacce4, 0x003b66454a67ca5a, 0x004611c2db0b322c
        .quad   0x005af45342a8fd1b, 0x00d09d1aa6e09a1d, 0x00ccf10fd2bd679b, 0x008e89b455fbd68a
        .quad   0x00e13d9f8418c82b, 0x003a2f8a0674bbcb, 0x00a876fba469e1d8, 0x00c0901a48778b0d
        .quad   0x000ebbc42541c4d1, 0x002db54df09aaa31, 0x0086735f364efef8, 0x003094c5ae49a0eb
        .quad   0x0021941f4301ccd9, 0x00df7c2b89d6141b, 0x00d69292bcb5505f, 0x00d753a65942cae8
        .quad   0x00cfc0946bbcf19a, 0x00f8014a75260cbb, 0x000addb13c4f7606, 0x007a9655547bafd8
        .quad   0x00ba90fe61b0b87d, 0x0008767b1e485045, 0x006d000b741ee802, 0x0069fed0a5d8fc60
        .quad   0x00f53a53e2a31536, 0x00964fb7c1e06c3c, 0x0053d0b371e0020a, 0x00e981b06a26e3fa
        .quad   0x001555549411a656, 0x0030bd34058cb428, 0x0026c5b89963ab51, 0x007ffa8bd21d0529
        .quad   0x0074c4c3fd88ac1c, 0x00b0ad4ec7b62c3e, 0x00072967dcbbe1ac, 0x0012ff3da34cfbf8
        .quad   0x008babd2b30d2bbe, 0x00e03faab45e700d, 0x0032ffb047955451, 0x0010957b80b9686b
        .quad   0x001ff4244dd7caec, 0x007c2329e1d0915b, 0x00d8a6fb998237a0, 0x0017f2e669287ff1
        .quad   0x00d742c99219d756, 0x00b7b9ca345ab667, 0x00518c2f2c7a9743, 0x009e9a6e3d035cef
        .quad   0x00038baf2c493e91, 0x006f078cfbc705e2, 0x002b96bc84a87dea, 0x00704431da0d2fda
        .quad   0x00ca66b2c81590f7, 0x005fd3755fd39b18, 0x00f746b0f42528c4, 0x00ce5a3cbc7a25f7
        .quad   0x00a5e30cdca0f6ee, 0x0070bbeca571b050, 0x009020e2a9b800b2, 0x00973ac3d6be8c92
        .quad   0x003635b033c25d49, 0x000337373c14deda, 0x00c2dcb5edf1055a, 0x0039e16a53a236f2
        .quad   0x000669b2af29da39, 0x009eed6ae06ed595, 0x00ba9fcb1bf64b50, 0x00c9aa5f20650c44
        .quad   0x003c959682d59a9a, 0x005c765108bff363, 0x00ea5cd863986a9b, 0x00c55e8ec9fb476c
        .quad   0x007e0a906628804f, 0x005f8a29e3eb42ac, 0x0044fd06edd436b2, 0x005f58f7399a03f4
        .quad   0x0074d26062bb1467, 0x00673793063c97dc, 0x007a0c6cf4e87618, 0x0058c7894e3291b8
        .quad   0x003f527041b5af1a, 0x00b3a660f35943c5, 0x00f3ccc1711b4b61, 0x005eebb5ed828c4a
        .quad   0x0000696d90a874be, 0x006a929f2ad0a7d9, 0x00a1c305ea28b9c2, 0x00829e611f090ec0
        .quad   0x0042952dccdc3134, 0x00037f2cafeda14e, 0x00a109fd8a554d5d, 0x00b9a8c00d36ab8b
        .quad   0x0014bdf18dc6f2ab, 0x0041bef08ab7f1b5, 0x00961a5efd4378af, 0x009b3ea417b9ab70
        .quad   0x00beeb99df175362, 0x00c00c5ef2787f80, 0x009c44de1bb85ccf, 0x007cfe62dd7e13af
        .quad   0x00fb245c5c20c6c3, 0x00de02f721dd0fe3, 0x00d8588073fc167b, 0x003be0bf4789cd03
        .quad   0x00f50a2b5b89f064, 0x0060ef83873bf672, 0x00cc4f6ac983fa48, 0x0086b45249b25845
        .quad   0x002e1ec5cb3a7664, 0x008d2e40fb0a5442, 0x0026b898db2c608d, 0x0008121c1d9ff573
        .quad   0x000a0525ca51629a, 0x001c9e40a0c01233, 0x000122ed7336cf1a, 0x007a399cb75d4822
        .quad   0x00a849a3fa20ba74, 0x003471d81cb612fe, 0x00c5afcf82bc2caa, 0x002bb81d11d31f11
        .quad   0x00f1a1823af74557, 0x00f38b9a905b1bc7, 0x00d11f401d6b9c23, 0x0043cd223fc8f982
        .quad   0x00dcb5e8901b4530, 0x00f011e5c02602dd, 0x00cf7d1b8b47258a, 0x008069b1f45ad408
        .quad   0x006d767597c361a5, 0x009588c9a1b33680, 0x003b32280ef4db48, 0x00ddaf0f0f99c147
        .quad   0x007e8c6b649d5887, 0x00369159846f07e8, 0x00123876a102de89, 0x00981f47c2c63153
        .quad   0x00c775cc80a56607, 0x005ac91450e38506, 0x0099e8b9c3308c86, 0x007358f4e9a9ed3c
        .quad   0x00580d17cda93810, 0x00dc0078740aedc5, 0x002a2cc05e14bc2b, 0x00773cbf0c38d3f8
        .quad   0x00b7a241927f031b, 0x00fd97d478a1be2d, 0x0030767ca2be355b, 0x00fda18559c27906
        .quad   0x00c5537764e51637, 0x00979516b922fd65, 0x00f1c5bd7fa0f5b7, 0x0094db84f6023121
        .quad   0x0074d8891433e0ea, 0x00b3d76600a372fe, 0x00fb25420af42c48, 0x008156da6413bcda
        .quad   0x00189d143b288b1a, 0x0066d82346db412b, 0x0077b7a13abd0324, 0x002013f262a05162
        .quad   0x004b1028447456c3, 0x00ed80c5f1caa312, 0x002c505490135daf, 0x00cce873f568641c
        .quad   0x00a734fe7e7d472f, 0x004623bc28f586ff, 0x00ff3eb99d4914d6, 0x00cb3f94069dc926
        .quad   0x00991e0616946498, 0x009f2fda40d475be, 0x008b1fba674b8a5e, 0x0008247044b2c9cf
        .quad   0x001b42d803716d00, 0x004192fb8c19b3ee, 0x0019fd59307e5bd0, 0x000b4c5e358151bb
        .quad   0x00a2062aac83bad4, 0x00c8b6693ca61f0a, 0x003ba6cd3b61b974, 0x00745a247caf3e58
        .quad   0x00eb689a58858e5a, 0x000feecf16eb6c6d, 0x00adaff97a523450, 0x005ae1cd40873c47
        .quad   0x00dbe72d0c734dbe, 0x005d2c0dab07f60a, 0x0068c1d7e3bdf202, 0x0004e7c1bcb1b966
        .quad   0x0081f54d08bd78da, 0x00627c89804712c1, 0x000420239b1f900a, 0x00e5c73811360bc7
        .quad   0x00cf35bbc1785dbe, 0x00b076aa48b9de14, 0x001cfc49d0775362, 0x0035a0a4c1a1f93d
        .quad   0x006ec822d3c92876, 0x0029b56c8d6592f1, 0x00a764245f3310cf, 0x00b36a797aa92e32
        .quad   0x00db90fafb6cc58c, 0x0095bb4a1618436d, 0x009ed0bd0036f0cb, 0x0054588a6b187449
        .quad   0x0079fbac73c82c61, 0x00aebc3da4d59f58, 0x00d9ae46563af0b2, 0x00b1af3b313b38eb
        .quad   0x0008b0b051f460e5, 0x00dd65ab463da3bd, 0x0026e54a32a3f341, 0x00bd75b46052b661
        .quad   0x0063ea2cd7964608, 0x00f99ea182d6e2e7, 0x0095ccc2ecfae0a8, 0x00dac433528e8b05
        .quad   0x0083ac9bf721a4e9, 0x0031d0ab42c9d8ec, 0x00b4d8c6e8125360, 0x006fd6906c77128a
        .quad   0x00d7584dd64f474f, 0x00456e61912521a3, 0x00484d181443540b, 0x009de8cb337ba597
        .quad   0x0069fcf0c8786600, 0x003ec252422fd850, 0x0071eba969ffa475, 0x00ffb6623c36f04a
        .quad   0x0043a740b7adb76d, 0x002a698e304c94ff, 0x00de324936b96d53, 0x0002d0e168bc1c81
        .quad   0x0024e7de095afbbe, 0x008259cc2085c379, 0x00e5c09c9d6038cb, 0x00e2b25df0cb306a
        .quad   0x00a539a82a082f74, 0x007db97ec71d3ada, 0x006b2fcf27f9acfa, 0x0068e7fa1a1f8077
        .quad   0x008fbb66b55f4cda, 0x00d66546163a9d91, 0x005fd8cfe5fb11ca, 0x001c39cdad132089
        .quad   0x00b7924648159453, 0x008a2d0f4d0b864d, 0x0031e8b6a70d167a, 0x004580e3a0725943
        .quad   0x001b9033a17bab1b, 0x00e402d3585df85d, 0x005585a60a5cd8af, 0x00d1bca64176bff7
        .quad   0x004f05090cc3f7b4, 0x00ad5cdc0fbf3c50, 0x00bb5c2baf98872d, 0x0064978d96535955
        .quad   0x003f0cb217f890c7, 0x008de46320a7328b, 0x009896c13a7fc605, 0x00d568006ec10939
        .quad   0x00c8673706eae184, 0x0017910d0fe1ca24, 0x00d09ff2c4adfd9e, 0x0011c17963c4fa73
        .quad   0x0084938417dc7a0c, 0x0061e53695417b10, 0x00b7218f66d56b9c, 0x007af4ade6905279
        .quad   0x001e7411b6c1b134, 0x008e0f5c8bcfa2f7, 0x00975af749f2f29a, 0x009378b78e3dce85
        .quad   0x009087531cd0331b, 0x00fc061f22b3b761, 0x00dd7cad347d2bc2, 0x0089aec3f1dbfb26
        .quad   0x008c88c1fbbacb14, 0x00b591f98cc3f145, 0x00fae94cf21a791e, 0x0041d9803e8e92c6
        .quad   0x0062075211b7a860, 0x0076c17ff37d16c9, 0x00fcfc2ba8a5636b, 0x00b12a00c0640f26
        .quad   0x002cd400feb469aa, 0x00aa7f78f23ad13c, 0x00d9014e77da83b1, 0x001d5edf895d2691
        .quad   0x007275793b487478, 0x00483251edc83460, 0x004d4bbe303a52bd, 0x00e2742ba398308d
        .quad   0x00ab5a2ce8c88301, 0x005209b1d0fc5802, 0x0032d9e29b09cf4d, 0x00f1a136aa71b8f5
        .quad   0x00dc7712d0368a1b, 0x00554e38f983df5d, 0x00d6648c6bf64294, 0x007c7f798cfd061b
        .quad   0x002d801ff084855e, 0x00d3e58438a26bd3, 0x00e6abebfecc8f57, 0x0042f62bc34a5176
        .quad   0x00705380fb7ac9c6, 0x00c74dfa8d8cbb6c, 0x0057e64310a423a1, 0x008386ddd6b79ab3
        .quad   0x00e1b3bd6af24f0e, 0x0038b7a80c860696, 0x000b7969a8307b7a, 0x000afed48962de88
        .quad   0x008e43bc6f6df999, 0x00f857b81a4e1ccb, 0x0071de7e4da393b3, 0x00f84339ec84c840

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
