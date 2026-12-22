// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Scalar multiplication for the edwards448 standard basepoint
// Input scalar[7]; output res[14]
//
// extern void edwards448_scalarmulbase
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
// scalar instructions, so the timing and memory access pattern do not
// depend on the scalar. Except for the first, the scans are interleaved
// with the mixed addition before the one that uses their result. The
// accumulator starts as the neutral point, so the first selected entry is
// added by a mixed addition too. The field arithmetic of the point
// operations is inline, with NEON instructions on pairs of field elements
// in radix 2^28 (16 limbs per field element as 32-bit words, not fully
// reduced); the table entries are stored in the same form. At the end the
// accumulator is converted to radix 2^56 (8 limbs) for the final
// multiplications, and the inversion is a call of a local copy of
// bignum_inv_p448.
//
// Standard ARM ABI: X0 = res, X1 = scalar
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(edwards448_scalarmulbase)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(edwards448_scalarmulbase)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(edwards448_scalarmulbase)

        .text
        .balign 4

// Stack layout (offsets from sp in the main code):
//
//   sp + 0     scratch: the radix-2^56 field operations at the end (128
//              bytes) and spills of the point operations (256 bytes)
//   sp + 128   radix-2^56 temporaries T0, ..., T5 at the end
//   sp + 512   (= x0) the accumulator X, Y, Z, T (extended coordinates)
//              and the selected table entry x, y, k = d * x * y, in radix
//              2^28 (16 words of 32 bits each), X, Y, Z converted to radix
//              2^56 (8 words) at the end
//   sp + 1024  the scalar word w = 2^(14 - i) * u in round i (8 words)
//   sp + 1096  the result pointer
//   sp + 1104  the table pointer
//   sp + 1112  the round counter
//   sp + 1120  Z in 7 words for the inverse, and its inverse
//   sp + 1184  three 320-byte buffers for the right operands of the NEON
//              multiplications
//
// The local subroutine for the inverse uses 304 bytes below sp.

#define NSPACE 2144

S2N_BN_SYMBOL(edwards448_scalarmulbase):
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
        adrp    x2, S2N_BN_SYMBOL(edwards448_scalarmulbase_table)
        add     x2, x2, :lo12:S2N_BN_SYMBOL(edwards448_scalarmulbase_table)
#else
        adrp    x2, S2N_BN_SYMBOL(edwards448_scalarmulbase_table)@PAGE
        add     x2, x2, S2N_BN_SYMBOL(edwards448_scalarmulbase_table)@PAGEOFF
#endif
        str     x2, [sp, #1104]
        add     x0, sp, #512

// The first round (i = 14). The digit computations take from w the index
// and sign of the entry of block m, and x1 = its window. The entry of
// block 4 is selected, the accumulator is set to the neutral point
// (0,1,1,0), and then each mixed addition of the selected entry selects
// the next one: blocks 3, 2, 1, 0, then block 4 of the next round (after
// shifting w).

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
        CFI_BL(Ledwards448_scalarmulbase_select)
        mov     x4, #1
        stp     xzr, xzr, [x0, #0]
        stp     xzr, xzr, [x0, #16]
        stp     xzr, xzr, [x0, #32]
        stp     xzr, xzr, [x0, #48]
        stp     x4, xzr, [x0, #64]
        stp     xzr, xzr, [x0, #80]
        stp     xzr, xzr, [x0, #96]
        stp     xzr, xzr, [x0, #112]
        stp     x4, xzr, [x0, #128]
        stp     xzr, xzr, [x0, #144]
        stp     xzr, xzr, [x0, #160]
        stp     xzr, xzr, [x0, #176]
        stp     xzr, xzr, [x0, #192]
        stp     xzr, xzr, [x0, #208]
        stp     xzr, xzr, [x0, #224]
        stp     xzr, xzr, [x0, #240]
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
        CFI_BL(Ledwards448_scalarmulbase_madd_scan)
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
        CFI_BL(Ledwards448_scalarmulbase_madd_scan)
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
        CFI_BL(Ledwards448_scalarmulbase_madd_scan)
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
        CFI_BL(Ledwards448_scalarmulbase_madd_scan)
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
        CFI_BL(Ledwards448_scalarmulbase_madd_scan)

// The other 14 rounds (i = 13, ..., 0): a doubling, then the additions of
// the entries of blocks 4, ..., 0, each with the selection of the next. In
// the last round the last selection is not used.

        mov     x2, #13
        str     x2, [sp, #1112]
Ledwards448_scalarmulbase_loop:
        CFI_BL(Ledwards448_scalarmulbase_dbl)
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
        CFI_BL(Ledwards448_scalarmulbase_madd_scan)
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
        CFI_BL(Ledwards448_scalarmulbase_madd_scan)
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
        CFI_BL(Ledwards448_scalarmulbase_madd_scan)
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
        CFI_BL(Ledwards448_scalarmulbase_madd_scan)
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
        CFI_BL(Ledwards448_scalarmulbase_madd_scan)
        ldr     x2, [sp, #1112]
        subs    x2, x2, #1
        str     x2, [sp, #1112]
        bcs     Ledwards448_scalarmulbase_loop

// X, Y, Z to radix 2^56, Z to 7 words, then its inverse

        ldp     x4, x5, [x0]
        ldp     x6, x7, [x0, #16]
        ldp     x8, x9, [x0, #32]
        ldp     x10, x11, [x0, #48]
        and     x12, x4, #0xffffffff
        lsr     x4, x4, #32
        add     x4, x12, x4, lsl #28
        and     x12, x5, #0xffffffff
        lsr     x5, x5, #32
        add     x5, x12, x5, lsl #28
        and     x12, x6, #0xffffffff
        lsr     x6, x6, #32
        add     x6, x12, x6, lsl #28
        and     x12, x7, #0xffffffff
        lsr     x7, x7, #32
        add     x7, x12, x7, lsl #28
        and     x12, x8, #0xffffffff
        lsr     x8, x8, #32
        add     x8, x12, x8, lsl #28
        and     x12, x9, #0xffffffff
        lsr     x9, x9, #32
        add     x9, x12, x9, lsl #28
        and     x12, x10, #0xffffffff
        lsr     x10, x10, #32
        add     x10, x12, x10, lsl #28
        and     x12, x11, #0xffffffff
        lsr     x11, x11, #32
        add     x11, x12, x11, lsl #28
        stp     x4, x5, [x0]
        stp     x6, x7, [x0, #16]
        stp     x8, x9, [x0, #32]
        stp     x10, x11, [x0, #48]
        ldp     x4, x5, [x0, #64]
        ldp     x6, x7, [x0, #80]
        ldp     x8, x9, [x0, #96]
        ldp     x10, x11, [x0, #112]
        and     x12, x4, #0xffffffff
        lsr     x4, x4, #32
        add     x4, x12, x4, lsl #28
        and     x12, x5, #0xffffffff
        lsr     x5, x5, #32
        add     x5, x12, x5, lsl #28
        and     x12, x6, #0xffffffff
        lsr     x6, x6, #32
        add     x6, x12, x6, lsl #28
        and     x12, x7, #0xffffffff
        lsr     x7, x7, #32
        add     x7, x12, x7, lsl #28
        and     x12, x8, #0xffffffff
        lsr     x8, x8, #32
        add     x8, x12, x8, lsl #28
        and     x12, x9, #0xffffffff
        lsr     x9, x9, #32
        add     x9, x12, x9, lsl #28
        and     x12, x10, #0xffffffff
        lsr     x10, x10, #32
        add     x10, x12, x10, lsl #28
        and     x12, x11, #0xffffffff
        lsr     x11, x11, #32
        add     x11, x12, x11, lsl #28
        stp     x4, x5, [x0, #64]
        stp     x6, x7, [x0, #80]
        stp     x8, x9, [x0, #96]
        stp     x10, x11, [x0, #112]
        ldp     x4, x5, [x0, #128]
        ldp     x6, x7, [x0, #144]
        ldp     x8, x9, [x0, #160]
        ldp     x10, x11, [x0, #176]
        and     x12, x4, #0xffffffff
        lsr     x4, x4, #32
        add     x4, x12, x4, lsl #28
        and     x12, x5, #0xffffffff
        lsr     x5, x5, #32
        add     x5, x12, x5, lsl #28
        and     x12, x6, #0xffffffff
        lsr     x6, x6, #32
        add     x6, x12, x6, lsl #28
        and     x12, x7, #0xffffffff
        lsr     x7, x7, #32
        add     x7, x12, x7, lsl #28
        and     x12, x8, #0xffffffff
        lsr     x8, x8, #32
        add     x8, x12, x8, lsl #28
        and     x12, x9, #0xffffffff
        lsr     x9, x9, #32
        add     x9, x12, x9, lsl #28
        and     x12, x10, #0xffffffff
        lsr     x10, x10, #32
        add     x10, x12, x10, lsl #28
        and     x12, x11, #0xffffffff
        lsr     x11, x11, #32
        add     x11, x12, x11, lsl #28
        stp     x4, x5, [x0, #128]
        stp     x6, x7, [x0, #144]
        stp     x8, x9, [x0, #160]
        stp     x10, x11, [x0, #176]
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
        CFI_BL(Ledwards448_scalarmulbase_bignum_inv_p448)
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

S2N_BN_SIZE_DIRECTIVE(edwards448_scalarmulbase)

// Local subroutine: select entry x2 - 1 (1 <= x2 <= 32) of the window at
// x1, negated (x and k replaced by 2 * p_448 - x and 2 * p_448 - k, limb
// by limb) if x3 = -1 (not if x3 = 0), into x, y, k of the point block at
// x0, by a full scan of the window.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmulbase_select)

Ledwards448_scalarmulbase_select:
        CFI_START
        ldp     x4, x5, [x1]
        ldp     x6, x7, [x1, #16]
        ldp     x8, x9, [x1, #32]
        ldp     x10, x11, [x1, #48]
        add     x12, x1, #192
        cmp     x2, #1
        ldp     x13, x14, [x12]
        csel    x4, x13, x4, hi
        csel    x5, x14, x5, hi
        ldp     x13, x14, [x12, #16]
        csel    x6, x13, x6, hi
        csel    x7, x14, x7, hi
        ldp     x13, x14, [x12, #32]
        csel    x8, x13, x8, hi
        csel    x9, x14, x9, hi
        ldp     x13, x14, [x12, #48]
        csel    x10, x13, x10, hi
        csel    x11, x14, x11, hi
        add     x12, x12, #192
        cmp     x2, #2
        ldp     x13, x14, [x12]
        csel    x4, x13, x4, hi
        csel    x5, x14, x5, hi
        ldp     x13, x14, [x12, #16]
        csel    x6, x13, x6, hi
        csel    x7, x14, x7, hi
        ldp     x13, x14, [x12, #32]
        csel    x8, x13, x8, hi
        csel    x9, x14, x9, hi
        ldp     x13, x14, [x12, #48]
        csel    x10, x13, x10, hi
        csel    x11, x14, x11, hi
        add     x12, x12, #192
        cmp     x2, #3
        ldp     x13, x14, [x12]
        csel    x4, x13, x4, hi
        csel    x5, x14, x5, hi
        ldp     x13, x14, [x12, #16]
        csel    x6, x13, x6, hi
        csel    x7, x14, x7, hi
        ldp     x13, x14, [x12, #32]
        csel    x8, x13, x8, hi
        csel    x9, x14, x9, hi
        ldp     x13, x14, [x12, #48]
        csel    x10, x13, x10, hi
        csel    x11, x14, x11, hi
        add     x12, x12, #192
        cmp     x2, #4
        ldp     x13, x14, [x12]
        csel    x4, x13, x4, hi
        csel    x5, x14, x5, hi
        ldp     x13, x14, [x12, #16]
        csel    x6, x13, x6, hi
        csel    x7, x14, x7, hi
        ldp     x13, x14, [x12, #32]
        csel    x8, x13, x8, hi
        csel    x9, x14, x9, hi
        ldp     x13, x14, [x12, #48]
        csel    x10, x13, x10, hi
        csel    x11, x14, x11, hi
        add     x12, x12, #192
        cmp     x2, #5
        ldp     x13, x14, [x12]
        csel    x4, x13, x4, hi
        csel    x5, x14, x5, hi
        ldp     x13, x14, [x12, #16]
        csel    x6, x13, x6, hi
        csel    x7, x14, x7, hi
        ldp     x13, x14, [x12, #32]
        csel    x8, x13, x8, hi
        csel    x9, x14, x9, hi
        ldp     x13, x14, [x12, #48]
        csel    x10, x13, x10, hi
        csel    x11, x14, x11, hi
        add     x12, x12, #192
        cmp     x2, #6
        ldp     x13, x14, [x12]
        csel    x4, x13, x4, hi
        csel    x5, x14, x5, hi
        ldp     x13, x14, [x12, #16]
        csel    x6, x13, x6, hi
        csel    x7, x14, x7, hi
        ldp     x13, x14, [x12, #32]
        csel    x8, x13, x8, hi
        csel    x9, x14, x9, hi
        ldp     x13, x14, [x12, #48]
        csel    x10, x13, x10, hi
        csel    x11, x14, x11, hi
        add     x12, x12, #192
        cmp     x2, #7
        ldp     x13, x14, [x12]
        csel    x4, x13, x4, hi
        csel    x5, x14, x5, hi
        ldp     x13, x14, [x12, #16]
        csel    x6, x13, x6, hi
        csel    x7, x14, x7, hi
        ldp     x13, x14, [x12, #32]
        csel    x8, x13, x8, hi
        csel    x9, x14, x9, hi
        ldp     x13, x14, [x12, #48]
        csel    x10, x13, x10, hi
        csel    x11, x14, x11, hi
        add     x12, x12, #192
        cmp     x2, #8
        ldp     x13, x14, [x12]
        csel    x4, x13, x4, hi
        csel    x5, x14, x5, hi
        ldp     x13, x14, [x12, #16]
        csel    x6, x13, x6, hi
        csel    x7, x14, x7, hi
        ldp     x13, x14, [x12, #32]
        csel    x8, x13, x8, hi
        csel    x9, x14, x9, hi
        ldp     x13, x14, [x12, #48]
        csel    x10, x13, x10, hi
        csel    x11, x14, x11, hi
        add     x12, x12, #192
        cmp     x2, #9
        ldp     x13, x14, [x12]
        csel    x4, x13, x4, hi
        csel    x5, x14, x5, hi
        ldp     x13, x14, [x12, #16]
        csel    x6, x13, x6, hi
        csel    x7, x14, x7, hi
        ldp     x13, x14, [x12, #32]
        csel    x8, x13, x8, hi
        csel    x9, x14, x9, hi
        ldp     x13, x14, [x12, #48]
        csel    x10, x13, x10, hi
        csel    x11, x14, x11, hi
        add     x12, x12, #192
        cmp     x2, #10
        ldp     x13, x14, [x12]
        csel    x4, x13, x4, hi
        csel    x5, x14, x5, hi
        ldp     x13, x14, [x12, #16]
        csel    x6, x13, x6, hi
        csel    x7, x14, x7, hi
        ldp     x13, x14, [x12, #32]
        csel    x8, x13, x8, hi
        csel    x9, x14, x9, hi
        ldp     x13, x14, [x12, #48]
        csel    x10, x13, x10, hi
        csel    x11, x14, x11, hi
        add     x12, x12, #192
        cmp     x2, #11
        ldp     x13, x14, [x12]
        csel    x4, x13, x4, hi
        csel    x5, x14, x5, hi
        ldp     x13, x14, [x12, #16]
        csel    x6, x13, x6, hi
        csel    x7, x14, x7, hi
        ldp     x13, x14, [x12, #32]
        csel    x8, x13, x8, hi
        csel    x9, x14, x9, hi
        ldp     x13, x14, [x12, #48]
        csel    x10, x13, x10, hi
        csel    x11, x14, x11, hi
        add     x12, x12, #192
        cmp     x2, #12
        ldp     x13, x14, [x12]
        csel    x4, x13, x4, hi
        csel    x5, x14, x5, hi
        ldp     x13, x14, [x12, #16]
        csel    x6, x13, x6, hi
        csel    x7, x14, x7, hi
        ldp     x13, x14, [x12, #32]
        csel    x8, x13, x8, hi
        csel    x9, x14, x9, hi
        ldp     x13, x14, [x12, #48]
        csel    x10, x13, x10, hi
        csel    x11, x14, x11, hi
        add     x12, x12, #192
        cmp     x2, #13
        ldp     x13, x14, [x12]
        csel    x4, x13, x4, hi
        csel    x5, x14, x5, hi
        ldp     x13, x14, [x12, #16]
        csel    x6, x13, x6, hi
        csel    x7, x14, x7, hi
        ldp     x13, x14, [x12, #32]
        csel    x8, x13, x8, hi
        csel    x9, x14, x9, hi
        ldp     x13, x14, [x12, #48]
        csel    x10, x13, x10, hi
        csel    x11, x14, x11, hi
        add     x12, x12, #192
        cmp     x2, #14
        ldp     x13, x14, [x12]
        csel    x4, x13, x4, hi
        csel    x5, x14, x5, hi
        ldp     x13, x14, [x12, #16]
        csel    x6, x13, x6, hi
        csel    x7, x14, x7, hi
        ldp     x13, x14, [x12, #32]
        csel    x8, x13, x8, hi
        csel    x9, x14, x9, hi
        ldp     x13, x14, [x12, #48]
        csel    x10, x13, x10, hi
        csel    x11, x14, x11, hi
        add     x12, x12, #192
        cmp     x2, #15
        ldp     x13, x14, [x12]
        csel    x4, x13, x4, hi
        csel    x5, x14, x5, hi
        ldp     x13, x14, [x12, #16]
        csel    x6, x13, x6, hi
        csel    x7, x14, x7, hi
        ldp     x13, x14, [x12, #32]
        csel    x8, x13, x8, hi
        csel    x9, x14, x9, hi
        ldp     x13, x14, [x12, #48]
        csel    x10, x13, x10, hi
        csel    x11, x14, x11, hi
        add     x12, x12, #192
        cmp     x2, #16
        ldp     x13, x14, [x12]
        csel    x4, x13, x4, hi
        csel    x5, x14, x5, hi
        ldp     x13, x14, [x12, #16]
        csel    x6, x13, x6, hi
        csel    x7, x14, x7, hi
        ldp     x13, x14, [x12, #32]
        csel    x8, x13, x8, hi
        csel    x9, x14, x9, hi
        ldp     x13, x14, [x12, #48]
        csel    x10, x13, x10, hi
        csel    x11, x14, x11, hi
        add     x12, x12, #192
        cmp     x2, #17
        ldp     x13, x14, [x12]
        csel    x4, x13, x4, hi
        csel    x5, x14, x5, hi
        ldp     x13, x14, [x12, #16]
        csel    x6, x13, x6, hi
        csel    x7, x14, x7, hi
        ldp     x13, x14, [x12, #32]
        csel    x8, x13, x8, hi
        csel    x9, x14, x9, hi
        ldp     x13, x14, [x12, #48]
        csel    x10, x13, x10, hi
        csel    x11, x14, x11, hi
        add     x12, x12, #192
        cmp     x2, #18
        ldp     x13, x14, [x12]
        csel    x4, x13, x4, hi
        csel    x5, x14, x5, hi
        ldp     x13, x14, [x12, #16]
        csel    x6, x13, x6, hi
        csel    x7, x14, x7, hi
        ldp     x13, x14, [x12, #32]
        csel    x8, x13, x8, hi
        csel    x9, x14, x9, hi
        ldp     x13, x14, [x12, #48]
        csel    x10, x13, x10, hi
        csel    x11, x14, x11, hi
        add     x12, x12, #192
        cmp     x2, #19
        ldp     x13, x14, [x12]
        csel    x4, x13, x4, hi
        csel    x5, x14, x5, hi
        ldp     x13, x14, [x12, #16]
        csel    x6, x13, x6, hi
        csel    x7, x14, x7, hi
        ldp     x13, x14, [x12, #32]
        csel    x8, x13, x8, hi
        csel    x9, x14, x9, hi
        ldp     x13, x14, [x12, #48]
        csel    x10, x13, x10, hi
        csel    x11, x14, x11, hi
        add     x12, x12, #192
        cmp     x2, #20
        ldp     x13, x14, [x12]
        csel    x4, x13, x4, hi
        csel    x5, x14, x5, hi
        ldp     x13, x14, [x12, #16]
        csel    x6, x13, x6, hi
        csel    x7, x14, x7, hi
        ldp     x13, x14, [x12, #32]
        csel    x8, x13, x8, hi
        csel    x9, x14, x9, hi
        ldp     x13, x14, [x12, #48]
        csel    x10, x13, x10, hi
        csel    x11, x14, x11, hi
        add     x12, x12, #192
        cmp     x2, #21
        ldp     x13, x14, [x12]
        csel    x4, x13, x4, hi
        csel    x5, x14, x5, hi
        ldp     x13, x14, [x12, #16]
        csel    x6, x13, x6, hi
        csel    x7, x14, x7, hi
        ldp     x13, x14, [x12, #32]
        csel    x8, x13, x8, hi
        csel    x9, x14, x9, hi
        ldp     x13, x14, [x12, #48]
        csel    x10, x13, x10, hi
        csel    x11, x14, x11, hi
        add     x12, x12, #192
        cmp     x2, #22
        ldp     x13, x14, [x12]
        csel    x4, x13, x4, hi
        csel    x5, x14, x5, hi
        ldp     x13, x14, [x12, #16]
        csel    x6, x13, x6, hi
        csel    x7, x14, x7, hi
        ldp     x13, x14, [x12, #32]
        csel    x8, x13, x8, hi
        csel    x9, x14, x9, hi
        ldp     x13, x14, [x12, #48]
        csel    x10, x13, x10, hi
        csel    x11, x14, x11, hi
        add     x12, x12, #192
        cmp     x2, #23
        ldp     x13, x14, [x12]
        csel    x4, x13, x4, hi
        csel    x5, x14, x5, hi
        ldp     x13, x14, [x12, #16]
        csel    x6, x13, x6, hi
        csel    x7, x14, x7, hi
        ldp     x13, x14, [x12, #32]
        csel    x8, x13, x8, hi
        csel    x9, x14, x9, hi
        ldp     x13, x14, [x12, #48]
        csel    x10, x13, x10, hi
        csel    x11, x14, x11, hi
        add     x12, x12, #192
        cmp     x2, #24
        ldp     x13, x14, [x12]
        csel    x4, x13, x4, hi
        csel    x5, x14, x5, hi
        ldp     x13, x14, [x12, #16]
        csel    x6, x13, x6, hi
        csel    x7, x14, x7, hi
        ldp     x13, x14, [x12, #32]
        csel    x8, x13, x8, hi
        csel    x9, x14, x9, hi
        ldp     x13, x14, [x12, #48]
        csel    x10, x13, x10, hi
        csel    x11, x14, x11, hi
        add     x12, x12, #192
        cmp     x2, #25
        ldp     x13, x14, [x12]
        csel    x4, x13, x4, hi
        csel    x5, x14, x5, hi
        ldp     x13, x14, [x12, #16]
        csel    x6, x13, x6, hi
        csel    x7, x14, x7, hi
        ldp     x13, x14, [x12, #32]
        csel    x8, x13, x8, hi
        csel    x9, x14, x9, hi
        ldp     x13, x14, [x12, #48]
        csel    x10, x13, x10, hi
        csel    x11, x14, x11, hi
        add     x12, x12, #192
        cmp     x2, #26
        ldp     x13, x14, [x12]
        csel    x4, x13, x4, hi
        csel    x5, x14, x5, hi
        ldp     x13, x14, [x12, #16]
        csel    x6, x13, x6, hi
        csel    x7, x14, x7, hi
        ldp     x13, x14, [x12, #32]
        csel    x8, x13, x8, hi
        csel    x9, x14, x9, hi
        ldp     x13, x14, [x12, #48]
        csel    x10, x13, x10, hi
        csel    x11, x14, x11, hi
        add     x12, x12, #192
        cmp     x2, #27
        ldp     x13, x14, [x12]
        csel    x4, x13, x4, hi
        csel    x5, x14, x5, hi
        ldp     x13, x14, [x12, #16]
        csel    x6, x13, x6, hi
        csel    x7, x14, x7, hi
        ldp     x13, x14, [x12, #32]
        csel    x8, x13, x8, hi
        csel    x9, x14, x9, hi
        ldp     x13, x14, [x12, #48]
        csel    x10, x13, x10, hi
        csel    x11, x14, x11, hi
        add     x12, x12, #192
        cmp     x2, #28
        ldp     x13, x14, [x12]
        csel    x4, x13, x4, hi
        csel    x5, x14, x5, hi
        ldp     x13, x14, [x12, #16]
        csel    x6, x13, x6, hi
        csel    x7, x14, x7, hi
        ldp     x13, x14, [x12, #32]
        csel    x8, x13, x8, hi
        csel    x9, x14, x9, hi
        ldp     x13, x14, [x12, #48]
        csel    x10, x13, x10, hi
        csel    x11, x14, x11, hi
        add     x12, x12, #192
        cmp     x2, #29
        ldp     x13, x14, [x12]
        csel    x4, x13, x4, hi
        csel    x5, x14, x5, hi
        ldp     x13, x14, [x12, #16]
        csel    x6, x13, x6, hi
        csel    x7, x14, x7, hi
        ldp     x13, x14, [x12, #32]
        csel    x8, x13, x8, hi
        csel    x9, x14, x9, hi
        ldp     x13, x14, [x12, #48]
        csel    x10, x13, x10, hi
        csel    x11, x14, x11, hi
        add     x12, x12, #192
        cmp     x2, #30
        ldp     x13, x14, [x12]
        csel    x4, x13, x4, hi
        csel    x5, x14, x5, hi
        ldp     x13, x14, [x12, #16]
        csel    x6, x13, x6, hi
        csel    x7, x14, x7, hi
        ldp     x13, x14, [x12, #32]
        csel    x8, x13, x8, hi
        csel    x9, x14, x9, hi
        ldp     x13, x14, [x12, #48]
        csel    x10, x13, x10, hi
        csel    x11, x14, x11, hi
        add     x12, x12, #192
        cmp     x2, #31
        ldp     x13, x14, [x12]
        csel    x4, x13, x4, hi
        csel    x5, x14, x5, hi
        ldp     x13, x14, [x12, #16]
        csel    x6, x13, x6, hi
        csel    x7, x14, x7, hi
        ldp     x13, x14, [x12, #32]
        csel    x8, x13, x8, hi
        csel    x9, x14, x9, hi
        ldp     x12, x13, [x12, #48]
        csel    x10, x12, x10, hi
        csel    x11, x13, x11, hi
        cmp     x3, #0
        movz    x12, #0xfffe, lsl #0
        movk    x12, #0x1fff, lsl #16
        movk    x12, #0xfffe, lsl #32
        movk    x12, #0x1fff, lsl #48
        sub     x13, x12, x4
        csel    x4, x13, x4, ne
        sub     x13, x12, x5
        csel    x5, x13, x5, ne
        sub     x13, x12, x6
        csel    x6, x13, x6, ne
        sub     x13, x12, x7
        csel    x7, x13, x7, ne
        movz    x13, #0xfffc, lsl #0
        movk    x13, #0x1fff, lsl #16
        movk    x13, #0xfffe, lsl #32
        movk    x13, #0x1fff, lsl #48
        sub     x14, x13, x8
        csel    x8, x14, x8, ne
        sub     x14, x12, x9
        csel    x9, x14, x9, ne
        sub     x14, x12, x10
        csel    x10, x14, x10, ne
        sub     x14, x12, x11
        csel    x11, x14, x11, ne
        stp     x4, x5, [x0, #256]
        stp     x6, x7, [x0, #272]
        stp     x8, x9, [x0, #288]
        stp     x10, x11, [x0, #304]
        ldp     x4, x5, [x1, #64]
        ldp     x6, x7, [x1, #80]
        ldp     x8, x9, [x1, #96]
        ldp     x10, x11, [x1, #112]
        add     x14, x1, #192
        cmp     x2, #1
        ldp     x15, x16, [x14, #64]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #80]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #96]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #112]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #2
        ldp     x15, x16, [x14, #64]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #80]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #96]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #112]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #3
        ldp     x15, x16, [x14, #64]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #80]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #96]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #112]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #4
        ldp     x15, x16, [x14, #64]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #80]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #96]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #112]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #5
        ldp     x15, x16, [x14, #64]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #80]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #96]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #112]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #6
        ldp     x15, x16, [x14, #64]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #80]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #96]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #112]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #7
        ldp     x15, x16, [x14, #64]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #80]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #96]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #112]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #8
        ldp     x15, x16, [x14, #64]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #80]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #96]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #112]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #9
        ldp     x15, x16, [x14, #64]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #80]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #96]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #112]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #10
        ldp     x15, x16, [x14, #64]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #80]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #96]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #112]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #11
        ldp     x15, x16, [x14, #64]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #80]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #96]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #112]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #12
        ldp     x15, x16, [x14, #64]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #80]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #96]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #112]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #13
        ldp     x15, x16, [x14, #64]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #80]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #96]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #112]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #14
        ldp     x15, x16, [x14, #64]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #80]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #96]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #112]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #15
        ldp     x15, x16, [x14, #64]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #80]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #96]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #112]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #16
        ldp     x15, x16, [x14, #64]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #80]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #96]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #112]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #17
        ldp     x15, x16, [x14, #64]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #80]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #96]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #112]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #18
        ldp     x15, x16, [x14, #64]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #80]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #96]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #112]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #19
        ldp     x15, x16, [x14, #64]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #80]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #96]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #112]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #20
        ldp     x15, x16, [x14, #64]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #80]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #96]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #112]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #21
        ldp     x15, x16, [x14, #64]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #80]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #96]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #112]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #22
        ldp     x15, x16, [x14, #64]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #80]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #96]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #112]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #23
        ldp     x15, x16, [x14, #64]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #80]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #96]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #112]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #24
        ldp     x15, x16, [x14, #64]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #80]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #96]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #112]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #25
        ldp     x15, x16, [x14, #64]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #80]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #96]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #112]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #26
        ldp     x15, x16, [x14, #64]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #80]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #96]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #112]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #27
        ldp     x15, x16, [x14, #64]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #80]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #96]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #112]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #28
        ldp     x15, x16, [x14, #64]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #80]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #96]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #112]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #29
        ldp     x15, x16, [x14, #64]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #80]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #96]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #112]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #30
        ldp     x15, x16, [x14, #64]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #80]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #96]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #112]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #31
        ldp     x15, x16, [x14, #64]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #80]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #96]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x14, x15, [x14, #112]
        csel    x10, x14, x10, hi
        csel    x11, x15, x11, hi
        stp     x4, x5, [x0, #320]
        stp     x6, x7, [x0, #336]
        stp     x8, x9, [x0, #352]
        stp     x10, x11, [x0, #368]
        ldp     x4, x5, [x1, #128]
        ldp     x6, x7, [x1, #144]
        ldp     x8, x9, [x1, #160]
        ldp     x10, x11, [x1, #176]
        add     x14, x1, #192
        cmp     x2, #1
        ldp     x15, x16, [x14, #128]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #144]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #160]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #176]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #2
        ldp     x15, x16, [x14, #128]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #144]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #160]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #176]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #3
        ldp     x15, x16, [x14, #128]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #144]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #160]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #176]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #4
        ldp     x15, x16, [x14, #128]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #144]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #160]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #176]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #5
        ldp     x15, x16, [x14, #128]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #144]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #160]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #176]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #6
        ldp     x15, x16, [x14, #128]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #144]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #160]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #176]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #7
        ldp     x15, x16, [x14, #128]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #144]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #160]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #176]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #8
        ldp     x15, x16, [x14, #128]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #144]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #160]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #176]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #9
        ldp     x15, x16, [x14, #128]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #144]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #160]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #176]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #10
        ldp     x15, x16, [x14, #128]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #144]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #160]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #176]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #11
        ldp     x15, x16, [x14, #128]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #144]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #160]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #176]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #12
        ldp     x15, x16, [x14, #128]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #144]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #160]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #176]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #13
        ldp     x15, x16, [x14, #128]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #144]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #160]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #176]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #14
        ldp     x15, x16, [x14, #128]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #144]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #160]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #176]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #15
        ldp     x15, x16, [x14, #128]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #144]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #160]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #176]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #16
        ldp     x15, x16, [x14, #128]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #144]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #160]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #176]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #17
        ldp     x15, x16, [x14, #128]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #144]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #160]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #176]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #18
        ldp     x15, x16, [x14, #128]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #144]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #160]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #176]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #19
        ldp     x15, x16, [x14, #128]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #144]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #160]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #176]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #20
        ldp     x15, x16, [x14, #128]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #144]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #160]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #176]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #21
        ldp     x15, x16, [x14, #128]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #144]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #160]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #176]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #22
        ldp     x15, x16, [x14, #128]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #144]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #160]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #176]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #23
        ldp     x15, x16, [x14, #128]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #144]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #160]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #176]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #24
        ldp     x15, x16, [x14, #128]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #144]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #160]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #176]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #25
        ldp     x15, x16, [x14, #128]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #144]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #160]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #176]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #26
        ldp     x15, x16, [x14, #128]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #144]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #160]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #176]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #27
        ldp     x15, x16, [x14, #128]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #144]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #160]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #176]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #28
        ldp     x15, x16, [x14, #128]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #144]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #160]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #176]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #29
        ldp     x15, x16, [x14, #128]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #144]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #160]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #176]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #30
        ldp     x15, x16, [x14, #128]
        csel    x4, x15, x4, hi
        csel    x5, x16, x5, hi
        ldp     x15, x16, [x14, #144]
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #160]
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #176]
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        add     x14, x14, #192
        cmp     x2, #31
        ldp     x2, x15, [x14, #128]
        csel    x2, x2, x4, hi
        csel    x4, x15, x5, hi
        ldp     x5, x15, [x14, #144]
        csel    x5, x5, x6, hi
        csel    x6, x15, x7, hi
        ldp     x7, x15, [x14, #160]
        csel    x7, x7, x8, hi
        csel    x8, x15, x9, hi
        ldp     x9, x14, [x14, #176]
        csel    x9, x9, x10, hi
        csel    x10, x14, x11, hi
        cmp     x3, #0
        sub     x3, x12, x2
        csel    x2, x3, x2, ne
        sub     x3, x12, x4
        csel    x3, x3, x4, ne
        sub     x4, x12, x5
        csel    x4, x4, x5, ne
        sub     x5, x12, x6
        csel    x5, x5, x6, ne
        sub     x6, x13, x7
        csel    x6, x6, x7, ne
        sub     x7, x12, x8
        csel    x7, x7, x8, ne
        sub     x8, x12, x9
        csel    x8, x8, x9, ne
        sub     x9, x12, x10
        csel    x9, x9, x10, ne
        stp     x2, x3, [x0, #384]
        stp     x4, x5, [x0, #400]
        stp     x6, x7, [x0, #416]
        stp     x8, x9, [x0, #432]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmulbase_select)

// Local subroutine: the mixed addition of the selected entry x, y, k to
// the accumulator X, Y, Z, T of the point block at x0, with the scan for
// the next selection (x1, x2, x3 as for select) interleaved.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmulbase_madd_scan)

Ledwards448_scalarmulbase_madd_scan:
        CFI_START
        ldp     q0, q1, [x0, #256]
        ldp     q2, q3, [x0, #288]
        ldp     q4, q5, [x0, #320]
        ldp     q6, q7, [x0, #352]
        add     v8.4s, v0.4s, v4.4s
        add     v9.4s, v1.4s, v5.4s
        add     v10.4s, v2.4s, v6.4s
        add     v11.4s, v3.4s, v7.4s
        zip1    v12.4s, v0.4s, v4.4s
        zip2    v0.4s, v0.4s, v4.4s
        zip1    v4.4s, v1.4s, v5.4s
        zip2    v1.4s, v1.4s, v5.4s
        zip1    v5.4s, v2.4s, v6.4s
        zip2    v2.4s, v2.4s, v6.4s
        zip1    v6.4s, v3.4s, v7.4s
        zip2    v3.4s, v3.4s, v7.4s
        add     x4, sp, #1312
        add     v7.4s, v12.4s, v5.4s
        add     v13.4s, v0.4s, v2.4s
        add     v14.4s, v4.4s, v6.4s
        add     v15.4s, v1.4s, v3.4s
        add     v16.4s, v7.4s, v5.4s
        add     v17.4s, v13.4s, v2.4s
        add     v18.4s, v14.4s, v6.4s
        add     v19.4s, v15.4s, v3.4s
        stp     q12, q0, [x4, #-112]
        stp     q4, q1, [x4, #-80]
        stp     q5, q2, [x4, #-48]
        stp     q6, q3, [x4, #-16]
        stp     q7, q13, [x4, #32]
        stp     q14, q15, [x4, #64]
        stp     q16, q17, [x4, #112]
        stp     q18, q19, [x4, #144]
        ldp     q0, q1, [x0, #384]
        ldp     q2, q3, [x0, #416]
        zip1    v4.4s, v0.4s, v8.4s
        zip2    v0.4s, v0.4s, v8.4s
        zip1    v5.4s, v1.4s, v9.4s
        zip2    v1.4s, v1.4s, v9.4s
        zip1    v6.4s, v2.4s, v10.4s
        zip2    v2.4s, v2.4s, v10.4s
        zip1    v7.4s, v3.4s, v11.4s
        zip2    v3.4s, v3.4s, v11.4s
        movi    v8.2d, #0xffffffffffffffff
        ushr    v8.4s, v8.4s, #4
        ushr    v9.4s, v4.4s, #28
        ushr    v10.4s, v0.4s, #28
        ushr    v11.4s, v5.4s, #28
        ushr    v12.4s, v1.4s, #28
        ushr    v13.4s, v6.4s, #28
        ushr    v14.4s, v2.4s, #28
        ushr    v15.4s, v7.4s, #28
        ushr    v16.4s, v3.4s, #28
        and     v4.16b, v4.16b, v8.16b
        and     v0.16b, v0.16b, v8.16b
        and     v5.16b, v5.16b, v8.16b
        and     v1.16b, v1.16b, v8.16b
        and     v6.16b, v6.16b, v8.16b
        and     v2.16b, v2.16b, v8.16b
        and     v7.16b, v7.16b, v8.16b
        and     v3.16b, v3.16b, v8.16b
        ext     v8.16b, v16.16b, v9.16b, #8
        add     v4.4s, v4.4s, v8.4s
        ext     v8.16b, v9.16b, v10.16b, #8
        add     v0.4s, v0.4s, v8.4s
        ext     v8.16b, v10.16b, v11.16b, #8
        add     v5.4s, v5.4s, v8.4s
        ext     v8.16b, v11.16b, v12.16b, #8
        add     v1.4s, v1.4s, v8.4s
        add     v8.4s, v12.4s, v16.4s
        ext     v8.16b, v8.16b, v13.16b, #8
        add     v6.4s, v6.4s, v8.4s
        ext     v8.16b, v13.16b, v14.16b, #8
        add     v2.4s, v2.4s, v8.4s
        ext     v8.16b, v14.16b, v15.16b, #8
        add     v7.4s, v7.4s, v8.4s
        ext     v8.16b, v15.16b, v16.16b, #8
        add     v3.4s, v3.4s, v8.4s
        add     x5, sp, #1632
        add     v8.4s, v4.4s, v6.4s
        add     v9.4s, v0.4s, v2.4s
        add     v10.4s, v5.4s, v7.4s
        add     v11.4s, v1.4s, v3.4s
        add     v12.4s, v8.4s, v6.4s
        add     v13.4s, v9.4s, v2.4s
        add     v14.4s, v10.4s, v7.4s
        add     v15.4s, v11.4s, v3.4s
        stp     q4, q0, [x5, #-112]
        stp     q5, q1, [x5, #-80]
        stp     q6, q2, [x5, #-48]
        stp     q7, q3, [x5, #-16]
        stp     q8, q9, [x5, #32]
        stp     q10, q11, [x5, #64]
        stp     q12, q13, [x5, #112]
        stp     q14, q15, [x5, #144]
        ldp     q0, q1, [x0, #0]
        ldp     q2, q3, [x0, #32]
        ldp     q4, q5, [x0, #64]
        ldp     q6, q7, [x0, #96]
        zip1    v8.4s, v0.4s, v4.4s
        zip2    v0.4s, v0.4s, v4.4s
        zip1    v4.4s, v1.4s, v5.4s
        zip2    v1.4s, v1.4s, v5.4s
        zip1    v5.4s, v2.4s, v6.4s
        zip2    v2.4s, v2.4s, v6.4s
        zip1    v6.4s, v3.4s, v7.4s
        zip2    v3.4s, v3.4s, v7.4s
        ldur    q7, [x4, #-112]
        umull   v9.2d, v8.2s, v7.2s
        umull2  v10.2d, v8.4s, v7.4s
        umlal   v10.2d, v0.2s, v7.2s
        umull2  v11.2d, v0.4s, v7.4s
        umlal   v11.2d, v4.2s, v7.2s
        umull2  v12.2d, v4.4s, v7.4s
        umlal   v12.2d, v1.2s, v7.2s
        ldur    q7, [x4, #-48]
        umull   v13.2d, v5.2s, v7.2s
        umlal2  v9.2d, v1.4s, v7.4s
        umull2  v14.2d, v5.4s, v7.4s
        umlal   v14.2d, v2.2s, v7.2s
        umull2  v15.2d, v2.4s, v7.4s
        umlal   v15.2d, v6.2s, v7.2s
        umull2  v16.2d, v6.4s, v7.4s
        umlal   v16.2d, v3.2s, v7.2s
        ldr     q7, [x4, #0]
        umlal2  v9.2d, v8.4s, v7.4s
        umlal   v9.2d, v0.2s, v7.2s
        umlal2  v10.2d, v0.4s, v7.4s
        umlal   v10.2d, v4.2s, v7.2s
        umlal2  v11.2d, v4.4s, v7.4s
        umlal   v11.2d, v1.2s, v7.2s
        umlal   v16.2d, v5.2s, v7.2s
        umlal2  v12.2d, v1.4s, v7.4s
        ldr     q7, [x4, #80]
        umlal2  v13.2d, v5.4s, v7.4s
        umlal   v13.2d, v2.2s, v7.2s
        umlal2  v14.2d, v2.4s, v7.4s
        umlal   v14.2d, v6.2s, v7.2s
        umlal2  v15.2d, v6.4s, v7.4s
        umlal   v15.2d, v3.2s, v7.2s
        umlal2  v16.2d, v3.4s, v7.4s
        ldur    q7, [x4, #-16]
        umlal2  v9.2d, v0.4s, v7.4s
        umlal   v9.2d, v4.2s, v7.2s
        umlal2  v10.2d, v4.4s, v7.4s
        umlal   v10.2d, v1.2s, v7.2s
        umlal   v15.2d, v5.2s, v7.2s
        umlal2  v11.2d, v1.4s, v7.4s
        umlal2  v16.2d, v5.4s, v7.4s
        umlal   v16.2d, v2.2s, v7.2s
        ldr     q7, [x4, #64]
        umlal2  v13.2d, v2.4s, v7.4s
        umlal   v13.2d, v6.2s, v7.2s
        ldp     x6, x7, [x1]
        umlal2  v14.2d, v6.4s, v7.4s
        ldp     x8, x9, [x1, #16]
        umlal   v14.2d, v3.2s, v7.2s
        ldp     x10, x11, [x1, #32]
        umlal2  v15.2d, v3.4s, v7.4s
        ldp     x12, x13, [x1, #48]
        ldur    q7, [x4, #-32]
        add     x14, x1, #192
        umlal2  v9.2d, v4.4s, v7.4s
        cmp     x2, #1
        umlal   v9.2d, v1.2s, v7.2s
        ldp     x15, x16, [x14]
        csel    x6, x15, x6, hi
        umlal   v14.2d, v5.2s, v7.2s
        csel    x7, x16, x7, hi
        umlal2  v10.2d, v1.4s, v7.4s
        ldp     x15, x16, [x14, #16]
        umlal2  v15.2d, v5.4s, v7.4s
        csel    x8, x15, x8, hi
        umlal   v15.2d, v2.2s, v7.2s
        csel    x9, x16, x9, hi
        umlal2  v16.2d, v2.4s, v7.4s
        ldp     x15, x16, [x14, #32]
        umlal   v16.2d, v6.2s, v7.2s
        csel    x10, x15, x10, hi
        ldr     q7, [x4, #48]
        csel    x11, x16, x11, hi
        umlal2  v13.2d, v6.4s, v7.4s
        ldp     x15, x16, [x14, #48]
        csel    x12, x15, x12, hi
        umlal   v13.2d, v3.2s, v7.2s
        csel    x13, x16, x13, hi
        umlal2  v14.2d, v3.4s, v7.4s
        add     x14, x14, #192
        ldr     q7, [x4, #32]
        cmp     x2, #2
        umlal2  v13.2d, v3.4s, v7.4s
        ldp     x15, x16, [x14]
        ldur    q7, [x4, #-96]
        csel    x6, x15, x6, hi
        umlal   v10.2d, v8.2s, v7.2s
        csel    x7, x16, x7, hi
        umlal2  v11.2d, v8.4s, v7.4s
        ldp     x15, x16, [x14, #16]
        umlal   v11.2d, v0.2s, v7.2s
        csel    x8, x15, x8, hi
        umlal2  v12.2d, v0.4s, v7.4s
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #32]
        umlal   v12.2d, v4.2s, v7.2s
        csel    x10, x15, x10, hi
        ldur    q7, [x4, #-80]
        csel    x11, x16, x11, hi
        umlal   v11.2d, v8.2s, v7.2s
        ldp     x15, x16, [x14, #48]
        umlal2  v12.2d, v8.4s, v7.4s
        csel    x12, x15, x12, hi
        umlal   v12.2d, v0.2s, v7.2s
        csel    x13, x16, x13, hi
        ldur    q7, [x4, #-64]
        add     x14, x14, #192
        umlal   v12.2d, v8.2s, v7.2s
        cmp     x2, #3
        add     v7.2d, v13.2d, v9.2d
        ldp     x15, x16, [x14]
        add     v13.2d, v14.2d, v10.2d
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        add     v14.2d, v15.2d, v11.2d
        ldp     x15, x16, [x14, #16]
        add     v15.2d, v16.2d, v12.2d
        csel    x8, x15, x8, hi
        ldr     q16, [x4, #32]
        csel    x9, x16, x9, hi
        add     v17.4s, v8.4s, v5.4s
        ldp     x15, x16, [x14, #32]
        add     v18.4s, v0.4s, v2.4s
        csel    x10, x15, x10, hi
        add     v19.4s, v4.4s, v6.4s
        csel    x11, x16, x11, hi
        add     v20.4s, v1.4s, v3.4s
        ldp     x15, x16, [x14, #48]
        umull   v21.2d, v17.2s, v16.2s
        csel    x12, x15, x12, hi
        umull2  v22.2d, v17.4s, v16.4s
        csel    x13, x16, x13, hi
        add     x14, x14, #192
        umlal   v22.2d, v18.2s, v16.2s
        cmp     x2, #4
        umull2  v23.2d, v18.4s, v16.4s
        ldp     x15, x16, [x14]
        umlal   v23.2d, v19.2s, v16.2s
        csel    x6, x15, x6, hi
        umull2  v24.2d, v19.4s, v16.4s
        csel    x7, x16, x7, hi
        umlal   v24.2d, v20.2s, v16.2s
        ldp     x15, x16, [x14, #16]
        ldr     q16, [x4, #160]
        csel    x8, x15, x8, hi
        umlal2  v21.2d, v17.4s, v16.4s
        csel    x9, x16, x9, hi
        umlal   v21.2d, v18.2s, v16.2s
        ldp     x15, x16, [x14, #32]
        csel    x10, x15, x10, hi
        umlal2  v22.2d, v18.4s, v16.4s
        csel    x11, x16, x11, hi
        umlal   v22.2d, v19.2s, v16.2s
        ldp     x15, x16, [x14, #48]
        umlal2  v23.2d, v19.4s, v16.4s
        csel    x12, x15, x12, hi
        umlal   v23.2d, v20.2s, v16.2s
        csel    x13, x16, x13, hi
        umlal2  v24.2d, v20.4s, v16.4s
        add     x14, x14, #192
        ldr     q16, [x4, #144]
        cmp     x2, #5
        umlal2  v21.2d, v18.4s, v16.4s
        ldp     x15, x16, [x14]
        umlal   v21.2d, v19.2s, v16.2s
        csel    x6, x15, x6, hi
        umlal2  v22.2d, v19.4s, v16.4s
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #16]
        umlal   v22.2d, v20.2s, v16.2s
        csel    x8, x15, x8, hi
        umlal2  v23.2d, v20.4s, v16.4s
        csel    x9, x16, x9, hi
        ldr     q16, [x4, #128]
        ldp     x15, x16, [x14, #32]
        umlal2  v21.2d, v19.4s, v16.4s
        csel    x10, x15, x10, hi
        umlal   v21.2d, v20.2s, v16.2s
        csel    x11, x16, x11, hi
        umlal2  v22.2d, v20.4s, v16.4s
        ldp     x15, x16, [x14, #48]
        ldr     q16, [x4, #112]
        csel    x12, x15, x12, hi
        umlal2  v21.2d, v20.4s, v16.4s
        csel    x13, x16, x13, hi
        ldr     q16, [x4, #48]
        add     x14, x14, #192
        cmp     x2, #6
        umlal   v22.2d, v17.2s, v16.2s
        ldp     x15, x16, [x14]
        umlal2  v23.2d, v17.4s, v16.4s
        csel    x6, x15, x6, hi
        umlal   v23.2d, v18.2s, v16.2s
        csel    x7, x16, x7, hi
        umlal2  v24.2d, v18.4s, v16.4s
        ldp     x15, x16, [x14, #16]
        umlal   v24.2d, v19.2s, v16.2s
        csel    x8, x15, x8, hi
        ldr     q16, [x4, #64]
        csel    x9, x16, x9, hi
        umlal   v23.2d, v17.2s, v16.2s
        ldp     x15, x16, [x14, #32]
        umlal2  v24.2d, v17.4s, v16.4s
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        umlal   v24.2d, v18.2s, v16.2s
        ldp     x15, x16, [x14, #48]
        ldr     q16, [x4, #80]
        csel    x12, x15, x12, hi
        umlal   v24.2d, v17.2s, v16.2s
        csel    x13, x16, x13, hi
        sub     v9.2d, v21.2d, v9.2d
        add     x14, x14, #192
        sub     v10.2d, v22.2d, v10.2d
        cmp     x2, #7
        sub     v11.2d, v23.2d, v11.2d
        ldp     x15, x16, [x14]
        sub     v12.2d, v24.2d, v12.2d
        csel    x6, x15, x6, hi
        ldur    q16, [x4, #-104]
        csel    x7, x16, x7, hi
        umull   v21.2d, v8.2s, v16.2s
        ldp     x15, x16, [x14, #16]
        csel    x8, x15, x8, hi
        umull2  v22.2d, v8.4s, v16.4s
        csel    x9, x16, x9, hi
        umlal   v22.2d, v0.2s, v16.2s
        ldp     x15, x16, [x14, #32]
        umull2  v23.2d, v0.4s, v16.4s
        csel    x10, x15, x10, hi
        umlal   v23.2d, v4.2s, v16.2s
        csel    x11, x16, x11, hi
        umull2  v24.2d, v4.4s, v16.4s
        ldp     x15, x16, [x14, #48]
        umlal   v24.2d, v1.2s, v16.2s
        csel    x12, x15, x12, hi
        ldur    q16, [x4, #-40]
        csel    x13, x16, x13, hi
        umull   v25.2d, v5.2s, v16.2s
        add     x14, x14, #192
        umlal2  v21.2d, v1.4s, v16.4s
        cmp     x2, #8
        ldp     x15, x16, [x14]
        umull2  v26.2d, v5.4s, v16.4s
        csel    x6, x15, x6, hi
        umlal   v26.2d, v2.2s, v16.2s
        csel    x7, x16, x7, hi
        umull2  v27.2d, v2.4s, v16.4s
        ldp     x15, x16, [x14, #16]
        umlal   v27.2d, v6.2s, v16.2s
        csel    x8, x15, x8, hi
        umull2  v28.2d, v6.4s, v16.4s
        csel    x9, x16, x9, hi
        umlal   v28.2d, v3.2s, v16.2s
        ldp     x15, x16, [x14, #32]
        ldur    q16, [x4, #-120]
        csel    x10, x15, x10, hi
        umlal2  v21.2d, v8.4s, v16.4s
        csel    x11, x16, x11, hi
        umlal2  v22.2d, v0.4s, v16.4s
        ldp     x15, x16, [x14, #48]
        csel    x12, x15, x12, hi
        umlal2  v23.2d, v4.4s, v16.4s
        csel    x13, x16, x13, hi
        umlal2  v24.2d, v1.4s, v16.4s
        add     x14, x14, #192
        ldur    q16, [x4, #-56]
        cmp     x2, #9
        umlal2  v25.2d, v5.4s, v16.4s
        ldp     x15, x16, [x14]
        umlal2  v26.2d, v2.4s, v16.4s
        csel    x6, x15, x6, hi
        umlal2  v27.2d, v6.4s, v16.4s
        csel    x7, x16, x7, hi
        umlal   v24.2d, v8.2s, v16.2s
        ldp     x15, x16, [x14, #16]
        umlal2  v28.2d, v3.4s, v16.4s
        csel    x8, x15, x8, hi
        csel    x9, x16, x9, hi
        ldur    q16, [x4, #8]
        ldp     x15, x16, [x14, #32]
        umlal   v21.2d, v0.2s, v16.2s
        csel    x10, x15, x10, hi
        umlal   v22.2d, v4.2s, v16.2s
        csel    x11, x16, x11, hi
        umlal   v23.2d, v1.2s, v16.2s
        ldp     x15, x16, [x14, #48]
        umlal   v28.2d, v5.2s, v16.2s
        csel    x12, x15, x12, hi
        ldur    q16, [x4, #88]
        csel    x13, x16, x13, hi
        umlal   v25.2d, v2.2s, v16.2s
        add     x14, x14, #192
        umlal   v26.2d, v6.2s, v16.2s
        cmp     x2, #10
        umlal   v27.2d, v3.2s, v16.2s
        ldp     x15, x16, [x14]
        csel    x6, x15, x6, hi
        ldur    q16, [x4, #-8]
        csel    x7, x16, x7, hi
        umlal2  v21.2d, v0.4s, v16.4s
        ldp     x15, x16, [x14, #16]
        umlal   v21.2d, v4.2s, v16.2s
        csel    x8, x15, x8, hi
        umlal2  v22.2d, v4.4s, v16.4s
        csel    x9, x16, x9, hi
        umlal   v22.2d, v1.2s, v16.2s
        ldp     x15, x16, [x14, #32]
        umlal   v27.2d, v5.2s, v16.2s
        csel    x10, x15, x10, hi
        umlal2  v23.2d, v1.4s, v16.4s
        csel    x11, x16, x11, hi
        umlal2  v28.2d, v5.4s, v16.4s
        ldp     x15, x16, [x14, #48]
        umlal   v28.2d, v2.2s, v16.2s
        csel    x12, x15, x12, hi
        csel    x13, x16, x13, hi
        ldur    q16, [x4, #72]
        add     x14, x14, #192
        umlal2  v25.2d, v2.4s, v16.4s
        cmp     x2, #11
        umlal   v25.2d, v6.2s, v16.2s
        ldp     x15, x16, [x14]
        umlal2  v26.2d, v6.4s, v16.4s
        csel    x6, x15, x6, hi
        umlal   v26.2d, v3.2s, v16.2s
        csel    x7, x16, x7, hi
        umlal2  v27.2d, v3.4s, v16.4s
        ldp     x15, x16, [x14, #16]
        ldur    q16, [x4, #-24]
        csel    x8, x15, x8, hi
        umlal2  v21.2d, v4.4s, v16.4s
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x14, #32]
        umlal   v21.2d, v1.2s, v16.2s
        csel    x10, x15, x10, hi
        umlal   v26.2d, v5.2s, v16.2s
        csel    x11, x16, x11, hi
        umlal2  v22.2d, v1.4s, v16.4s
        ldp     x15, x16, [x14, #48]
        umlal2  v27.2d, v5.4s, v16.4s
        csel    x12, x15, x12, hi
        umlal   v27.2d, v2.2s, v16.2s
        csel    x13, x16, x13, hi
        umlal2  v28.2d, v2.4s, v16.4s
        add     x14, x14, #192
        umlal   v28.2d, v6.2s, v16.2s
        cmp     x2, #12
        ldur    q1, [x4, #56]
        ldp     x15, x16, [x14]
        umlal2  v25.2d, v6.4s, v1.4s
        csel    x6, x15, x6, hi
        csel    x7, x16, x7, hi
        umlal   v25.2d, v3.2s, v1.2s
        ldp     x15, x16, [x14, #16]
        umlal2  v26.2d, v3.4s, v1.4s
        csel    x8, x15, x8, hi
        ldur    q1, [x4, #40]
        csel    x9, x16, x9, hi
        umlal2  v25.2d, v3.4s, v1.4s
        ldp     x15, x16, [x14, #32]
        ldur    q1, [x4, #-88]
        csel    x10, x15, x10, hi
        umlal   v22.2d, v8.2s, v1.2s
        csel    x11, x16, x11, hi
        umlal2  v23.2d, v8.4s, v1.4s
        ldp     x15, x16, [x14, #48]
        umlal   v23.2d, v0.2s, v1.2s
        csel    x12, x15, x12, hi
        umlal2  v24.2d, v0.4s, v1.4s
        csel    x13, x16, x13, hi
        add     x14, x14, #192
        umlal   v24.2d, v4.2s, v1.2s
        cmp     x2, #13
        ldur    q1, [x4, #-72]
        ldp     x15, x16, [x14]
        umlal   v23.2d, v8.2s, v1.2s
        csel    x6, x15, x6, hi
        umlal2  v24.2d, v8.4s, v1.4s
        csel    x7, x16, x7, hi
        umlal   v24.2d, v0.2s, v1.2s
        ldp     x15, x16, [x14, #16]
        add     v0.2d, v25.2d, v21.2d
        csel    x8, x15, x8, hi
        add     v1.2d, v26.2d, v22.2d
        csel    x9, x16, x9, hi
        add     v2.2d, v27.2d, v23.2d
        ldp     x15, x16, [x14, #32]
        csel    x10, x15, x10, hi
        add     v3.2d, v28.2d, v24.2d
        csel    x11, x16, x11, hi
        ldur    q4, [x4, #40]
        ldp     x15, x16, [x14, #48]
        umull   v5.2d, v17.2s, v4.2s
        csel    x12, x15, x12, hi
        umull2  v6.2d, v17.4s, v4.4s
        csel    x13, x16, x13, hi
        umlal   v6.2d, v18.2s, v4.2s
        add     x14, x14, #192
        umull2  v8.2d, v18.4s, v4.4s
        cmp     x2, #14
        umlal   v8.2d, v19.2s, v4.2s
        ldp     x15, x16, [x14]
        umull2  v16.2d, v19.4s, v4.4s
        csel    x6, x15, x6, hi
        umlal   v16.2d, v20.2s, v4.2s
        csel    x7, x16, x7, hi
        ldp     x15, x16, [x14, #16]
        ldur    q4, [x4, #24]
        csel    x8, x15, x8, hi
        umlal2  v5.2d, v17.4s, v4.4s
        csel    x9, x16, x9, hi
        umlal2  v6.2d, v18.4s, v4.4s
        ldp     x15, x16, [x14, #32]
        umlal2  v8.2d, v19.4s, v4.4s
        csel    x10, x15, x10, hi
        umlal2  v16.2d, v20.4s, v4.4s
        csel    x11, x16, x11, hi
        ldur    q4, [x4, #168]
        ldp     x15, x16, [x14, #48]
        umlal   v5.2d, v18.2s, v4.2s
        csel    x12, x15, x12, hi
        umlal   v6.2d, v19.2s, v4.2s
        csel    x13, x16, x13, hi
        umlal   v8.2d, v20.2s, v4.2s
        add     x14, x14, #192
        cmp     x2, #15
        ldur    q4, [x4, #152]
        ldp     x15, x16, [x14]
        umlal2  v5.2d, v18.4s, v4.4s
        csel    x6, x15, x6, hi
        umlal   v5.2d, v19.2s, v4.2s
        csel    x7, x16, x7, hi
        umlal2  v6.2d, v19.4s, v4.4s
        ldp     x15, x16, [x14, #16]
        umlal   v6.2d, v20.2s, v4.2s
        csel    x8, x15, x8, hi
        umlal2  v8.2d, v20.4s, v4.4s
        csel    x9, x16, x9, hi
        ldur    q4, [x4, #136]
        ldp     x15, x16, [x14, #32]
        umlal2  v5.2d, v19.4s, v4.4s
        csel    x10, x15, x10, hi
        umlal   v5.2d, v20.2s, v4.2s
        csel    x11, x16, x11, hi
        ldp     x15, x16, [x14, #48]
        umlal2  v6.2d, v20.4s, v4.4s
        csel    x12, x15, x12, hi
        ldur    q4, [x4, #120]
        csel    x13, x16, x13, hi
        umlal2  v5.2d, v20.4s, v4.4s
        add     x14, x14, #192
        ldur    q4, [x4, #56]
        cmp     x2, #16
        umlal   v6.2d, v17.2s, v4.2s
        ldp     x15, x16, [x14]
        umlal2  v8.2d, v17.4s, v4.4s
        csel    x6, x15, x6, hi
        umlal   v8.2d, v18.2s, v4.2s
        csel    x7, x16, x7, hi
        umlal2  v16.2d, v18.4s, v4.4s
        ldp     x15, x16, [x14, #16]
        csel    x8, x15, x8, hi
        umlal   v16.2d, v19.2s, v4.2s
        csel    x9, x16, x9, hi
        ldur    q4, [x4, #72]
        ldp     x15, x16, [x14, #32]
        umlal   v8.2d, v17.2s, v4.2s
        csel    x10, x15, x10, hi
        umlal2  v16.2d, v17.4s, v4.4s
        csel    x11, x16, x11, hi
        umlal   v16.2d, v18.2s, v4.2s
        ldp     x15, x16, [x14, #48]
        ldur    q4, [x4, #88]
        csel    x4, x15, x12, hi
        umlal   v16.2d, v17.2s, v4.2s
        csel    x12, x16, x13, hi
        sub     v4.2d, v5.2d, v21.2d
        add     x13, x14, #192
        sub     v5.2d, v6.2d, v22.2d
        cmp     x2, #17
        ldp     x14, x15, [x13]
        sub     v6.2d, v8.2d, v23.2d
        csel    x6, x14, x6, hi
        sub     v8.2d, v16.2d, v24.2d
        csel    x7, x15, x7, hi
        movi    v16.2d, #0xffffffff
        ldp     x14, x15, [x13, #16]
        ushr    v16.2d, v16.2d, #4
        csel    x8, x14, x8, hi
        usra    v0.2d, v7.2d, #28
        csel    x9, x15, x9, hi
        and     v7.16b, v7.16b, v16.16b
        ldp     x14, x15, [x13, #32]
        usra    v4.2d, v9.2d, #28
        csel    x10, x14, x10, hi
        and     v9.16b, v9.16b, v16.16b
        csel    x11, x15, x11, hi
        usra    v13.2d, v0.2d, #28
        ldp     x14, x15, [x13, #48]
        csel    x4, x14, x4, hi
        and     v0.16b, v0.16b, v16.16b
        csel    x12, x15, x12, hi
        usra    v10.2d, v4.2d, #28
        add     x13, x13, #192
        and     v4.16b, v4.16b, v16.16b
        cmp     x2, #18
        usra    v1.2d, v13.2d, #28
        ldp     x14, x15, [x13]
        and     v13.16b, v13.16b, v16.16b
        csel    x6, x14, x6, hi
        usra    v5.2d, v10.2d, #28
        csel    x7, x15, x7, hi
        and     v10.16b, v10.16b, v16.16b
        ldp     x14, x15, [x13, #16]
        usra    v14.2d, v1.2d, #28
        csel    x8, x14, x8, hi
        csel    x9, x15, x9, hi
        and     v1.16b, v1.16b, v16.16b
        ldp     x14, x15, [x13, #32]
        usra    v11.2d, v5.2d, #28
        csel    x10, x14, x10, hi
        and     v5.16b, v5.16b, v16.16b
        csel    x11, x15, x11, hi
        usra    v2.2d, v14.2d, #28
        ldp     x14, x15, [x13, #48]
        and     v14.16b, v14.16b, v16.16b
        csel    x4, x14, x4, hi
        usra    v6.2d, v11.2d, #28
        csel    x12, x15, x12, hi
        and     v11.16b, v11.16b, v16.16b
        add     x13, x13, #192
        usra    v15.2d, v2.2d, #28
        cmp     x2, #19
        and     v2.16b, v2.16b, v16.16b
        ldp     x14, x15, [x13]
        csel    x6, x14, x6, hi
        usra    v12.2d, v6.2d, #28
        csel    x7, x15, x7, hi
        and     v6.16b, v6.16b, v16.16b
        ldp     x14, x15, [x13, #16]
        usra    v3.2d, v15.2d, #28
        csel    x8, x14, x8, hi
        and     v15.16b, v15.16b, v16.16b
        csel    x9, x15, x9, hi
        usra    v8.2d, v12.2d, #28
        ldp     x14, x15, [x13, #32]
        and     v12.16b, v12.16b, v16.16b
        csel    x10, x14, x10, hi
        usra    v9.2d, v3.2d, #28
        csel    x11, x15, x11, hi
        usra    v9.2d, v8.2d, #28
        ldp     x14, x15, [x13, #48]
        usra    v7.2d, v8.2d, #28
        csel    x4, x14, x4, hi
        csel    x12, x15, x12, hi
        and     v3.16b, v3.16b, v16.16b
        add     x13, x13, #192
        and     v8.16b, v8.16b, v16.16b
        cmp     x2, #20
        usra    v0.2d, v7.2d, #28
        ldp     x14, x15, [x13]
        and     v7.16b, v7.16b, v16.16b
        csel    x6, x14, x6, hi
        usra    v4.2d, v9.2d, #28
        csel    x7, x15, x7, hi
        and     v9.16b, v9.16b, v16.16b
        ldp     x14, x15, [x13, #16]
        uzp1    v0.4s, v7.4s, v0.4s
        csel    x8, x14, x8, hi
        uzp1    v1.4s, v13.4s, v1.4s
        csel    x9, x15, x9, hi
        ldp     x14, x15, [x13, #32]
        uzp1    v2.4s, v14.4s, v2.4s
        csel    x10, x14, x10, hi
        uzp1    v3.4s, v15.4s, v3.4s
        csel    x11, x15, x11, hi
        uzp1    v4.4s, v9.4s, v4.4s
        ldp     x14, x15, [x13, #48]
        uzp1    v5.4s, v10.4s, v5.4s
        csel    x4, x14, x4, hi
        uzp1    v6.4s, v11.4s, v6.4s
        csel    x12, x15, x12, hi
        uzp1    v7.4s, v12.4s, v8.4s
        add     x13, x13, #192
        stp     q0, q1, [sp, #0]
        cmp     x2, #21
        stp     q2, q3, [sp, #32]
        ldp     x14, x15, [x13]
        stp     q4, q5, [sp, #64]
        csel    x6, x14, x6, hi
        csel    x7, x15, x7, hi
        stp     q6, q7, [sp, #96]
        ldp     x14, x15, [x13, #16]
        ldp     q0, q1, [x0, #0]
        csel    x8, x14, x8, hi
        ldp     q2, q3, [x0, #32]
        csel    x9, x15, x9, hi
        ldp     q4, q5, [x0, #64]
        ldp     x14, x15, [x13, #32]
        ldp     q6, q7, [x0, #96]
        csel    x10, x14, x10, hi
        ldp     q8, q9, [x0, #192]
        csel    x11, x15, x11, hi
        ldp     q10, q11, [x0, #224]
        ldp     x14, x15, [x13, #48]
        add     v0.4s, v0.4s, v4.4s
        csel    x4, x14, x4, hi
        add     v1.4s, v1.4s, v5.4s
        csel    x12, x15, x12, hi
        add     x13, x13, #192
        add     v2.4s, v2.4s, v6.4s
        cmp     x2, #22
        add     v3.4s, v3.4s, v7.4s
        ldp     x14, x15, [x13]
        zip1    v4.4s, v8.4s, v0.4s
        csel    x6, x14, x6, hi
        zip2    v0.4s, v8.4s, v0.4s
        csel    x7, x15, x7, hi
        zip1    v5.4s, v9.4s, v1.4s
        ldp     x14, x15, [x13, #16]
        zip2    v1.4s, v9.4s, v1.4s
        csel    x8, x14, x8, hi
        zip1    v6.4s, v10.4s, v2.4s
        csel    x9, x15, x9, hi
        zip2    v2.4s, v10.4s, v2.4s
        ldp     x14, x15, [x13, #32]
        zip1    v7.4s, v11.4s, v3.4s
        csel    x10, x14, x10, hi
        csel    x11, x15, x11, hi
        zip2    v3.4s, v11.4s, v3.4s
        ldp     x14, x15, [x13, #48]
        ldur    q8, [x5, #-112]
        csel    x4, x14, x4, hi
        umull   v9.2d, v4.2s, v8.2s
        csel    x12, x15, x12, hi
        umull2  v10.2d, v4.4s, v8.4s
        add     x13, x13, #192
        umlal   v10.2d, v0.2s, v8.2s
        cmp     x2, #23
        umull2  v11.2d, v0.4s, v8.4s
        ldp     x14, x15, [x13]
        umlal   v11.2d, v5.2s, v8.2s
        csel    x6, x14, x6, hi
        umull2  v12.2d, v5.4s, v8.4s
        csel    x7, x15, x7, hi
        ldp     x14, x15, [x13, #16]
        umlal   v12.2d, v1.2s, v8.2s
        csel    x8, x14, x8, hi
        ldur    q8, [x5, #-48]
        csel    x9, x15, x9, hi
        umull   v13.2d, v6.2s, v8.2s
        ldp     x14, x15, [x13, #32]
        umlal2  v9.2d, v1.4s, v8.4s
        csel    x10, x14, x10, hi
        umull2  v14.2d, v6.4s, v8.4s
        csel    x11, x15, x11, hi
        umlal   v14.2d, v2.2s, v8.2s
        ldp     x14, x15, [x13, #48]
        umull2  v15.2d, v2.4s, v8.4s
        csel    x4, x14, x4, hi
        umlal   v15.2d, v7.2s, v8.2s
        csel    x12, x15, x12, hi
        umull2  v16.2d, v7.4s, v8.4s
        add     x13, x13, #192
        cmp     x2, #24
        umlal   v16.2d, v3.2s, v8.2s
        ldp     x14, x15, [x13]
        ldr     q8, [x5, #0]
        csel    x6, x14, x6, hi
        umlal2  v9.2d, v4.4s, v8.4s
        csel    x7, x15, x7, hi
        umlal   v9.2d, v0.2s, v8.2s
        ldp     x14, x15, [x13, #16]
        umlal2  v10.2d, v0.4s, v8.4s
        csel    x8, x14, x8, hi
        umlal   v10.2d, v5.2s, v8.2s
        csel    x9, x15, x9, hi
        umlal2  v11.2d, v5.4s, v8.4s
        ldp     x14, x15, [x13, #32]
        umlal   v11.2d, v1.2s, v8.2s
        csel    x10, x14, x10, hi
        umlal   v16.2d, v6.2s, v8.2s
        csel    x11, x15, x11, hi
        ldp     x14, x15, [x13, #48]
        umlal2  v12.2d, v1.4s, v8.4s
        csel    x4, x14, x4, hi
        ldr     q8, [x5, #80]
        csel    x12, x15, x12, hi
        umlal2  v13.2d, v6.4s, v8.4s
        add     x13, x13, #192
        umlal   v13.2d, v2.2s, v8.2s
        cmp     x2, #25
        umlal2  v14.2d, v2.4s, v8.4s
        ldp     x14, x15, [x13]
        umlal   v14.2d, v7.2s, v8.2s
        csel    x6, x14, x6, hi
        umlal2  v15.2d, v7.4s, v8.4s
        csel    x7, x15, x7, hi
        umlal   v15.2d, v3.2s, v8.2s
        ldp     x14, x15, [x13, #16]
        csel    x8, x14, x8, hi
        umlal2  v16.2d, v3.4s, v8.4s
        csel    x9, x15, x9, hi
        ldur    q8, [x5, #-16]
        ldp     x14, x15, [x13, #32]
        umlal2  v9.2d, v0.4s, v8.4s
        csel    x10, x14, x10, hi
        umlal   v9.2d, v5.2s, v8.2s
        csel    x11, x15, x11, hi
        umlal2  v10.2d, v5.4s, v8.4s
        ldp     x14, x15, [x13, #48]
        umlal   v10.2d, v1.2s, v8.2s
        csel    x4, x14, x4, hi
        umlal   v15.2d, v6.2s, v8.2s
        csel    x12, x15, x12, hi
        umlal2  v11.2d, v1.4s, v8.4s
        add     x13, x13, #192
        umlal2  v16.2d, v6.4s, v8.4s
        cmp     x2, #26
        ldp     x14, x15, [x13]
        umlal   v16.2d, v2.2s, v8.2s
        csel    x6, x14, x6, hi
        ldr     q8, [x5, #64]
        csel    x7, x15, x7, hi
        umlal2  v13.2d, v2.4s, v8.4s
        ldp     x14, x15, [x13, #16]
        umlal   v13.2d, v7.2s, v8.2s
        csel    x8, x14, x8, hi
        umlal2  v14.2d, v7.4s, v8.4s
        csel    x9, x15, x9, hi
        umlal   v14.2d, v3.2s, v8.2s
        ldp     x14, x15, [x13, #32]
        umlal2  v15.2d, v3.4s, v8.4s
        csel    x10, x14, x10, hi
        ldur    q8, [x5, #-32]
        csel    x11, x15, x11, hi
        umlal2  v9.2d, v5.4s, v8.4s
        ldp     x14, x15, [x13, #48]
        csel    x4, x14, x4, hi
        umlal   v9.2d, v1.2s, v8.2s
        csel    x12, x15, x12, hi
        umlal   v14.2d, v6.2s, v8.2s
        add     x13, x13, #192
        umlal2  v10.2d, v1.4s, v8.4s
        cmp     x2, #27
        umlal2  v15.2d, v6.4s, v8.4s
        ldp     x14, x15, [x13]
        umlal   v15.2d, v2.2s, v8.2s
        csel    x6, x14, x6, hi
        umlal2  v16.2d, v2.4s, v8.4s
        csel    x7, x15, x7, hi
        umlal   v16.2d, v7.2s, v8.2s
        ldp     x14, x15, [x13, #16]
        ldr     q8, [x5, #48]
        csel    x8, x14, x8, hi
        csel    x9, x15, x9, hi
        umlal2  v13.2d, v7.4s, v8.4s
        ldp     x14, x15, [x13, #32]
        umlal   v13.2d, v3.2s, v8.2s
        csel    x10, x14, x10, hi
        umlal2  v14.2d, v3.4s, v8.4s
        csel    x11, x15, x11, hi
        ldr     q8, [x5, #32]
        ldp     x14, x15, [x13, #48]
        umlal2  v13.2d, v3.4s, v8.4s
        csel    x4, x14, x4, hi
        ldur    q8, [x5, #-96]
        csel    x12, x15, x12, hi
        umlal   v10.2d, v4.2s, v8.2s
        add     x13, x13, #192
        umlal2  v11.2d, v4.4s, v8.4s
        cmp     x2, #28
        umlal   v11.2d, v0.2s, v8.2s
        ldp     x14, x15, [x13]
        csel    x6, x14, x6, hi
        umlal2  v12.2d, v0.4s, v8.4s
        csel    x7, x15, x7, hi
        umlal   v12.2d, v5.2s, v8.2s
        ldp     x14, x15, [x13, #16]
        ldur    q8, [x5, #-80]
        csel    x8, x14, x8, hi
        umlal   v11.2d, v4.2s, v8.2s
        csel    x9, x15, x9, hi
        umlal2  v12.2d, v4.4s, v8.4s
        ldp     x14, x15, [x13, #32]
        umlal   v12.2d, v0.2s, v8.2s
        csel    x10, x14, x10, hi
        ldur    q8, [x5, #-64]
        csel    x11, x15, x11, hi
        umlal   v12.2d, v4.2s, v8.2s
        ldp     x14, x15, [x13, #48]
        add     v8.2d, v13.2d, v9.2d
        csel    x4, x14, x4, hi
        csel    x12, x15, x12, hi
        add     v13.2d, v14.2d, v10.2d
        add     x13, x13, #192
        add     v14.2d, v15.2d, v11.2d
        cmp     x2, #29
        add     v15.2d, v16.2d, v12.2d
        ldp     x14, x15, [x13]
        ldr     q16, [x5, #32]
        csel    x6, x14, x6, hi
        add     v17.4s, v4.4s, v6.4s
        csel    x7, x15, x7, hi
        add     v18.4s, v0.4s, v2.4s
        ldp     x14, x15, [x13, #16]
        add     v19.4s, v5.4s, v7.4s
        csel    x8, x14, x8, hi
        add     v20.4s, v1.4s, v3.4s
        csel    x9, x15, x9, hi
        umull   v21.2d, v17.2s, v16.2s
        ldp     x14, x15, [x13, #32]
        csel    x10, x14, x10, hi
        umull2  v22.2d, v17.4s, v16.4s
        csel    x11, x15, x11, hi
        umlal   v22.2d, v18.2s, v16.2s
        ldp     x14, x15, [x13, #48]
        umull2  v23.2d, v18.4s, v16.4s
        csel    x4, x14, x4, hi
        umlal   v23.2d, v19.2s, v16.2s
        csel    x12, x15, x12, hi
        umull2  v24.2d, v19.4s, v16.4s
        add     x13, x13, #192
        umlal   v24.2d, v20.2s, v16.2s
        cmp     x2, #30
        ldr     q16, [x5, #160]
        ldp     x14, x15, [x13]
        umlal2  v21.2d, v17.4s, v16.4s
        csel    x6, x14, x6, hi
        csel    x7, x15, x7, hi
        umlal   v21.2d, v18.2s, v16.2s
        ldp     x14, x15, [x13, #16]
        umlal2  v22.2d, v18.4s, v16.4s
        csel    x8, x14, x8, hi
        umlal   v22.2d, v19.2s, v16.2s
        csel    x9, x15, x9, hi
        umlal2  v23.2d, v19.4s, v16.4s
        ldp     x14, x15, [x13, #32]
        umlal   v23.2d, v20.2s, v16.2s
        csel    x10, x14, x10, hi
        umlal2  v24.2d, v20.4s, v16.4s
        csel    x11, x15, x11, hi
        ldr     q16, [x5, #144]
        ldp     x14, x15, [x13, #48]
        umlal2  v21.2d, v18.4s, v16.4s
        csel    x4, x14, x4, hi
        umlal   v21.2d, v19.2s, v16.2s
        csel    x12, x15, x12, hi
        add     x13, x13, #192
        umlal2  v22.2d, v19.4s, v16.4s
        cmp     x2, #31
        umlal   v22.2d, v20.2s, v16.2s
        ldp     x14, x15, [x13]
        umlal2  v23.2d, v20.4s, v16.4s
        csel    x6, x14, x6, hi
        ldr     q16, [x5, #128]
        csel    x7, x15, x7, hi
        umlal2  v21.2d, v19.4s, v16.4s
        ldp     x14, x15, [x13, #16]
        umlal   v21.2d, v20.2s, v16.2s
        csel    x8, x14, x8, hi
        umlal2  v22.2d, v20.4s, v16.4s
        csel    x9, x15, x9, hi
        ldr     q16, [x5, #112]
        ldp     x14, x15, [x13, #32]
        umlal2  v21.2d, v20.4s, v16.4s
        csel    x10, x14, x10, hi
        csel    x11, x15, x11, hi
        ldr     q16, [x5, #48]
        ldp     x13, x14, [x13, #48]
        umlal   v22.2d, v17.2s, v16.2s
        csel    x4, x13, x4, hi
        umlal2  v23.2d, v17.4s, v16.4s
        csel    x12, x14, x12, hi
        umlal   v23.2d, v18.2s, v16.2s
        cmp     x3, #0
        umlal2  v24.2d, v18.4s, v16.4s
        movz    x13, #0xfffe, lsl #0
        movk    x13, #0x1fff, lsl #16
        movk    x13, #0xfffe, lsl #32
        movk    x13, #0x1fff, lsl #48
        umlal   v24.2d, v19.2s, v16.2s
        sub     x14, x13, x6
        ldr     q16, [x5, #64]
        csel    x6, x14, x6, ne
        umlal   v23.2d, v17.2s, v16.2s
        sub     x14, x13, x7
        csel    x7, x14, x7, ne
        umlal2  v24.2d, v17.4s, v16.4s
        sub     x14, x13, x8
        umlal   v24.2d, v18.2s, v16.2s
        csel    x8, x14, x8, ne
        ldr     q16, [x5, #80]
        sub     x14, x13, x9
        umlal   v24.2d, v17.2s, v16.2s
        csel    x9, x14, x9, ne
        sub     v9.2d, v21.2d, v9.2d
        movz    x14, #0xfffc, lsl #0
        movk    x14, #0x1fff, lsl #16
        movk    x14, #0xfffe, lsl #32
        movk    x14, #0x1fff, lsl #48
        sub     v10.2d, v22.2d, v10.2d
        sub     x15, x14, x10
        sub     v11.2d, v23.2d, v11.2d
        csel    x10, x15, x10, ne
        sub     v12.2d, v24.2d, v12.2d
        sub     x15, x13, x11
        ldur    q16, [x5, #-104]
        csel    x11, x15, x11, ne
        sub     x15, x13, x4
        umull   v21.2d, v4.2s, v16.2s
        csel    x4, x15, x4, ne
        umull2  v22.2d, v4.4s, v16.4s
        sub     x15, x13, x12
        umlal   v22.2d, v0.2s, v16.2s
        csel    x12, x15, x12, ne
        umull2  v23.2d, v0.4s, v16.4s
        stp     x6, x7, [x0, #256]
        umlal   v23.2d, v5.2s, v16.2s
        stp     x8, x9, [x0, #272]
        umull2  v24.2d, v5.4s, v16.4s
        stp     x10, x11, [x0, #288]
        umlal   v24.2d, v1.2s, v16.2s
        stp     x4, x12, [x0, #304]
        ldur    q16, [x5, #-40]
        ldp     x4, x6, [x1, #64]
        umull   v25.2d, v6.2s, v16.2s
        ldp     x7, x8, [x1, #80]
        ldp     x9, x10, [x1, #96]
        umlal2  v21.2d, v1.4s, v16.4s
        ldp     x11, x12, [x1, #112]
        umull2  v26.2d, v6.4s, v16.4s
        add     x15, x1, #192
        umlal   v26.2d, v2.2s, v16.2s
        cmp     x2, #1
        umull2  v27.2d, v2.4s, v16.4s
        ldp     x16, x17, [x15, #64]
        umlal   v27.2d, v7.2s, v16.2s
        csel    x4, x16, x4, hi
        umull2  v28.2d, v7.4s, v16.4s
        csel    x6, x17, x6, hi
        umlal   v28.2d, v3.2s, v16.2s
        ldp     x16, x17, [x15, #80]
        ldur    q16, [x5, #-120]
        csel    x7, x16, x7, hi
        csel    x8, x17, x8, hi
        umlal2  v21.2d, v4.4s, v16.4s
        ldp     x16, x17, [x15, #96]
        umlal2  v22.2d, v0.4s, v16.4s
        csel    x9, x16, x9, hi
        umlal2  v23.2d, v5.4s, v16.4s
        csel    x10, x17, x10, hi
        umlal2  v24.2d, v1.4s, v16.4s
        ldp     x16, x17, [x15, #112]
        ldur    q16, [x5, #-56]
        csel    x11, x16, x11, hi
        umlal2  v25.2d, v6.4s, v16.4s
        csel    x12, x17, x12, hi
        umlal2  v26.2d, v2.4s, v16.4s
        add     x15, x15, #192
        umlal2  v27.2d, v7.4s, v16.4s
        cmp     x2, #2
        umlal   v24.2d, v4.2s, v16.2s
        ldp     x16, x17, [x15, #64]
        csel    x4, x16, x4, hi
        umlal2  v28.2d, v3.4s, v16.4s
        csel    x6, x17, x6, hi
        ldur    q16, [x5, #8]
        ldp     x16, x17, [x15, #80]
        umlal   v21.2d, v0.2s, v16.2s
        csel    x7, x16, x7, hi
        umlal   v22.2d, v5.2s, v16.2s
        csel    x8, x17, x8, hi
        umlal   v23.2d, v1.2s, v16.2s
        ldp     x16, x17, [x15, #96]
        umlal   v28.2d, v6.2s, v16.2s
        csel    x9, x16, x9, hi
        ldur    q16, [x5, #88]
        csel    x10, x17, x10, hi
        umlal   v25.2d, v2.2s, v16.2s
        ldp     x16, x17, [x15, #112]
        umlal   v26.2d, v7.2s, v16.2s
        csel    x11, x16, x11, hi
        csel    x12, x17, x12, hi
        umlal   v27.2d, v3.2s, v16.2s
        add     x15, x15, #192
        ldur    q16, [x5, #-8]
        cmp     x2, #3
        umlal2  v21.2d, v0.4s, v16.4s
        ldp     x16, x17, [x15, #64]
        umlal   v21.2d, v5.2s, v16.2s
        csel    x4, x16, x4, hi
        umlal2  v22.2d, v5.4s, v16.4s
        csel    x6, x17, x6, hi
        umlal   v22.2d, v1.2s, v16.2s
        ldp     x16, x17, [x15, #80]
        umlal   v27.2d, v6.2s, v16.2s
        csel    x7, x16, x7, hi
        umlal2  v23.2d, v1.4s, v16.4s
        csel    x8, x17, x8, hi
        umlal2  v28.2d, v6.4s, v16.4s
        ldp     x16, x17, [x15, #96]
        csel    x9, x16, x9, hi
        umlal   v28.2d, v2.2s, v16.2s
        csel    x10, x17, x10, hi
        ldur    q16, [x5, #72]
        ldp     x16, x17, [x15, #112]
        umlal2  v25.2d, v2.4s, v16.4s
        csel    x11, x16, x11, hi
        umlal   v25.2d, v7.2s, v16.2s
        csel    x12, x17, x12, hi
        umlal2  v26.2d, v7.4s, v16.4s
        add     x15, x15, #192
        umlal   v26.2d, v3.2s, v16.2s
        cmp     x2, #4
        umlal2  v27.2d, v3.4s, v16.4s
        ldp     x16, x17, [x15, #64]
        ldur    q16, [x5, #-24]
        csel    x4, x16, x4, hi
        csel    x6, x17, x6, hi
        umlal2  v21.2d, v5.4s, v16.4s
        ldp     x16, x17, [x15, #80]
        umlal   v21.2d, v1.2s, v16.2s
        csel    x7, x16, x7, hi
        umlal   v26.2d, v6.2s, v16.2s
        csel    x8, x17, x8, hi
        umlal2  v22.2d, v1.4s, v16.4s
        ldp     x16, x17, [x15, #96]
        umlal2  v27.2d, v6.4s, v16.4s
        csel    x9, x16, x9, hi
        umlal   v27.2d, v2.2s, v16.2s
        csel    x10, x17, x10, hi
        umlal2  v28.2d, v2.4s, v16.4s
        ldp     x16, x17, [x15, #112]
        umlal   v28.2d, v7.2s, v16.2s
        csel    x11, x16, x11, hi
        ldur    q1, [x5, #56]
        csel    x12, x17, x12, hi
        add     x15, x15, #192
        umlal2  v25.2d, v7.4s, v1.4s
        cmp     x2, #5
        umlal   v25.2d, v3.2s, v1.2s
        ldp     x16, x17, [x15, #64]
        umlal2  v26.2d, v3.4s, v1.4s
        csel    x4, x16, x4, hi
        ldur    q1, [x5, #40]
        csel    x6, x17, x6, hi
        umlal2  v25.2d, v3.4s, v1.4s
        ldp     x16, x17, [x15, #80]
        ldur    q1, [x5, #-88]
        csel    x7, x16, x7, hi
        umlal   v22.2d, v4.2s, v1.2s
        csel    x8, x17, x8, hi
        umlal2  v23.2d, v4.4s, v1.4s
        ldp     x16, x17, [x15, #96]
        umlal   v23.2d, v0.2s, v1.2s
        csel    x9, x16, x9, hi
        csel    x10, x17, x10, hi
        umlal2  v24.2d, v0.4s, v1.4s
        ldp     x16, x17, [x15, #112]
        umlal   v24.2d, v5.2s, v1.2s
        csel    x11, x16, x11, hi
        ldur    q1, [x5, #-72]
        csel    x12, x17, x12, hi
        umlal   v23.2d, v4.2s, v1.2s
        add     x15, x15, #192
        umlal2  v24.2d, v4.4s, v1.4s
        cmp     x2, #6
        umlal   v24.2d, v0.2s, v1.2s
        ldp     x16, x17, [x15, #64]
        add     v0.2d, v25.2d, v21.2d
        csel    x4, x16, x4, hi
        add     v1.2d, v26.2d, v22.2d
        csel    x6, x17, x6, hi
        ldp     x16, x17, [x15, #80]
        add     v2.2d, v27.2d, v23.2d
        csel    x7, x16, x7, hi
        add     v3.2d, v28.2d, v24.2d
        csel    x8, x17, x8, hi
        ldur    q4, [x5, #40]
        ldp     x16, x17, [x15, #96]
        umull   v5.2d, v17.2s, v4.2s
        csel    x9, x16, x9, hi
        umull2  v6.2d, v17.4s, v4.4s
        csel    x10, x17, x10, hi
        umlal   v6.2d, v18.2s, v4.2s
        ldp     x16, x17, [x15, #112]
        umull2  v7.2d, v18.4s, v4.4s
        csel    x11, x16, x11, hi
        umlal   v7.2d, v19.2s, v4.2s
        csel    x12, x17, x12, hi
        umull2  v16.2d, v19.4s, v4.4s
        add     x15, x15, #192
        cmp     x2, #7
        umlal   v16.2d, v20.2s, v4.2s
        ldp     x16, x17, [x15, #64]
        ldur    q4, [x5, #24]
        csel    x4, x16, x4, hi
        umlal2  v5.2d, v17.4s, v4.4s
        csel    x6, x17, x6, hi
        umlal2  v6.2d, v18.4s, v4.4s
        ldp     x16, x17, [x15, #80]
        umlal2  v7.2d, v19.4s, v4.4s
        csel    x7, x16, x7, hi
        umlal2  v16.2d, v20.4s, v4.4s
        csel    x8, x17, x8, hi
        ldur    q4, [x5, #168]
        ldp     x16, x17, [x15, #96]
        umlal   v5.2d, v18.2s, v4.2s
        csel    x9, x16, x9, hi
        umlal   v6.2d, v19.2s, v4.2s
        csel    x10, x17, x10, hi
        ldp     x16, x17, [x15, #112]
        umlal   v7.2d, v20.2s, v4.2s
        csel    x11, x16, x11, hi
        ldur    q4, [x5, #152]
        csel    x12, x17, x12, hi
        umlal2  v5.2d, v18.4s, v4.4s
        add     x15, x15, #192
        umlal   v5.2d, v19.2s, v4.2s
        cmp     x2, #8
        umlal2  v6.2d, v19.4s, v4.4s
        ldp     x16, x17, [x15, #64]
        umlal   v6.2d, v20.2s, v4.2s
        csel    x4, x16, x4, hi
        umlal2  v7.2d, v20.4s, v4.4s
        csel    x6, x17, x6, hi
        ldur    q4, [x5, #136]
        ldp     x16, x17, [x15, #80]
        csel    x7, x16, x7, hi
        umlal2  v5.2d, v19.4s, v4.4s
        csel    x8, x17, x8, hi
        umlal   v5.2d, v20.2s, v4.2s
        ldp     x16, x17, [x15, #96]
        umlal2  v6.2d, v20.4s, v4.4s
        csel    x9, x16, x9, hi
        ldur    q4, [x5, #120]
        csel    x10, x17, x10, hi
        umlal2  v5.2d, v20.4s, v4.4s
        ldp     x16, x17, [x15, #112]
        ldur    q4, [x5, #56]
        csel    x11, x16, x11, hi
        umlal   v6.2d, v17.2s, v4.2s
        csel    x12, x17, x12, hi
        umlal2  v7.2d, v17.4s, v4.4s
        add     x15, x15, #192
        umlal   v7.2d, v18.2s, v4.2s
        cmp     x2, #9
        ldp     x16, x17, [x15, #64]
        umlal2  v16.2d, v18.4s, v4.4s
        csel    x4, x16, x4, hi
        umlal   v16.2d, v19.2s, v4.2s
        csel    x6, x17, x6, hi
        ldur    q4, [x5, #72]
        ldp     x16, x17, [x15, #80]
        umlal   v7.2d, v17.2s, v4.2s
        csel    x7, x16, x7, hi
        umlal2  v16.2d, v17.4s, v4.4s
        csel    x8, x17, x8, hi
        umlal   v16.2d, v18.2s, v4.2s
        ldp     x16, x17, [x15, #96]
        ldur    q4, [x5, #88]
        csel    x5, x16, x9, hi
        umlal   v16.2d, v17.2s, v4.2s
        csel    x9, x17, x10, hi
        sub     v4.2d, v5.2d, v21.2d
        ldp     x10, x16, [x15, #112]
        csel    x10, x10, x11, hi
        sub     v5.2d, v6.2d, v22.2d
        csel    x11, x16, x12, hi
        sub     v6.2d, v7.2d, v23.2d
        add     x12, x15, #192
        sub     v7.2d, v16.2d, v24.2d
        cmp     x2, #10
        movi    v16.2d, #0xffffffff
        ldp     x15, x16, [x12, #64]
        ushr    v16.2d, v16.2d, #4
        csel    x4, x15, x4, hi
        usra    v0.2d, v8.2d, #28
        csel    x6, x16, x6, hi
        and     v8.16b, v8.16b, v16.16b
        ldp     x15, x16, [x12, #80]
        usra    v4.2d, v9.2d, #28
        csel    x7, x15, x7, hi
        and     v9.16b, v9.16b, v16.16b
        csel    x8, x16, x8, hi
        ldp     x15, x16, [x12, #96]
        usra    v13.2d, v0.2d, #28
        csel    x5, x15, x5, hi
        and     v0.16b, v0.16b, v16.16b
        csel    x9, x16, x9, hi
        usra    v10.2d, v4.2d, #28
        ldp     x15, x16, [x12, #112]
        and     v4.16b, v4.16b, v16.16b
        csel    x10, x15, x10, hi
        usra    v1.2d, v13.2d, #28
        csel    x11, x16, x11, hi
        and     v13.16b, v13.16b, v16.16b
        add     x12, x12, #192
        usra    v5.2d, v10.2d, #28
        cmp     x2, #11
        and     v10.16b, v10.16b, v16.16b
        ldp     x15, x16, [x12, #64]
        csel    x4, x15, x4, hi
        usra    v14.2d, v1.2d, #28
        csel    x6, x16, x6, hi
        and     v1.16b, v1.16b, v16.16b
        ldp     x15, x16, [x12, #80]
        usra    v11.2d, v5.2d, #28
        csel    x7, x15, x7, hi
        and     v5.16b, v5.16b, v16.16b
        csel    x8, x16, x8, hi
        usra    v2.2d, v14.2d, #28
        ldp     x15, x16, [x12, #96]
        and     v14.16b, v14.16b, v16.16b
        csel    x5, x15, x5, hi
        usra    v6.2d, v11.2d, #28
        csel    x9, x16, x9, hi
        and     v11.16b, v11.16b, v16.16b
        ldp     x15, x16, [x12, #112]
        usra    v15.2d, v2.2d, #28
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        and     v2.16b, v2.16b, v16.16b
        add     x12, x12, #192
        usra    v12.2d, v6.2d, #28
        cmp     x2, #12
        and     v6.16b, v6.16b, v16.16b
        ldp     x15, x16, [x12, #64]
        usra    v3.2d, v15.2d, #28
        csel    x4, x15, x4, hi
        and     v15.16b, v15.16b, v16.16b
        csel    x6, x16, x6, hi
        usra    v7.2d, v12.2d, #28
        ldp     x15, x16, [x12, #80]
        and     v12.16b, v12.16b, v16.16b
        csel    x7, x15, x7, hi
        usra    v9.2d, v3.2d, #28
        csel    x8, x16, x8, hi
        usra    v9.2d, v7.2d, #28
        ldp     x15, x16, [x12, #96]
        csel    x5, x15, x5, hi
        usra    v8.2d, v7.2d, #28
        csel    x9, x16, x9, hi
        and     v3.16b, v3.16b, v16.16b
        ldp     x15, x16, [x12, #112]
        and     v7.16b, v7.16b, v16.16b
        csel    x10, x15, x10, hi
        usra    v0.2d, v8.2d, #28
        csel    x11, x16, x11, hi
        and     v8.16b, v8.16b, v16.16b
        add     x12, x12, #192
        usra    v4.2d, v9.2d, #28
        cmp     x2, #13
        and     v9.16b, v9.16b, v16.16b
        ldp     x15, x16, [x12, #64]
        uzp1    v0.4s, v8.4s, v0.4s
        csel    x4, x15, x4, hi
        csel    x6, x16, x6, hi
        uzp1    v1.4s, v13.4s, v1.4s
        ldp     x15, x16, [x12, #80]
        uzp1    v2.4s, v14.4s, v2.4s
        csel    x7, x15, x7, hi
        uzp1    v3.4s, v15.4s, v3.4s
        csel    x8, x16, x8, hi
        uzp1    v4.4s, v9.4s, v4.4s
        ldp     x15, x16, [x12, #96]
        uzp1    v5.4s, v10.4s, v5.4s
        csel    x5, x15, x5, hi
        uzp1    v6.4s, v11.4s, v6.4s
        csel    x9, x16, x9, hi
        uzp1    v7.4s, v12.4s, v7.4s
        ldp     x15, x16, [x12, #112]
        ldp     q8, q9, [sp, #0]
        csel    x10, x15, x10, hi
        ldp     q10, q11, [sp, #32]
        csel    x11, x16, x11, hi
        add     x12, x12, #192
        ldp     q12, q13, [sp, #64]
        cmp     x2, #14
        ldp     q14, q15, [sp, #96]
        ldp     x15, x16, [x12, #64]
        ldp     q16, q17, [x0, #128]
        csel    x4, x15, x4, hi
        ldp     q18, q19, [x0, #160]
        csel    x6, x16, x6, hi
        movi    v20.2d, #0xffffffffffffffff
        ldp     x15, x16, [x12, #80]
        ushr    v21.4s, v20.4s, #4
        csel    x7, x15, x7, hi
        shl     v21.4s, v21.4s, #1
        csel    x8, x16, x8, hi
        ushr    v20.4s, v20.4s, #5
        ldp     x15, x16, [x12, #96]
        shl     v20.4s, v20.4s, #2
        csel    x5, x15, x5, hi
        csel    x9, x16, x9, hi
        zip1    v20.2d, v20.2d, v21.2d
        ldp     x15, x16, [x12, #112]
        shl     v22.4s, v21.4s, #1
        csel    x10, x15, x10, hi
        shl     v23.4s, v20.4s, #1
        csel    x11, x16, x11, hi
        zip1    v24.4s, v16.4s, v16.4s
        add     x12, x12, #192
        trn2    v25.4s, v24.4s, v8.4s
        cmp     x2, #15
        trn1    v26.4s, v0.4s, v8.4s
        ldp     x15, x16, [x12, #64]
        add     v25.4s, v25.4s, v21.4s
        csel    x4, x15, x4, hi
        sub     v25.4s, v25.4s, v26.4s
        csel    x6, x16, x6, hi
        ldp     x15, x16, [x12, #80]
        rev64   v26.4s, v8.4s
        csel    x7, x15, x7, hi
        add     v8.4s, v8.4s, v26.4s
        csel    x8, x16, x8, hi
        sub     v8.4s, v22.4s, v8.4s
        ldp     x15, x16, [x12, #96]
        trn1    v8.4s, v8.4s, v0.4s
        csel    x5, x15, x5, hi
        trn2    v0.4s, v0.4s, v24.4s
        csel    x9, x16, x9, hi
        add     v0.4s, v0.4s, v8.4s
        ldp     x15, x16, [x12, #112]
        zip2    v8.4s, v16.4s, v16.4s
        csel    x10, x15, x10, hi
        trn2    v16.4s, v8.4s, v9.4s
        csel    x11, x16, x11, hi
        trn1    v24.4s, v1.4s, v9.4s
        add     x12, x12, #192
        cmp     x2, #16
        add     v16.4s, v16.4s, v21.4s
        ldp     x15, x16, [x12, #64]
        sub     v16.4s, v16.4s, v24.4s
        csel    x4, x15, x4, hi
        rev64   v24.4s, v9.4s
        csel    x6, x16, x6, hi
        add     v9.4s, v9.4s, v24.4s
        ldp     x15, x16, [x12, #80]
        sub     v9.4s, v22.4s, v9.4s
        csel    x7, x15, x7, hi
        trn1    v9.4s, v9.4s, v1.4s
        csel    x8, x16, x8, hi
        trn2    v1.4s, v1.4s, v8.4s
        ldp     x15, x16, [x12, #96]
        add     v1.4s, v1.4s, v9.4s
        csel    x5, x15, x5, hi
        zip1    v8.4s, v17.4s, v17.4s
        csel    x9, x16, x9, hi
        ldp     x15, x16, [x12, #112]
        trn2    v9.4s, v8.4s, v10.4s
        csel    x10, x15, x10, hi
        trn1    v24.4s, v2.4s, v10.4s
        csel    x11, x16, x11, hi
        add     v9.4s, v9.4s, v21.4s
        add     x12, x12, #192
        sub     v9.4s, v9.4s, v24.4s
        cmp     x2, #17
        rev64   v24.4s, v10.4s
        ldp     x15, x16, [x12, #64]
        add     v10.4s, v10.4s, v24.4s
        csel    x4, x15, x4, hi
        sub     v10.4s, v22.4s, v10.4s
        csel    x6, x16, x6, hi
        trn1    v10.4s, v10.4s, v2.4s
        ldp     x15, x16, [x12, #80]
        trn2    v2.4s, v2.4s, v8.4s
        csel    x7, x15, x7, hi
        csel    x8, x16, x8, hi
        add     v2.4s, v2.4s, v10.4s
        ldp     x15, x16, [x12, #96]
        zip2    v8.4s, v17.4s, v17.4s
        csel    x5, x15, x5, hi
        trn2    v10.4s, v8.4s, v11.4s
        csel    x9, x16, x9, hi
        trn1    v17.4s, v3.4s, v11.4s
        ldp     x15, x16, [x12, #112]
        add     v10.4s, v10.4s, v21.4s
        csel    x10, x15, x10, hi
        sub     v10.4s, v10.4s, v17.4s
        csel    x11, x16, x11, hi
        rev64   v17.4s, v11.4s
        add     x12, x12, #192
        add     v11.4s, v11.4s, v17.4s
        cmp     x2, #18
        ldp     x15, x16, [x12, #64]
        sub     v11.4s, v22.4s, v11.4s
        csel    x4, x15, x4, hi
        trn1    v11.4s, v11.4s, v3.4s
        csel    x6, x16, x6, hi
        trn2    v3.4s, v3.4s, v8.4s
        ldp     x15, x16, [x12, #80]
        add     v3.4s, v3.4s, v11.4s
        csel    x7, x15, x7, hi
        zip1    v8.4s, v18.4s, v18.4s
        csel    x8, x16, x8, hi
        trn2    v11.4s, v8.4s, v12.4s
        ldp     x15, x16, [x12, #96]
        trn1    v17.4s, v4.4s, v12.4s
        csel    x5, x15, x5, hi
        add     v11.4s, v11.4s, v20.4s
        csel    x9, x16, x9, hi
        sub     v11.4s, v11.4s, v17.4s
        ldp     x15, x16, [x12, #112]
        csel    x10, x15, x10, hi
        rev64   v17.4s, v12.4s
        csel    x11, x16, x11, hi
        add     v12.4s, v12.4s, v17.4s
        add     x12, x12, #192
        sub     v12.4s, v23.4s, v12.4s
        cmp     x2, #19
        trn1    v12.4s, v12.4s, v4.4s
        ldp     x15, x16, [x12, #64]
        trn2    v4.4s, v4.4s, v8.4s
        csel    x4, x15, x4, hi
        add     v4.4s, v4.4s, v12.4s
        csel    x6, x16, x6, hi
        zip2    v8.4s, v18.4s, v18.4s
        ldp     x15, x16, [x12, #80]
        trn2    v12.4s, v8.4s, v13.4s
        csel    x7, x15, x7, hi
        trn1    v17.4s, v5.4s, v13.4s
        csel    x8, x16, x8, hi
        ldp     x15, x16, [x12, #96]
        add     v12.4s, v12.4s, v21.4s
        csel    x5, x15, x5, hi
        sub     v12.4s, v12.4s, v17.4s
        csel    x9, x16, x9, hi
        rev64   v17.4s, v13.4s
        ldp     x15, x16, [x12, #112]
        add     v13.4s, v13.4s, v17.4s
        csel    x10, x15, x10, hi
        sub     v13.4s, v22.4s, v13.4s
        csel    x11, x16, x11, hi
        trn1    v13.4s, v13.4s, v5.4s
        add     x12, x12, #192
        trn2    v5.4s, v5.4s, v8.4s
        cmp     x2, #20
        add     v5.4s, v5.4s, v13.4s
        ldp     x15, x16, [x12, #64]
        csel    x4, x15, x4, hi
        zip1    v8.4s, v19.4s, v19.4s
        csel    x6, x16, x6, hi
        trn2    v13.4s, v8.4s, v14.4s
        ldp     x15, x16, [x12, #80]
        trn1    v17.4s, v6.4s, v14.4s
        csel    x7, x15, x7, hi
        add     v13.4s, v13.4s, v21.4s
        csel    x8, x16, x8, hi
        sub     v13.4s, v13.4s, v17.4s
        ldp     x15, x16, [x12, #96]
        rev64   v17.4s, v14.4s
        csel    x5, x15, x5, hi
        add     v14.4s, v14.4s, v17.4s
        csel    x9, x16, x9, hi
        sub     v14.4s, v22.4s, v14.4s
        ldp     x15, x16, [x12, #112]
        trn1    v14.4s, v14.4s, v6.4s
        csel    x10, x15, x10, hi
        csel    x11, x16, x11, hi
        trn2    v6.4s, v6.4s, v8.4s
        add     x12, x12, #192
        add     v6.4s, v6.4s, v14.4s
        cmp     x2, #21
        zip2    v8.4s, v19.4s, v19.4s
        ldp     x15, x16, [x12, #64]
        trn2    v14.4s, v8.4s, v15.4s
        csel    x4, x15, x4, hi
        trn1    v17.4s, v7.4s, v15.4s
        csel    x6, x16, x6, hi
        add     v14.4s, v14.4s, v21.4s
        ldp     x15, x16, [x12, #80]
        sub     v14.4s, v14.4s, v17.4s
        csel    x7, x15, x7, hi
        rev64   v17.4s, v15.4s
        csel    x8, x16, x8, hi
        add     v15.4s, v15.4s, v17.4s
        ldp     x15, x16, [x12, #96]
        csel    x5, x15, x5, hi
        sub     v15.4s, v22.4s, v15.4s
        csel    x9, x16, x9, hi
        trn1    v15.4s, v15.4s, v7.4s
        ldp     x15, x16, [x12, #112]
        trn2    v7.4s, v7.4s, v8.4s
        csel    x10, x15, x10, hi
        add     v7.4s, v7.4s, v15.4s
        csel    x11, x16, x11, hi
        add     x15, sp, #1952
        add     x12, x12, #192
        add     v8.4s, v25.4s, v11.4s
        cmp     x2, #22
        add     v15.4s, v16.4s, v12.4s
        ldp     x16, x17, [x12, #64]
        add     v17.4s, v9.4s, v13.4s
        csel    x4, x16, x4, hi
        csel    x6, x17, x6, hi
        add     v18.4s, v10.4s, v14.4s
        ldp     x16, x17, [x12, #80]
        add     v19.4s, v8.4s, v11.4s
        csel    x7, x16, x7, hi
        add     v20.4s, v15.4s, v12.4s
        csel    x8, x17, x8, hi
        add     v21.4s, v17.4s, v13.4s
        ldp     x16, x17, [x12, #96]
        add     v22.4s, v18.4s, v14.4s
        csel    x5, x16, x5, hi
        stp     q25, q16, [x15, #-112]
        csel    x9, x17, x9, hi
        stp     q9, q10, [x15, #-80]
        ldp     x16, x17, [x12, #112]
        stp     q11, q12, [x15, #-48]
        csel    x10, x16, x10, hi
        stp     q13, q14, [x15, #-16]
        csel    x11, x17, x11, hi
        add     x12, x12, #192
        stp     q8, q15, [x15, #32]
        cmp     x2, #23
        stp     q17, q18, [x15, #64]
        ldp     x16, x17, [x12, #64]
        stp     q19, q20, [x15, #112]
        csel    x4, x16, x4, hi
        stp     q21, q22, [x15, #144]
        csel    x6, x17, x6, hi
        movi    v8.2d, #0xffffffffffffffff
        ldp     x16, x17, [x12, #80]
        ushr    v8.4s, v8.4s, #4
        csel    x7, x16, x7, hi
        ushr    v9.4s, v0.4s, #28
        csel    x8, x17, x8, hi
        ushr    v10.4s, v1.4s, #28
        ldp     x16, x17, [x12, #96]
        ushr    v11.4s, v2.4s, #28
        csel    x5, x16, x5, hi
        csel    x9, x17, x9, hi
        ushr    v12.4s, v3.4s, #28
        ldp     x16, x17, [x12, #112]
        ushr    v13.4s, v4.4s, #28
        csel    x10, x16, x10, hi
        ushr    v14.4s, v5.4s, #28
        csel    x11, x17, x11, hi
        ushr    v15.4s, v6.4s, #28
        add     x12, x12, #192
        ushr    v16.4s, v7.4s, #28
        cmp     x2, #24
        and     v0.16b, v0.16b, v8.16b
        ldp     x16, x17, [x12, #64]
        and     v1.16b, v1.16b, v8.16b
        csel    x4, x16, x4, hi
        and     v2.16b, v2.16b, v8.16b
        csel    x6, x17, x6, hi
        and     v3.16b, v3.16b, v8.16b
        ldp     x16, x17, [x12, #80]
        csel    x7, x16, x7, hi
        and     v4.16b, v4.16b, v8.16b
        csel    x8, x17, x8, hi
        and     v5.16b, v5.16b, v8.16b
        ldp     x16, x17, [x12, #96]
        and     v6.16b, v6.16b, v8.16b
        csel    x5, x16, x5, hi
        and     v7.16b, v7.16b, v8.16b
        csel    x9, x17, x9, hi
        ext     v8.16b, v16.16b, v9.16b, #8
        ldp     x16, x17, [x12, #112]
        add     v0.4s, v0.4s, v8.4s
        csel    x10, x16, x10, hi
        ext     v8.16b, v9.16b, v10.16b, #8
        csel    x11, x17, x11, hi
        add     v1.4s, v1.4s, v8.4s
        add     x12, x12, #192
        cmp     x2, #25
        ext     v8.16b, v10.16b, v11.16b, #8
        ldp     x16, x17, [x12, #64]
        add     v2.4s, v2.4s, v8.4s
        csel    x4, x16, x4, hi
        ext     v8.16b, v11.16b, v12.16b, #8
        csel    x6, x17, x6, hi
        add     v3.4s, v3.4s, v8.4s
        ldp     x16, x17, [x12, #80]
        add     v8.4s, v12.4s, v16.4s
        csel    x7, x16, x7, hi
        ext     v8.16b, v8.16b, v13.16b, #8
        csel    x8, x17, x8, hi
        add     v4.4s, v4.4s, v8.4s
        ldp     x16, x17, [x12, #96]
        ext     v8.16b, v13.16b, v14.16b, #8
        csel    x5, x16, x5, hi
        add     v5.4s, v5.4s, v8.4s
        csel    x9, x17, x9, hi
        ldp     x16, x17, [x12, #112]
        ext     v8.16b, v14.16b, v15.16b, #8
        csel    x10, x16, x10, hi
        add     v6.4s, v6.4s, v8.4s
        csel    x11, x17, x11, hi
        ext     v8.16b, v15.16b, v16.16b, #8
        add     x12, x12, #192
        add     v7.4s, v7.4s, v8.4s
        cmp     x2, #26
        stp     q0, q1, [sp, #128]
        ldp     x16, x17, [x12, #64]
        stp     q2, q3, [sp, #160]
        csel    x4, x16, x4, hi
        stp     q4, q5, [sp, #192]
        csel    x6, x17, x6, hi
        stp     q6, q7, [sp, #224]
        ldp     x16, x17, [x12, #80]
        ldur    q8, [x15, #-112]
        csel    x7, x16, x7, hi
        csel    x8, x17, x8, hi
        umull   v9.2d, v0.2s, v8.2s
        ldp     x16, x17, [x12, #96]
        umull2  v10.2d, v0.4s, v8.4s
        csel    x5, x16, x5, hi
        umlal   v10.2d, v1.2s, v8.2s
        csel    x9, x17, x9, hi
        umull2  v11.2d, v1.4s, v8.4s
        ldp     x16, x17, [x12, #112]
        umlal   v11.2d, v2.2s, v8.2s
        csel    x10, x16, x10, hi
        umull2  v12.2d, v2.4s, v8.4s
        csel    x11, x17, x11, hi
        umlal   v12.2d, v3.2s, v8.2s
        add     x12, x12, #192
        ldur    q8, [x15, #-48]
        cmp     x2, #27
        ldp     x16, x17, [x12, #64]
        umull   v13.2d, v4.2s, v8.2s
        csel    x4, x16, x4, hi
        umlal2  v9.2d, v3.4s, v8.4s
        csel    x6, x17, x6, hi
        umull2  v14.2d, v4.4s, v8.4s
        ldp     x16, x17, [x12, #80]
        umlal   v14.2d, v5.2s, v8.2s
        csel    x7, x16, x7, hi
        umull2  v15.2d, v5.4s, v8.4s
        csel    x8, x17, x8, hi
        umlal   v15.2d, v6.2s, v8.2s
        ldp     x16, x17, [x12, #96]
        umull2  v16.2d, v6.4s, v8.4s
        csel    x5, x16, x5, hi
        umlal   v16.2d, v7.2s, v8.2s
        csel    x9, x17, x9, hi
        ldr     q8, [x15, #0]
        ldp     x16, x17, [x12, #112]
        csel    x10, x16, x10, hi
        umlal2  v9.2d, v0.4s, v8.4s
        csel    x11, x17, x11, hi
        umlal   v9.2d, v1.2s, v8.2s
        add     x12, x12, #192
        umlal2  v10.2d, v1.4s, v8.4s
        cmp     x2, #28
        umlal   v10.2d, v2.2s, v8.2s
        ldp     x16, x17, [x12, #64]
        umlal2  v11.2d, v2.4s, v8.4s
        csel    x4, x16, x4, hi
        umlal   v11.2d, v3.2s, v8.2s
        csel    x6, x17, x6, hi
        umlal   v16.2d, v4.2s, v8.2s
        ldp     x16, x17, [x12, #80]
        umlal2  v12.2d, v3.4s, v8.4s
        csel    x7, x16, x7, hi
        ldr     q8, [x15, #80]
        csel    x8, x17, x8, hi
        ldp     x16, x17, [x12, #96]
        umlal2  v13.2d, v4.4s, v8.4s
        csel    x5, x16, x5, hi
        umlal   v13.2d, v5.2s, v8.2s
        csel    x9, x17, x9, hi
        umlal2  v14.2d, v5.4s, v8.4s
        ldp     x16, x17, [x12, #112]
        umlal   v14.2d, v6.2s, v8.2s
        csel    x10, x16, x10, hi
        umlal2  v15.2d, v6.4s, v8.4s
        csel    x11, x17, x11, hi
        umlal   v15.2d, v7.2s, v8.2s
        add     x12, x12, #192
        umlal2  v16.2d, v7.4s, v8.4s
        cmp     x2, #29
        ldur    q8, [x15, #-16]
        ldp     x16, x17, [x12, #64]
        csel    x4, x16, x4, hi
        umlal2  v9.2d, v1.4s, v8.4s
        csel    x6, x17, x6, hi
        umlal   v9.2d, v2.2s, v8.2s
        ldp     x16, x17, [x12, #80]
        umlal2  v10.2d, v2.4s, v8.4s
        csel    x7, x16, x7, hi
        umlal   v10.2d, v3.2s, v8.2s
        csel    x8, x17, x8, hi
        umlal   v15.2d, v4.2s, v8.2s
        ldp     x16, x17, [x12, #96]
        umlal2  v11.2d, v3.4s, v8.4s
        csel    x5, x16, x5, hi
        umlal2  v16.2d, v4.4s, v8.4s
        csel    x9, x17, x9, hi
        umlal   v16.2d, v5.2s, v8.2s
        ldp     x16, x17, [x12, #112]
        ldr     q8, [x15, #64]
        csel    x10, x16, x10, hi
        csel    x11, x17, x11, hi
        umlal2  v13.2d, v5.4s, v8.4s
        add     x12, x12, #192
        umlal   v13.2d, v6.2s, v8.2s
        cmp     x2, #30
        umlal2  v14.2d, v6.4s, v8.4s
        ldp     x16, x17, [x12, #64]
        umlal   v14.2d, v7.2s, v8.2s
        csel    x4, x16, x4, hi
        umlal2  v15.2d, v7.4s, v8.4s
        csel    x6, x17, x6, hi
        ldur    q8, [x15, #-32]
        ldp     x16, x17, [x12, #80]
        umlal2  v9.2d, v2.4s, v8.4s
        csel    x7, x16, x7, hi
        umlal   v9.2d, v3.2s, v8.2s
        csel    x8, x17, x8, hi
        umlal   v14.2d, v4.2s, v8.2s
        ldp     x16, x17, [x12, #96]
        csel    x5, x16, x5, hi
        umlal2  v10.2d, v3.4s, v8.4s
        csel    x9, x17, x9, hi
        umlal2  v15.2d, v4.4s, v8.4s
        ldp     x16, x17, [x12, #112]
        umlal   v15.2d, v5.2s, v8.2s
        csel    x10, x16, x10, hi
        umlal2  v16.2d, v5.4s, v8.4s
        csel    x11, x17, x11, hi
        umlal   v16.2d, v6.2s, v8.2s
        add     x12, x12, #192
        ldr     q8, [x15, #48]
        cmp     x2, #31
        umlal2  v13.2d, v6.4s, v8.4s
        ldp     x16, x17, [x12, #64]
        umlal   v13.2d, v7.2s, v8.2s
        csel    x4, x16, x4, hi
        umlal2  v14.2d, v7.4s, v8.4s
        csel    x6, x17, x6, hi
        ldp     x16, x17, [x12, #80]
        ldr     q8, [x15, #32]
        csel    x7, x16, x7, hi
        umlal2  v13.2d, v7.4s, v8.4s
        csel    x8, x17, x8, hi
        ldur    q8, [x15, #-96]
        ldp     x16, x17, [x12, #96]
        umlal   v10.2d, v0.2s, v8.2s
        csel    x5, x16, x5, hi
        umlal2  v11.2d, v0.4s, v8.4s
        csel    x9, x17, x9, hi
        umlal   v11.2d, v1.2s, v8.2s
        ldp     x12, x16, [x12, #112]
        umlal2  v12.2d, v1.4s, v8.4s
        csel    x10, x12, x10, hi
        umlal   v12.2d, v2.2s, v8.2s
        csel    x11, x16, x11, hi
        stp     x4, x6, [x0, #320]
        ldur    q8, [x15, #-80]
        stp     x7, x8, [x0, #336]
        umlal   v11.2d, v0.2s, v8.2s
        stp     x5, x9, [x0, #352]
        umlal2  v12.2d, v0.4s, v8.4s
        stp     x10, x11, [x0, #368]
        umlal   v12.2d, v1.2s, v8.2s
        ldp     x4, x5, [x1, #128]
        ldur    q8, [x15, #-64]
        ldp     x6, x7, [x1, #144]
        umlal   v12.2d, v0.2s, v8.2s
        ldp     x8, x9, [x1, #160]
        add     v8.2d, v13.2d, v9.2d
        ldp     x10, x11, [x1, #176]
        add     v13.2d, v14.2d, v10.2d
        add     x12, x1, #192
        add     v14.2d, v15.2d, v11.2d
        cmp     x2, #1
        ldp     x16, x17, [x12, #128]
        add     v15.2d, v16.2d, v12.2d
        csel    x4, x16, x4, hi
        ldr     q16, [x15, #32]
        csel    x5, x17, x5, hi
        add     v17.4s, v0.4s, v4.4s
        ldp     x16, x17, [x12, #144]
        add     v18.4s, v1.4s, v5.4s
        csel    x6, x16, x6, hi
        add     v19.4s, v2.4s, v6.4s
        csel    x7, x17, x7, hi
        add     v20.4s, v3.4s, v7.4s
        ldp     x16, x17, [x12, #160]
        umull   v21.2d, v17.2s, v16.2s
        csel    x8, x16, x8, hi
        umull2  v22.2d, v17.4s, v16.4s
        csel    x9, x17, x9, hi
        umlal   v22.2d, v18.2s, v16.2s
        ldp     x16, x17, [x12, #176]
        csel    x10, x16, x10, hi
        umull2  v23.2d, v18.4s, v16.4s
        csel    x11, x17, x11, hi
        umlal   v23.2d, v19.2s, v16.2s
        add     x12, x12, #192
        umull2  v24.2d, v19.4s, v16.4s
        cmp     x2, #2
        umlal   v24.2d, v20.2s, v16.2s
        ldp     x16, x17, [x12, #128]
        ldr     q16, [x15, #160]
        csel    x4, x16, x4, hi
        umlal2  v21.2d, v17.4s, v16.4s
        csel    x5, x17, x5, hi
        umlal   v21.2d, v18.2s, v16.2s
        ldp     x16, x17, [x12, #144]
        umlal2  v22.2d, v18.4s, v16.4s
        csel    x6, x16, x6, hi
        csel    x7, x17, x7, hi
        umlal   v22.2d, v19.2s, v16.2s
        ldp     x16, x17, [x12, #160]
        umlal2  v23.2d, v19.4s, v16.4s
        csel    x8, x16, x8, hi
        umlal   v23.2d, v20.2s, v16.2s
        csel    x9, x17, x9, hi
        umlal2  v24.2d, v20.4s, v16.4s
        ldp     x16, x17, [x12, #176]
        ldr     q16, [x15, #144]
        csel    x10, x16, x10, hi
        umlal2  v21.2d, v18.4s, v16.4s
        csel    x11, x17, x11, hi
        umlal   v21.2d, v19.2s, v16.2s
        add     x12, x12, #192
        umlal2  v22.2d, v19.4s, v16.4s
        cmp     x2, #3
        umlal   v22.2d, v20.2s, v16.2s
        ldp     x16, x17, [x12, #128]
        csel    x4, x16, x4, hi
        umlal2  v23.2d, v20.4s, v16.4s
        csel    x5, x17, x5, hi
        ldr     q16, [x15, #128]
        ldp     x16, x17, [x12, #144]
        umlal2  v21.2d, v19.4s, v16.4s
        csel    x6, x16, x6, hi
        umlal   v21.2d, v20.2s, v16.2s
        csel    x7, x17, x7, hi
        umlal2  v22.2d, v20.4s, v16.4s
        ldp     x16, x17, [x12, #160]
        ldr     q16, [x15, #112]
        csel    x8, x16, x8, hi
        umlal2  v21.2d, v20.4s, v16.4s
        csel    x9, x17, x9, hi
        ldr     q16, [x15, #48]
        ldp     x16, x17, [x12, #176]
        umlal   v22.2d, v17.2s, v16.2s
        csel    x10, x16, x10, hi
        csel    x11, x17, x11, hi
        umlal2  v23.2d, v17.4s, v16.4s
        add     x12, x12, #192
        umlal   v23.2d, v18.2s, v16.2s
        cmp     x2, #4
        umlal2  v24.2d, v18.4s, v16.4s
        ldp     x16, x17, [x12, #128]
        umlal   v24.2d, v19.2s, v16.2s
        csel    x4, x16, x4, hi
        ldr     q16, [x15, #64]
        csel    x5, x17, x5, hi
        umlal   v23.2d, v17.2s, v16.2s
        ldp     x16, x17, [x12, #144]
        umlal2  v24.2d, v17.4s, v16.4s
        csel    x6, x16, x6, hi
        umlal   v24.2d, v18.2s, v16.2s
        csel    x7, x17, x7, hi
        ldp     x16, x17, [x12, #160]
        ldr     q16, [x15, #80]
        csel    x8, x16, x8, hi
        umlal   v24.2d, v17.2s, v16.2s
        csel    x9, x17, x9, hi
        sub     v9.2d, v21.2d, v9.2d
        ldp     x16, x17, [x12, #176]
        sub     v10.2d, v22.2d, v10.2d
        csel    x10, x16, x10, hi
        sub     v11.2d, v23.2d, v11.2d
        csel    x11, x17, x11, hi
        sub     v12.2d, v24.2d, v12.2d
        add     x12, x12, #192
        ldur    q16, [x15, #-104]
        cmp     x2, #5
        umull   v21.2d, v0.2s, v16.2s
        ldp     x16, x17, [x12, #128]
        umull2  v22.2d, v0.4s, v16.4s
        csel    x4, x16, x4, hi
        csel    x5, x17, x5, hi
        umlal   v22.2d, v1.2s, v16.2s
        ldp     x16, x17, [x12, #144]
        umull2  v23.2d, v1.4s, v16.4s
        csel    x6, x16, x6, hi
        umlal   v23.2d, v2.2s, v16.2s
        csel    x7, x17, x7, hi
        umull2  v24.2d, v2.4s, v16.4s
        ldp     x16, x17, [x12, #160]
        umlal   v24.2d, v3.2s, v16.2s
        csel    x8, x16, x8, hi
        ldur    q16, [x15, #-40]
        csel    x9, x17, x9, hi
        umull   v25.2d, v4.2s, v16.2s
        ldp     x16, x17, [x12, #176]
        umlal2  v21.2d, v3.4s, v16.4s
        csel    x10, x16, x10, hi
        umull2  v26.2d, v4.4s, v16.4s
        csel    x11, x17, x11, hi
        add     x12, x12, #192
        umlal   v26.2d, v5.2s, v16.2s
        cmp     x2, #6
        umull2  v27.2d, v5.4s, v16.4s
        ldp     x16, x17, [x12, #128]
        umlal   v27.2d, v6.2s, v16.2s
        csel    x4, x16, x4, hi
        umull2  v28.2d, v6.4s, v16.4s
        csel    x5, x17, x5, hi
        umlal   v28.2d, v7.2s, v16.2s
        ldp     x16, x17, [x12, #144]
        ldur    q16, [x15, #-120]
        csel    x6, x16, x6, hi
        umlal2  v21.2d, v0.4s, v16.4s
        csel    x7, x17, x7, hi
        umlal2  v22.2d, v1.4s, v16.4s
        ldp     x16, x17, [x12, #160]
        umlal2  v23.2d, v2.4s, v16.4s
        csel    x8, x16, x8, hi
        csel    x9, x17, x9, hi
        umlal2  v24.2d, v3.4s, v16.4s
        ldp     x16, x17, [x12, #176]
        ldur    q16, [x15, #-56]
        csel    x10, x16, x10, hi
        umlal2  v25.2d, v4.4s, v16.4s
        csel    x11, x17, x11, hi
        umlal2  v26.2d, v5.4s, v16.4s
        add     x12, x12, #192
        umlal2  v27.2d, v6.4s, v16.4s
        cmp     x2, #7
        umlal   v24.2d, v0.2s, v16.2s
        ldp     x16, x17, [x12, #128]
        umlal2  v28.2d, v7.4s, v16.4s
        csel    x4, x16, x4, hi
        ldur    q16, [x15, #8]
        csel    x5, x17, x5, hi
        ldp     x16, x17, [x12, #144]
        umlal   v21.2d, v1.2s, v16.2s
        csel    x6, x16, x6, hi
        umlal   v22.2d, v2.2s, v16.2s
        csel    x7, x17, x7, hi
        umlal   v23.2d, v3.2s, v16.2s
        ldp     x16, x17, [x12, #160]
        umlal   v28.2d, v4.2s, v16.2s
        csel    x8, x16, x8, hi
        ldur    q16, [x15, #88]
        csel    x9, x17, x9, hi
        umlal   v25.2d, v5.2s, v16.2s
        ldp     x16, x17, [x12, #176]
        umlal   v26.2d, v6.2s, v16.2s
        csel    x10, x16, x10, hi
        umlal   v27.2d, v7.2s, v16.2s
        csel    x11, x17, x11, hi
        ldur    q16, [x15, #-8]
        add     x12, x12, #192
        cmp     x2, #8
        umlal2  v21.2d, v1.4s, v16.4s
        ldp     x16, x17, [x12, #128]
        umlal   v21.2d, v2.2s, v16.2s
        csel    x4, x16, x4, hi
        umlal2  v22.2d, v2.4s, v16.4s
        csel    x5, x17, x5, hi
        umlal   v22.2d, v3.2s, v16.2s
        ldp     x16, x17, [x12, #144]
        umlal   v27.2d, v4.2s, v16.2s
        csel    x6, x16, x6, hi
        umlal2  v23.2d, v3.4s, v16.4s
        csel    x7, x17, x7, hi
        umlal2  v28.2d, v4.4s, v16.4s
        ldp     x16, x17, [x12, #160]
        umlal   v28.2d, v5.2s, v16.2s
        csel    x8, x16, x8, hi
        ldur    q16, [x15, #72]
        csel    x9, x17, x9, hi
        ldp     x16, x17, [x12, #176]
        umlal2  v25.2d, v5.4s, v16.4s
        csel    x10, x16, x10, hi
        umlal   v25.2d, v6.2s, v16.2s
        csel    x11, x17, x11, hi
        umlal2  v26.2d, v6.4s, v16.4s
        add     x12, x12, #192
        umlal   v26.2d, v7.2s, v16.2s
        cmp     x2, #9
        umlal2  v27.2d, v7.4s, v16.4s
        ldp     x16, x17, [x12, #128]
        ldur    q16, [x15, #-24]
        csel    x4, x16, x4, hi
        umlal2  v21.2d, v2.4s, v16.4s
        csel    x5, x17, x5, hi
        umlal   v21.2d, v3.2s, v16.2s
        ldp     x16, x17, [x12, #144]
        csel    x6, x16, x6, hi
        umlal   v26.2d, v4.2s, v16.2s
        csel    x7, x17, x7, hi
        umlal2  v22.2d, v3.4s, v16.4s
        ldp     x16, x17, [x12, #160]
        umlal2  v27.2d, v4.4s, v16.4s
        csel    x8, x16, x8, hi
        umlal   v27.2d, v5.2s, v16.2s
        csel    x9, x17, x9, hi
        umlal2  v28.2d, v5.4s, v16.4s
        ldp     x16, x17, [x12, #176]
        umlal   v28.2d, v6.2s, v16.2s
        csel    x10, x16, x10, hi
        ldur    q3, [x15, #56]
        csel    x11, x17, x11, hi
        umlal2  v25.2d, v6.4s, v3.4s
        add     x12, x12, #192
        umlal   v25.2d, v7.2s, v3.2s
        cmp     x2, #10
        ldp     x16, x17, [x12, #128]
        umlal2  v26.2d, v7.4s, v3.4s
        csel    x4, x16, x4, hi
        ldur    q3, [x15, #40]
        csel    x5, x17, x5, hi
        umlal2  v25.2d, v7.4s, v3.4s
        ldp     x16, x17, [x12, #144]
        ldur    q3, [x15, #-88]
        csel    x6, x16, x6, hi
        umlal   v22.2d, v0.2s, v3.2s
        csel    x7, x17, x7, hi
        umlal2  v23.2d, v0.4s, v3.4s
        ldp     x16, x17, [x12, #160]
        umlal   v23.2d, v1.2s, v3.2s
        csel    x8, x16, x8, hi
        umlal2  v24.2d, v1.4s, v3.4s
        csel    x9, x17, x9, hi
        umlal   v24.2d, v2.2s, v3.2s
        ldp     x16, x17, [x12, #176]
        csel    x10, x16, x10, hi
        ldur    q2, [x15, #-72]
        csel    x11, x17, x11, hi
        umlal   v23.2d, v0.2s, v2.2s
        add     x12, x12, #192
        umlal2  v24.2d, v0.4s, v2.4s
        cmp     x2, #11
        umlal   v24.2d, v1.2s, v2.2s
        ldp     x16, x17, [x12, #128]
        add     v0.2d, v25.2d, v21.2d
        csel    x4, x16, x4, hi
        add     v1.2d, v26.2d, v22.2d
        csel    x5, x17, x5, hi
        add     v2.2d, v27.2d, v23.2d
        ldp     x16, x17, [x12, #144]
        add     v3.2d, v28.2d, v24.2d
        csel    x6, x16, x6, hi
        csel    x7, x17, x7, hi
        ldur    q4, [x15, #40]
        ldp     x16, x17, [x12, #160]
        umull   v5.2d, v17.2s, v4.2s
        csel    x8, x16, x8, hi
        umull2  v6.2d, v17.4s, v4.4s
        csel    x9, x17, x9, hi
        umlal   v6.2d, v18.2s, v4.2s
        ldp     x16, x17, [x12, #176]
        umull2  v7.2d, v18.4s, v4.4s
        csel    x10, x16, x10, hi
        umlal   v7.2d, v19.2s, v4.2s
        csel    x11, x17, x11, hi
        umull2  v16.2d, v19.4s, v4.4s
        add     x12, x12, #192
        umlal   v16.2d, v20.2s, v4.2s
        cmp     x2, #12
        ldur    q4, [x15, #24]
        ldp     x16, x17, [x12, #128]
        csel    x4, x16, x4, hi
        umlal2  v5.2d, v17.4s, v4.4s
        csel    x5, x17, x5, hi
        umlal2  v6.2d, v18.4s, v4.4s
        ldp     x16, x17, [x12, #144]
        umlal2  v7.2d, v19.4s, v4.4s
        csel    x6, x16, x6, hi
        umlal2  v16.2d, v20.4s, v4.4s
        csel    x7, x17, x7, hi
        ldur    q4, [x15, #168]
        ldp     x16, x17, [x12, #160]
        umlal   v5.2d, v18.2s, v4.2s
        csel    x8, x16, x8, hi
        umlal   v6.2d, v19.2s, v4.2s
        csel    x9, x17, x9, hi
        umlal   v7.2d, v20.2s, v4.2s
        ldp     x16, x17, [x12, #176]
        ldur    q4, [x15, #152]
        csel    x10, x16, x10, hi
        csel    x11, x17, x11, hi
        umlal2  v5.2d, v18.4s, v4.4s
        add     x12, x12, #192
        umlal   v5.2d, v19.2s, v4.2s
        cmp     x2, #13
        umlal2  v6.2d, v19.4s, v4.4s
        ldp     x16, x17, [x12, #128]
        umlal   v6.2d, v20.2s, v4.2s
        csel    x4, x16, x4, hi
        umlal2  v7.2d, v20.4s, v4.4s
        csel    x5, x17, x5, hi
        ldur    q4, [x15, #136]
        ldp     x16, x17, [x12, #144]
        umlal2  v5.2d, v19.4s, v4.4s
        csel    x6, x16, x6, hi
        umlal   v5.2d, v20.2s, v4.2s
        csel    x7, x17, x7, hi
        umlal2  v6.2d, v20.4s, v4.4s
        ldp     x16, x17, [x12, #160]
        csel    x8, x16, x8, hi
        ldur    q4, [x15, #120]
        csel    x9, x17, x9, hi
        umlal2  v5.2d, v20.4s, v4.4s
        ldp     x16, x17, [x12, #176]
        ldur    q4, [x15, #56]
        csel    x10, x16, x10, hi
        umlal   v6.2d, v17.2s, v4.2s
        csel    x11, x17, x11, hi
        umlal2  v7.2d, v17.4s, v4.4s
        add     x12, x12, #192
        umlal   v7.2d, v18.2s, v4.2s
        cmp     x2, #14
        umlal2  v16.2d, v18.4s, v4.4s
        ldp     x16, x17, [x12, #128]
        umlal   v16.2d, v19.2s, v4.2s
        csel    x4, x16, x4, hi
        csel    x5, x17, x5, hi
        ldur    q4, [x15, #72]
        ldp     x16, x17, [x12, #144]
        umlal   v7.2d, v17.2s, v4.2s
        csel    x6, x16, x6, hi
        umlal2  v16.2d, v17.4s, v4.4s
        csel    x7, x17, x7, hi
        umlal   v16.2d, v18.2s, v4.2s
        ldp     x16, x17, [x12, #160]
        ldur    q4, [x15, #88]
        csel    x8, x16, x8, hi
        umlal   v16.2d, v17.2s, v4.2s
        csel    x9, x17, x9, hi
        sub     v4.2d, v5.2d, v21.2d
        ldp     x16, x17, [x12, #176]
        sub     v5.2d, v6.2d, v22.2d
        csel    x10, x16, x10, hi
        sub     v6.2d, v7.2d, v23.2d
        csel    x11, x17, x11, hi
        add     x12, x12, #192
        sub     v7.2d, v16.2d, v24.2d
        cmp     x2, #15
        movi    v16.2d, #0xffffffff
        ldp     x16, x17, [x12, #128]
        ushr    v16.2d, v16.2d, #4
        csel    x4, x16, x4, hi
        usra    v0.2d, v8.2d, #28
        csel    x5, x17, x5, hi
        and     v8.16b, v8.16b, v16.16b
        ldp     x16, x17, [x12, #144]
        usra    v4.2d, v9.2d, #28
        csel    x6, x16, x6, hi
        and     v9.16b, v9.16b, v16.16b
        csel    x7, x17, x7, hi
        usra    v13.2d, v0.2d, #28
        ldp     x16, x17, [x12, #160]
        and     v0.16b, v0.16b, v16.16b
        csel    x8, x16, x8, hi
        csel    x9, x17, x9, hi
        usra    v10.2d, v4.2d, #28
        ldp     x16, x17, [x12, #176]
        and     v4.16b, v4.16b, v16.16b
        csel    x10, x16, x10, hi
        usra    v1.2d, v13.2d, #28
        csel    x11, x17, x11, hi
        and     v13.16b, v13.16b, v16.16b
        add     x12, x12, #192
        usra    v5.2d, v10.2d, #28
        cmp     x2, #16
        and     v10.16b, v10.16b, v16.16b
        ldp     x16, x17, [x12, #128]
        usra    v14.2d, v1.2d, #28
        csel    x4, x16, x4, hi
        and     v1.16b, v1.16b, v16.16b
        csel    x5, x17, x5, hi
        ldp     x16, x17, [x12, #144]
        usra    v11.2d, v5.2d, #28
        csel    x6, x16, x6, hi
        and     v5.16b, v5.16b, v16.16b
        csel    x7, x17, x7, hi
        usra    v2.2d, v14.2d, #28
        ldp     x16, x17, [x12, #160]
        and     v14.16b, v14.16b, v16.16b
        csel    x8, x16, x8, hi
        usra    v6.2d, v11.2d, #28
        csel    x9, x17, x9, hi
        and     v11.16b, v11.16b, v16.16b
        ldp     x16, x17, [x12, #176]
        usra    v15.2d, v2.2d, #28
        csel    x10, x16, x10, hi
        and     v2.16b, v2.16b, v16.16b
        csel    x11, x17, x11, hi
        usra    v12.2d, v6.2d, #28
        add     x12, x12, #192
        cmp     x2, #17
        and     v6.16b, v6.16b, v16.16b
        ldp     x16, x17, [x12, #128]
        usra    v3.2d, v15.2d, #28
        csel    x4, x16, x4, hi
        and     v15.16b, v15.16b, v16.16b
        csel    x5, x17, x5, hi
        usra    v7.2d, v12.2d, #28
        ldp     x16, x17, [x12, #144]
        and     v12.16b, v12.16b, v16.16b
        csel    x6, x16, x6, hi
        usra    v9.2d, v3.2d, #28
        csel    x7, x17, x7, hi
        usra    v9.2d, v7.2d, #28
        ldp     x16, x17, [x12, #160]
        usra    v8.2d, v7.2d, #28
        csel    x8, x16, x8, hi
        and     v3.16b, v3.16b, v16.16b
        csel    x9, x17, x9, hi
        ldp     x16, x17, [x12, #176]
        and     v7.16b, v7.16b, v16.16b
        csel    x10, x16, x10, hi
        usra    v0.2d, v8.2d, #28
        csel    x11, x17, x11, hi
        and     v8.16b, v8.16b, v16.16b
        add     x12, x12, #192
        usra    v4.2d, v9.2d, #28
        cmp     x2, #18
        and     v9.16b, v9.16b, v16.16b
        ldp     x16, x17, [x12, #128]
        uzp1    v0.4s, v8.4s, v0.4s
        csel    x4, x16, x4, hi
        uzp1    v1.4s, v13.4s, v1.4s
        csel    x5, x17, x5, hi
        uzp1    v2.4s, v14.4s, v2.4s
        ldp     x16, x17, [x12, #144]
        csel    x6, x16, x6, hi
        uzp1    v3.4s, v15.4s, v3.4s
        csel    x7, x17, x7, hi
        uzp1    v4.4s, v9.4s, v4.4s
        ldp     x16, x17, [x12, #160]
        uzp1    v5.4s, v10.4s, v5.4s
        csel    x8, x16, x8, hi
        uzp1    v6.4s, v11.4s, v6.4s
        csel    x9, x17, x9, hi
        uzp1    v7.4s, v12.4s, v7.4s
        ldp     x16, x17, [x12, #176]
        uzp1    v8.4s, v0.4s, v1.4s
        csel    x10, x16, x10, hi
        uzp1    v9.4s, v2.4s, v3.4s
        csel    x11, x17, x11, hi
        uzp1    v10.4s, v4.4s, v5.4s
        add     x12, x12, #192
        uzp1    v11.4s, v6.4s, v7.4s
        cmp     x2, #19
        ldp     x16, x17, [x12, #128]
        stp     q8, q9, [x0, #0]
        csel    x4, x16, x4, hi
        stp     q10, q11, [x0, #32]
        csel    x5, x17, x5, hi
        uzp2    v0.4s, v0.4s, v1.4s
        ldp     x16, x17, [x12, #144]
        uzp2    v1.4s, v2.4s, v3.4s
        csel    x6, x16, x6, hi
        uzp2    v2.4s, v4.4s, v5.4s
        csel    x7, x17, x7, hi
        uzp2    v3.4s, v6.4s, v7.4s
        ldp     x16, x17, [x12, #160]
        stp     q0, q1, [x0, #64]
        csel    x8, x16, x8, hi
        stp     q2, q3, [x0, #96]
        csel    x9, x17, x9, hi
        ldp     q0, q1, [sp, #128]
        ldp     x16, x17, [x12, #176]
        csel    x10, x16, x10, hi
        ldp     q2, q3, [sp, #160]
        csel    x11, x17, x11, hi
        ldp     q4, q5, [sp, #192]
        add     x12, x12, #192
        ldp     q6, q7, [sp, #224]
        cmp     x2, #20
        rev64   v0.4s, v0.4s
        ldp     x16, x17, [x12, #128]
        rev64   v1.4s, v1.4s
        csel    x4, x16, x4, hi
        rev64   v2.4s, v2.4s
        csel    x5, x17, x5, hi
        rev64   v3.4s, v3.4s
        ldp     x16, x17, [x12, #144]
        rev64   v4.4s, v4.4s
        csel    x6, x16, x6, hi
        rev64   v5.4s, v5.4s
        csel    x7, x17, x7, hi
        ldp     x16, x17, [x12, #160]
        rev64   v6.4s, v6.4s
        csel    x8, x16, x8, hi
        rev64   v7.4s, v7.4s
        csel    x9, x17, x9, hi
        ldur    q8, [x15, #-112]
        ldp     x16, x17, [x12, #176]
        umull   v9.2d, v0.2s, v8.2s
        csel    x10, x16, x10, hi
        umull2  v10.2d, v0.4s, v8.4s
        csel    x11, x17, x11, hi
        umlal   v10.2d, v1.2s, v8.2s
        add     x12, x12, #192
        umull2  v11.2d, v1.4s, v8.4s
        cmp     x2, #21
        umlal   v11.2d, v2.2s, v8.2s
        ldp     x16, x17, [x12, #128]
        csel    x4, x16, x4, hi
        umull2  v12.2d, v2.4s, v8.4s
        csel    x5, x17, x5, hi
        umlal   v12.2d, v3.2s, v8.2s
        ldp     x16, x17, [x12, #144]
        ldur    q8, [x15, #-48]
        csel    x6, x16, x6, hi
        umull   v13.2d, v4.2s, v8.2s
        csel    x7, x17, x7, hi
        umlal2  v9.2d, v3.4s, v8.4s
        ldp     x16, x17, [x12, #160]
        umull2  v14.2d, v4.4s, v8.4s
        csel    x8, x16, x8, hi
        umlal   v14.2d, v5.2s, v8.2s
        csel    x9, x17, x9, hi
        umull2  v15.2d, v5.4s, v8.4s
        ldp     x16, x17, [x12, #176]
        umlal   v15.2d, v6.2s, v8.2s
        csel    x10, x16, x10, hi
        csel    x11, x17, x11, hi
        umull2  v16.2d, v6.4s, v8.4s
        add     x12, x12, #192
        umlal   v16.2d, v7.2s, v8.2s
        cmp     x2, #22
        ldr     q8, [x15, #0]
        ldp     x16, x17, [x12, #128]
        umlal2  v9.2d, v0.4s, v8.4s
        csel    x4, x16, x4, hi
        umlal   v9.2d, v1.2s, v8.2s
        csel    x5, x17, x5, hi
        umlal2  v10.2d, v1.4s, v8.4s
        ldp     x16, x17, [x12, #144]
        umlal   v10.2d, v2.2s, v8.2s
        csel    x6, x16, x6, hi
        umlal2  v11.2d, v2.4s, v8.4s
        csel    x7, x17, x7, hi
        umlal   v11.2d, v3.2s, v8.2s
        ldp     x16, x17, [x12, #160]
        csel    x8, x16, x8, hi
        umlal   v16.2d, v4.2s, v8.2s
        csel    x9, x17, x9, hi
        umlal2  v12.2d, v3.4s, v8.4s
        ldp     x16, x17, [x12, #176]
        ldr     q8, [x15, #80]
        csel    x10, x16, x10, hi
        umlal2  v13.2d, v4.4s, v8.4s
        csel    x11, x17, x11, hi
        umlal   v13.2d, v5.2s, v8.2s
        add     x12, x12, #192
        umlal2  v14.2d, v5.4s, v8.4s
        cmp     x2, #23
        umlal   v14.2d, v6.2s, v8.2s
        ldp     x16, x17, [x12, #128]
        umlal2  v15.2d, v6.4s, v8.4s
        csel    x4, x16, x4, hi
        csel    x5, x17, x5, hi
        umlal   v15.2d, v7.2s, v8.2s
        ldp     x16, x17, [x12, #144]
        umlal2  v16.2d, v7.4s, v8.4s
        csel    x6, x16, x6, hi
        ldur    q8, [x15, #-16]
        csel    x7, x17, x7, hi
        umlal2  v9.2d, v1.4s, v8.4s
        ldp     x16, x17, [x12, #160]
        umlal   v9.2d, v2.2s, v8.2s
        csel    x8, x16, x8, hi
        umlal2  v10.2d, v2.4s, v8.4s
        csel    x9, x17, x9, hi
        umlal   v10.2d, v3.2s, v8.2s
        ldp     x16, x17, [x12, #176]
        umlal   v15.2d, v4.2s, v8.2s
        csel    x10, x16, x10, hi
        umlal2  v11.2d, v3.4s, v8.4s
        csel    x11, x17, x11, hi
        add     x12, x12, #192
        umlal2  v16.2d, v4.4s, v8.4s
        cmp     x2, #24
        umlal   v16.2d, v5.2s, v8.2s
        ldp     x16, x17, [x12, #128]
        ldr     q8, [x15, #64]
        csel    x4, x16, x4, hi
        umlal2  v13.2d, v5.4s, v8.4s
        csel    x5, x17, x5, hi
        umlal   v13.2d, v6.2s, v8.2s
        ldp     x16, x17, [x12, #144]
        umlal2  v14.2d, v6.4s, v8.4s
        csel    x6, x16, x6, hi
        umlal   v14.2d, v7.2s, v8.2s
        csel    x7, x17, x7, hi
        umlal2  v15.2d, v7.4s, v8.4s
        ldp     x16, x17, [x12, #160]
        ldur    q8, [x15, #-32]
        csel    x8, x16, x8, hi
        csel    x9, x17, x9, hi
        umlal2  v9.2d, v2.4s, v8.4s
        ldp     x16, x17, [x12, #176]
        umlal   v9.2d, v3.2s, v8.2s
        csel    x10, x16, x10, hi
        umlal   v14.2d, v4.2s, v8.2s
        csel    x11, x17, x11, hi
        umlal2  v10.2d, v3.4s, v8.4s
        add     x12, x12, #192
        umlal2  v15.2d, v4.4s, v8.4s
        cmp     x2, #25
        umlal   v15.2d, v5.2s, v8.2s
        ldp     x16, x17, [x12, #128]
        umlal2  v16.2d, v5.4s, v8.4s
        csel    x4, x16, x4, hi
        umlal   v16.2d, v6.2s, v8.2s
        csel    x5, x17, x5, hi
        ldr     q8, [x15, #48]
        ldp     x16, x17, [x12, #144]
        csel    x6, x16, x6, hi
        umlal2  v13.2d, v6.4s, v8.4s
        csel    x7, x17, x7, hi
        umlal   v13.2d, v7.2s, v8.2s
        ldp     x16, x17, [x12, #160]
        umlal2  v14.2d, v7.4s, v8.4s
        csel    x8, x16, x8, hi
        ldr     q8, [x15, #32]
        csel    x9, x17, x9, hi
        umlal2  v13.2d, v7.4s, v8.4s
        ldp     x16, x17, [x12, #176]
        ldur    q8, [x15, #-96]
        csel    x10, x16, x10, hi
        umlal   v10.2d, v0.2s, v8.2s
        csel    x11, x17, x11, hi
        umlal2  v11.2d, v0.4s, v8.4s
        add     x12, x12, #192
        cmp     x2, #26
        umlal   v11.2d, v1.2s, v8.2s
        ldp     x16, x17, [x12, #128]
        umlal2  v12.2d, v1.4s, v8.4s
        csel    x4, x16, x4, hi
        umlal   v12.2d, v2.2s, v8.2s
        csel    x5, x17, x5, hi
        ldur    q8, [x15, #-80]
        ldp     x16, x17, [x12, #144]
        umlal   v11.2d, v0.2s, v8.2s
        csel    x6, x16, x6, hi
        umlal2  v12.2d, v0.4s, v8.4s
        csel    x7, x17, x7, hi
        umlal   v12.2d, v1.2s, v8.2s
        ldp     x16, x17, [x12, #160]
        ldur    q8, [x15, #-64]
        csel    x8, x16, x8, hi
        umlal   v12.2d, v0.2s, v8.2s
        csel    x9, x17, x9, hi
        ldp     x16, x17, [x12, #176]
        add     v8.2d, v13.2d, v9.2d
        csel    x10, x16, x10, hi
        add     v13.2d, v14.2d, v10.2d
        csel    x11, x17, x11, hi
        add     v14.2d, v15.2d, v11.2d
        add     x12, x12, #192
        add     v15.2d, v16.2d, v12.2d
        cmp     x2, #27
        ldr     q16, [x15, #32]
        ldp     x16, x17, [x12, #128]
        add     v17.4s, v0.4s, v4.4s
        csel    x4, x16, x4, hi
        add     v18.4s, v1.4s, v5.4s
        csel    x5, x17, x5, hi
        add     v19.4s, v2.4s, v6.4s
        ldp     x16, x17, [x12, #144]
        add     v20.4s, v3.4s, v7.4s
        csel    x6, x16, x6, hi
        csel    x7, x17, x7, hi
        umull   v21.2d, v17.2s, v16.2s
        ldp     x16, x17, [x12, #160]
        umull2  v22.2d, v17.4s, v16.4s
        csel    x8, x16, x8, hi
        umlal   v22.2d, v18.2s, v16.2s
        csel    x9, x17, x9, hi
        umull2  v23.2d, v18.4s, v16.4s
        ldp     x16, x17, [x12, #176]
        umlal   v23.2d, v19.2s, v16.2s
        csel    x10, x16, x10, hi
        umull2  v24.2d, v19.4s, v16.4s
        csel    x11, x17, x11, hi
        umlal   v24.2d, v20.2s, v16.2s
        add     x12, x12, #192
        ldr     q16, [x15, #160]
        cmp     x2, #28
        ldp     x16, x17, [x12, #128]
        umlal2  v21.2d, v17.4s, v16.4s
        csel    x4, x16, x4, hi
        umlal   v21.2d, v18.2s, v16.2s
        csel    x5, x17, x5, hi
        umlal2  v22.2d, v18.4s, v16.4s
        ldp     x16, x17, [x12, #144]
        umlal   v22.2d, v19.2s, v16.2s
        csel    x6, x16, x6, hi
        umlal2  v23.2d, v19.4s, v16.4s
        csel    x7, x17, x7, hi
        umlal   v23.2d, v20.2s, v16.2s
        ldp     x16, x17, [x12, #160]
        umlal2  v24.2d, v20.4s, v16.4s
        csel    x8, x16, x8, hi
        ldr     q16, [x15, #144]
        csel    x9, x17, x9, hi
        umlal2  v21.2d, v18.4s, v16.4s
        ldp     x16, x17, [x12, #176]
        csel    x10, x16, x10, hi
        umlal   v21.2d, v19.2s, v16.2s
        csel    x11, x17, x11, hi
        umlal2  v22.2d, v19.4s, v16.4s
        add     x12, x12, #192
        umlal   v22.2d, v20.2s, v16.2s
        cmp     x2, #29
        umlal2  v23.2d, v20.4s, v16.4s
        ldp     x16, x17, [x12, #128]
        ldr     q16, [x15, #128]
        csel    x4, x16, x4, hi
        umlal2  v21.2d, v19.4s, v16.4s
        csel    x5, x17, x5, hi
        umlal   v21.2d, v20.2s, v16.2s
        ldp     x16, x17, [x12, #144]
        umlal2  v22.2d, v20.4s, v16.4s
        csel    x6, x16, x6, hi
        ldr     q16, [x15, #112]
        csel    x7, x17, x7, hi
        ldp     x16, x17, [x12, #160]
        umlal2  v21.2d, v20.4s, v16.4s
        csel    x8, x16, x8, hi
        ldr     q16, [x15, #48]
        csel    x9, x17, x9, hi
        umlal   v22.2d, v17.2s, v16.2s
        ldp     x16, x17, [x12, #176]
        umlal2  v23.2d, v17.4s, v16.4s
        csel    x10, x16, x10, hi
        umlal   v23.2d, v18.2s, v16.2s
        csel    x11, x17, x11, hi
        umlal2  v24.2d, v18.4s, v16.4s
        add     x12, x12, #192
        umlal   v24.2d, v19.2s, v16.2s
        cmp     x2, #30
        ldr     q16, [x15, #64]
        ldp     x16, x17, [x12, #128]
        csel    x4, x16, x4, hi
        umlal   v23.2d, v17.2s, v16.2s
        csel    x5, x17, x5, hi
        umlal2  v24.2d, v17.4s, v16.4s
        ldp     x16, x17, [x12, #144]
        umlal   v24.2d, v18.2s, v16.2s
        csel    x6, x16, x6, hi
        ldr     q16, [x15, #80]
        csel    x7, x17, x7, hi
        umlal   v24.2d, v17.2s, v16.2s
        ldp     x16, x17, [x12, #160]
        sub     v9.2d, v21.2d, v9.2d
        csel    x8, x16, x8, hi
        sub     v10.2d, v22.2d, v10.2d
        csel    x9, x17, x9, hi
        sub     v11.2d, v23.2d, v11.2d
        ldp     x16, x17, [x12, #176]
        sub     v12.2d, v24.2d, v12.2d
        csel    x10, x16, x10, hi
        csel    x11, x17, x11, hi
        ldur    q16, [x15, #-104]
        add     x12, x12, #192
        umull   v21.2d, v0.2s, v16.2s
        cmp     x2, #31
        umull2  v22.2d, v0.4s, v16.4s
        ldp     x2, x16, [x12, #128]
        umlal   v22.2d, v1.2s, v16.2s
        csel    x2, x2, x4, hi
        umull2  v23.2d, v1.4s, v16.4s
        csel    x4, x16, x5, hi
        umlal   v23.2d, v2.2s, v16.2s
        ldp     x5, x16, [x12, #144]
        umull2  v24.2d, v2.4s, v16.4s
        csel    x5, x5, x6, hi
        umlal   v24.2d, v3.2s, v16.2s
        csel    x6, x16, x7, hi
        ldur    q16, [x15, #-40]
        ldp     x7, x16, [x12, #160]
        csel    x7, x7, x8, hi
        umull   v25.2d, v4.2s, v16.2s
        csel    x8, x16, x9, hi
        umlal2  v21.2d, v3.4s, v16.4s
        ldp     x9, x12, [x12, #176]
        umull2  v26.2d, v4.4s, v16.4s
        csel    x9, x9, x10, hi
        umlal   v26.2d, v5.2s, v16.2s
        csel    x10, x12, x11, hi
        umull2  v27.2d, v5.4s, v16.4s
        cmp     x3, #0
        umlal   v27.2d, v6.2s, v16.2s
        sub     x3, x13, x2
        umull2  v28.2d, v6.4s, v16.4s
        csel    x2, x3, x2, ne
        umlal   v28.2d, v7.2s, v16.2s
        sub     x3, x13, x4
        ldur    q16, [x15, #-120]
        csel    x3, x3, x4, ne
        sub     x4, x13, x5
        umlal2  v21.2d, v0.4s, v16.4s
        csel    x4, x4, x5, ne
        umlal2  v22.2d, v1.4s, v16.4s
        sub     x5, x13, x6
        umlal2  v23.2d, v2.4s, v16.4s
        csel    x5, x5, x6, ne
        umlal2  v24.2d, v3.4s, v16.4s
        sub     x6, x14, x7
        ldur    q16, [x15, #-56]
        csel    x6, x6, x7, ne
        umlal2  v25.2d, v4.4s, v16.4s
        sub     x7, x13, x8
        umlal2  v26.2d, v5.4s, v16.4s
        csel    x7, x7, x8, ne
        umlal2  v27.2d, v6.4s, v16.4s
        sub     x8, x13, x9
        csel    x8, x8, x9, ne
        umlal   v24.2d, v0.2s, v16.2s
        sub     x9, x13, x10
        umlal2  v28.2d, v7.4s, v16.4s
        csel    x9, x9, x10, ne
        ldur    q16, [x15, #8]
        stp     x2, x3, [x0, #384]
        umlal   v21.2d, v1.2s, v16.2s
        stp     x4, x5, [x0, #400]
        umlal   v22.2d, v2.2s, v16.2s
        stp     x6, x7, [x0, #416]
        umlal   v23.2d, v3.2s, v16.2s
        stp     x8, x9, [x0, #432]
        umlal   v28.2d, v4.2s, v16.2s
        ldur    q16, [x15, #88]
        umlal   v25.2d, v5.2s, v16.2s
        umlal   v26.2d, v6.2s, v16.2s
        umlal   v27.2d, v7.2s, v16.2s
        ldur    q16, [x15, #-8]
        umlal2  v21.2d, v1.4s, v16.4s
        umlal   v21.2d, v2.2s, v16.2s
        umlal2  v22.2d, v2.4s, v16.4s
        umlal   v22.2d, v3.2s, v16.2s
        umlal   v27.2d, v4.2s, v16.2s
        umlal2  v23.2d, v3.4s, v16.4s
        umlal2  v28.2d, v4.4s, v16.4s
        umlal   v28.2d, v5.2s, v16.2s
        ldur    q16, [x15, #72]
        umlal2  v25.2d, v5.4s, v16.4s
        umlal   v25.2d, v6.2s, v16.2s
        umlal2  v26.2d, v6.4s, v16.4s
        umlal   v26.2d, v7.2s, v16.2s
        umlal2  v27.2d, v7.4s, v16.4s
        ldur    q16, [x15, #-24]
        umlal2  v21.2d, v2.4s, v16.4s
        umlal   v21.2d, v3.2s, v16.2s
        umlal   v26.2d, v4.2s, v16.2s
        umlal2  v22.2d, v3.4s, v16.4s
        umlal2  v27.2d, v4.4s, v16.4s
        umlal   v27.2d, v5.2s, v16.2s
        umlal2  v28.2d, v5.4s, v16.4s
        umlal   v28.2d, v6.2s, v16.2s
        ldur    q3, [x15, #56]
        umlal2  v25.2d, v6.4s, v3.4s
        umlal   v25.2d, v7.2s, v3.2s
        umlal2  v26.2d, v7.4s, v3.4s
        ldur    q3, [x15, #40]
        umlal2  v25.2d, v7.4s, v3.4s
        ldur    q3, [x15, #-88]
        umlal   v22.2d, v0.2s, v3.2s
        umlal2  v23.2d, v0.4s, v3.4s
        umlal   v23.2d, v1.2s, v3.2s
        umlal2  v24.2d, v1.4s, v3.4s
        umlal   v24.2d, v2.2s, v3.2s
        ldur    q2, [x15, #-72]
        umlal   v23.2d, v0.2s, v2.2s
        umlal2  v24.2d, v0.4s, v2.4s
        umlal   v24.2d, v1.2s, v2.2s
        add     v0.2d, v25.2d, v21.2d
        add     v1.2d, v26.2d, v22.2d
        add     v2.2d, v27.2d, v23.2d
        add     v3.2d, v28.2d, v24.2d
        ldur    q4, [x15, #40]
        umull   v5.2d, v17.2s, v4.2s
        umull2  v6.2d, v17.4s, v4.4s
        umlal   v6.2d, v18.2s, v4.2s
        umull2  v7.2d, v18.4s, v4.4s
        umlal   v7.2d, v19.2s, v4.2s
        umull2  v16.2d, v19.4s, v4.4s
        umlal   v16.2d, v20.2s, v4.2s
        ldur    q4, [x15, #24]
        umlal2  v5.2d, v17.4s, v4.4s
        umlal2  v6.2d, v18.4s, v4.4s
        umlal2  v7.2d, v19.4s, v4.4s
        umlal2  v16.2d, v20.4s, v4.4s
        ldur    q4, [x15, #168]
        umlal   v5.2d, v18.2s, v4.2s
        umlal   v6.2d, v19.2s, v4.2s
        umlal   v7.2d, v20.2s, v4.2s
        ldur    q4, [x15, #152]
        umlal2  v5.2d, v18.4s, v4.4s
        umlal   v5.2d, v19.2s, v4.2s
        umlal2  v6.2d, v19.4s, v4.4s
        umlal   v6.2d, v20.2s, v4.2s
        umlal2  v7.2d, v20.4s, v4.4s
        ldur    q4, [x15, #136]
        umlal2  v5.2d, v19.4s, v4.4s
        umlal   v5.2d, v20.2s, v4.2s
        umlal2  v6.2d, v20.4s, v4.4s
        ldur    q4, [x15, #120]
        umlal2  v5.2d, v20.4s, v4.4s
        ldur    q4, [x15, #56]
        umlal   v6.2d, v17.2s, v4.2s
        umlal2  v7.2d, v17.4s, v4.4s
        umlal   v7.2d, v18.2s, v4.2s
        umlal2  v16.2d, v18.4s, v4.4s
        umlal   v16.2d, v19.2s, v4.2s
        ldur    q4, [x15, #72]
        umlal   v7.2d, v17.2s, v4.2s
        umlal2  v16.2d, v17.4s, v4.4s
        umlal   v16.2d, v18.2s, v4.2s
        ldur    q4, [x15, #88]
        umlal   v16.2d, v17.2s, v4.2s
        sub     v4.2d, v5.2d, v21.2d
        sub     v5.2d, v6.2d, v22.2d
        sub     v6.2d, v7.2d, v23.2d
        sub     v7.2d, v16.2d, v24.2d
        movi    v16.2d, #0xffffffff
        ushr    v16.2d, v16.2d, #4
        usra    v0.2d, v8.2d, #28
        and     v8.16b, v8.16b, v16.16b
        usra    v4.2d, v9.2d, #28
        and     v9.16b, v9.16b, v16.16b
        usra    v13.2d, v0.2d, #28
        and     v0.16b, v0.16b, v16.16b
        usra    v10.2d, v4.2d, #28
        and     v4.16b, v4.16b, v16.16b
        usra    v1.2d, v13.2d, #28
        and     v13.16b, v13.16b, v16.16b
        usra    v5.2d, v10.2d, #28
        and     v10.16b, v10.16b, v16.16b
        usra    v14.2d, v1.2d, #28
        and     v1.16b, v1.16b, v16.16b
        usra    v11.2d, v5.2d, #28
        and     v5.16b, v5.16b, v16.16b
        usra    v2.2d, v14.2d, #28
        and     v14.16b, v14.16b, v16.16b
        usra    v6.2d, v11.2d, #28
        and     v11.16b, v11.16b, v16.16b
        usra    v15.2d, v2.2d, #28
        and     v2.16b, v2.16b, v16.16b
        usra    v12.2d, v6.2d, #28
        and     v6.16b, v6.16b, v16.16b
        usra    v3.2d, v15.2d, #28
        and     v15.16b, v15.16b, v16.16b
        usra    v7.2d, v12.2d, #28
        and     v12.16b, v12.16b, v16.16b
        usra    v9.2d, v3.2d, #28
        usra    v9.2d, v7.2d, #28
        usra    v8.2d, v7.2d, #28
        and     v3.16b, v3.16b, v16.16b
        and     v7.16b, v7.16b, v16.16b
        usra    v0.2d, v8.2d, #28
        and     v8.16b, v8.16b, v16.16b
        usra    v4.2d, v9.2d, #28
        and     v9.16b, v9.16b, v16.16b
        uzp1    v0.4s, v8.4s, v0.4s
        uzp1    v1.4s, v13.4s, v1.4s
        uzp1    v2.4s, v14.4s, v2.4s
        uzp1    v3.4s, v15.4s, v3.4s
        uzp1    v4.4s, v9.4s, v4.4s
        uzp1    v5.4s, v10.4s, v5.4s
        uzp1    v6.4s, v11.4s, v6.4s
        uzp1    v7.4s, v12.4s, v7.4s
        uzp1    v8.4s, v0.4s, v1.4s
        uzp1    v9.4s, v2.4s, v3.4s
        uzp1    v10.4s, v4.4s, v5.4s
        uzp1    v11.4s, v6.4s, v7.4s
        stp     q8, q9, [x0, #128]
        stp     q10, q11, [x0, #160]
        uzp2    v0.4s, v0.4s, v1.4s
        uzp2    v1.4s, v2.4s, v3.4s
        uzp2    v2.4s, v4.4s, v5.4s
        uzp2    v3.4s, v6.4s, v7.4s
        stp     q0, q1, [x0, #192]
        stp     q2, q3, [x0, #224]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmulbase_madd_scan)

// Local subroutine: the doubling of the accumulator X, Y, Z (projective)
// of the point block at x0, giving X, Y, Z, T in extended coordinates.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmulbase_dbl)

Ledwards448_scalarmulbase_dbl:
        CFI_START
        ldp     q0, q1, [x0, #0]
        ldp     q2, q3, [x0, #32]
        ldp     q4, q5, [x0, #64]
        ldp     q6, q7, [x0, #96]
        zip1    v8.4s, v0.4s, v4.4s
        zip2    v0.4s, v0.4s, v4.4s
        zip1    v4.4s, v1.4s, v5.4s
        zip2    v1.4s, v1.4s, v5.4s
        zip1    v5.4s, v2.4s, v6.4s
        zip2    v2.4s, v2.4s, v6.4s
        zip1    v6.4s, v3.4s, v7.4s
        zip2    v3.4s, v3.4s, v7.4s
        add     v7.4s, v8.4s, v5.4s
        add     v9.4s, v0.4s, v2.4s
        add     v10.4s, v4.4s, v6.4s
        add     v11.4s, v1.4s, v3.4s
        umull2  v12.2d, v7.4s, v11.4s
        umull2  v13.2d, v7.4s, v11.4s
        umlal   v12.2d, v9.2s, v11.2s
        umlal   v13.2d, v9.2s, v11.2s
        umull2  v14.2d, v9.4s, v11.4s
        umull2  v15.2d, v9.4s, v11.4s
        umlal   v14.2d, v10.2s, v11.2s
        umlal   v15.2d, v10.2s, v11.2s
        umull2  v16.2d, v10.4s, v11.4s
        umull2  v17.2d, v10.4s, v11.4s
        umull   v18.2d, v7.2s, v11.2s
        umlal2  v12.2d, v9.4s, v10.4s
        umlal2  v13.2d, v9.4s, v10.4s
        umlal   v17.2d, v7.2s, v10.2s
        umlal2  v18.2d, v7.4s, v10.4s
        umlal   v18.2d, v9.2s, v10.2s
        umlal2  v13.2d, v5.4s, v3.4s
        umlal   v13.2d, v2.2s, v3.2s
        umlal2  v15.2d, v2.4s, v3.4s
        umlal   v15.2d, v6.2s, v3.2s
        umlal2  v17.2d, v6.4s, v3.4s
        umull   v19.2d, v5.2s, v3.2s
        umlal2  v13.2d, v2.4s, v6.4s
        umlal   v16.2d, v5.2s, v6.2s
        umlal2  v19.2d, v5.4s, v6.4s
        umlal   v19.2d, v2.2s, v6.2s
        umlal   v14.2d, v5.2s, v2.2s
        umlal2  v16.2d, v5.4s, v2.4s
        umlal   v15.2d, v7.2s, v9.2s
        umlal2  v17.2d, v7.4s, v9.4s
        umlal   v19.2d, v8.2s, v1.2s
        umlsl2  v12.2d, v8.4s, v1.4s
        umlsl   v12.2d, v0.2s, v1.2s
        umlsl2  v14.2d, v0.4s, v1.4s
        umlsl   v14.2d, v4.2s, v1.2s
        umlsl2  v16.2d, v4.4s, v1.4s
        umlsl   v18.2d, v8.2s, v1.2s
        umlal   v16.2d, v8.2s, v4.2s
        umlal2  v19.2d, v8.4s, v4.4s
        umlal   v19.2d, v0.2s, v4.2s
        umlsl2  v12.2d, v0.4s, v4.4s
        umlsl   v17.2d, v8.2s, v4.2s
        umlsl2  v18.2d, v8.4s, v4.4s
        umlsl   v18.2d, v0.2s, v4.2s
        umlal   v14.2d, v8.2s, v0.2s
        umlal2  v16.2d, v8.4s, v0.4s
        umlsl   v15.2d, v8.2s, v0.2s
        umlsl2  v17.2d, v8.4s, v0.4s
        add     v12.2d, v12.2d, v12.2d
        add     v13.2d, v13.2d, v13.2d
        add     v14.2d, v14.2d, v14.2d
        add     v15.2d, v15.2d, v15.2d
        add     v16.2d, v16.2d, v16.2d
        add     v17.2d, v17.2d, v17.2d
        add     v18.2d, v18.2d, v18.2d
        add     v19.2d, v19.2d, v19.2d
        umlal   v12.2d, v8.2s, v8.2s
        umlal   v12.2d, v10.2s, v10.2s
        umlal   v13.2d, v10.2s, v10.2s
        umlal   v12.2d, v5.2s, v5.2s
        umlal   v13.2d, v6.2s, v6.2s
        umlal   v13.2d, v7.2s, v7.2s
        umlal2  v14.2d, v8.4s, v8.4s
        umlal2  v14.2d, v10.4s, v10.4s
        umlal2  v15.2d, v10.4s, v10.4s
        umlal2  v14.2d, v5.4s, v5.4s
        umlal2  v15.2d, v6.4s, v6.4s
        umlal2  v15.2d, v7.4s, v7.4s
        umlal   v16.2d, v0.2s, v0.2s
        umlal   v16.2d, v11.2s, v11.2s
        umlal   v17.2d, v11.2s, v11.2s
        umlal   v16.2d, v2.2s, v2.2s
        umlal   v17.2d, v3.2s, v3.2s
        umlal   v17.2d, v9.2s, v9.2s
        umlal2  v19.2d, v0.4s, v0.4s
        umlal2  v19.2d, v11.4s, v11.4s
        umlal2  v18.2d, v11.4s, v11.4s
        umlal2  v19.2d, v2.4s, v2.4s
        umlal2  v18.2d, v3.4s, v3.4s
        umlal2  v18.2d, v9.4s, v9.4s
        umlsl   v13.2d, v8.2s, v8.2s
        umlsl   v12.2d, v4.2s, v4.2s
        umlsl2  v15.2d, v8.4s, v8.4s
        umlsl2  v14.2d, v4.4s, v4.4s
        umlsl   v17.2d, v0.2s, v0.2s
        umlsl   v16.2d, v1.2s, v1.2s
        umlsl2  v18.2d, v0.4s, v0.4s
        umlsl2  v19.2d, v1.4s, v1.4s
        ext     v20.16b, v11.16b, v11.16b, #8
        umull   v21.2d, v9.2s, v20.2s
        umull   v22.2d, v9.2s, v20.2s
        umull   v23.2d, v10.2s, v20.2s
        umull   v24.2d, v10.2s, v20.2s
        umull   v25.2d, v11.2s, v20.2s
        umull   v26.2d, v11.2s, v20.2s
        umull   v20.2d, v7.2s, v20.2s
        ext     v11.16b, v10.16b, v11.16b, #8
        umlal2  v21.2d, v9.4s, v11.4s
        umlal2  v22.2d, v9.4s, v11.4s
        umlal   v21.2d, v10.2s, v11.2s
        umlal   v22.2d, v10.2s, v11.2s
        umlal2  v23.2d, v10.4s, v11.4s
        umlal2  v24.2d, v10.4s, v11.4s
        umlal   v26.2d, v7.2s, v11.2s
        umlal2  v20.2d, v7.4s, v11.4s
        umlal   v20.2d, v9.2s, v11.2s
        ext     v11.16b, v5.16b, v2.16b, #8
        umlal   v21.2d, v5.2s, v11.2s
        umlal2  v23.2d, v5.4s, v11.4s
        ext     v11.16b, v3.16b, v3.16b, #8
        umlal   v22.2d, v2.2s, v11.2s
        umlal   v24.2d, v6.2s, v11.2s
        umlal   v26.2d, v3.2s, v11.2s
        umull   v11.2d, v5.2s, v11.2s
        ext     v3.16b, v6.16b, v3.16b, #8
        umlal2  v22.2d, v2.4s, v3.4s
        umlal   v22.2d, v6.2s, v3.2s
        umlal2  v24.2d, v6.4s, v3.4s
        umlal   v25.2d, v5.2s, v3.2s
        umlal2  v11.2d, v5.4s, v3.4s
        umlal   v11.2d, v2.2s, v3.2s
        ext     v3.16b, v7.16b, v9.16b, #8
        umlal   v22.2d, v7.2s, v3.2s
        umlal2  v24.2d, v7.4s, v3.4s
        ext     v3.16b, v2.16b, v6.16b, #8
        umlal   v23.2d, v5.2s, v3.2s
        umlal2  v25.2d, v5.4s, v3.4s
        umlal   v25.2d, v2.2s, v3.2s
        umlal2  v11.2d, v2.4s, v3.4s
        ext     v2.16b, v9.16b, v10.16b, #8
        umlal   v24.2d, v7.2s, v2.2s
        umlal2  v26.2d, v7.4s, v2.4s
        umlal   v26.2d, v9.2s, v2.2s
        umlal2  v20.2d, v9.4s, v2.4s
        ext     v2.16b, v8.16b, v0.16b, #8
        umlal   v21.2d, v8.2s, v2.2s
        umlal2  v23.2d, v8.4s, v2.4s
        umlsl   v22.2d, v8.2s, v2.2s
        umlsl2  v24.2d, v8.4s, v2.4s
        ext     v2.16b, v1.16b, v5.16b, #8
        umlal   v11.2d, v8.2s, v2.2s
        umlsl   v21.2d, v0.2s, v2.2s
        umlsl   v23.2d, v4.2s, v2.2s
        umlsl   v25.2d, v1.2s, v2.2s
        umlsl   v20.2d, v8.2s, v2.2s
        ext     v1.16b, v4.16b, v1.16b, #8
        umlal   v25.2d, v8.2s, v1.2s
        umlal2  v11.2d, v8.4s, v1.4s
        umlal   v11.2d, v0.2s, v1.2s
        umlsl2  v21.2d, v0.4s, v1.4s
        umlsl   v21.2d, v4.2s, v1.2s
        umlsl2  v23.2d, v4.4s, v1.4s
        umlsl   v26.2d, v8.2s, v1.2s
        umlsl2  v20.2d, v8.4s, v1.4s
        umlsl   v20.2d, v0.2s, v1.2s
        ext     v1.16b, v0.16b, v4.16b, #8
        umlal   v23.2d, v8.2s, v1.2s
        umlal2  v25.2d, v8.4s, v1.4s
        umlal   v25.2d, v0.2s, v1.2s
        umlal2  v11.2d, v0.4s, v1.4s
        umlsl   v24.2d, v8.2s, v1.2s
        umlsl2  v26.2d, v8.4s, v1.4s
        umlsl   v26.2d, v0.2s, v1.2s
        umlsl2  v20.2d, v0.4s, v1.4s
        add     v0.2d, v21.2d, v21.2d
        add     v1.2d, v22.2d, v22.2d
        add     v2.2d, v23.2d, v23.2d
        add     v3.2d, v24.2d, v24.2d
        add     v4.2d, v25.2d, v25.2d
        add     v5.2d, v26.2d, v26.2d
        add     v6.2d, v20.2d, v20.2d
        add     v7.2d, v11.2d, v11.2d
        movi    v8.2d, #0xffffffff
        ushr    v8.2d, v8.2d, #4
        usra    v0.2d, v12.2d, #28
        and     v9.16b, v12.16b, v8.16b
        usra    v1.2d, v13.2d, #28
        and     v10.16b, v13.16b, v8.16b
        usra    v14.2d, v0.2d, #28
        and     v0.16b, v0.16b, v8.16b
        usra    v15.2d, v1.2d, #28
        and     v1.16b, v1.16b, v8.16b
        usra    v2.2d, v14.2d, #28
        and     v11.16b, v14.16b, v8.16b
        usra    v3.2d, v15.2d, #28
        and     v12.16b, v15.16b, v8.16b
        usra    v16.2d, v2.2d, #28
        and     v2.16b, v2.16b, v8.16b
        usra    v17.2d, v3.2d, #28
        and     v3.16b, v3.16b, v8.16b
        usra    v4.2d, v16.2d, #28
        and     v13.16b, v16.16b, v8.16b
        usra    v5.2d, v17.2d, #28
        and     v14.16b, v17.16b, v8.16b
        usra    v19.2d, v4.2d, #28
        and     v4.16b, v4.16b, v8.16b
        usra    v18.2d, v5.2d, #28
        and     v5.16b, v5.16b, v8.16b
        usra    v7.2d, v19.2d, #28
        and     v15.16b, v19.16b, v8.16b
        usra    v6.2d, v18.2d, #28
        and     v16.16b, v18.16b, v8.16b
        usra    v10.2d, v7.2d, #28
        usra    v10.2d, v6.2d, #28
        usra    v9.2d, v6.2d, #28
        and     v7.16b, v7.16b, v8.16b
        and     v6.16b, v6.16b, v8.16b
        usra    v0.2d, v9.2d, #28
        and     v9.16b, v9.16b, v8.16b
        usra    v1.2d, v10.2d, #28
        and     v8.16b, v10.16b, v8.16b
        uzp1    v0.4s, v9.4s, v0.4s
        uzp1    v2.4s, v11.4s, v2.4s
        uzp1    v4.4s, v13.4s, v4.4s
        uzp1    v7.4s, v15.4s, v7.4s
        uzp1    v1.4s, v8.4s, v1.4s
        uzp1    v3.4s, v12.4s, v3.4s
        uzp1    v5.4s, v14.4s, v5.4s
        uzp1    v6.4s, v16.4s, v6.4s
        stp     q0, q2, [sp, #0]
        stp     q4, q7, [sp, #32]
        stp     q1, q3, [sp, #64]
        stp     q5, q6, [sp, #96]
        ldp     q0, q1, [x0, #0]
        ldp     q2, q3, [x0, #32]
        ldp     q4, q5, [x0, #64]
        ldp     q6, q7, [x0, #96]
        ldp     q8, q9, [x0, #128]
        ldp     q10, q11, [x0, #160]
        add     v0.4s, v0.4s, v4.4s
        add     v1.4s, v1.4s, v5.4s
        add     v2.4s, v2.4s, v6.4s
        add     v3.4s, v3.4s, v7.4s
        zip1    v4.4s, v8.4s, v0.4s
        zip2    v0.4s, v8.4s, v0.4s
        zip1    v5.4s, v9.4s, v1.4s
        zip2    v1.4s, v9.4s, v1.4s
        zip1    v6.4s, v10.4s, v2.4s
        zip2    v2.4s, v10.4s, v2.4s
        zip1    v7.4s, v11.4s, v3.4s
        zip2    v3.4s, v11.4s, v3.4s
        add     v8.4s, v4.4s, v6.4s
        add     v9.4s, v0.4s, v2.4s
        add     v10.4s, v5.4s, v7.4s
        add     v11.4s, v1.4s, v3.4s
        umull2  v12.2d, v8.4s, v11.4s
        umull2  v13.2d, v8.4s, v11.4s
        umlal   v12.2d, v9.2s, v11.2s
        umlal   v13.2d, v9.2s, v11.2s
        umull2  v14.2d, v9.4s, v11.4s
        umull2  v15.2d, v9.4s, v11.4s
        umlal   v14.2d, v10.2s, v11.2s
        umlal   v15.2d, v10.2s, v11.2s
        umull2  v16.2d, v10.4s, v11.4s
        umull2  v17.2d, v10.4s, v11.4s
        umull   v18.2d, v8.2s, v11.2s
        umlal2  v12.2d, v9.4s, v10.4s
        umlal2  v13.2d, v9.4s, v10.4s
        umlal   v17.2d, v8.2s, v10.2s
        umlal2  v18.2d, v8.4s, v10.4s
        umlal   v18.2d, v9.2s, v10.2s
        umlal2  v13.2d, v6.4s, v3.4s
        umlal   v13.2d, v2.2s, v3.2s
        umlal2  v15.2d, v2.4s, v3.4s
        umlal   v15.2d, v7.2s, v3.2s
        umlal2  v17.2d, v7.4s, v3.4s
        umull   v19.2d, v6.2s, v3.2s
        umlal2  v13.2d, v2.4s, v7.4s
        umlal   v16.2d, v6.2s, v7.2s
        umlal2  v19.2d, v6.4s, v7.4s
        umlal   v19.2d, v2.2s, v7.2s
        umlal   v14.2d, v6.2s, v2.2s
        umlal2  v16.2d, v6.4s, v2.4s
        umlal   v15.2d, v8.2s, v9.2s
        umlal2  v17.2d, v8.4s, v9.4s
        umlal   v19.2d, v4.2s, v1.2s
        umlsl2  v12.2d, v4.4s, v1.4s
        umlsl   v12.2d, v0.2s, v1.2s
        umlsl2  v14.2d, v0.4s, v1.4s
        umlsl   v14.2d, v5.2s, v1.2s
        umlsl2  v16.2d, v5.4s, v1.4s
        umlsl   v18.2d, v4.2s, v1.2s
        umlal   v16.2d, v4.2s, v5.2s
        umlal2  v19.2d, v4.4s, v5.4s
        umlal   v19.2d, v0.2s, v5.2s
        umlsl2  v12.2d, v0.4s, v5.4s
        umlsl   v17.2d, v4.2s, v5.2s
        umlsl2  v18.2d, v4.4s, v5.4s
        umlsl   v18.2d, v0.2s, v5.2s
        umlal   v14.2d, v4.2s, v0.2s
        umlal2  v16.2d, v4.4s, v0.4s
        umlsl   v15.2d, v4.2s, v0.2s
        umlsl2  v17.2d, v4.4s, v0.4s
        add     v12.2d, v12.2d, v12.2d
        add     v13.2d, v13.2d, v13.2d
        add     v14.2d, v14.2d, v14.2d
        add     v15.2d, v15.2d, v15.2d
        add     v16.2d, v16.2d, v16.2d
        add     v17.2d, v17.2d, v17.2d
        add     v18.2d, v18.2d, v18.2d
        add     v19.2d, v19.2d, v19.2d
        umlal   v12.2d, v4.2s, v4.2s
        umlal   v12.2d, v10.2s, v10.2s
        umlal   v13.2d, v10.2s, v10.2s
        umlal   v12.2d, v6.2s, v6.2s
        umlal   v13.2d, v7.2s, v7.2s
        umlal   v13.2d, v8.2s, v8.2s
        umlal2  v14.2d, v4.4s, v4.4s
        umlal2  v14.2d, v10.4s, v10.4s
        umlal2  v15.2d, v10.4s, v10.4s
        umlal2  v14.2d, v6.4s, v6.4s
        umlal2  v15.2d, v7.4s, v7.4s
        umlal2  v15.2d, v8.4s, v8.4s
        umlal   v16.2d, v0.2s, v0.2s
        umlal   v16.2d, v11.2s, v11.2s
        umlal   v17.2d, v11.2s, v11.2s
        umlal   v16.2d, v2.2s, v2.2s
        umlal   v17.2d, v3.2s, v3.2s
        umlal   v17.2d, v9.2s, v9.2s
        umlal2  v19.2d, v0.4s, v0.4s
        umlal2  v19.2d, v11.4s, v11.4s
        umlal2  v18.2d, v11.4s, v11.4s
        umlal2  v19.2d, v2.4s, v2.4s
        umlal2  v18.2d, v3.4s, v3.4s
        umlal2  v18.2d, v9.4s, v9.4s
        umlsl   v13.2d, v4.2s, v4.2s
        umlsl   v12.2d, v5.2s, v5.2s
        umlsl2  v15.2d, v4.4s, v4.4s
        umlsl2  v14.2d, v5.4s, v5.4s
        umlsl   v17.2d, v0.2s, v0.2s
        umlsl   v16.2d, v1.2s, v1.2s
        umlsl2  v18.2d, v0.4s, v0.4s
        umlsl2  v19.2d, v1.4s, v1.4s
        ext     v20.16b, v11.16b, v11.16b, #8
        umull   v21.2d, v9.2s, v20.2s
        umull   v22.2d, v9.2s, v20.2s
        umull   v23.2d, v10.2s, v20.2s
        umull   v24.2d, v10.2s, v20.2s
        umull   v25.2d, v11.2s, v20.2s
        umull   v26.2d, v11.2s, v20.2s
        umull   v20.2d, v8.2s, v20.2s
        ext     v11.16b, v10.16b, v11.16b, #8
        umlal2  v21.2d, v9.4s, v11.4s
        umlal2  v22.2d, v9.4s, v11.4s
        umlal   v21.2d, v10.2s, v11.2s
        umlal   v22.2d, v10.2s, v11.2s
        umlal2  v23.2d, v10.4s, v11.4s
        umlal2  v24.2d, v10.4s, v11.4s
        umlal   v26.2d, v8.2s, v11.2s
        umlal2  v20.2d, v8.4s, v11.4s
        umlal   v20.2d, v9.2s, v11.2s
        ext     v11.16b, v6.16b, v2.16b, #8
        umlal   v21.2d, v6.2s, v11.2s
        umlal2  v23.2d, v6.4s, v11.4s
        ext     v11.16b, v3.16b, v3.16b, #8
        umlal   v22.2d, v2.2s, v11.2s
        umlal   v24.2d, v7.2s, v11.2s
        umlal   v26.2d, v3.2s, v11.2s
        umull   v11.2d, v6.2s, v11.2s
        ext     v3.16b, v7.16b, v3.16b, #8
        umlal2  v22.2d, v2.4s, v3.4s
        umlal   v22.2d, v7.2s, v3.2s
        umlal2  v24.2d, v7.4s, v3.4s
        umlal   v25.2d, v6.2s, v3.2s
        umlal2  v11.2d, v6.4s, v3.4s
        umlal   v11.2d, v2.2s, v3.2s
        ext     v3.16b, v8.16b, v9.16b, #8
        umlal   v22.2d, v8.2s, v3.2s
        umlal2  v24.2d, v8.4s, v3.4s
        ext     v3.16b, v2.16b, v7.16b, #8
        umlal   v23.2d, v6.2s, v3.2s
        umlal2  v25.2d, v6.4s, v3.4s
        umlal   v25.2d, v2.2s, v3.2s
        umlal2  v11.2d, v2.4s, v3.4s
        ext     v2.16b, v9.16b, v10.16b, #8
        umlal   v24.2d, v8.2s, v2.2s
        umlal2  v26.2d, v8.4s, v2.4s
        umlal   v26.2d, v9.2s, v2.2s
        umlal2  v20.2d, v9.4s, v2.4s
        ext     v2.16b, v4.16b, v0.16b, #8
        umlal   v21.2d, v4.2s, v2.2s
        umlal2  v23.2d, v4.4s, v2.4s
        umlsl   v22.2d, v4.2s, v2.2s
        umlsl2  v24.2d, v4.4s, v2.4s
        ext     v2.16b, v1.16b, v6.16b, #8
        umlal   v11.2d, v4.2s, v2.2s
        umlsl   v21.2d, v0.2s, v2.2s
        umlsl   v23.2d, v5.2s, v2.2s
        umlsl   v25.2d, v1.2s, v2.2s
        umlsl   v20.2d, v4.2s, v2.2s
        ext     v1.16b, v5.16b, v1.16b, #8
        umlal   v25.2d, v4.2s, v1.2s
        umlal2  v11.2d, v4.4s, v1.4s
        umlal   v11.2d, v0.2s, v1.2s
        umlsl2  v21.2d, v0.4s, v1.4s
        umlsl   v21.2d, v5.2s, v1.2s
        umlsl2  v23.2d, v5.4s, v1.4s
        umlsl   v26.2d, v4.2s, v1.2s
        umlsl2  v20.2d, v4.4s, v1.4s
        umlsl   v20.2d, v0.2s, v1.2s
        ext     v1.16b, v0.16b, v5.16b, #8
        umlal   v23.2d, v4.2s, v1.2s
        umlal2  v25.2d, v4.4s, v1.4s
        umlal   v25.2d, v0.2s, v1.2s
        umlal2  v11.2d, v0.4s, v1.4s
        umlsl   v24.2d, v4.2s, v1.2s
        umlsl2  v26.2d, v4.4s, v1.4s
        umlsl   v26.2d, v0.2s, v1.2s
        umlsl2  v20.2d, v0.4s, v1.4s
        add     v0.2d, v21.2d, v21.2d
        add     v1.2d, v22.2d, v22.2d
        add     v2.2d, v23.2d, v23.2d
        add     v3.2d, v24.2d, v24.2d
        add     v4.2d, v25.2d, v25.2d
        add     v5.2d, v26.2d, v26.2d
        add     v6.2d, v20.2d, v20.2d
        add     v7.2d, v11.2d, v11.2d
        movi    v8.2d, #0xffffffff
        ushr    v8.2d, v8.2d, #4
        usra    v0.2d, v12.2d, #28
        and     v9.16b, v12.16b, v8.16b
        usra    v1.2d, v13.2d, #28
        and     v10.16b, v13.16b, v8.16b
        usra    v14.2d, v0.2d, #28
        and     v0.16b, v0.16b, v8.16b
        usra    v15.2d, v1.2d, #28
        and     v1.16b, v1.16b, v8.16b
        usra    v2.2d, v14.2d, #28
        and     v11.16b, v14.16b, v8.16b
        usra    v3.2d, v15.2d, #28
        and     v12.16b, v15.16b, v8.16b
        usra    v16.2d, v2.2d, #28
        and     v2.16b, v2.16b, v8.16b
        usra    v17.2d, v3.2d, #28
        and     v3.16b, v3.16b, v8.16b
        usra    v4.2d, v16.2d, #28
        and     v13.16b, v16.16b, v8.16b
        usra    v5.2d, v17.2d, #28
        and     v14.16b, v17.16b, v8.16b
        usra    v19.2d, v4.2d, #28
        and     v4.16b, v4.16b, v8.16b
        usra    v18.2d, v5.2d, #28
        and     v5.16b, v5.16b, v8.16b
        usra    v7.2d, v19.2d, #28
        and     v15.16b, v19.16b, v8.16b
        usra    v6.2d, v18.2d, #28
        and     v16.16b, v18.16b, v8.16b
        usra    v10.2d, v7.2d, #28
        usra    v10.2d, v6.2d, #28
        usra    v9.2d, v6.2d, #28
        and     v7.16b, v7.16b, v8.16b
        and     v6.16b, v6.16b, v8.16b
        usra    v0.2d, v9.2d, #28
        and     v9.16b, v9.16b, v8.16b
        usra    v1.2d, v10.2d, #28
        and     v8.16b, v10.16b, v8.16b
        uzp1    v0.4s, v9.4s, v0.4s
        uzp1    v2.4s, v11.4s, v2.4s
        uzp1    v4.4s, v13.4s, v4.4s
        uzp1    v7.4s, v15.4s, v7.4s
        uzp1    v1.4s, v8.4s, v1.4s
        uzp1    v3.4s, v12.4s, v3.4s
        uzp1    v5.4s, v14.4s, v5.4s
        uzp1    v6.4s, v16.4s, v6.4s
        ldp     q8, q9, [sp, #0]
        ldp     q10, q11, [sp, #32]
        ldp     q12, q13, [sp, #64]
        ldp     q14, q15, [sp, #96]
        movi    v16.2d, #0xffffffffffffffff
        ushr    v17.4s, v16.4s, #4
        shl     v17.4s, v17.4s, #1
        ushr    v16.4s, v16.4s, #5
        shl     v16.4s, v16.4s, #2
        zip1    v16.2d, v16.2d, v17.2d
        shl     v18.4s, v17.4s, #1
        shl     v19.4s, v16.4s, #1
        rev64   v20.4s, v8.4s
        add     v21.4s, v8.4s, v20.4s
        add     v22.4s, v0.4s, v18.4s
        sub     v22.4s, v22.4s, v21.4s
        trn2    v21.4s, v22.4s, v21.4s
        add     v0.4s, v0.4s, v22.4s
        add     v20.4s, v20.4s, v17.4s
        sub     v8.4s, v20.4s, v8.4s
        trn1    v0.4s, v0.4s, v8.4s
        rev64   v8.4s, v9.4s
        add     v20.4s, v9.4s, v8.4s
        add     v22.4s, v2.4s, v18.4s
        sub     v22.4s, v22.4s, v20.4s
        trn2    v20.4s, v22.4s, v20.4s
        add     v2.4s, v2.4s, v22.4s
        add     v8.4s, v8.4s, v17.4s
        sub     v8.4s, v8.4s, v9.4s
        trn1    v2.4s, v2.4s, v8.4s
        rev64   v8.4s, v10.4s
        add     v9.4s, v10.4s, v8.4s
        add     v22.4s, v4.4s, v18.4s
        sub     v22.4s, v22.4s, v9.4s
        trn2    v9.4s, v22.4s, v9.4s
        add     v4.4s, v4.4s, v22.4s
        add     v8.4s, v8.4s, v17.4s
        sub     v8.4s, v8.4s, v10.4s
        trn1    v4.4s, v4.4s, v8.4s
        rev64   v8.4s, v11.4s
        add     v10.4s, v11.4s, v8.4s
        add     v22.4s, v7.4s, v18.4s
        sub     v22.4s, v22.4s, v10.4s
        trn2    v10.4s, v22.4s, v10.4s
        add     v7.4s, v7.4s, v22.4s
        add     v8.4s, v8.4s, v17.4s
        sub     v8.4s, v8.4s, v11.4s
        trn1    v7.4s, v7.4s, v8.4s
        rev64   v8.4s, v12.4s
        add     v11.4s, v12.4s, v8.4s
        add     v19.4s, v1.4s, v19.4s
        sub     v19.4s, v19.4s, v11.4s
        trn2    v11.4s, v19.4s, v11.4s
        add     v1.4s, v1.4s, v19.4s
        add     v8.4s, v8.4s, v16.4s
        sub     v8.4s, v8.4s, v12.4s
        trn1    v1.4s, v1.4s, v8.4s
        rev64   v8.4s, v13.4s
        add     v12.4s, v13.4s, v8.4s
        add     v16.4s, v3.4s, v18.4s
        sub     v16.4s, v16.4s, v12.4s
        trn2    v12.4s, v16.4s, v12.4s
        add     v3.4s, v3.4s, v16.4s
        add     v8.4s, v8.4s, v17.4s
        sub     v8.4s, v8.4s, v13.4s
        trn1    v3.4s, v3.4s, v8.4s
        rev64   v8.4s, v14.4s
        add     v13.4s, v14.4s, v8.4s
        add     v16.4s, v5.4s, v18.4s
        sub     v16.4s, v16.4s, v13.4s
        trn2    v13.4s, v16.4s, v13.4s
        add     v5.4s, v5.4s, v16.4s
        add     v8.4s, v8.4s, v17.4s
        sub     v8.4s, v8.4s, v14.4s
        trn1    v5.4s, v5.4s, v8.4s
        rev64   v8.4s, v15.4s
        add     v14.4s, v15.4s, v8.4s
        add     v16.4s, v6.4s, v18.4s
        sub     v16.4s, v16.4s, v14.4s
        trn2    v14.4s, v16.4s, v14.4s
        add     v6.4s, v6.4s, v16.4s
        add     v8.4s, v8.4s, v17.4s
        sub     v8.4s, v8.4s, v15.4s
        trn1    v6.4s, v6.4s, v8.4s
        movi    v8.2d, #0xffffffffffffffff
        ushr    v8.4s, v8.4s, #4
        ushr    v15.4s, v0.4s, #28
        ushr    v16.4s, v2.4s, #28
        ushr    v17.4s, v4.4s, #28
        ushr    v18.4s, v7.4s, #28
        ushr    v19.4s, v1.4s, #28
        ushr    v22.4s, v3.4s, #28
        ushr    v23.4s, v5.4s, #28
        ushr    v24.4s, v6.4s, #28
        and     v0.16b, v0.16b, v8.16b
        and     v2.16b, v2.16b, v8.16b
        and     v4.16b, v4.16b, v8.16b
        and     v7.16b, v7.16b, v8.16b
        and     v1.16b, v1.16b, v8.16b
        and     v3.16b, v3.16b, v8.16b
        and     v5.16b, v5.16b, v8.16b
        and     v6.16b, v6.16b, v8.16b
        ext     v8.16b, v24.16b, v15.16b, #8
        add     v0.4s, v0.4s, v8.4s
        ext     v8.16b, v15.16b, v16.16b, #8
        add     v2.4s, v2.4s, v8.4s
        ext     v8.16b, v16.16b, v17.16b, #8
        add     v4.4s, v4.4s, v8.4s
        ext     v8.16b, v17.16b, v18.16b, #8
        add     v7.4s, v7.4s, v8.4s
        add     v8.4s, v18.4s, v24.4s
        ext     v8.16b, v8.16b, v19.16b, #8
        add     v1.4s, v1.4s, v8.4s
        ext     v8.16b, v19.16b, v22.16b, #8
        add     v3.4s, v3.4s, v8.4s
        ext     v8.16b, v22.16b, v23.16b, #8
        add     v5.4s, v5.4s, v8.4s
        ext     v8.16b, v23.16b, v24.16b, #8
        add     v6.4s, v6.4s, v8.4s
        add     x4, sp, #1952
        add     v8.4s, v0.4s, v1.4s
        add     v15.4s, v2.4s, v3.4s
        add     v16.4s, v4.4s, v5.4s
        add     v17.4s, v7.4s, v6.4s
        add     v18.4s, v8.4s, v1.4s
        add     v19.4s, v15.4s, v3.4s
        add     v22.4s, v16.4s, v5.4s
        add     v23.4s, v17.4s, v6.4s
        stp     q0, q2, [x4, #-112]
        stp     q4, q7, [x4, #-80]
        stp     q1, q3, [x4, #-48]
        stp     q5, q6, [x4, #-16]
        stp     q8, q15, [x4, #32]
        stp     q16, q17, [x4, #64]
        stp     q18, q19, [x4, #112]
        stp     q22, q23, [x4, #144]
        movi    v0.2d, #0xffffffffffffffff
        ushr    v0.4s, v0.4s, #4
        ushr    v1.4s, v21.4s, #28
        ushr    v2.4s, v20.4s, #28
        ushr    v3.4s, v9.4s, #28
        ushr    v4.4s, v10.4s, #28
        ushr    v5.4s, v11.4s, #28
        ushr    v6.4s, v12.4s, #28
        ushr    v7.4s, v13.4s, #28
        ushr    v8.4s, v14.4s, #28
        and     v15.16b, v21.16b, v0.16b
        and     v16.16b, v20.16b, v0.16b
        and     v9.16b, v9.16b, v0.16b
        and     v10.16b, v10.16b, v0.16b
        and     v11.16b, v11.16b, v0.16b
        and     v12.16b, v12.16b, v0.16b
        and     v13.16b, v13.16b, v0.16b
        and     v0.16b, v14.16b, v0.16b
        ext     v14.16b, v8.16b, v1.16b, #8
        add     v14.4s, v15.4s, v14.4s
        ext     v1.16b, v1.16b, v2.16b, #8
        add     v1.4s, v16.4s, v1.4s
        ext     v2.16b, v2.16b, v3.16b, #8
        add     v2.4s, v9.4s, v2.4s
        ext     v3.16b, v3.16b, v4.16b, #8
        add     v3.4s, v10.4s, v3.4s
        add     v4.4s, v4.4s, v8.4s
        ext     v4.16b, v4.16b, v5.16b, #8
        add     v4.4s, v11.4s, v4.4s
        ext     v5.16b, v5.16b, v6.16b, #8
        add     v5.4s, v12.4s, v5.4s
        ext     v6.16b, v6.16b, v7.16b, #8
        add     v6.4s, v13.4s, v6.4s
        ext     v7.16b, v7.16b, v8.16b, #8
        add     v0.4s, v0.4s, v7.4s
        stp     q14, q1, [sp, #128]
        stp     q2, q3, [sp, #160]
        stp     q4, q5, [sp, #192]
        stp     q6, q0, [sp, #224]
        ldur    q7, [x4, #-112]
        umull   v8.2d, v14.2s, v7.2s
        umull2  v9.2d, v14.4s, v7.4s
        umlal   v9.2d, v1.2s, v7.2s
        umull2  v10.2d, v1.4s, v7.4s
        umlal   v10.2d, v2.2s, v7.2s
        umull2  v11.2d, v2.4s, v7.4s
        umlal   v11.2d, v3.2s, v7.2s
        ldur    q7, [x4, #-48]
        umull   v12.2d, v4.2s, v7.2s
        umlal2  v8.2d, v3.4s, v7.4s
        umull2  v13.2d, v4.4s, v7.4s
        umlal   v13.2d, v5.2s, v7.2s
        umull2  v15.2d, v5.4s, v7.4s
        umlal   v15.2d, v6.2s, v7.2s
        umull2  v16.2d, v6.4s, v7.4s
        umlal   v16.2d, v0.2s, v7.2s
        ldr     q7, [x4, #0]
        umlal2  v8.2d, v14.4s, v7.4s
        umlal   v8.2d, v1.2s, v7.2s
        umlal2  v9.2d, v1.4s, v7.4s
        umlal   v9.2d, v2.2s, v7.2s
        umlal2  v10.2d, v2.4s, v7.4s
        umlal   v10.2d, v3.2s, v7.2s
        umlal   v16.2d, v4.2s, v7.2s
        umlal2  v11.2d, v3.4s, v7.4s
        ldr     q7, [x4, #80]
        umlal2  v12.2d, v4.4s, v7.4s
        umlal   v12.2d, v5.2s, v7.2s
        umlal2  v13.2d, v5.4s, v7.4s
        umlal   v13.2d, v6.2s, v7.2s
        umlal2  v15.2d, v6.4s, v7.4s
        umlal   v15.2d, v0.2s, v7.2s
        umlal2  v16.2d, v0.4s, v7.4s
        ldur    q7, [x4, #-16]
        umlal2  v8.2d, v1.4s, v7.4s
        umlal   v8.2d, v2.2s, v7.2s
        umlal2  v9.2d, v2.4s, v7.4s
        umlal   v9.2d, v3.2s, v7.2s
        umlal   v15.2d, v4.2s, v7.2s
        umlal2  v10.2d, v3.4s, v7.4s
        umlal2  v16.2d, v4.4s, v7.4s
        umlal   v16.2d, v5.2s, v7.2s
        ldr     q7, [x4, #64]
        umlal2  v12.2d, v5.4s, v7.4s
        umlal   v12.2d, v6.2s, v7.2s
        umlal2  v13.2d, v6.4s, v7.4s
        umlal   v13.2d, v0.2s, v7.2s
        umlal2  v15.2d, v0.4s, v7.4s
        ldur    q7, [x4, #-32]
        umlal2  v8.2d, v2.4s, v7.4s
        umlal   v8.2d, v3.2s, v7.2s
        umlal   v13.2d, v4.2s, v7.2s
        umlal2  v9.2d, v3.4s, v7.4s
        umlal2  v15.2d, v4.4s, v7.4s
        umlal   v15.2d, v5.2s, v7.2s
        umlal2  v16.2d, v5.4s, v7.4s
        umlal   v16.2d, v6.2s, v7.2s
        ldr     q7, [x4, #48]
        umlal2  v12.2d, v6.4s, v7.4s
        umlal   v12.2d, v0.2s, v7.2s
        umlal2  v13.2d, v0.4s, v7.4s
        ldr     q7, [x4, #32]
        umlal2  v12.2d, v0.4s, v7.4s
        ldur    q7, [x4, #-96]
        umlal   v9.2d, v14.2s, v7.2s
        umlal2  v10.2d, v14.4s, v7.4s
        umlal   v10.2d, v1.2s, v7.2s
        umlal2  v11.2d, v1.4s, v7.4s
        umlal   v11.2d, v2.2s, v7.2s
        ldur    q7, [x4, #-80]
        umlal   v10.2d, v14.2s, v7.2s
        umlal2  v11.2d, v14.4s, v7.4s
        umlal   v11.2d, v1.2s, v7.2s
        ldur    q7, [x4, #-64]
        umlal   v11.2d, v14.2s, v7.2s
        add     v7.2d, v12.2d, v8.2d
        add     v12.2d, v13.2d, v9.2d
        add     v13.2d, v15.2d, v10.2d
        add     v15.2d, v16.2d, v11.2d
        ldr     q16, [x4, #32]
        add     v17.4s, v14.4s, v4.4s
        add     v18.4s, v1.4s, v5.4s
        add     v19.4s, v2.4s, v6.4s
        add     v20.4s, v3.4s, v0.4s
        umull   v21.2d, v17.2s, v16.2s
        umull2  v22.2d, v17.4s, v16.4s
        umlal   v22.2d, v18.2s, v16.2s
        umull2  v23.2d, v18.4s, v16.4s
        umlal   v23.2d, v19.2s, v16.2s
        umull2  v24.2d, v19.4s, v16.4s
        umlal   v24.2d, v20.2s, v16.2s
        ldr     q16, [x4, #160]
        umlal2  v21.2d, v17.4s, v16.4s
        umlal   v21.2d, v18.2s, v16.2s
        umlal2  v22.2d, v18.4s, v16.4s
        umlal   v22.2d, v19.2s, v16.2s
        umlal2  v23.2d, v19.4s, v16.4s
        umlal   v23.2d, v20.2s, v16.2s
        umlal2  v24.2d, v20.4s, v16.4s
        ldr     q16, [x4, #144]
        umlal2  v21.2d, v18.4s, v16.4s
        umlal   v21.2d, v19.2s, v16.2s
        umlal2  v22.2d, v19.4s, v16.4s
        umlal   v22.2d, v20.2s, v16.2s
        umlal2  v23.2d, v20.4s, v16.4s
        ldr     q16, [x4, #128]
        umlal2  v21.2d, v19.4s, v16.4s
        umlal   v21.2d, v20.2s, v16.2s
        umlal2  v22.2d, v20.4s, v16.4s
        ldr     q16, [x4, #112]
        umlal2  v21.2d, v20.4s, v16.4s
        ldr     q16, [x4, #48]
        umlal   v22.2d, v17.2s, v16.2s
        umlal2  v23.2d, v17.4s, v16.4s
        umlal   v23.2d, v18.2s, v16.2s
        umlal2  v24.2d, v18.4s, v16.4s
        umlal   v24.2d, v19.2s, v16.2s
        ldr     q16, [x4, #64]
        umlal   v23.2d, v17.2s, v16.2s
        umlal2  v24.2d, v17.4s, v16.4s
        umlal   v24.2d, v18.2s, v16.2s
        ldr     q16, [x4, #80]
        umlal   v24.2d, v17.2s, v16.2s
        sub     v8.2d, v21.2d, v8.2d
        sub     v9.2d, v22.2d, v9.2d
        sub     v10.2d, v23.2d, v10.2d
        sub     v11.2d, v24.2d, v11.2d
        ldur    q16, [x4, #-104]
        umull   v21.2d, v14.2s, v16.2s
        umull2  v22.2d, v14.4s, v16.4s
        umlal   v22.2d, v1.2s, v16.2s
        umull2  v23.2d, v1.4s, v16.4s
        umlal   v23.2d, v2.2s, v16.2s
        umull2  v24.2d, v2.4s, v16.4s
        umlal   v24.2d, v3.2s, v16.2s
        ldur    q16, [x4, #-40]
        umull   v25.2d, v4.2s, v16.2s
        umlal2  v21.2d, v3.4s, v16.4s
        umull2  v26.2d, v4.4s, v16.4s
        umlal   v26.2d, v5.2s, v16.2s
        umull2  v27.2d, v5.4s, v16.4s
        umlal   v27.2d, v6.2s, v16.2s
        umull2  v28.2d, v6.4s, v16.4s
        umlal   v28.2d, v0.2s, v16.2s
        ldur    q16, [x4, #-120]
        umlal2  v21.2d, v14.4s, v16.4s
        umlal2  v22.2d, v1.4s, v16.4s
        umlal2  v23.2d, v2.4s, v16.4s
        umlal2  v24.2d, v3.4s, v16.4s
        ldur    q16, [x4, #-56]
        umlal2  v25.2d, v4.4s, v16.4s
        umlal2  v26.2d, v5.4s, v16.4s
        umlal2  v27.2d, v6.4s, v16.4s
        umlal   v24.2d, v14.2s, v16.2s
        umlal2  v28.2d, v0.4s, v16.4s
        ldur    q16, [x4, #8]
        umlal   v21.2d, v1.2s, v16.2s
        umlal   v22.2d, v2.2s, v16.2s
        umlal   v23.2d, v3.2s, v16.2s
        umlal   v28.2d, v4.2s, v16.2s
        ldur    q16, [x4, #88]
        umlal   v25.2d, v5.2s, v16.2s
        umlal   v26.2d, v6.2s, v16.2s
        umlal   v27.2d, v0.2s, v16.2s
        ldur    q16, [x4, #-8]
        umlal2  v21.2d, v1.4s, v16.4s
        umlal   v21.2d, v2.2s, v16.2s
        umlal2  v22.2d, v2.4s, v16.4s
        umlal   v22.2d, v3.2s, v16.2s
        umlal   v27.2d, v4.2s, v16.2s
        umlal2  v23.2d, v3.4s, v16.4s
        umlal2  v28.2d, v4.4s, v16.4s
        umlal   v28.2d, v5.2s, v16.2s
        ldur    q16, [x4, #72]
        umlal2  v25.2d, v5.4s, v16.4s
        umlal   v25.2d, v6.2s, v16.2s
        umlal2  v26.2d, v6.4s, v16.4s
        umlal   v26.2d, v0.2s, v16.2s
        umlal2  v27.2d, v0.4s, v16.4s
        ldur    q16, [x4, #-24]
        umlal2  v21.2d, v2.4s, v16.4s
        umlal   v21.2d, v3.2s, v16.2s
        umlal   v26.2d, v4.2s, v16.2s
        umlal2  v22.2d, v3.4s, v16.4s
        umlal2  v27.2d, v4.4s, v16.4s
        umlal   v27.2d, v5.2s, v16.2s
        umlal2  v28.2d, v5.4s, v16.4s
        umlal   v28.2d, v6.2s, v16.2s
        ldur    q3, [x4, #56]
        umlal2  v25.2d, v6.4s, v3.4s
        umlal   v25.2d, v0.2s, v3.2s
        umlal2  v26.2d, v0.4s, v3.4s
        ldur    q3, [x4, #40]
        umlal2  v25.2d, v0.4s, v3.4s
        ldur    q0, [x4, #-88]
        umlal   v22.2d, v14.2s, v0.2s
        umlal2  v23.2d, v14.4s, v0.4s
        umlal   v23.2d, v1.2s, v0.2s
        umlal2  v24.2d, v1.4s, v0.4s
        umlal   v24.2d, v2.2s, v0.2s
        ldur    q0, [x4, #-72]
        umlal   v23.2d, v14.2s, v0.2s
        umlal2  v24.2d, v14.4s, v0.4s
        umlal   v24.2d, v1.2s, v0.2s
        add     v0.2d, v25.2d, v21.2d
        add     v1.2d, v26.2d, v22.2d
        add     v2.2d, v27.2d, v23.2d
        add     v3.2d, v28.2d, v24.2d
        ldur    q4, [x4, #40]
        umull   v5.2d, v17.2s, v4.2s
        umull2  v6.2d, v17.4s, v4.4s
        umlal   v6.2d, v18.2s, v4.2s
        umull2  v14.2d, v18.4s, v4.4s
        umlal   v14.2d, v19.2s, v4.2s
        umull2  v16.2d, v19.4s, v4.4s
        umlal   v16.2d, v20.2s, v4.2s
        ldur    q4, [x4, #24]
        umlal2  v5.2d, v17.4s, v4.4s
        umlal2  v6.2d, v18.4s, v4.4s
        umlal2  v14.2d, v19.4s, v4.4s
        umlal2  v16.2d, v20.4s, v4.4s
        ldur    q4, [x4, #168]
        umlal   v5.2d, v18.2s, v4.2s
        umlal   v6.2d, v19.2s, v4.2s
        umlal   v14.2d, v20.2s, v4.2s
        ldur    q4, [x4, #152]
        umlal2  v5.2d, v18.4s, v4.4s
        umlal   v5.2d, v19.2s, v4.2s
        umlal2  v6.2d, v19.4s, v4.4s
        umlal   v6.2d, v20.2s, v4.2s
        umlal2  v14.2d, v20.4s, v4.4s
        ldur    q4, [x4, #136]
        umlal2  v5.2d, v19.4s, v4.4s
        umlal   v5.2d, v20.2s, v4.2s
        umlal2  v6.2d, v20.4s, v4.4s
        ldur    q4, [x4, #120]
        umlal2  v5.2d, v20.4s, v4.4s
        ldur    q4, [x4, #56]
        umlal   v6.2d, v17.2s, v4.2s
        umlal2  v14.2d, v17.4s, v4.4s
        umlal   v14.2d, v18.2s, v4.2s
        umlal2  v16.2d, v18.4s, v4.4s
        umlal   v16.2d, v19.2s, v4.2s
        ldur    q4, [x4, #72]
        umlal   v14.2d, v17.2s, v4.2s
        umlal2  v16.2d, v17.4s, v4.4s
        umlal   v16.2d, v18.2s, v4.2s
        ldur    q4, [x4, #88]
        umlal   v16.2d, v17.2s, v4.2s
        sub     v4.2d, v5.2d, v21.2d
        sub     v5.2d, v6.2d, v22.2d
        sub     v6.2d, v14.2d, v23.2d
        sub     v14.2d, v16.2d, v24.2d
        movi    v16.2d, #0xffffffff
        ushr    v16.2d, v16.2d, #4
        usra    v0.2d, v7.2d, #28
        and     v7.16b, v7.16b, v16.16b
        usra    v4.2d, v8.2d, #28
        and     v8.16b, v8.16b, v16.16b
        usra    v12.2d, v0.2d, #28
        and     v0.16b, v0.16b, v16.16b
        usra    v9.2d, v4.2d, #28
        and     v4.16b, v4.16b, v16.16b
        usra    v1.2d, v12.2d, #28
        and     v12.16b, v12.16b, v16.16b
        usra    v5.2d, v9.2d, #28
        and     v9.16b, v9.16b, v16.16b
        usra    v13.2d, v1.2d, #28
        and     v1.16b, v1.16b, v16.16b
        usra    v10.2d, v5.2d, #28
        and     v5.16b, v5.16b, v16.16b
        usra    v2.2d, v13.2d, #28
        and     v13.16b, v13.16b, v16.16b
        usra    v6.2d, v10.2d, #28
        and     v10.16b, v10.16b, v16.16b
        usra    v15.2d, v2.2d, #28
        and     v2.16b, v2.16b, v16.16b
        usra    v11.2d, v6.2d, #28
        and     v6.16b, v6.16b, v16.16b
        usra    v3.2d, v15.2d, #28
        and     v15.16b, v15.16b, v16.16b
        usra    v14.2d, v11.2d, #28
        and     v11.16b, v11.16b, v16.16b
        usra    v8.2d, v3.2d, #28
        usra    v8.2d, v14.2d, #28
        usra    v7.2d, v14.2d, #28
        and     v3.16b, v3.16b, v16.16b
        and     v14.16b, v14.16b, v16.16b
        usra    v0.2d, v7.2d, #28
        and     v7.16b, v7.16b, v16.16b
        usra    v4.2d, v8.2d, #28
        and     v8.16b, v8.16b, v16.16b
        uzp1    v0.4s, v7.4s, v0.4s
        uzp1    v1.4s, v12.4s, v1.4s
        uzp1    v2.4s, v13.4s, v2.4s
        uzp1    v3.4s, v15.4s, v3.4s
        uzp1    v4.4s, v8.4s, v4.4s
        uzp1    v5.4s, v9.4s, v5.4s
        uzp1    v6.4s, v10.4s, v6.4s
        uzp1    v7.4s, v11.4s, v14.4s
        uzp1    v8.4s, v0.4s, v1.4s
        uzp1    v9.4s, v2.4s, v3.4s
        uzp1    v10.4s, v4.4s, v5.4s
        uzp1    v11.4s, v6.4s, v7.4s
        stp     q8, q9, [x0, #0]
        stp     q10, q11, [x0, #32]
        uzp2    v0.4s, v0.4s, v1.4s
        uzp2    v1.4s, v2.4s, v3.4s
        uzp2    v2.4s, v4.4s, v5.4s
        uzp2    v3.4s, v6.4s, v7.4s
        stp     q0, q1, [x0, #64]
        stp     q2, q3, [x0, #96]
        ldp     q0, q1, [sp, #128]
        ldp     q2, q3, [sp, #160]
        ldp     q4, q5, [sp, #192]
        ldp     q6, q7, [sp, #224]
        rev64   v0.4s, v0.4s
        rev64   v1.4s, v1.4s
        rev64   v2.4s, v2.4s
        rev64   v3.4s, v3.4s
        rev64   v4.4s, v4.4s
        rev64   v5.4s, v5.4s
        rev64   v6.4s, v6.4s
        rev64   v7.4s, v7.4s
        ldur    q8, [x4, #-112]
        umull   v9.2d, v0.2s, v8.2s
        umull2  v10.2d, v0.4s, v8.4s
        umlal   v10.2d, v1.2s, v8.2s
        umull2  v11.2d, v1.4s, v8.4s
        umlal   v11.2d, v2.2s, v8.2s
        umull2  v12.2d, v2.4s, v8.4s
        umlal   v12.2d, v3.2s, v8.2s
        ldur    q8, [x4, #-48]
        umull   v13.2d, v4.2s, v8.2s
        umlal2  v9.2d, v3.4s, v8.4s
        umull2  v14.2d, v4.4s, v8.4s
        umlal   v14.2d, v5.2s, v8.2s
        umull2  v15.2d, v5.4s, v8.4s
        umlal   v15.2d, v6.2s, v8.2s
        umull2  v16.2d, v6.4s, v8.4s
        umlal   v16.2d, v7.2s, v8.2s
        ldr     q8, [x4, #0]
        umlal2  v9.2d, v0.4s, v8.4s
        umlal   v9.2d, v1.2s, v8.2s
        umlal2  v10.2d, v1.4s, v8.4s
        umlal   v10.2d, v2.2s, v8.2s
        umlal2  v11.2d, v2.4s, v8.4s
        umlal   v11.2d, v3.2s, v8.2s
        umlal   v16.2d, v4.2s, v8.2s
        umlal2  v12.2d, v3.4s, v8.4s
        ldr     q8, [x4, #80]
        umlal2  v13.2d, v4.4s, v8.4s
        umlal   v13.2d, v5.2s, v8.2s
        umlal2  v14.2d, v5.4s, v8.4s
        umlal   v14.2d, v6.2s, v8.2s
        umlal2  v15.2d, v6.4s, v8.4s
        umlal   v15.2d, v7.2s, v8.2s
        umlal2  v16.2d, v7.4s, v8.4s
        ldur    q8, [x4, #-16]
        umlal2  v9.2d, v1.4s, v8.4s
        umlal   v9.2d, v2.2s, v8.2s
        umlal2  v10.2d, v2.4s, v8.4s
        umlal   v10.2d, v3.2s, v8.2s
        umlal   v15.2d, v4.2s, v8.2s
        umlal2  v11.2d, v3.4s, v8.4s
        umlal2  v16.2d, v4.4s, v8.4s
        umlal   v16.2d, v5.2s, v8.2s
        ldr     q8, [x4, #64]
        umlal2  v13.2d, v5.4s, v8.4s
        umlal   v13.2d, v6.2s, v8.2s
        umlal2  v14.2d, v6.4s, v8.4s
        umlal   v14.2d, v7.2s, v8.2s
        umlal2  v15.2d, v7.4s, v8.4s
        ldur    q8, [x4, #-32]
        umlal2  v9.2d, v2.4s, v8.4s
        umlal   v9.2d, v3.2s, v8.2s
        umlal   v14.2d, v4.2s, v8.2s
        umlal2  v10.2d, v3.4s, v8.4s
        umlal2  v15.2d, v4.4s, v8.4s
        umlal   v15.2d, v5.2s, v8.2s
        umlal2  v16.2d, v5.4s, v8.4s
        umlal   v16.2d, v6.2s, v8.2s
        ldr     q8, [x4, #48]
        umlal2  v13.2d, v6.4s, v8.4s
        umlal   v13.2d, v7.2s, v8.2s
        umlal2  v14.2d, v7.4s, v8.4s
        ldr     q8, [x4, #32]
        umlal2  v13.2d, v7.4s, v8.4s
        ldur    q8, [x4, #-96]
        umlal   v10.2d, v0.2s, v8.2s
        umlal2  v11.2d, v0.4s, v8.4s
        umlal   v11.2d, v1.2s, v8.2s
        umlal2  v12.2d, v1.4s, v8.4s
        umlal   v12.2d, v2.2s, v8.2s
        ldur    q8, [x4, #-80]
        umlal   v11.2d, v0.2s, v8.2s
        umlal2  v12.2d, v0.4s, v8.4s
        umlal   v12.2d, v1.2s, v8.2s
        ldur    q8, [x4, #-64]
        umlal   v12.2d, v0.2s, v8.2s
        add     v8.2d, v13.2d, v9.2d
        add     v13.2d, v14.2d, v10.2d
        add     v14.2d, v15.2d, v11.2d
        add     v15.2d, v16.2d, v12.2d
        ldr     q16, [x4, #32]
        add     v17.4s, v0.4s, v4.4s
        add     v18.4s, v1.4s, v5.4s
        add     v19.4s, v2.4s, v6.4s
        add     v20.4s, v3.4s, v7.4s
        umull   v21.2d, v17.2s, v16.2s
        umull2  v22.2d, v17.4s, v16.4s
        umlal   v22.2d, v18.2s, v16.2s
        umull2  v23.2d, v18.4s, v16.4s
        umlal   v23.2d, v19.2s, v16.2s
        umull2  v24.2d, v19.4s, v16.4s
        umlal   v24.2d, v20.2s, v16.2s
        ldr     q16, [x4, #160]
        umlal2  v21.2d, v17.4s, v16.4s
        umlal   v21.2d, v18.2s, v16.2s
        umlal2  v22.2d, v18.4s, v16.4s
        umlal   v22.2d, v19.2s, v16.2s
        umlal2  v23.2d, v19.4s, v16.4s
        umlal   v23.2d, v20.2s, v16.2s
        umlal2  v24.2d, v20.4s, v16.4s
        ldr     q16, [x4, #144]
        umlal2  v21.2d, v18.4s, v16.4s
        umlal   v21.2d, v19.2s, v16.2s
        umlal2  v22.2d, v19.4s, v16.4s
        umlal   v22.2d, v20.2s, v16.2s
        umlal2  v23.2d, v20.4s, v16.4s
        ldr     q16, [x4, #128]
        umlal2  v21.2d, v19.4s, v16.4s
        umlal   v21.2d, v20.2s, v16.2s
        umlal2  v22.2d, v20.4s, v16.4s
        ldr     q16, [x4, #112]
        umlal2  v21.2d, v20.4s, v16.4s
        ldr     q16, [x4, #48]
        umlal   v22.2d, v17.2s, v16.2s
        umlal2  v23.2d, v17.4s, v16.4s
        umlal   v23.2d, v18.2s, v16.2s
        umlal2  v24.2d, v18.4s, v16.4s
        umlal   v24.2d, v19.2s, v16.2s
        ldr     q16, [x4, #64]
        umlal   v23.2d, v17.2s, v16.2s
        umlal2  v24.2d, v17.4s, v16.4s
        umlal   v24.2d, v18.2s, v16.2s
        ldr     q16, [x4, #80]
        umlal   v24.2d, v17.2s, v16.2s
        sub     v9.2d, v21.2d, v9.2d
        sub     v10.2d, v22.2d, v10.2d
        sub     v11.2d, v23.2d, v11.2d
        sub     v12.2d, v24.2d, v12.2d
        ldur    q16, [x4, #-104]
        umull   v21.2d, v0.2s, v16.2s
        umull2  v22.2d, v0.4s, v16.4s
        umlal   v22.2d, v1.2s, v16.2s
        umull2  v23.2d, v1.4s, v16.4s
        umlal   v23.2d, v2.2s, v16.2s
        umull2  v24.2d, v2.4s, v16.4s
        umlal   v24.2d, v3.2s, v16.2s
        ldur    q16, [x4, #-40]
        umull   v25.2d, v4.2s, v16.2s
        umlal2  v21.2d, v3.4s, v16.4s
        umull2  v26.2d, v4.4s, v16.4s
        umlal   v26.2d, v5.2s, v16.2s
        umull2  v27.2d, v5.4s, v16.4s
        umlal   v27.2d, v6.2s, v16.2s
        umull2  v28.2d, v6.4s, v16.4s
        umlal   v28.2d, v7.2s, v16.2s
        ldur    q16, [x4, #-120]
        umlal2  v21.2d, v0.4s, v16.4s
        umlal2  v22.2d, v1.4s, v16.4s
        umlal2  v23.2d, v2.4s, v16.4s
        umlal2  v24.2d, v3.4s, v16.4s
        ldur    q16, [x4, #-56]
        umlal2  v25.2d, v4.4s, v16.4s
        umlal2  v26.2d, v5.4s, v16.4s
        umlal2  v27.2d, v6.4s, v16.4s
        umlal   v24.2d, v0.2s, v16.2s
        umlal2  v28.2d, v7.4s, v16.4s
        ldur    q16, [x4, #8]
        umlal   v21.2d, v1.2s, v16.2s
        umlal   v22.2d, v2.2s, v16.2s
        umlal   v23.2d, v3.2s, v16.2s
        umlal   v28.2d, v4.2s, v16.2s
        ldur    q16, [x4, #88]
        umlal   v25.2d, v5.2s, v16.2s
        umlal   v26.2d, v6.2s, v16.2s
        umlal   v27.2d, v7.2s, v16.2s
        ldur    q16, [x4, #-8]
        umlal2  v21.2d, v1.4s, v16.4s
        umlal   v21.2d, v2.2s, v16.2s
        umlal2  v22.2d, v2.4s, v16.4s
        umlal   v22.2d, v3.2s, v16.2s
        umlal   v27.2d, v4.2s, v16.2s
        umlal2  v23.2d, v3.4s, v16.4s
        umlal2  v28.2d, v4.4s, v16.4s
        umlal   v28.2d, v5.2s, v16.2s
        ldur    q16, [x4, #72]
        umlal2  v25.2d, v5.4s, v16.4s
        umlal   v25.2d, v6.2s, v16.2s
        umlal2  v26.2d, v6.4s, v16.4s
        umlal   v26.2d, v7.2s, v16.2s
        umlal2  v27.2d, v7.4s, v16.4s
        ldur    q16, [x4, #-24]
        umlal2  v21.2d, v2.4s, v16.4s
        umlal   v21.2d, v3.2s, v16.2s
        umlal   v26.2d, v4.2s, v16.2s
        umlal2  v22.2d, v3.4s, v16.4s
        umlal2  v27.2d, v4.4s, v16.4s
        umlal   v27.2d, v5.2s, v16.2s
        umlal2  v28.2d, v5.4s, v16.4s
        umlal   v28.2d, v6.2s, v16.2s
        ldur    q3, [x4, #56]
        umlal2  v25.2d, v6.4s, v3.4s
        umlal   v25.2d, v7.2s, v3.2s
        umlal2  v26.2d, v7.4s, v3.4s
        ldur    q3, [x4, #40]
        umlal2  v25.2d, v7.4s, v3.4s
        ldur    q3, [x4, #-88]
        umlal   v22.2d, v0.2s, v3.2s
        umlal2  v23.2d, v0.4s, v3.4s
        umlal   v23.2d, v1.2s, v3.2s
        umlal2  v24.2d, v1.4s, v3.4s
        umlal   v24.2d, v2.2s, v3.2s
        ldur    q2, [x4, #-72]
        umlal   v23.2d, v0.2s, v2.2s
        umlal2  v24.2d, v0.4s, v2.4s
        umlal   v24.2d, v1.2s, v2.2s
        add     v0.2d, v25.2d, v21.2d
        add     v1.2d, v26.2d, v22.2d
        add     v2.2d, v27.2d, v23.2d
        add     v3.2d, v28.2d, v24.2d
        ldur    q4, [x4, #40]
        umull   v5.2d, v17.2s, v4.2s
        umull2  v6.2d, v17.4s, v4.4s
        umlal   v6.2d, v18.2s, v4.2s
        umull2  v7.2d, v18.4s, v4.4s
        umlal   v7.2d, v19.2s, v4.2s
        umull2  v16.2d, v19.4s, v4.4s
        umlal   v16.2d, v20.2s, v4.2s
        ldur    q4, [x4, #24]
        umlal2  v5.2d, v17.4s, v4.4s
        umlal2  v6.2d, v18.4s, v4.4s
        umlal2  v7.2d, v19.4s, v4.4s
        umlal2  v16.2d, v20.4s, v4.4s
        ldur    q4, [x4, #168]
        umlal   v5.2d, v18.2s, v4.2s
        umlal   v6.2d, v19.2s, v4.2s
        umlal   v7.2d, v20.2s, v4.2s
        ldur    q4, [x4, #152]
        umlal2  v5.2d, v18.4s, v4.4s
        umlal   v5.2d, v19.2s, v4.2s
        umlal2  v6.2d, v19.4s, v4.4s
        umlal   v6.2d, v20.2s, v4.2s
        umlal2  v7.2d, v20.4s, v4.4s
        ldur    q4, [x4, #136]
        umlal2  v5.2d, v19.4s, v4.4s
        umlal   v5.2d, v20.2s, v4.2s
        umlal2  v6.2d, v20.4s, v4.4s
        ldur    q4, [x4, #120]
        umlal2  v5.2d, v20.4s, v4.4s
        ldur    q4, [x4, #56]
        umlal   v6.2d, v17.2s, v4.2s
        umlal2  v7.2d, v17.4s, v4.4s
        umlal   v7.2d, v18.2s, v4.2s
        umlal2  v16.2d, v18.4s, v4.4s
        umlal   v16.2d, v19.2s, v4.2s
        ldur    q4, [x4, #72]
        umlal   v7.2d, v17.2s, v4.2s
        umlal2  v16.2d, v17.4s, v4.4s
        umlal   v16.2d, v18.2s, v4.2s
        ldur    q4, [x4, #88]
        umlal   v16.2d, v17.2s, v4.2s
        sub     v4.2d, v5.2d, v21.2d
        sub     v5.2d, v6.2d, v22.2d
        sub     v6.2d, v7.2d, v23.2d
        sub     v7.2d, v16.2d, v24.2d
        movi    v16.2d, #0xffffffff
        ushr    v16.2d, v16.2d, #4
        usra    v0.2d, v8.2d, #28
        and     v8.16b, v8.16b, v16.16b
        usra    v4.2d, v9.2d, #28
        and     v9.16b, v9.16b, v16.16b
        usra    v13.2d, v0.2d, #28
        and     v0.16b, v0.16b, v16.16b
        usra    v10.2d, v4.2d, #28
        and     v4.16b, v4.16b, v16.16b
        usra    v1.2d, v13.2d, #28
        and     v13.16b, v13.16b, v16.16b
        usra    v5.2d, v10.2d, #28
        and     v10.16b, v10.16b, v16.16b
        usra    v14.2d, v1.2d, #28
        and     v1.16b, v1.16b, v16.16b
        usra    v11.2d, v5.2d, #28
        and     v5.16b, v5.16b, v16.16b
        usra    v2.2d, v14.2d, #28
        and     v14.16b, v14.16b, v16.16b
        usra    v6.2d, v11.2d, #28
        and     v11.16b, v11.16b, v16.16b
        usra    v15.2d, v2.2d, #28
        and     v2.16b, v2.16b, v16.16b
        usra    v12.2d, v6.2d, #28
        and     v6.16b, v6.16b, v16.16b
        usra    v3.2d, v15.2d, #28
        and     v15.16b, v15.16b, v16.16b
        usra    v7.2d, v12.2d, #28
        and     v12.16b, v12.16b, v16.16b
        usra    v9.2d, v3.2d, #28
        usra    v9.2d, v7.2d, #28
        usra    v8.2d, v7.2d, #28
        and     v3.16b, v3.16b, v16.16b
        and     v7.16b, v7.16b, v16.16b
        usra    v0.2d, v8.2d, #28
        and     v8.16b, v8.16b, v16.16b
        usra    v4.2d, v9.2d, #28
        and     v9.16b, v9.16b, v16.16b
        uzp1    v0.4s, v8.4s, v0.4s
        uzp1    v1.4s, v13.4s, v1.4s
        uzp1    v2.4s, v14.4s, v2.4s
        uzp1    v3.4s, v15.4s, v3.4s
        uzp1    v4.4s, v9.4s, v4.4s
        uzp1    v5.4s, v10.4s, v5.4s
        uzp1    v6.4s, v11.4s, v6.4s
        uzp1    v7.4s, v12.4s, v7.4s
        uzp1    v8.4s, v0.4s, v1.4s
        uzp1    v9.4s, v2.4s, v3.4s
        uzp1    v10.4s, v4.4s, v5.4s
        uzp1    v11.4s, v6.4s, v7.4s
        stp     q8, q9, [x0, #128]
        stp     q10, q11, [x0, #160]
        uzp2    v0.4s, v0.4s, v1.4s
        uzp2    v1.4s, v2.4s, v3.4s
        uzp2    v2.4s, v4.4s, v5.4s
        uzp2    v3.4s, v6.4s, v7.4s
        stp     q0, q1, [x0, #192]
        stp     q2, q3, [x0, #224]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmulbase_dbl)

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

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmulbase_bignum_inv_p448)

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

Ledwards448_scalarmulbase_bignum_inv_p448:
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
        b       Ledwards448_scalarmulbase_inv_midloop

Ledwards448_scalarmulbase_inv_loop:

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

Ledwards448_scalarmulbase_inv_midloop:

        mov     x1, d
        ldr     x2, [f]
        ldr     x3, [g]
        divstep59()
        mov     d, x1

// Next iteration

        subs    i, i, #1
        bne     Ledwards448_scalarmulbase_inv_loop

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

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmulbase_bignum_inv_p448)

#if defined(__ELF__)
.section .rodata
.type S2N_BN_SYMBOL(edwards448_scalarmulbase_table), %object
.size S2N_BN_SYMBOL(edwards448_scalarmulbase_table), 30720
#elif defined(__APPLE__)
.const_data
#endif

// The precomputed table: for each block m = 4, ..., 0 a window of 32
// entries (x,y,d*x*y), x, y the affine coordinates of a multiple of the
// basepoint, each in radix 2^28 (16 limbs < 2^28, two per word).

        .balign 64
S2N_BN_SYMBOL(edwards448_scalarmulbase_table):
        .quad   0x01cef82a0b278756, 0x055748440bdd3baf, 0x0aef8675065dd90f, 0x0f4d783605084dd8
        .quad   0x002131f60dac9dfb, 0x08e1cece096bf11f, 0x053639a90ebcef6a, 0x0831b9d30d96be36
        .quad   0x047c66e80609567f, 0x07b251c7067205da, 0x04a5272f01dea7e4, 0x0a2d833b0def07fc
        .quad   0x048958a5079b0771, 0x0db1abb80efdb169, 0x0370d3e106aa00b6, 0x02520fa508501971
        .quad   0x0afd992e0367659c, 0x0a28cd980894d5b7, 0x08384f5c00c87283, 0x0fcee4490efd24e4
        .quad   0x09581af60cff4c06, 0x0ae509d7029add77, 0x0a78670905769209, 0x08cc34ab0b12db47
        .quad   0x0aae41ce0cc7a5f3, 0x03b08f99041b3cf3, 0x02d8cf980db41414, 0x0117e06c09a19a05
        .quad   0x0da854520db43dc5, 0x0f9bca3b090c9885, 0x0953f4350e53e584, 0x00eb4c5902914acc
        .quad   0x087bb1b6041df135, 0x0faa85070000e0d4, 0x0b0c09c602f3b3a7, 0x0d5300730b53aea1
        .quad   0x0052d06d00ba42aa, 0x040c2abb050e2194, 0x0c4a7ac80ab03edf, 0x0612a01103c08766
        .quad   0x0eff3dd506d9d077, 0x085a00e90a7ce9ad, 0x0d34eb4107db5a0e, 0x0c9f41400a300124
        .quad   0x0c5b3ea3039afabf, 0x0c3835830bc57d4a, 0x071b695d07d834c7, 0x0d3ab3330d355803
        .quad   0x0f2c3b1602dbd356, 0x037937070abe7278, 0x05a389fd0e35676f, 0x0ab470a60ae51797
        .quad   0x0cc5be500261e07d, 0x018ec4270d8b348c, 0x04ed797e01ec4c1c, 0x0b157f8b0fe1c1e8
        .quad   0x027dd5880d38619c, 0x01e017c60a20c629, 0x0b2e706e0cf2452f, 0x0c8bca3b0f165d4b
        .quad   0x08b31d9a087dc8d9, 0x033e58510cd7ba4f, 0x041741af0ca148bb, 0x0411f76709a196b5
        .quad   0x0e8b871e05d7dffa, 0x044b942f07cabaad, 0x0bf58ba80c9f8c8b, 0x0410165a00061d44
        .quad   0x0e0c08910872b124, 0x0f979f6600e937fb, 0x0b5d6e39028841be, 0x0f16960d0dfc7f75
        .quad   0x05dbd6ce0cf9ce4e, 0x0b4589da04f913db, 0x079dbc2904aec693, 0x00a51bc00b13f179
        .quad   0x052a73610f240174, 0x02c7fd0a02f377f4, 0x07810b1c0fc31441, 0x0e6ab2b600fe06f5
        .quad   0x0fa526d403d11cc5, 0x020489b30fad9992, 0x02a68eb80d276e09, 0x059c30f80e3109a8
        .quad   0x0e4b0143018bbb83, 0x09e883a2058d7625, 0x00182f1101331ded, 0x0a86de1906e97e73
        .quad   0x0b3128ad05fa2dd5, 0x06b7214009aa317c, 0x04e209ef07898db9, 0x0a7bcabc0307a373
        .quad   0x0ffd34a60502d50e, 0x089f4de00b449c25, 0x0bdac7ab00d0bb1f, 0x00d4f17b00cccb14
        .quad   0x0bcfd19204818be3, 0x0544751302f37d81, 0x0d3825110cfa7fdc, 0x04f5a31906c720a6
        .quad   0x071ddae00251304c, 0x05e51f83086313cc, 0x06ee1b0d0e18342b, 0x055772a30a03e436
        .quad   0x08a617e30cd92c89, 0x0da16aa7077300a2, 0x039ee5f708da0e53, 0x0f2b5a7d09333c11
        .quad   0x0a1d354f071a3ff7, 0x05ea116c078b48a4, 0x0556aca4023fbe13, 0x0f86886401ec0d9f
        .quad   0x0c4c88240e6ee660, 0x0e616166048a4fc8, 0x0ed293d70b451a77, 0x060a40ed03a980fb
        .quad   0x048c59a2088b9fa2, 0x01ea5a160d5e3c7b, 0x0a0d8b4f040d47f5, 0x08fa28be04647da2
        .quad   0x006dadf401337fd0, 0x0eafa0b40a1fb179, 0x01ba23770288151a, 0x0ebc6b550ad61b11
        .quad   0x09302d200b677a94, 0x0414b6350523782d, 0x021c1b72072c71b0, 0x0a41311d0b29b1f1
        .quad   0x047411ad0bb0550f, 0x08013b480a4860df, 0x0d7bc9ac095bb96d, 0x0b7cc14b031729a6
        .quad   0x0e56e67903ee76d4, 0x0030c5ba0f9fe1d6, 0x04a22dea068a402a, 0x0806666e05446476
        .quad   0x0d3be3f703151eaa, 0x00b431b60a2f2d16, 0x0555702a0a4367f6, 0x090e64890f6911b8
        .quad   0x01b288ad08d9a506, 0x0361db7b0eaaa298, 0x0b8e27ab0483a5f3, 0x073ec02707907e08
        .quad   0x098480f900b8b693, 0x0834a8c10f60eb61, 0x07f6e09c0f9934ae, 0x0be8aa6203a8d08e
        .quad   0x0243f8ef05bbfec0, 0x08c904740055c8d3, 0x020f2f930df8d0a8, 0x07a185e801e586e6
        .quad   0x08c91c050149cd5b, 0x0790fba60b541106, 0x074fa96b0680f13a, 0x069817c80a458f3f
        .quad   0x0b4c5b4e0e5daca1, 0x010d559c076e438f, 0x0244e8570d155069, 0x01a935d203ef56d4
        .quad   0x0d6029f30a8e9457, 0x0ff157030b49db9e, 0x0da7d0d30eaed33e, 0x044b04bb08a02b03
        .quad   0x07cd08190d3d27cd, 0x0bff85080966e4eb, 0x08e400d80250bebe, 0x0796de390a9c2d5d
        .quad   0x051793d500d26ff2, 0x0920da030860f0ad, 0x076ac6b00846b9c4, 0x0dca2b3c086f4bee
        .quad   0x0ebae1ba0d6f9096, 0x0954f9a807438a58, 0x032dc70607432bf9, 0x0755eece09853838
        .quad   0x0bbd81940f2c23d5, 0x047e9768007edddb, 0x0e4786740b71f154, 0x0eab107306080614
        .quad   0x061d6b0b0e6caf57, 0x07e014b907ad9584, 0x0443538a0bc3f7ab, 0x0ad61eda0f18175f
        .quad   0x0dce33360f574b0e, 0x048cd80409da87b5, 0x0003b1e90d71743d, 0x0044c0c00abb3ce7
        .quad   0x0c530d300087e494, 0x07717afc0486f2cc, 0x0890dccb070a36e0, 0x06e4293208fd7c29
        .quad   0x08c38410056093a1, 0x0d997f240068f980, 0x0268cab60a017f7e, 0x0e0ebaf00a6563f3
        .quad   0x0410c2b704031cb8, 0x0139c7e30771a09f, 0x0113b03508b4485e, 0x01a004a0054a6d0d
        .quad   0x080a64d0089cfff3, 0x0e0d90f902e388e3, 0x05829026020e2dc4, 0x080da5500e0aa7d1
        .quad   0x06b14c7a056be7a0, 0x079b2b890c7ef9c4, 0x061105e80f2f7b17, 0x07786a080410ed51
        .quad   0x02e5e95003ed88aa, 0x08a51c3e0070ff51, 0x0eaf8bc00f3ac418, 0x0ef30d4f0ac51657
        .quad   0x0e7836c20575680f, 0x0b7cd8e40e99549b, 0x0448a6a30cc3c12e, 0x0ac637520f618e3f
        .quad   0x0724f152067ac389, 0x0eae81eb0b4353a9, 0x0a17e3ae06fa31ea, 0x0de1840607722977
        .quad   0x0ad2ac3804836f27, 0x09a5ffe70d5f4a3e, 0x0f757b830b43239f, 0x0259694804175a6f
        .quad   0x0138df9e066fa4ab, 0x0650ba860a7b8c6c, 0x0907ba350a85a799, 0x0d412f630df10ae7
        .quad   0x02093eaa0ebc88a5, 0x0145927c0b822d34, 0x0eb4c1230917bb82, 0x09010225079fae75
        .quad   0x061ac5cd0bd21f58, 0x0642a27d0fceb718, 0x06161ff701adcc0d, 0x0d4f88330a7bfe41
        .quad   0x0b395411059748df, 0x0925e3ac04d174de, 0x08139eb903e019d3, 0x0ef7adc600d8c11d
        .quad   0x0f66dfc90939bcda, 0x055f098301610036, 0x002727690b2d1378, 0x098987cf0745be47
        .quad   0x0f4df60e0b9cfb44, 0x0b5715920622eb17, 0x0fa31d0109a5d966, 0x0d5d93a700f6c5b5
        .quad   0x02ecee480314eaa3, 0x00a245870e6b3187, 0x0aaefa9b0030fcd6, 0x0920a9890d02678c
        .quad   0x086e75450fef6cdc, 0x049de3ec0510b38d, 0x0460dbdd0a2f79c7, 0x02aa5bf9056fee5d
        .quad   0x04fd150103dc1f69, 0x01633fd301635da1, 0x005e97e20178567d, 0x01aa8cf0070f33eb
        .quad   0x0730bfd60364d980, 0x00d102c4044485a2, 0x00ec94e5025e0fe8, 0x029c34c40a4ade2d
        .quad   0x08dc031609630c38, 0x0d7cfb8706fae527, 0x09a950e800581378, 0x005e7c400932340e
        .quad   0x0f69a4a0055bd102, 0x0d5afb4e08570d87, 0x07047aa8047819d4, 0x09f10d760f2b39ce
        .quad   0x0b7906310c4a5bb3, 0x0e93e8da00a9219b, 0x0aaccaa1090a1bb4, 0x00edb59204fe8e5b
        .quad   0x0c4659a30c2c762e, 0x0c5f4cbc0e80cfc3, 0x0ddaf4190cef0279, 0x0f4935500f217632
        .quad   0x0a968a2b0e9e442f, 0x01c712540848e098, 0x0de573b70c0f3894, 0x03916cd30c5fcf9a
        .quad   0x036af29a0a212cdc, 0x012627810022ae29, 0x06b8d8fa0ac86462, 0x048b37ec0c32aea2
        .quad   0x03ec2d1b087d2a99, 0x057b33450cc3dc0a, 0x0ef1d82309af9675, 0x0e90eb51020d43b6
        .quad   0x01c05f1705fe9566, 0x01922cc40fa31e70, 0x0e0c53220ea71433, 0x050484750ff15c4b
        .quad   0x06e7be400453c9d9, 0x0652220b04fbf419, 0x0894e9050e91258e, 0x0300716507545c7e
        .quad   0x048c61790d9cc0d0, 0x0eed098808719c64, 0x0782335a061d4fed, 0x0b09c9d10ad7b619
        .quad   0x0360b2a304fddce9, 0x0d61dc570afb2ce0, 0x0ada374d00c103e0, 0x03808023077fcff5
        .quad   0x040cb72406e93381, 0x08f3831708e3d92c, 0x0acde95306a8b590, 0x0d6467020e7d902b
        .quad   0x0c2fc59c046b1829, 0x040fa8ae0badf0c8, 0x0e418672074875ac, 0x025a01260959b57c
        .quad   0x03ae0fcd00099eb3, 0x0abf80750ab764df, 0x0cf1ccc30100bac0, 0x04f4eca800262947
        .quad   0x0d3a030d086127d7, 0x058b6ed907bfacd7, 0x0fd617c808a616d7, 0x086e3b090ddc04ad
        .quad   0x0940c5bc07b26e09, 0x0c73f00a02cfc8f0, 0x00e0846703a145bf, 0x0f1cc6070bd3d72f
        .quad   0x00551f96018ee5f1, 0x0412b9410ca8d158, 0x053430d50faf435e, 0x0bfdba3e05720f0f
        .quad   0x06e6b26206131b96, 0x02cd76430c341677, 0x0c86fd510d2c5d7d, 0x0b5312a10c67d241
        .quad   0x035f2cf205694ab9, 0x0e09b31d0e154216, 0x006799f80f62d27d, 0x010915100d8befdf
        .quad   0x07f36ae20db8c3cf, 0x0f71a5740a28b2d7, 0x0cc34a7d0a153549, 0x0f0d573d0e831140
        .quad   0x0de915560b0bb21f, 0x0d35b80100d2db1a, 0x07811fd3036010ed, 0x0445f98c08ab233b
        .quad   0x04a9551a015c6552, 0x03bbe07600aa2e71, 0x0703c5d60c6c0221, 0x0a5c9b3f001b1b0e
        .quad   0x0d162d8708ab93e2, 0x0f3450550edf5c44, 0x0c4001c80dc5b0b0, 0x03e4f67f034a6cf6
        .quad   0x031c10530fec5200, 0x0953b3bd01722f87, 0x002eded10e213b3c, 0x0ab43d1b0581f8ff
        .quad   0x0763fccb0a857192, 0x00d4d48d084334d9, 0x00acd16e02e618fe, 0x0f3ba45007ccaabf
        .quad   0x0719a90309ac022d, 0x0a67cbb70f00c6f2, 0x045a97d30f1e4310, 0x0bb2929f0b545ba7
        .quad   0x0ca1f8400f234f63, 0x0c64e33106a3c1c3, 0x07409c8d0134d28a, 0x06b3b96b0e9d32aa
        .quad   0x0c383dbb07b16fe9, 0x0e0cfbd40c453ae3, 0x08fe99d80eacffaf, 0x00a58a410a2acc47
        .quad   0x09df75470b058f95, 0x0262427607973286, 0x0c6a04530432ca81, 0x0defa77f0667039e
        .quad   0x09c44a8804839683, 0x0d256f150dbf3142, 0x047901ed0a1b0650, 0x0838a1db05ab9530
        .quad   0x0e57283d026f6948, 0x0490236d0656d168, 0x0a5735cc05a3e138, 0x08fde426041c57e6
        .quad   0x0be1af1b0467e624, 0x0f75c5cb0c515e3d, 0x09d4f7770da66bee, 0x09710ef60b9e01df
        .quad   0x0cc98be20e793990, 0x0731a4fa02e70e1e, 0x069556520ec20c88, 0x003c12970d7ceb92
        .quad   0x0efb52c90d42ccb4, 0x086fb79b01c0071f, 0x067289b70995166c, 0x0e8f01770311a080
        .quad   0x005073c007ab1b16, 0x0c15dfcd0d27cc44, 0x0733bfac09b1a4a1, 0x0725da830a1d1b62
        .quad   0x0e4241c6001816e9, 0x05639c3500c7ed57, 0x0e6654ef059c0056, 0x0eb92e5e080a78be
        .quad   0x0431a4cc02787e67, 0x04d8ae790ef22e0f, 0x08cff35104389fad, 0x0ed1daaa037859ea
        .quad   0x04e1f2870aebba4a, 0x0c88b5510b67052b, 0x0ed5e0c20faad7cf, 0x0b071f400b5ac6fe
        .quad   0x0753c286037109cc, 0x059c1ffd05e21723, 0x0dfa8dde0fa1466e, 0x07796e4804f9adf9
        .quad   0x0dfeb1690d0e2a48, 0x03fba2d007357f1b, 0x024fcccf0288fae4, 0x03d0505d0c9f90b1
        .quad   0x07c96ede001f3f12, 0x017afb9100070675, 0x0c02ed0a0adfa717, 0x077b30de04bebf9a
        .quad   0x0f655e990abfc1d4, 0x0a4a75e108be3d37, 0x0a0a7ad807149a53, 0x037e7e7a0ec79fbf
        .quad   0x04950dc609fa2b13, 0x0a7948ad0477767c, 0x09bbca7f0d4cc5e9, 0x0958b18606e4d13a
        .quad   0x09f77c2f0a921af7, 0x035116bd0e14222f, 0x067b811803e1476d, 0x05c76109041ddbe7
        .quad   0x0ad65ee7098615c3, 0x01df6e57081daf7b, 0x0aad2d22022c0a87, 0x023b88f707be4206
        .quad   0x0c6f520401c04d0c, 0x0fbab5000826ebd4, 0x0fdf9dba02ea1aca, 0x09923ebd004b67a3
        .quad   0x0c1498da0e3e8839, 0x0431cf560fd0f352, 0x074d4e980025ca99, 0x0be7e5af0d32857a
        .quad   0x0c3c88b807997397, 0x0882d4c309f9c1af, 0x06648ff8056a8e2e, 0x01490d360c8ea87b
        .quad   0x07d4490a0fffdb50, 0x020636150e8d2f15, 0x008257f102da0f29, 0x085dd53d02653f9a
        .quad   0x014140e7021f9359, 0x00f07e73039e7c2e, 0x07f92198086459cb, 0x0bc19c6204ccb721
        .quad   0x0756d57104470d02, 0x0567dfb402c78055, 0x082c59f70ddbac81, 0x07a278910e0f4c83
        .quad   0x0f68539609a55189, 0x0cddf1c10746da9c, 0x0427b48f0669de5c, 0x0a89780c0bc806f1
        .quad   0x0cb5607004f776fc, 0x0d415e1107b29c45, 0x0ba124b009ce1526, 0x000a0209087d8b98
        .quad   0x022d1da80f5628f7, 0x001398b103eb6fe2, 0x0fa102e60a39299b, 0x0a8a69c909707c3d
        .quad   0x03b5e0d2097cc070, 0x09bc046909e8f41e, 0x0290f81f0814c403, 0x057bc798087daa69
        .quad   0x0f268cbe00f8a657, 0x0936932805ca6976, 0x004bd059040fd2ef, 0x0850f5eb02e661d6
        .quad   0x07fbab470895c524, 0x0fcec6b1070cdc76, 0x0d6e2b5104e182ca, 0x03797d940a8db7f9
        .quad   0x011344190b6309d9, 0x05ba203609c5dc6f, 0x0da4a00d032a1657, 0x013c85f500927e39
        .quad   0x03188b33004d6f7c, 0x0bc48fbe05bc97b5, 0x05d67bf5042b1626, 0x06306a3b07fb306f
        .quad   0x03b045ca0749c744, 0x0305484401545019, 0x036e6ec10212d396, 0x00e3cf6e0da2590f
        .quad   0x00d945ad071fa6b8, 0x0a13424b03b3c319, 0x039332a40afe858c, 0x08f49ef90afdb0f9
        .quad   0x0890375f00a33df7, 0x096eca3e0456f4fb, 0x07a1f5120a7955c3, 0x0b892b190a6fe7c8
        .quad   0x0729cff50f922456, 0x04fc8ad80c9c1916, 0x03a7f968076f5e6a, 0x003f386301f27db8
        .quad   0x0145670d0f22892a, 0x04149a870a530b74, 0x065afacc03455b32, 0x09bc6f2b073c2132
        .quad   0x08f5c83b038bdc55, 0x00710d200ba82933, 0x069f236e09a411a6, 0x02c561610766bbe3
        .quad   0x09612897047abf56, 0x0037d86a07f90aae, 0x086e887802c45728, 0x0875192e0b62baa3
        .quad   0x067c67fd058c4c5b, 0x0ae61c060edb1213, 0x097eb33c0683b001, 0x0ca283af0d4c2dc3
        .quad   0x0c9312760ce20362, 0x0125975e0584c8ff, 0x07df489e03de29b6, 0x0b2662a709aa9064
        .quad   0x0e98a3f40406b611, 0x0906316a0602bb41, 0x0602298308f4d4e5, 0x02739ea306c941ea
        .quad   0x09c3cb9907668cc7, 0x08ea32980255e22e, 0x0a2cc19c0ce6635f, 0x09f18c7508e2e4c9
        .quad   0x0df1c4a40c8b129d, 0x096917e80c21d1ab, 0x01aac9d305ba2609, 0x005279cb03947424
        .quad   0x0874af090e72eee6, 0x0e666b7404af6cb3, 0x088b82e30dfac7ca, 0x0349fc71087a3043
        .quad   0x0d4e81ac091dcdc4, 0x02c9739e0ef2d424, 0x0b298f2700a5455e, 0x0b77958b08d535aa
        .quad   0x0a13cbe80c38f08a, 0x058a60120174f3b7, 0x076b00230dbfafc6, 0x09c705170e721b8d
        .quad   0x017c3a1301517efe, 0x0b92ac720f4de4ec, 0x0059476e043ace91, 0x0e8b96180bf31766
        .quad   0x09bc82d40f1802c8, 0x0460933c0679fa04, 0x09c7f45b01a13a83, 0x03c9af660bca0bbe
        .quad   0x0eb68c71058042c2, 0x08e5e88e08de11c6, 0x084612f7099570d6, 0x01865c3d0d74cfe9
        .quad   0x01f002550065f5de, 0x0874938307df9bdc, 0x08422ccc0abe91b7, 0x0285d966022577de
        .quad   0x031bacde0acb9e47, 0x0ad77f6c072bb84e, 0x0ee63bcb054ca12c, 0x03f2aa580dc068e1
        .quad   0x04f5fc02002af623, 0x08c98a9c0a68bb12, 0x0d7790ea01dc2beb, 0x01ad38a001bda224
        .quad   0x0d4e2b6907c33ebc, 0x0440d83c037b346f, 0x00f538cf0c5d35d2, 0x047229310b9e001e
        .quad   0x0cc8dae2052dc5ef, 0x02d5838a08b4908d, 0x005375a306ba160b, 0x048eb9f1074a2e07
        .quad   0x0c69b89c0ea5f685, 0x02e2bb7e06fd2ae3, 0x0df2ddc5085a5cbf, 0x0ecff9b001634488
        .quad   0x0110bde00fffbecc, 0x0b477e7b05733ed5, 0x05f4833501ce8132, 0x0fa2d984094e4fb0
        .quad   0x06e6e71c052b26e5, 0x04e2ba8805956f29, 0x0ebd011f0b68f7af, 0x03925bbb03315f54
        .quad   0x038b8648094fa563, 0x03f6f29106ee1031, 0x09795f430152def8, 0x020ac47202e43ff7
        .quad   0x025f5a0f0404269d, 0x0d463c39033cf735, 0x042dc49305e69e42, 0x0339df57019e1f08
        .quad   0x0a9aea9d0b08cbc6, 0x0513f3a40449d829, 0x075e6bf60454f87c, 0x05d344800e3a3336
        .quad   0x06b2d8000ef4697f, 0x05d53ab4044cdba9, 0x02db33e80c49d674, 0x087908c404188e63
        .quad   0x08046f5d0545346c, 0x0ae5d7980ec45b8e, 0x07931cf30d459ce2, 0x09cc6f0201a4012e
        .quad   0x0277f3270e2462eb, 0x0cbff7bf012a3d0a, 0x058a82cf03fe8f03, 0x0b529dfd0671dc76
        .quad   0x0f7494740c4b37ab, 0x0496245c0881019d, 0x01cb43d2064ab9b4, 0x09d6b71c05e5d3aa
        .quad   0x0c776e920969f205, 0x0335d14a05326643, 0x02b02c1502c344d3, 0x0c24775e00df71ed
        .quad   0x0278540b0b431234, 0x0aa562690275a6c3, 0x0ccb7d940dee18bb, 0x0348e1560d93a0ae
        .quad   0x0ba13eb1072bb118, 0x019f615503957ec9, 0x01b01d0708c9340a, 0x0b48822d06359b14
        .quad   0x0e2265c70d01dc7d, 0x087bd65b03a29c41, 0x0dfd200d0b53fda7, 0x0fc95e3e0243e5a7
        .quad   0x02493d1d0ef4bc7a, 0x0dca0a640349ad13, 0x0a79ec0a0a0a07be, 0x049f20ab0da57cdf
        .quad   0x074cee340a146c27, 0x07c0ec2b022a11f1, 0x0d197e2b0587b282, 0x09c2d38802db21db
        .quad   0x0fa928e40cc2dae8, 0x071c62b40c5ff11d, 0x06e7fe5c0194dba1, 0x0bc3cdbd00741379
        .quad   0x021635d30fd86240, 0x0ea56af90343bdaf, 0x0f90168803d4e5ac, 0x04a2ab53009b3067
        .quad   0x0dfbf24c0627012d, 0x0d751af80e8b1e9f, 0x08c2530a00336e2d, 0x070aea700f50b724
        .quad   0x034c511904e61898, 0x0f6e2637024705aa, 0x015cb6d008e634c5, 0x044e207c00840fa8
        .quad   0x050ac7ed07adcf63, 0x0eda3b5b0eae8ae3, 0x0b002f06079667ed, 0x072e0f1907768fa7
        .quad   0x0a3fb94c0359e442, 0x058bbdae0a3b46d0, 0x03a85c6b0d11dc8b, 0x0bd5facb082d9716
        .quad   0x026bf2f308bcb84a, 0x030e9498086e3cbb, 0x01e14fb6071334b7, 0x05f9eff70dc1e034
        .quad   0x00ee91540cea0767, 0x06621c860dda6589, 0x015bb819099a658b, 0x0953a2d206dfec47
        .quad   0x05b6751c063dda88, 0x0eb6dfad0b77c637, 0x0b1a127c0b0abbb0, 0x0b91869b05bef9b0
        .quad   0x0e5f7ee1098226f3, 0x0ba0f62b0400784b, 0x06b83f810d4aa946, 0x0a4bfdf405d4b62d
        .quad   0x0ccb74b304d0dc66, 0x0ee66cc309fbb17d, 0x06e249c00371489e, 0x045d5d740437d44b
        .quad   0x00cdb7de04688058, 0x0dcb04c509641d29, 0x083831ac0599eb11, 0x04cb73520c9838d5
        .quad   0x0bf1c1250997a12e, 0x027b4a8c02f789f8, 0x0150285a016512bb, 0x0ef02c9303f693f4
        .quad   0x00d45526077fef7a, 0x04bd3b8e0f20b62e, 0x0bee6a13063124b6, 0x088dd9a60ec6f940
        .quad   0x0c0ce7850d6071b4, 0x05ffb1360fe2a307, 0x0daf3c050233fec4, 0x0a9dacd109dc5b2b
        .quad   0x031408a205f0150a, 0x03be9402066cd5fd, 0x042fee640eb61f1b, 0x0c9fbf000a1f0364
        .quad   0x0f2cbdec0703eec8, 0x02144df10ef4f42c, 0x01bc4c1f01800c7d, 0x02c3f307041b6a39
        .quad   0x03977a900fbc4ad9, 0x0d2117ad053df931, 0x086fd0e402d6c347, 0x061aaee10fec7193
        .quad   0x09ff5fcb014ceeb5, 0x036273c00941a7e8, 0x0b46ec0b04565ab9, 0x0276a3240c5ecefb
        .quad   0x0e9fdc1201c8d551, 0x045c71280cdd687f, 0x00cd760c01a87d11, 0x00a949480e68e3d0
        .quad   0x09380649020a7be0, 0x0b62617c02946684, 0x00f1927b05c6364c, 0x0049802d08658bca
        .quad   0x0ea06fe800227bb3, 0x0f6b9b06028a79f5, 0x0132c4150318dff4, 0x021bb07905a7ea42
        .quad   0x0c610d110193f24f, 0x0d444e8603618ff4, 0x02e2b8b0026cc9eb, 0x0d46063d0880a833
        .quad   0x059e86660d44444e, 0x09df0ba204b0f794, 0x036084b607b7785e, 0x037d2949054ed32f
        .quad   0x055df6cb065240f4, 0x037027130e21aaf2, 0x0ed092d20025e48e, 0x0d32f33a0f60bd4b
        .quad   0x0c38088402ade95a, 0x063bbb7d03d8bbeb, 0x0c44cee509b466e8, 0x0a4759960c20a92a
        .quad   0x0e24c9f3098d6b79, 0x0759bf31012b80f2, 0x0485e3f708b10a13, 0x01fba8280cbd3a4a
        .quad   0x02cd4c540bd17369, 0x0a501b59044cf22e, 0x0d92bde3021274ab, 0x070355ff027d19ad
        .quad   0x07f2c0a4041a07b0, 0x0f7d2dde0a9a78ee, 0x0322b44f0c7ccb3f, 0x0a97e70408dda949
        .quad   0x077ac81f099073d3, 0x0a8ae7780066ff77, 0x0cba14ad09dc95bb, 0x00b0fc3401775e07
        .quad   0x0fdb832006d11159, 0x00514f570eafe1dc, 0x0b3357d606e620a5, 0x08eda8b902776c51
        .quad   0x07cfe534028fe3ee, 0x088649fb0d87fde8, 0x0ae5c0a206f2be6c, 0x03e5536b0f8f7379
        .quad   0x0bbb293a0625229c, 0x0933b8fd0454bf3f, 0x0b3a827304890b3f, 0x0249823d04664755
        .quad   0x0d9527cf06ab555a, 0x0bc9a87201d506a7, 0x0446d8360ed93046, 0x045209cd0f21b32b
        .quad   0x0c74c507095bb1c2, 0x02d0cab006801846, 0x075a71b50a17757e, 0x09045dd70ada8ec3
        .quad   0x07669aec07b823a8, 0x0894948f08cc2889, 0x0ff561a1000d2c48, 0x0b3a119f0fea768b
        .quad   0x07a430fa0de8c055, 0x052844b7083413c8, 0x07cdc50f04fb3b3c, 0x07542c65004bb9b9
        .quad   0x00c18fd1038ce613, 0x090c66ef03c53e41, 0x0d60f4620cb7308a, 0x030296360fec26d5
        .quad   0x0c7bf9380128e4c5, 0x0cfc1c7a09f28625, 0x04989ba60d20b465, 0x0159e8cf0d6c7b43
        .quad   0x0b38924a0d703100, 0x00288daa0e43e209, 0x033a54d9043bc2fb, 0x01fda38b07af97f8
        .quad   0x00dacd3008842b1c, 0x0a6e7c580f879cc0, 0x06c7e7480e0b6fe2, 0x05c0055b0547dc4c
        .quad   0x000caa1504c17d50, 0x04ca01c1028a3c97, 0x04c6a23a06243157, 0x0b259b720eeede9c
        .quad   0x0acca3c70a92fc08, 0x03c24a3b04df1bf7, 0x06fa76660bf1843b, 0x0b9912a80170e18d
        .quad   0x0893c867037de954, 0x025e932b0f7460a9, 0x0a7726b20f3365cf, 0x05454e350307db6b
        .quad   0x0fe1feff03e2e47e, 0x019eb4730e8bb60e, 0x0836f9ba01c303da, 0x063fb8a90a4287b1
        .quad   0x0ed3a2f50d8db9d5, 0x0f87c758055c440e, 0x0dffe5280af13068, 0x08be8b6e0955f4f2
        .quad   0x07a3f7dd0a33fceb, 0x0b3a1b190c724d35, 0x0bd1703204d1f911, 0x04b3dacc0f7edc1c
        .quad   0x07a4670b0a5eba39, 0x029055f30988788a, 0x0f1ff2fb015d69b5, 0x0373c761067620cc
        .quad   0x05e272f90d9d2b17, 0x00222c220808ab0e, 0x0fffee72069bc25a, 0x0f6c177b0b0b71cf
        .quad   0x004e717802b8a11a, 0x05563cd501b9fbb1, 0x0f1208be0d3540b7, 0x02c2c3d607a02897
        .quad   0x0706e6390d92176d, 0x0269b02700c29c92, 0x0cc06f4f0a686ecf, 0x0aa1916602cd2df7
        .quad   0x081b950f07e9da83, 0x002c7d850a60e9d0, 0x0031e5970857a590, 0x0fb3ad310d93e5b8
        .quad   0x02919be005458d80, 0x093dcb490c006ccb, 0x063997350604530a, 0x01d20c4c0d2ca88f
        .quad   0x03015b5b065671d2, 0x0976d6710302b361, 0x07570e6e08a64ba6, 0x0aff2cb10ffa689e
        .quad   0x0f96dde00b6bcf14, 0x02ba35b109bfb24d, 0x0104a87605fe90c8, 0x0f075e5f0a4efeb4
        .quad   0x016c843e09579424, 0x0c9580c90d9e26b9, 0x01ff9b610e60c9cc, 0x0a751bb507634ac7
        .quad   0x0124169c03eb4c96, 0x05ae6a3b07f6ada0, 0x01762ece0bb8fe53, 0x0a7d5eb70815ad44
        .quad   0x052700fa021cff19, 0x09423003087241fc, 0x00172d12096fed18, 0x03cd5dfa02d8dc05
        .quad   0x082197f20c691a44, 0x0b0feb8502c42851, 0x09f5b02f0de57c46, 0x080d58da0c1e7a65
        .quad   0x0a3ad59c073331a8, 0x0de1ec000149ccac, 0x05bfbdb30348c609, 0x0ac0bb210eb139ab
        .quad   0x0531e13605e7f51b, 0x014bbca405355f23, 0x0eca70cf0f17cc47, 0x09c756cf0e8f07c1
        .quad   0x05106d9f0249baa2, 0x0287a22d0fcbfd28, 0x050512930bcb70e0, 0x0b5608be0a8c1d89
        .quad   0x05cb6a040fc509fc, 0x08580e790826d73b, 0x02100cad04af6ed9, 0x0913e9710b3dbcba
        .quad   0x078eca6d0c6ff36b, 0x0965b69604e52d94, 0x08c7a2e80a60b7eb, 0x016c2a5c0944201a
        .quad   0x0de8936106b39a8f, 0x02576d92026273c5, 0x06dd97340ff9ddd9, 0x0334186704ca0bca
        .quad   0x0d29b2ad035b2e00, 0x055d56c50b674f84, 0x02753dc90592dc00, 0x07a1599f0c8c03fd
        .quad   0x06ef86d7025383eb, 0x023b197101ba8042, 0x0e1405790791d9c9, 0x0a751dca01182deb
        .quad   0x0cc3c84900f6d123, 0x0e7535c10d142064, 0x056e8b870ab4a36c, 0x079a2fd60718c40b
        .quad   0x06995325094c7833, 0x0beae0350f8f352b, 0x0bbc6316092bc523, 0x0ff7378a09277886
        .quad   0x0d58cacb09324311, 0x0f293d6e0aed77fd, 0x0a488a880201b933, 0x061056de0774106f
        .quad   0x018c511d03df51c6, 0x045044960f5d299a, 0x0c006dd80a8e8c9d, 0x08e90750042064bb
        .quad   0x0b0645900eab7f2f, 0x0341263b0d871f69, 0x0f3745b103cc1b0f, 0x0c8dfe910f4e91f8
        .quad   0x0bb191e404915b21, 0x0509bc2607f5fb04, 0x06284ffa04ade246, 0x0341f33807601ffa
        .quad   0x0b38fae3030d098a, 0x00babf1d0a8246b8, 0x0c25dd530a2aa2e6, 0x089d4554052ac9c5
        .quad   0x0d9c704103c29541, 0x0fb4e2dd0cd2ff1a, 0x0aeee0020b8ed325, 0x0527800b0d3a0375
        .quad   0x054e771203ceeedb, 0x0d7906e10c818726, 0x01d05e740ee01142, 0x001561190e956b65
        .quad   0x021ccdfe0f16d9b6, 0x0f99597401efe9bb, 0x0a31f8cc0d28b1ae, 0x0d90be2f0d46ef8e
        .quad   0x05154104016b9ab7, 0x0451dc8a0bcbc863, 0x09d09b7d0804a9f5, 0x0ed7302601b858df
        .quad   0x038ee08606d56bcc, 0x02224e5001967054, 0x0ea97dc90c17ff68, 0x0fc92361067df996
        .quad   0x032066f307cb56db, 0x0de17de50366d7b4, 0x033b58250a1f8d5d, 0x0988a4810863b644
        .quad   0x0981d90200327718, 0x0b97883102f92ba7, 0x09370f0f0e8b35a1, 0x0e73ea5f0d3990f0
        .quad   0x083b639d019d392b, 0x0f44960a0c82db70, 0x086bc2a70598cdcc, 0x001522cb0e2c4065
        .quad   0x082888520d18c5e4, 0x07e44556003f554e, 0x029bbbc303926d14, 0x0bde65f00d02d750
        .quad   0x06318e8e073c044e, 0x0c83edc20c80d3bc, 0x033372e2036313fa, 0x02b7adea05612cf9
        .quad   0x0fbeeb2e016fb4a8, 0x0d776aac0e8f99af, 0x04418af703de47d0, 0x0cfdfaaf043cdee1
        .quad   0x07a365ff040fecad, 0x01d637920f56a9ff, 0x078d280d06f41f58, 0x0a3777370d4e5f81
        .quad   0x09bd0b120466a252, 0x0947f63c00afe31a, 0x09a2a6d1094c9e88, 0x090bc8c3023f72a6
        .quad   0x04cb3ab6054b58ec, 0x058c7f6e0a2abf9e, 0x07792635094e7d04, 0x0bf916ca01660056
        .quad   0x0b0cc71e0bb1c153, 0x01ecc813074bfc30, 0x07a8d8b90d6d521c, 0x0ae15b5509862935
        .quad   0x0b01705a01572550, 0x07e21b4604ca13f7, 0x0bb456e60792b9ab, 0x0bbb4bae07c2153b
        .quad   0x0f0357d707723f0e, 0x002f99d802624a30, 0x08201672025b9aba, 0x0d6f6ca10fc0a3a9
        .quad   0x0b5eb9760f4b2d33, 0x0a29be3d0de0f7ce, 0x0ed11bc50cb37c78, 0x0ff5701a0c32c562
        .quad   0x0a13bc1b0e3f2d6f, 0x0d310a8d08ae0d80, 0x09f0eee6012a72db, 0x07fe39ae04837db9
        .quad   0x0e3887260f59f37c, 0x0e50b01701a8ed8d, 0x08e9db5f08784bb3, 0x03d4999400ad07f5
        .quad   0x09aa6f5903c1e9da, 0x0243f0fb0f2a58eb, 0x0705d0050b28990a, 0x0518bbd40aab1cc6
        .quad   0x0ae895fa007fc25e, 0x0d8dfe800f478aaf, 0x080c35dc0f1abe82, 0x054809220e8fc67e
        .quad   0x0cd5fec10260138c, 0x061a6ad009d5da03, 0x08a8d9a102eb4702, 0x0c093e7f063cd8e4
        .quad   0x0c05959f0025400f, 0x09b2082605bfd8ba, 0x01760551066824f1, 0x0f8686300c2b1109
        .quad   0x03ec70580ac464c2, 0x02325bad0bbee2fa, 0x0d17b3690be65d4f, 0x0e2fc9eb0c848d19
        .quad   0x079af04909fd16b4, 0x03c935cc0c48fab0, 0x039c7edc07fe7db8, 0x0e2369380193636c
        .quad   0x02d3fa54024dd422, 0x0607325501aa8a6d, 0x08926cc002250439, 0x0229644c0baf8072
        .quad   0x09b07e3d01eefd9e, 0x05e4c5e10609d8fb, 0x00391e920d2299b3, 0x099db5dc0e67fa12
        .quad   0x0dcab4560f3256e1, 0x071b9d06020c45a0, 0x0849414006af1ea1, 0x0dc9aba50e9a5d56
        .quad   0x0780dc69035817b5, 0x08649f16053a049a, 0x0745d5190031da34, 0x0d40ab000ca50982
        .quad   0x06b7dee10c0e5347, 0x0933b0e9098878b9, 0x0196a62803c5a969, 0x0aaea04d0c989f18
        .quad   0x076ef3190cbf6ffa, 0x09d2140a0faed746, 0x0cd6508002db2d26, 0x0e0ca39b0bd0f631
        .quad   0x095d5d3805d464d0, 0x0dd6b4970eb484e1, 0x0c4fd52b0e72d3b2, 0x0e9f8848011c1dba
        .quad   0x0e423bd50ed19854, 0x0f38bac9094464e1, 0x0e5685af021bebdd, 0x0663a68708d89007
        .quad   0x0a0691950e9995bd, 0x0130e14c08b368ff, 0x06648bb805379753, 0x0e902270034b9c86
        .quad   0x0154fb710637f053, 0x08df61dd04089b11, 0x08a37e9406f90cbe, 0x05d4946a0eb7a0e9
        .quad   0x04c01562095336f4, 0x070d6eaa01211048, 0x03f9886d0d5bf57d, 0x0182fb03096b27e0
        .quad   0x09a6935e0fe352ec, 0x01da10f30f611d5b, 0x0686fe0d0a01b32e, 0x02fa2790090b90e3
        .quad   0x0296f0ed0859bff4, 0x0b56f59203900371, 0x07608a250a142bbb, 0x0daacc720e767eb8
        .quad   0x0226e4ee0442ec66, 0x0f4ecdd1088a4d2f, 0x0c238f8e08d8c1e1, 0x0a47ed6e0d81eba9
        .quad   0x05be8cfd0a8d6ed2, 0x0fdb3fa505724a9a, 0x0cec7e790ff12ac1, 0x03f199050a39aa42
        .quad   0x0d2b69c705538fb2, 0x0e99a28204f076f1, 0x0b1e767d0f592df1, 0x0db1682c0c28968c
        .quad   0x0c025fc10835b748, 0x0da2cf160650e686, 0x06ba1e890ef73a16, 0x014df846033bfc62
        .quad   0x063d2ff9075b3d30, 0x0a6470ea0be95240, 0x05b8c8bb028c3858, 0x06ae8bff023b7a90
        .quad   0x05bb44290ea112c3, 0x044bcbc404a789df, 0x0e4cfd8e06aeab48, 0x0e6e9d1c0c91168f
        .quad   0x0af467f3080a7a6e, 0x035a3bda0df02b1e, 0x08018b140dea82c8, 0x019c74850fd212bd
        .quad   0x017fc9f70086228e, 0x0e7424d203a34702, 0x0710208106eedde6, 0x0abf5b9d09f1e5a5
        .quad   0x066ef6620d6aa27b, 0x0a18792e0cea2921, 0x042d197404575975, 0x086fdc3907c00447
        .quad   0x0c11bbab0a13b7c3, 0x04686b840cef80c1, 0x0e69defd0a5a3026, 0x0ed9f90b025c4124
        .quad   0x0c88b31504c5093f, 0x0f89e06107dd43df, 0x06caef7403703475, 0x077f915d0aeb49c2
        .quad   0x0682e8cd0bfdbcdd, 0x00f8a1300174ad0b, 0x099bcf500e2d36cd, 0x066b03580aa13d9f
        .quad   0x056c5267060bfe16, 0x07c2430308b59c40, 0x02fde88503f1514a, 0x0cf0459c02794661
        .quad   0x028ab3b80cb0f29e, 0x0ebe2c4e095189ab, 0x08070f2604f9959b, 0x0e4fa6450f4b0f62
        .quad   0x03b3a1440de69a71, 0x0d04d46404dc9038, 0x0befe780089db6b7, 0x0188a30a0f84c283
        .quad   0x038992da081790af, 0x049b09a100a1cfe8, 0x078f13f10dc454c4, 0x0314959a08a07182
        .quad   0x030eb03b06836bb3, 0x066d58310262748a, 0x0cd103280adc6137, 0x0c81b5240cd154c1
        .quad   0x0acc4fd60ce55f5c, 0x08e17e190d443e88, 0x05f650d0030579c9, 0x069951870fd375b3
        .quad   0x0605d0cc034ce535, 0x0ab9cb8a098377d0, 0x05330fe9019f1bc4, 0x099d8482028ddf7d
        .quad   0x047ba2b60fa8e7a9, 0x073a761a031249bd, 0x00c44c42030da025, 0x09d8c61f0acd7536
        .quad   0x0322cead0e50f4a5, 0x01fb8e070105d905, 0x0430a27e07443cb5, 0x0df02bb108f0efba
        .quad   0x0bed12310e96d7e8, 0x016b11a3014311ba, 0x07627e9c02ee4120, 0x014b8b120069e3b2
        .quad   0x00e710ad09038259, 0x044e43cf002a832d, 0x04d18a230f0c86f2, 0x084f3ee207924b13
        .quad   0x0b9b7b680026e58e, 0x0871a2cf0c5e9de2, 0x09dd85c30dd2c511, 0x0b42723d07a57067
        .quad   0x041f405507eb7202, 0x020a52050a718235, 0x06a5e4c2078fac74, 0x017ec9620e9b40c6
        .quad   0x0751691c04b53b4b, 0x0d76a5450bdd298c, 0x03a8a1d70f99284a, 0x03254b3e0ce626e6
        .quad   0x0b6003e702348287, 0x0f2a8c7b09fd9acb, 0x0e5d2ecd0634c729, 0x0ca014340a3452ec
        .quad   0x0e3920220d1d8a38, 0x0c04776606467985, 0x0cf0f71a0d28cc17, 0x0794c0220a5c6eee
        .quad   0x072e61d50688d138, 0x007e657f0bae0f94, 0x086e6c6c0f7b63e7, 0x001df1140f0c6c6c
        .quad   0x019a427c0846a5e9, 0x0446505d0acd1575, 0x0f35e534031c4e13, 0x056368490d1564fa
        .quad   0x063dbe860b3ec434, 0x08e1fc2801317709, 0x0675440e0dc7b75b, 0x01447fbf0043305f
        .quad   0x0f31fbff0343a39a, 0x037ad9ae0b70d731, 0x0b721acc0d71a7f1, 0x00cdecab04c7acd8
        .quad   0x06ded0de079e971c, 0x04e1114c0eaf02e6, 0x022d612007f6686d, 0x0a84a2e8061713eb
        .quad   0x02491927049b1c68, 0x04adf2d00e9b56c9, 0x042c259c04b45d3e, 0x021d136b05006c15
        .quad   0x0f61f1990054548f, 0x0ac577080929ab9b, 0x00e617360680e953, 0x01614bfb08e5d1ff
        .quad   0x0220d7ba0e6569cf, 0x04848cc405259838, 0x0845ae6a050ab0fd, 0x001e962b0c2e39a3
        .quad   0x012e972f07ff8ad4, 0x07258c9b0778eb08, 0x0cd733d3075eccd3, 0x01ef51bb0c0d5750
        .quad   0x0a90053603e87128, 0x0b678ef80ba7ec1f, 0x027c355805a1d2a1, 0x0c46bdf90a3aa55a
        .quad   0x0fdcab6704257a88, 0x05dcb883079479b2, 0x054e4e3d0afdf720, 0x0b74288206edba63
        .quad   0x0a30994d092700cb, 0x04cdbc200551c1e7, 0x0f8ebbd707268ef0, 0x08855fe208a47911
        .quad   0x0cfdde7b0ec86265, 0x0cf1a3440534f588, 0x0d33095302fa7e9a, 0x0a1927c6057c09b5
        .quad   0x041a47350856a490, 0x0dce995307e467ad, 0x0c68b319071e29fd, 0x0d7127c50ba127de
        .quad   0x09a29ea301dd27d0, 0x01b75de303992c5b, 0x0fcaa8d9062c6066, 0x0066936b05c6c3cb
        .quad   0x0438f0c509147658, 0x03396c5208fa9d88, 0x063424850500a624, 0x0c5de94e03f324d0
        .quad   0x07b5867a0e7f827c, 0x0edd174f0689e2de, 0x0fac7f18052d40a4, 0x0a49ad4c08adcbc8
        .quad   0x0485a5b806805cfb, 0x0207e73b07c59033, 0x06570385074c238f, 0x0129562601c7f27b
        .quad   0x03359f54022049e1, 0x08b86d7f021acad4, 0x088e76fe01ba219a, 0x0c1c251d0359dfcf
        .quad   0x08eae31106b2b078, 0x0353b7120143b5c4, 0x066651a30c548cf4, 0x033959e00552f0c4
        .quad   0x028f06ea08cc0f6b, 0x04fd4b120e25438b, 0x019dd1db06907add, 0x060fa5a50b9481e8
        .quad   0x05b9ea2204897ad7, 0x016b0e090012c45e, 0x07b2aa650d3c5b7b, 0x0f7b8e4c0a369664
        .quad   0x0c6597960a2a944c, 0x057dfcab044b6b7a, 0x0e6b29350a541856, 0x0f83aefb0b02cf89
        .quad   0x0cc0ed7609f160bc, 0x06b166010444148e, 0x01764a8e0e2d449c, 0x084a6ad005195309
        .quad   0x0e0430ed0acf8a0c, 0x0fc7cbe50b85039c, 0x036cef870032898a, 0x07cd5ccd03aab47b
        .quad   0x0282ae270ae27f7d, 0x0bead3930684b0aa, 0x0d729a740211f691, 0x07ce50ac05a94178
        .quad   0x03de87530445ce3d, 0x09faf16008864259, 0x0e48abac0212188a, 0x041f6add029d65d5
        .quad   0x09f75de003fe484b, 0x017d118e08f1d114, 0x07aba4ee09e31463, 0x068e99b30dee93c9
        .quad   0x0059013002e09bbe, 0x03c8843f085e562d, 0x0c939b0d0e892e6e, 0x081d72d903bc77d2
        .quad   0x0e5462fd0fc4b3ce, 0x08c52f4202b3e1f3, 0x0fbc21240fdcd981, 0x0ee6b51a064d5d2e
        .quad   0x0fff1a9000d1e784, 0x012fcf84053a72eb, 0x0a1382880c83268a, 0x03f2b0d309053e24
        .quad   0x084528400c981cd3, 0x0895248203866395, 0x0478aef60cb6a8b5, 0x0371167901c473dc
        .quad   0x0e0e98ad07fd29d5, 0x018e4f3c0cfd2fc7, 0x0ffb7b320ef79e61, 0x0febaf680c08c7d5
        .quad   0x0a344ead0d3bbeb4, 0x0b0c9c8d090a8307, 0x00ac86d30ce1f776, 0x0850a352002c3761
        .quad   0x0454e2ec099781aa, 0x05070d49017ece87, 0x07ea60080b746bca, 0x07901280014e1da3
        .quad   0x0a9ce1d301063b27, 0x02ca18b501796887, 0x0643ea860d5895ee, 0x0a031e140959e64b
        .quad   0x07d148b006440720, 0x06e9aaaf0c2900af, 0x06dfbb7b008f2d6e, 0x025234ac0bf67f96
        .quad   0x0adf83a703cc601a, 0x09260e33038091cc, 0x070faaea0bc2d218, 0x0981fd310e6a9f29
        .quad   0x0908a47d057f49f8, 0x0c1ef97a0c24df03, 0x075ed6060236998d, 0x0a07f57b0af6994b
        .quad   0x0d68afef00b09db1, 0x09b14b7c0b924397, 0x0ca1b7430c21028a, 0x02a9f1ba0187b0fb
        .quad   0x0905809b00c87727, 0x014ea717040b8f39, 0x09300d270fabf180, 0x0437dc7a00e7c482
        .quad   0x0a49c9a901407f85, 0x09c15c6c0c3bf8d7, 0x0e7a09db014712a1, 0x0d51cd1e0ab88bfc
        .quad   0x0a6c13860873bcce, 0x0898e3b308d71388, 0x08390e7d05dfa0c1, 0x01a5a8030499cee0
        .quad   0x0290255b0477f597, 0x0d82d52306ac75cd, 0x0ef90d300220c147, 0x0caf62da0faf41e0
        .quad   0x091cc8320470f6b4, 0x0f74121207341131, 0x07b38a010317ca9e, 0x07e46569043e9842
        .quad   0x06f83fc908c58218, 0x07c3bc7807f3bc40, 0x0d394d32052131d2, 0x0c9577d70c828b1e
        .quad   0x0f3dd55f0fcc9ae2, 0x04965a6008e250a2, 0x0a0edf8c0e659972, 0x03d9ce8105f400a7
        .quad   0x05f656720930f42f, 0x005ed51706b6992c, 0x0d09daa10d692f80, 0x09908a360b115d74
        .quad   0x002c88000d7c5ea2, 0x0bc108eb01b5c0b3, 0x05aba7df0f7fa04b, 0x06baa4760a0c6f2c
        .quad   0x0cf5c61809ce3528, 0x0a229e6d06aa1d48, 0x074fe9cd0b8f2cae, 0x0f6be32903bc7e70
        .quad   0x0dc4863702acb87b, 0x0e77385a03cf30f1, 0x002e60b90cc23c5d, 0x0336b63809b1b2c8
        .quad   0x0be49bbc0d72b748, 0x0e47cc6d06389501, 0x0ace5750044484d8, 0x03825c1101dc307f
        .quad   0x02483c7c012badc2, 0x0fb2a21f0edf24f2, 0x051a6b290034b473, 0x06982d550bf35e8c
        .quad   0x080b3d6207c741e5, 0x0e42206602f2764d, 0x0d34cd2004d95f0d, 0x013a8f64019fc6b4
        .quad   0x00bff0930068b3ab, 0x071f5a020549e96a, 0x04bbd9670e0f6858, 0x0ff7115b0d07b2fc
        .quad   0x0163614602c3bcb7, 0x0ebee9cd0b987a5c, 0x0228c57d0ca320b9, 0x0f2cf5500b1a0d9c
        .quad   0x01295b45046279b5, 0x0d2c4f35052475ff, 0x0f78d87202b5cabe, 0x020573f80cc02266
        .quad   0x0a06efba02c40467, 0x0bc0609f01189908, 0x000e6fb50298fe98, 0x08330bc701b417c0
        .quad   0x0e35b87f07092114, 0x0fa6a9910c925d38, 0x0934fc9f08d77806, 0x0fe4fc350219fb7f
        .quad   0x01261df800db2565, 0x0f1a477e062a14f7, 0x06ef4579042537b7, 0x0c3ec4350754da0f
        .quad   0x0193909e0d11020b, 0x0d9dfe31060eaaaa, 0x07ebd7970fe8648d, 0x08a220f804a8f538
        .quad   0x0d6b38ca0f4b7afe, 0x0415f51d07324b02, 0x0305c3db02d4589e, 0x0799e77301ee6d7e
        .quad   0x0b3c9a0e0cbe341e, 0x07ca20e20ffd79ed, 0x0df706120a671db6, 0x00fd136e054af70c
        .quad   0x0c0909cc04949fd6, 0x079d98250d441980, 0x088e90d707ba2b51, 0x0bd5139f04182d48
        .quad   0x0077ecbf0e602d6d, 0x01b8e1940ab28efb, 0x0dceb9270c89a689, 0x064bf094079f3bfc
        .quad   0x0a67341106f472ae, 0x04eba6a60406e76e, 0x04f32b70043da4e0, 0x0c27c6090f449e37
        .quad   0x076fe7fb0b83467e, 0x004f32930c513e4a, 0x0c0071880bb94cdc, 0x0dc566c602a3152e
        .quad   0x0501de9f0689d456, 0x0a6de8760490562d, 0x022aef4e09e328ce, 0x0d5281d104b8e3cb
        .quad   0x05fac9cc011579fc, 0x0038c1af083f2e14, 0x0dfa11c00f5644d6, 0x02bfa3ec0571b937
        .quad   0x06d019520891d371, 0x024f909c0442a6b0, 0x0e09ce8b00374e9d, 0x0270506c0d6b4077
        .quad   0x0647822f0ec1b2e0, 0x0c2611c1091a414c, 0x01f7d48d06b8718e, 0x04e64eeb09e6af4d
        .quad   0x0fcec2e60617df62, 0x0f96690f03c399e1, 0x0fce519e027ebccb, 0x05083caf010d97f2
        .quad   0x0eade74c01994b50, 0x0c2662f5000d31df, 0x0963520f0db7d275, 0x09c831720447b923
        .quad   0x012f21fd01af7bbb, 0x0cb85e6105ecf9d4, 0x00d034e90f1ed548, 0x07271e900eba8f19
        .quad   0x028ca50e03398a8f, 0x03c917090dbee119, 0x013af15d06c86c38, 0x06ff0f0f0b073d06
        .quad   0x022751f7066095ca, 0x02bd4bd40a2ce9d2, 0x0c7f85b6023360b3, 0x04b790c20fc6e05e
        .quad   0x0b88a7e40510561c, 0x04eace6709951b5b, 0x0a73f42c0b622018, 0x0aa0c7ff06c39fa5
        .quad   0x0a5cba930b2b719e, 0x00ee863c0441b31d, 0x04ce1ca203b52dac, 0x0c38bf480cfab3df
        .quad   0x03646cb70f8be6fd, 0x01e4faff0eea064f, 0x0dc79fa306ac893d, 0x0ee3b3a408d270ad
        .quad   0x09e60485047ae412, 0x04a7586008312dea, 0x0f8995c607f3651d, 0x060f5e310dd4c51c
        .quad   0x0905de8f0a11247f, 0x02227e6e0fe0890b, 0x045330010d750f20, 0x0252bca10e7e3944
        .quad   0x000565d304d8a816, 0x05b34dd0082d11f0, 0x038ced860a551181, 0x08bc736708621fe7
        .quad   0x0d9e7c8002ec6e90, 0x07d7705c0d46251f, 0x0ebc645f0d6ada77, 0x0400defb06f39279
        .quad   0x06eba01c02ca094c, 0x01bc6a030cf1aa14, 0x060827ba01ce1444, 0x045329af08658760
        .quad   0x0505df7000b9a795, 0x02ff35c3056d8bb7, 0x081ce9f10c55abba, 0x0ba4ccc70490e588
        .quad   0x009daf2b09cb73b5, 0x0f95cead089df9ae, 0x021878bf08e0ad2f, 0x0e23a9200f708dce
        .quad   0x06f637770e816872, 0x0aecc2050148b730, 0x074c7e5808e48c43, 0x0ba73880020493dd
        .quad   0x0867aafa065112b8, 0x0bb3d0fc0aa58486, 0x04987a310761704e, 0x0fb717cd03124df7
        .quad   0x055503100947dd84, 0x0d2f5362008645c7, 0x0e0dab0f09ed8a33, 0x0b5b5f4c0b46d6b1
        .quad   0x04cbd6e00e89c177, 0x0565a6b400625079, 0x0bb91c2b05a600c6, 0x0bc303e6086a4c1f
        .quad   0x060fbbb900d0cb27, 0x04c4975a04db5658, 0x02d9d64d0b756a4a, 0x0ead1ccf0f0076d1
        .quad   0x03aa5566043db505, 0x089e8da607ba29c0, 0x0235ecbd0a41f35c, 0x0e32fb590e1b8461
        .quad   0x0ef4c7b603eed2c6, 0x028dd1d5049d8f1b, 0x0c6ec9470b927049, 0x0a38d83308fb79b7
        .quad   0x0cb2d8d50fe92c64, 0x0a45115e02bea862, 0x03191bea0677db15, 0x0df7d4700ca26d58
        .quad   0x07bc7bbd0447ae83, 0x0133150f0bc03350, 0x04fb7fdc0b16ad04, 0x05bee93b069fbab5
        .quad   0x0bb5df420fe19a0b, 0x0e467ac405559001, 0x0d69254f09e2323f, 0x0957212c0a5bf3df
        .quad   0x0126fd1e07efc9af, 0x0e0d3dcb004e3823, 0x07c2be680deb2556, 0x0ce890d00a5e6c6e
        .quad   0x03fd42b405cfd9ba, 0x054ff431042cbbce, 0x0173d85c0223ecee, 0x07275b3f0fd61a86
        .quad   0x0ab5083c0d51ecb6, 0x0de3cfde0207319d, 0x0e46c2180909151e, 0x07b5131f0fbb09c7
        .quad   0x0da43bb50eb7353f, 0x02b77f76060f3ccb, 0x086559bd09f80afe, 0x0c6f050a07df35e0
        .quad   0x0cecf7f3085f11e0, 0x02ef8e6e01a3c355, 0x0bab716106968e23, 0x0e69bcd70ec7f370
        .quad   0x03d951140411029b, 0x02f483120a79212c, 0x0077f8780d686e0b, 0x060ef95a06fbeeb2
        .quad   0x0c294cdf05080db7, 0x0d378d77021bc199, 0x0dc5a3f20786a4b1, 0x05679df30be0261f
        .quad   0x044c22af0cbd5ed9, 0x0301b40f007b7524, 0x0efc526b0165b86f, 0x0b19d39c0fc24446
        .quad   0x0e85029c0f27d178, 0x0275f5fc0310ce5b, 0x0acf3a9f0c551a2b, 0x0d2ba6d20d04722e
        .quad   0x0f704d3803d42303, 0x00d57b5b05856553, 0x07193f1205ef24bf, 0x0877a964054f9cac
        .quad   0x06801aac092e545c, 0x0a88909007cf42d6, 0x0fc2d2050f1dbec0, 0x0e8755fa07a8c87a
        .quad   0x09751c4f0ace2bde, 0x055a7a8f0a90ca39, 0x0be092e2036bb3a7, 0x0ee5771d02c4da81
        .quad   0x00ed100b08b08d54, 0x019f711d006cbffa, 0x0111cbc20214af86, 0x081a5da705fda0ad
        .quad   0x0b56a59b0ee83706, 0x0e98b6d40fdc75e9, 0x06a20ff509cd7150, 0x0855aefe0bc29546
        .quad   0x0735b95a04e44649, 0x0a2014fe07bceb58, 0x01c6901b0f88457b, 0x0d1215e3033fe193
        .quad   0x097e712006616053, 0x0bcd07ca00495c28, 0x0ca7c8ba040ed4f6, 0x0373e42506e5f51a
        .quad   0x03937cee0644b97e, 0x0dc098ea01e73535, 0x0739088a0170cd9c, 0x00b72e71078113f8
        .quad   0x03d8790e0d334d19, 0x0e1aaf120a9b955e, 0x07e8d8440d8daecb, 0x0ca9ba300f3aa5d0
        .quad   0x024623590878d272, 0x0bd2bbd007c9b1cb, 0x0478266a009b0a24, 0x005a5b610188b5f9
        .quad   0x041bf6a00b06f43b, 0x037800bc00263393, 0x0cd8ce6b01467449, 0x02ca266703a5b86a
        .quad   0x0501f1dd0367a34f, 0x061aec050fdab014, 0x0aaa74530655e65d, 0x0e68590603cd1386
        .quad   0x022e9f9f08ab8935, 0x0a7bc59808295133, 0x09c21857032353ee, 0x0724dfc90fff3101
        .quad   0x0591c8360e3949e1, 0x087f85dd0be41ca0, 0x05fb727d0bb1c48c, 0x00cd0e950bf267d2
        .quad   0x0ca9ee5402ff1025, 0x0c6dd4dd0228e625, 0x0526b0c001b3ea8b, 0x017276f5001f7d17
        .quad   0x0613a366020fe837, 0x0c31492c0e5f5d3d, 0x0786fce9039255a4, 0x011e7aa80d8da9d8
        .quad   0x029ad7d605980e2a, 0x0fc19d8901742b3e, 0x086399e104f22f23, 0x085621ee0c612f58
        .quad   0x093edcd807c72dce, 0x084b245309ce395d, 0x027d067c0c1f4d2e, 0x006df42b0bc8e1a7
        .quad   0x0faefdbb02b10b7d, 0x01d1916b0e3bb82d, 0x022443b70c391a5b, 0x0ef14133003297f2
        .quad   0x0234bcd107050f3d, 0x0dc63ef107a70139, 0x0beb931009e5c740, 0x03dd664e004b49fc
        .quad   0x069ebe0f07a23db8, 0x058a3ae600496b24, 0x0e52c5ab06e7895a, 0x0cec74490f2f90c4
        .quad   0x073740d10fc30c91, 0x0150e5fd097fa5cd, 0x0a4d8db303ccaea4, 0x0e199b5c0d313244
        .quad   0x0362c9fa08313547, 0x0966b33e0912f1ee, 0x0017a77d0eda82e7, 0x0d38b88202cbc683
        .quad   0x05e8fd4d01e5dbc0, 0x0e5f93c6068025df, 0x0767ea6500f31ea3, 0x0bf0c9920bd52fe3
        .quad   0x0a4810f90f21147a, 0x0a244d2204988667, 0x0aebff8f0f8e8552, 0x0413dac100dd7577
        .quad   0x024e8e7b027ef69e, 0x07b863b6019c4797, 0x07e3c85406c7c118, 0x0a71c3680453a6bd
        .quad   0x0ae7f07209b30589, 0x0ef518fa0b57043c, 0x0e14edc806588fee, 0x098fbd7f09875a08
        .quad   0x0aabcef0052a77e0, 0x084d6c5407924486, 0x05040a3c0e42b78f, 0x00cac41e02dc2d4e
        .quad   0x051fcc9e0cfe9411, 0x08f056bb0846c378, 0x0736e6c805c55883, 0x0196a67305e41b6f
        .quad   0x08a2b34f010987e9, 0x045972f007295bff, 0x02e360150d74c500, 0x00b70ef60cacfb8e
        .quad   0x0c268dbd061b0fe3, 0x0cb344440a4021c5, 0x0b7ad7f80548043a, 0x070922ca07988202
        .quad   0x0aaf5f0305929439, 0x0958b64e09149f54, 0x09bbf87e0f9e89fb, 0x04cfa7bd0915a111
        .quad   0x082ee04a0b070656, 0x0c0b472405133bb4, 0x0c239352015de469, 0x0aa439310bc204f8
        .quad   0x0d35c3b9071f6898, 0x03d0f0fa062cc4a7, 0x0b9cd21902ccf519, 0x09a2af5d0dcd4d6e
        .quad   0x0408bc0e047a506c, 0x0309c8850f6985a7, 0x01a28cf40f51d0c9, 0x0f91f6d70e917710
        .quad   0x0630a5520e05ff82, 0x0a25782b039b2d4b, 0x0552bd00037dbe8d, 0x05598a2a03fba8b9
        .quad   0x0f8353e007dd61f8, 0x0ea688b003c28de4, 0x02c68cf60a868c45, 0x002c27f40af38d7f
        .quad   0x0c09d24b0bc5afd8, 0x08f7c2990fe03577, 0x09965742031f8d63, 0x087c83fa05e0211c
        .quad   0x03515b0a00400f03, 0x00c9960d0fddf899, 0x0af58b770a7171c4, 0x0a08441f0fdabc66
        .quad   0x03711d5a0983c3a0, 0x0a94f1df068eb2f7, 0x0197e43a0a216e12, 0x0f2a774b0929c4b2
        .quad   0x089163de090d6382, 0x0c42c8a006d48886, 0x0c8c931e0e5d1366, 0x00ebc26100e39674
        .quad   0x0079ac9b0150d4c1, 0x03962e5601665014, 0x0a68c8d70eb862bd, 0x022e26160601733f
        .quad   0x0dac8b920de818fe, 0x055f69800edf863e, 0x016090db0f8e81d6, 0x0786984009916108
        .quad   0x0569eb300dceb9e1, 0x0694149a0fc9ebd0, 0x0ae6441d083a6ef8, 0x0b423ba30ff5da91
        .quad   0x00bb56530c1677f8, 0x00c8149400c6b7f8, 0x0120e7e006eb7ea5, 0x066505020b7af857
        .quad   0x01ea640007fb7ee2, 0x052721aa02e157fe, 0x0b55ff1208c1a463, 0x023b7d5d0b76fc3b
        .quad   0x0f919d6c0ab75aff, 0x0ebb413a03ee74c2, 0x0127378a03eae58e, 0x0eab6cd90c0241e7
        .quad   0x02b4136307f70482, 0x0e159f74044898d5, 0x09c949fe0e5acc1e, 0x0402c1420ca7d26a
        .quad   0x00a47fe902295c66, 0x06702c2f05c18fc9, 0x0618d0e90efb7d52, 0x037077280a1ab6fe
        .quad   0x01f7b92d0756b892, 0x036e82950d1071a8, 0x040d9254088fef54, 0x0762b909005ca6be
        .quad   0x03aee53e06b61ec7, 0x02973c230365d430, 0x008605d9099176c4, 0x0461b6210524549a
        .quad   0x082ccd3c0bb08047, 0x0906148206ec881a, 0x08e7c81c0e891e90, 0x029dce7509f6f453
        .quad   0x06b19ccb097e6bd5, 0x0f90e02b08d688b6, 0x0360676d016cdbca, 0x0fcd9bc20d81ebee
        .quad   0x06b7db9b06410ef8, 0x0cbaccff063af4d7, 0x0f84b9470d030673, 0x0aa193d80efe2bc4
        .quad   0x06789ad40e1afc24, 0x00b0819d039a2af9, 0x03591e8d061b384b, 0x0d01b1c50dd8118c
        .quad   0x0dd623da0420e8d8, 0x03d58bc40af00745, 0x049c33740ba7671e, 0x032a818300402294
        .quad   0x06b98602030d7026, 0x0e68f60e0682e8f6, 0x0cb7af460fb68136, 0x0bedbc4e0b8c1f2e
        .quad   0x0f177781090dc38d, 0x0e184068095a2d7e, 0x00dbbaf10a12cf6b, 0x0335547f090468e7
        .quad   0x0fc8183b048c858f, 0x00a3051400879ce0, 0x05fb0df105128015, 0x082b40ca08f5a265
        .quad   0x04576d610c27ea5f, 0x0b5d21400949da57, 0x0ba509d3025ba4d6, 0x0f7de3e90c84c386
        .quad   0x08f428ca0051ea96, 0x01203aa008bcf974, 0x06d663b90f465d00, 0x0205b70805c6662b
        .quad   0x09809c100de6822e, 0x093d269d0370b8b4, 0x091a9e7d0924d4eb, 0x00884c400e33a4e6
        .quad   0x03d51fc404f305f4, 0x0098e129096508c7, 0x0bcfd686041a8f7c, 0x0026734a0e4a37be
        .quad   0x095815000bf5cd9f, 0x06caa37a0e45f3cc, 0x0d540a0a003b4093, 0x021c9eec08ab6f0e
        .quad   0x0d6c6c490764b644, 0x0d5b82d102053aff, 0x02d8f10b027dcc24, 0x0249c5730ae22961
        .quad   0x0dc5ec1c085a8f96, 0x0d33593e08a97692, 0x09caebc901a6e111, 0x048af7ff0818326d
        .quad   0x086df2f10bf5e0ae, 0x0c62488e0a4f19a0, 0x01d2efa806f1a4c2, 0x0ce8194901538c03
        .quad   0x0a6137760a2c196f, 0x00586eca09451616, 0x0aa550de05829ec0, 0x02ee4d22001b00cc
        .quad   0x0e62c6570c8bc320, 0x0e1f6f71066e802f, 0x0a9e2ea70f8ac793, 0x0563301306d292d1
        .quad   0x04eaf1c90e7d1611, 0x09c001af0bbc872a, 0x08f687d30031a8da, 0x028238bc09d974ca
        .quad   0x06ad11f100541dd2, 0x08f12b2d0b85e2d8, 0x098ba181089953d0, 0x0411f4340c0a2cd4
        .quad   0x00bc7f7905ddf53d, 0x0a70219d09f55cac, 0x0c44b4980978b8b7, 0x01c0e72a015464e0
        .quad   0x09bc0a0e0e89f40c, 0x06149d6109649d64, 0x081b2bf5023c2ffe, 0x038f3a4d00068883
        .quad   0x05a0d20f04ec3a12, 0x0dba7c0203c1dffa, 0x0a171631005d098f, 0x0c9505e60f76bb6c
        .quad   0x088fc2fe0ff9abbf, 0x04f69286029d8aa0, 0x01370b3e04912215, 0x05984b920261e6b7
        .quad   0x0f9d20c6002366f4, 0x03d9db2608ebea47, 0x00f3debb03d90e6b, 0x0b1555e0040a9849
        .quad   0x0baf6747030dd6b5, 0x0bbb2f28093921e9, 0x0c7145d503b5c600, 0x039da04d0697c6fe
        .quad   0x0c91027f007cd970, 0x0f9dba970581e7bd, 0x05b7756b0b4f3c32, 0x04a582590366f1b4
        .quad   0x0997175e0b4053c7, 0x09e3fad80a0bb877, 0x0e7ae12e02e1a127, 0x07b61bee0f2ab17e
        .quad   0x09804c4b09ad5511, 0x04aacb2b0d2e7c7b, 0x033b6f35036ad21c, 0x05f1e05a0b160eda
        .quad   0x01bfb5ed0e2192ca, 0x0ead07d1009be6d6, 0x0ac0077e0877f55d, 0x0143ddb50642b9f3
        .quad   0x0c40fcd4098998d2, 0x098b2db904df5ad6, 0x0bbc855a02ec84b0, 0x0d1a33cf0e408940
        .quad   0x07c715c20625c29b, 0x03f0d013077dacd4, 0x0b6b3e27074de9c9, 0x09808ef40728a5a6
        .quad   0x0879e9c4053e5fea, 0x0ddd3b870ec5b2cd, 0x053d23f4030d7426, 0x0c1d200200f706a6
        .quad   0x08216ab9095d788b, 0x0527ace80243665a, 0x01e93e0c07ccd701, 0x0c2697f302644533
        .quad   0x000c19eb053fb9f4, 0x014fdf2c0aa83ebe, 0x002822830a230a16, 0x0bda26d505a904b7
        .quad   0x008e6eb60f4c87f6, 0x08e4dfee072bc239, 0x05da8b7e0afedd58, 0x0ef9e9680f92c19b
        .quad   0x0676cc4806d8d7f1, 0x0f2dc9e10c1b46b1, 0x015ec6280c174e7e, 0x033844a30a86c4b9
        .quad   0x0b5adf5008460971, 0x01661784061d0bba, 0x0e76f2ca0750bc85, 0x01c657e50a392a81
        .quad   0x0503b70e0c0ff91e, 0x0ab5799c0ae207a1, 0x0f83eaf700da537b, 0x08eedd1a0bf16df3
        .quad   0x0c4aa84e089fb025, 0x05da59e4046762a6, 0x067080f806ea7d5e, 0x020fb8f20d210c80
        .quad   0x02e77a7708eda870, 0x0156c6350795df34, 0x00da3f8b059e92f1, 0x02a04f66009c5b35
        .quad   0x048677440e98e2c2, 0x0f74fe1c0407e0a2, 0x0c599dc00f1b9d49, 0x0c6540a6087ecc65
        .quad   0x06e9a7790bcc56e0, 0x03c2dcab027bfd79, 0x0c0bc06d0e83fae9, 0x0fb014370e6f94e0
        .quad   0x04ea5caa00de7718, 0x0fc74a790e72f30f, 0x0d65a6ed0508fe6a, 0x043f30a60dcebe81
        .quad   0x074edc710ce51e7f, 0x0eef33bb0188b2a9, 0x0a8d7fd907632b23, 0x0be0332602033d5d
        .quad   0x088171d609bd5163, 0x0e045f71095a3246, 0x0d3ff46a071bfcb7, 0x051dd2620db165d5
        .quad   0x06d69f300bad52d2, 0x08b3cf0508861b23, 0x082de9b00529a0b0, 0x08f4b1b1061cc3c5
        .quad   0x0ceed12906eb1654, 0x05abbff109f62126, 0x039f47870af8fdab, 0x0d443bd80d2d3b4e
        .quad   0x0bfd12770723a728, 0x03aa796302b8a455, 0x0a37cacf0c1813d3, 0x0e2ba4650b094d2f
        .quad   0x003839410dafc6b8, 0x0a2a90f808130469, 0x040314a500211d64, 0x0352b7e702dc2563
        .quad   0x0c9d0378090fe571, 0x0a1fe2a405e17a21, 0x08bf11c20fce0b33, 0x01e487ea036fce08
        .quad   0x0f7d007703ef4301, 0x03f4e3290814e500, 0x0968081c0daa9532, 0x000750fc055d08e9
        .quad   0x0ab4063b06fe69de, 0x0bf37046078717de, 0x067298020d87fffd, 0x00ff0c8b0a97cd4a
        .quad   0x0a8970a109c4409c, 0x0a81c68f0b149b88, 0x0ed3400c01eed13e, 0x04a707720bb508b6
        .quad   0x0ab5466f063a5960, 0x0effb1cd0c7bed9b, 0x0be619d103408eba, 0x05ed46960e15f35d
        .quad   0x066c3e1f062e412a, 0x092a03a001bc30d0, 0x04a51f1f0c55cfbb, 0x0e99a62005fbc131
        .quad   0x05caf1140c583e78, 0x0e9440e3012b4d19, 0x086d431e08e26d5d, 0x01c825b30c9f1fe9
        .quad   0x02c54154045037bd, 0x0af9ec4e021797d3, 0x0392a0200c98dccb, 0x078a80ac01786a70
        .quad   0x09bf242c08f9a192, 0x0d347df70907a478, 0x025344f006677ebc, 0x00809a320e62be73
        .quad   0x0556266206622cb8, 0x028bd5b30fb084e4, 0x0c3667470374d5b7, 0x017c5d450b5bf756
        .quad   0x02613f2704a85a3b, 0x0cea01620a1ccc12, 0x03f549f506c61066, 0x07d98460000e26fc
        .quad   0x0ce626ae099e2ef0, 0x0de052cb0ebc5ace, 0x0131f6070fa68008, 0x004d6c8f0757ed96
        .quad   0x0d8cd5980b3dc066, 0x0cc50fd006f338cb, 0x0d08f1bd0a832963, 0x0d315c9c0238c53e
        .quad   0x071a630802ba2082, 0x0336c076081dce6a, 0x04474bee007cbed0, 0x09f7638004fec941
        .quad   0x01f2b0b008e51fcc, 0x09a864ec074420f9, 0x094779ea0b6c3f98, 0x074b9d33011583be
        .quad   0x03aa6e2e0bffc9db, 0x090f461a02b8ec25, 0x0e4a76870cada0a9, 0x0cab9ea9028d03b7
        .quad   0x0038b2aa089bb4cd, 0x07e905b002612b96, 0x022523a602c00c97, 0x0a1e215b039b622e
        .quad   0x03c1aba40c294594, 0x00efb8de0ada3dd0, 0x0928d4c5055f2dd7, 0x0603905307b8f752
        .quad   0x0ba5771704cdc7e6, 0x0cb5eb85000b91c0, 0x0bb4f6f603b408d3, 0x0a3498190fcae4be
        .quad   0x0d6b44b2017c398b, 0x084340e1087dccb7, 0x04ba6c21074a7286, 0x019e823b007e20ed
        .quad   0x04bee34d0d85d790, 0x050527320f2ffea7, 0x0ba8bef0011f0646, 0x0ddf7a210381657a
        .quad   0x07f5aca3081e1661, 0x04fb5fc3032aea19, 0x05e7af8208aa3c5d, 0x0f87c7ee05638213
        .quad   0x00d3345506a9350d, 0x06c4fcf10e822929, 0x024306a40953bf35, 0x0c86d1040e5e6300
        .quad   0x0a62c68c09a551c7, 0x0ff78c1e0a53df07, 0x0eec7cdc08e9fc2b, 0x00ebef62025db42c
        .quad   0x0e3d325a0ae7c419, 0x018018f707e01483, 0x0eea5f7d0aee8561, 0x06c1abc508a7672c
        .quad   0x056c658005053be0, 0x0c64d95c07938db9, 0x0c966a9e0a0bc6fc, 0x05b81a9806c3977d
        .quad   0x0bdc4d74000b77a3, 0x0c68252804954d3b, 0x0056cfe00edd0da1, 0x05ed238e0d10cc06
        .quad   0x02e9e1180df34173, 0x04c5dee60439c4eb, 0x0cead518045941b0, 0x08376bac0dd2d269
        .quad   0x095a7fea07aed1e5, 0x02fe249805e2ba76, 0x096df5c200cb4d65, 0x0114cc1e02f814ff
        .quad   0x0a75725c03b74068, 0x0542c94c03c7e80d, 0x03c9c0570b95bf48, 0x09af9c170ff5a2ba
        .quad   0x06aee6e00716f0c7, 0x02627e830de55ed3, 0x0c9be2210e51f2d5, 0x06bd200d071ed12a
        .quad   0x090dd6b80bb44971, 0x0f3e28c80c13d652, 0x00ddbb31056de0e4, 0x099c70390f9fb363
        .quad   0x0469bd0d01f37a7e, 0x0e8c81b509acafe6, 0x025f72b200896339, 0x0200303b00dcbe7c
        .quad   0x06eb58810ccc217a, 0x01cb4dd909eb3a08, 0x0619f99e08dda0d3, 0x02405d08080dd836
        .quad   0x03df71ca07a4bd8a, 0x0970e7a4072f6c84, 0x014bb36001156d5e, 0x064ef6180ff1a330
        .quad   0x0a7669040f2deee5, 0x0c3d9dbc0317cea1, 0x03eec375049c99fd, 0x026f82c901cf265d
        .quad   0x0973752a09fccf39, 0x00ad5b5b0fb7b7cf, 0x0a2c28ef091cf264, 0x03b5cab40c69ea9d
        .quad   0x07448be30cf2ca12, 0x078367d40b7599f7, 0x00cda2da07c68271, 0x0f4d00e40aa187b2
        .quad   0x0dddbbe60c47c11e, 0x03ed43c704e17d44, 0x07585b090e59a9e4, 0x003c9fb20faf538e
        .quad   0x019817a10068f7a7, 0x026ef7020fd6cc2d, 0x0ab8fe150029dd2a, 0x0754d2db0e6c912b
        .quad   0x038868fd0a99718e, 0x09c2159103dc06d8, 0x0f2267ce0ada647a, 0x00c59603024600ec
        .quad   0x0988454a024a23c1, 0x03d85e54054f85f8, 0x08c37e990ccb89b3, 0x0e8ecaca0243c263
        .quad   0x0f803b2c08afc651, 0x0ebe528602240d74, 0x01fbd60804da9540, 0x01b77d6d0d88e1ad
        .quad   0x0ffe7eab0daced33, 0x028fa82c0e2d9e60, 0x01c4e3e00076d12b, 0x0b96ed5e0ee63e89
        .quad   0x03357ba3041faabe, 0x0cc3e7770740b89a, 0x020c174d02124c86, 0x0d57e03a02bd6619
        .quad   0x05032ec0030055ef, 0x0c38cd9b0d068d5d, 0x061e0782058db2a1, 0x09df67fd06cf276b
        .quad   0x0208cfc903c2748e, 0x0174640400db3d31, 0x0f1c200e01f70beb, 0x04a4f8e005730d27
        .quad   0x038f03220b5ee85f, 0x08e577a404f2f0b5, 0x03f01ce60a23729d, 0x0b8221260030c50f
        .quad   0x0aa9b3ae00b68a7d, 0x0e3329cd09ace160, 0x0d3223280231168a, 0x07d38c7e08c34cd7
        .quad   0x0917ff1c062e6b5e, 0x045af94b07d9abc2, 0x0525695e01fe1fce, 0x0841288a08bff1e0
        .quad   0x0a08ef790cc56dca, 0x0e4b14db010d51e4, 0x073c45c30bd60752, 0x04b92a8303483f7a
        .quad   0x06e330610b810430, 0x0f0520d308313ba1, 0x0b6cd05507225694, 0x035f923f0cc99add
        .quad   0x0d92f65a0138f3e8, 0x038dee0f0a9e3651, 0x0aaccf5a0fc6541f, 0x01e39c28077d5d86
        .quad   0x0112d5ab0c82e4bd, 0x0b4baa0309691113, 0x0dded95402033bf2, 0x0209fa9904f82fe8
        .quad   0x0677e21d0ff99aa1, 0x0f259e290ac7295f, 0x0f48cb5c03093e26, 0x03de87e005e493db
        .quad   0x0c73cb860bff5a4b, 0x0fbcf7680e6b6782, 0x06d454340c2a0c0e, 0x0d2aa86a0281fbff
        .quad   0x0a7751fb0399bee3, 0x0497ecd50c6a250c, 0x01252e890e080c36, 0x0323d25b0e2ab0ca
        .quad   0x00016b1201bc2f1e, 0x0bbf7fea066d0991, 0x06e4d55005f7100b, 0x069383c6073696a9
        .quad   0x0210d624064c6634, 0x08f60dd3080c7b63, 0x084f502509b8cb28, 0x0c8afd270c747fac
        .quad   0x074c4a7f028a6fa5, 0x0375d5f70d0c5c50, 0x05bb5de501ef7a4d, 0x0553a1130c58315e
        .quad   0x0dc6baee06fda177, 0x00115b550c6abf76, 0x0094c4500b3a85ef, 0x0a6547f30f09eada
        .quad   0x0e59e96b03205351, 0x0bd1b974057f243a, 0x0d3939ba058176a4, 0x01a98f510a3ec7a7
        .quad   0x01d8322e034f70d8, 0x027211ea05cc7a5c, 0x0de998fa0a7a1b0b, 0x005d468f010d2989
        .quad   0x00fba673000349a2, 0x00bd7b0b03fd5d2c, 0x08f182150f7d82ee, 0x0c6063020710f405
        .quad   0x0de516140752676d, 0x0a645d90015be4ec, 0x07cb0dd90d2148c5, 0x0204d51d02fb8ae3
        .quad   0x0f6838f20ea0c254, 0x014a0e6907ac67ae, 0x02077d090171e8fe, 0x0f7b64bb06b19967
        .quad   0x07f5cae709ae4792, 0x0d34d3650cc9f47c, 0x0965db8e00ce6312, 0x04b31b2709c558bb
        .quad   0x0c37c53308cae33c, 0x011183290b35da27, 0x078d6e510ce90299, 0x0bd6dfff0a33c53c
        .quad   0x0637d2f60f9e8763, 0x01e0b8b702216a54, 0x027e9e13061ba6d7, 0x0a90ac1f04baae81
        .quad   0x012f8dc80870e2b8, 0x0b1562ae0b5c1b2b, 0x0b27777102cd5f20, 0x039a1aa90905c1df
        .quad   0x04224059066d290e, 0x01f007f90cd05fa7, 0x0bbdc719056c2b44, 0x09800f1306a1cff8
        .quad   0x04d5bb520ca676f8, 0x04cd4f9a036f967b, 0x0ad69f8c041d5756, 0x05e88b8403b7a54e
        .quad   0x04499a460d641328, 0x0016cb20082812f3, 0x0528e4eb0ab31b73, 0x09f3c577038c26f9
        .quad   0x0dcafca30c7177d1, 0x02860d0e0a3bf3aa, 0x05c9e9bb02b9be28, 0x0be1ac3200d25c89
        .quad   0x035e59b3090fc003, 0x0b21fb2700f5f948, 0x018167de026a1a84, 0x068d1845044d66c0
        .quad   0x0a1fd4be08369061, 0x0079dfbb09024a71, 0x0959ba2a0b16e747, 0x0b50ef3d057b621e
        .quad   0x05b59f29087ff6bd, 0x021623b603b538ee, 0x0ca0056a010dae6b, 0x03aa11210a69015d
        .quad   0x0b91a27e0d06799e, 0x06ad6f680bfb75b3, 0x0f301db6077142e6, 0x0b8d207f0f7ff23f
        .quad   0x050e7d2a08be2b50, 0x09b97e7103cc2629, 0x09e43db4076aec92, 0x0090def608082e62
        .quad   0x08e317ef04db9d2f, 0x0b10a21909169503, 0x069e53e309b88a55, 0x08143e560cf5a0e8
        .quad   0x0737549001b29ef7, 0x0db1522f038513c2, 0x09437f760948e37d, 0x041c4d080a55c5a7
        .quad   0x099ab87807a37b9a, 0x099074870183fb84, 0x0f2ccb86027a2599, 0x080d257c0231ad1e
        .quad   0x01ab3e3507ba0ae3, 0x09fd42b308ea3fb2, 0x0d70b0c90ed14ef9, 0x0e7748df01a22e18
        .quad   0x0d6bb87404092baa, 0x038154b6085d2db2, 0x03e2f7c201a0c24e, 0x0cedce2009d4c9cc
        .quad   0x0d99a67c0307acfc, 0x0bc864b00714a75e, 0x0a82206501b8f3cd, 0x092effc605323bf5
        .quad   0x016cdd4b04f19549, 0x0f404da90337d60b, 0x0bfac92a07b594ca, 0x0f835d9b0e8b3f20
        .quad   0x0cddcad70812f292, 0x01ff9bab0f6aa61b, 0x07a3f61604fb7372, 0x0567b29b01cc136a
        .quad   0x0c4597060a62d586, 0x0530eaae0698318f, 0x097901920704906e, 0x0ad7d2670d7e69ee
        .quad   0x004838380aaab912, 0x08a6e3d903b84cff, 0x0ecd221801489c2e, 0x0d4fc1d5057c70f5
        .quad   0x0c60bf60001a45f0, 0x0beedd110508f033, 0x029ed9fd0315225e, 0x0e8f1f7704fb883d
        .quad   0x0d7567d10892eb2a, 0x079f7d2d0645d89d, 0x060bc780059394c9, 0x0e680a980039fb00
        .quad   0x062d0ff409c83527, 0x008589fa00fa0e81, 0x087593610163e79c, 0x00b4bec906b28444
        .quad   0x03fab992023faf2a, 0x0ad57d3b045706c4, 0x078b30790350500e, 0x0ec67d860e727a13
        .quad   0x08893fea00a727fe, 0x0b83bdc0032e62db, 0x050883870bb542fe, 0x086b8c0a02a6304d
        .quad   0x03df03bc078382ef, 0x00369e3506e9e509, 0x0df12b0e0e7bf197, 0x0a1790f80a0d4923
        .quad   0x0c9dbcbe052ddda5, 0x073055c50cb32526, 0x0ab2fbbd008a2798, 0x0026831709028fab
        .quad   0x05db49d9086990ff, 0x00cd292007dc5348, 0x04b5761209a758e3, 0x0bec60210eef7673
        .quad   0x089d37340dcc49b2, 0x07af117701ce5f7b, 0x0efb7ca90fb2cee6, 0x078e76fc0874b723
        .quad   0x056c289f0dec7624, 0x00c72154088e6a4e, 0x030b0ffb0a8b5ff2, 0x065ec888019c4cbc
        .quad   0x0e32b92503feeb05, 0x0e0ac6b50d6890aa, 0x066188f802b9e7b3, 0x06d4279a0bc16d03
        .quad   0x0f96897b04731697, 0x001c524808578696, 0x0b7804c009b7a9cf, 0x09690de30a13830e
        .quad   0x0e80059800ba8daf, 0x02e1e6bb0d86a668, 0x0599edc403615cac, 0x0e03a70e055013cd
        .quad   0x09d91f170304680f, 0x086306980cd850ca, 0x0af527650c3ed49c, 0x04b937c10b7d6f89
        .quad   0x042c046b0d2e1dfa, 0x07af76620f203bb1, 0x096e7f610603fdfe, 0x0fbcad74073e74cc
        .quad   0x08de5cd60f7e9a2c, 0x0d3fc2a906756c63, 0x064948c50e20e8d5, 0x0c3c614b0f6d0f09
        .quad   0x049b642f088ea97e, 0x0589bb050731a966, 0x0db3b1af0ce11882, 0x06a9294006c5a478
        .quad   0x042449d30ff57cfb, 0x03c5d6450e17f1a3, 0x0ad521590a88ef7a, 0x02b561d205ed0c02
        .quad   0x0925f75401794c7d, 0x03119e2907aea03b, 0x0758b28b0d9cce35, 0x0a7c32fd0aef86c9
        .quad   0x06477dd20f5f65b6, 0x0a5c5a850e605a38, 0x0fcbe8ed01888eb2, 0x08e9794a0933f510
        .quad   0x033e6403007f1c38, 0x08b528420709919b, 0x0383d4bb0c34bf5f, 0x039d7998057c003c
        .quad   0x0e827f800f971bc2, 0x0b3e76890226b97f, 0x0777896805b54fee, 0x0cf157140194754e
        .quad   0x0188501c0ac325b6, 0x034fd58d0eb1c800, 0x006b48060acb15b9, 0x0e8024760b0c3076
        .quad   0x0470689602b5158d, 0x0890127900ce9ead, 0x07eb2d26043ade86, 0x0f3835d4035eb7ca
        .quad   0x0333b7e5074edf6e, 0x0df54b1d059ddc37, 0x0bd9d43d0b840f3b, 0x0b03bcf009f8aeaf
        .quad   0x0bf52e1b038e2e8e, 0x0589a3f004baa34c, 0x061a670b083b04c1, 0x00380b3a07d3d8ad
        .quad   0x013b2d400a077fe3, 0x08138cd90053e7c6, 0x0829147f03b0b6c0, 0x0a911a780f8d3fb4
        .quad   0x0131bb660e13d8ab, 0x05ae29e602e3b8f2, 0x01f262020713136f, 0x0e8e782e0588f915
        .quad   0x036ad7a4003d2d86, 0x086c97100800b9cb, 0x0668d34d0d59f78f, 0x0828613f015ec47e
        .quad   0x0125e18b00eb14d8, 0x0ce7e5c5089f71d1, 0x0e44fd300bcf3e13, 0x0958c8b804dbf9af
        .quad   0x00474d8f0d78069f, 0x0d1859f4070e168b, 0x03b28f7e0023f235, 0x0a2332320573d1cb
        .quad   0x00d5f90008b3dca6, 0x0f00712d017eaed2, 0x03960aef05100771, 0x04378bdc084c932c
        .quad   0x0c140a4206900f73, 0x0a0430310fb2cf03, 0x033f715c0bfea808, 0x0878be690cabdd5f
        .quad   0x089ebff7080dc9a7, 0x0df225ac02757590, 0x0934839b0f53fa84, 0x023eedda000c1d95
        .quad   0x06600d4e06844c7c, 0x0eda75de01cfa414, 0x0e583d6d0a6f7526, 0x0a140e650f9325f0
        .quad   0x013e096e039bf2df, 0x0050a0c405a77fdc, 0x0c675c6f041502a6, 0x0e79144404baf967
        .quad   0x05ead06e0fcc03cf, 0x056d1ba80fefc170, 0x0abc3dad0bcab87c, 0x0312b19b0a49f039
        .quad   0x00b92ad206134ce8, 0x07e6d4b60b658a4c, 0x04bbfdf50a1cb545, 0x004ed27c07598cf2
        .quad   0x06d20c650717416c, 0x0607e9d10a4ddf44, 0x0cf352b5092fe841, 0x0079bdac09482b94
        .quad   0x0761897b04f88666, 0x07b5204f0d5d22eb, 0x0ae887d50ce70d56, 0x023d602e0f16e180
        .quad   0x0687cbad09d3909f, 0x0e3f73ac095e7f22, 0x05c607780d96d6b2, 0x0c8453c401d276aa
        .quad   0x0db0925206f49596, 0x082f9480042a2620, 0x0b99816b08ca7ca0, 0x07443f690c0554e3
        .quad   0x0c1c3d320debb301, 0x06a6e3da01839a67, 0x0c7765dd05723c64, 0x0066696408d1a8d3
        .quad   0x069334e40fa2d22d, 0x0e166efd0b781c9a, 0x08e981cb0c4bbcbd, 0x05153d1f0e9c0f12
        .quad   0x02ecf21a0f3ec1b7, 0x0b6d88d7072e7058, 0x0c47ae2e07771b30, 0x0fb3ba620497a269
        .quad   0x0983a60a09421844, 0x0176e97101ef515d, 0x079f71c906850d28, 0x0e5066d40255b3b1
        .quad   0x04d886360744e400, 0x0d32dcc30da31401, 0x0430f7c900f79fc8, 0x0b4b41d001cf9af2
        .quad   0x0cc1d998041fcbd0, 0x091bc8ee0ced7eef, 0x0764984e09aa006e, 0x0127a7ae05f160cd
        .quad   0x019a9f0102cf3bf6, 0x0a148f0c06dd201b, 0x0d04870b0a858c10, 0x09bf96210fa1bb10
        .quad   0x078324f70ea101b1, 0x0558b99808c93f79, 0x077cd29b0ff248a6, 0x0822b14e0a57c80c
        .quad   0x0a1679110bf51519, 0x0ba303f40f6465f6, 0x03cffad507396ff9, 0x08597445010f3ba4
        .quad   0x021e9f56025a9cfc, 0x017b18810ba63022, 0x057eb0ea02445049, 0x0ade8d2e00109339
        .quad   0x097e17a20adf606f, 0x0b09949607e28325, 0x03701bed0becf402, 0x0da03a6f094f22a8
        .quad   0x0cc58ef708c67baa, 0x06cae5ca00f24297, 0x02c1fd990978eb9d, 0x061610c901ee2e92
        .quad   0x0a352bba04139014, 0x0f2326920f8520cd, 0x0a5f807e00437bc2, 0x02c9a4c00da96b00
        .quad   0x0dcb28570a39d2a0, 0x075dff850aa09f94, 0x0d2f170507695f4b, 0x07f037200bc9be71
        .quad   0x042001b20404edb8, 0x0a23801609638c32, 0x040332600639ed79, 0x04022ec80977154d
        .quad   0x0e551e5e073df63e, 0x035cc31a08a23e02, 0x043a9cf00983013e, 0x02ba05d5068ef07a
        .quad   0x01bdf2bb094037b3, 0x0d8e4f120288b520, 0x02cd8b9703bb1294, 0x0b76543b047d872b
        .quad   0x0960e5be06f72de9, 0x0be08e7706eabd5d, 0x0dfb01800603fc9a, 0x011699e30bbb786c
        .quad   0x0e6c1b5a0297303a, 0x0c96b0f90da365ac, 0x00ef40be0c268be2, 0x0b09a446048a2927
        .quad   0x0e5dc341030e8f6b, 0x0c34ea160517da2d, 0x0572ae2d033f38b6, 0x0cbd461804ff14d7
        .quad   0x0fb0dda80c72cecd, 0x0ee4e3f903cd992f, 0x0f9cc0d10da6ea4e, 0x098d96850dc9aaaf
        .quad   0x0c53ce5901bc52de, 0x05a56f260d4fd7b5, 0x01a40a88089509c5, 0x029fd51e024ed2d5
        .quad   0x0ee7c6f80441491b, 0x0ff2b541041853a8, 0x029f184201f18b55, 0x0f6addc10fdae10b
        .quad   0x0b608c5b0db1abe5, 0x0c5456140def6dbf, 0x04dc61b60e7a222a, 0x0bf836ab0e4ae200
        .quad   0x043addd10e38a11a, 0x0ecf815c00f48fbe, 0x0b2c840606cf613e, 0x086115240abae4a1
        .quad   0x03bf1edc0d5e47b9, 0x07c5f3ad03041e23, 0x08020ab70c64f60f, 0x0c7f693a0f6be36d
        .quad   0x035b828507ce9e6b, 0x0604857704864e2a, 0x0b46de4a04fbfc73, 0x0c34ba7f017fa06a
        .quad   0x0177a314042d07f6, 0x0aba329309524186, 0x0e94fb0b0f5f136d, 0x0193feda09d85b1f
        .quad   0x0972386c0967ffdc, 0x0b8a2f4b079b0547, 0x0b7e04ff0eeb3c1c, 0x0623a90706a57c58
        .quad   0x0a04683a0c833256, 0x038f172c0b996b3a, 0x0b96cfea05f9f30c, 0x031c621804464cc3
        .quad   0x045c726b0d2c62f6, 0x0c3c8e7b05f2398f, 0x00a569c30dad0f76, 0x0e1954020611485b
        .quad   0x0b365de5017eaf50, 0x07b666d209fb50f8, 0x0b2ad67c09e12481, 0x0704fc0b0ad75384
        .quad   0x0812f4af00c0f921, 0x02d31c8a0c63f589, 0x0fe4219301bdf30b, 0x04595427008c5e2d
        .quad   0x0b1a153303c49eae, 0x0313bef306eb213c, 0x07de19bb0e34ff2b, 0x0d9f9d4005b56c85
        .quad   0x096a211008871dfb, 0x0f84b1bb0d21c519, 0x005abcce03ddbfbc, 0x05e299890fe58989
        .quad   0x0c83624502980a54, 0x087527e807f04db0, 0x05a75284086bc56a, 0x0230d4d70ec27a39
        .quad   0x0cdf5107039d4e32, 0x0ac7151e080a78ff, 0x05df969804ffdb39, 0x059b1679001fb775
        .quad   0x0f0d36400fe2bd90, 0x0b13f46b08febc31, 0x0138b89301b5fcd1, 0x015ca6be0950141a
        .quad   0x091471f7034f463e, 0x055341e608ff5ee3, 0x01d0119b00a976d8, 0x088713240fec5e69
        .quad   0x0f20e89a0a9e4dbf, 0x0067f54a0a3f3b13, 0x0233a3f00e929ea6, 0x08b9d5be0068a943
        .quad   0x08d05fa50f15eaeb, 0x0fa764fb0e604231, 0x015212060ec9a6c1, 0x029586870b1abb44
        .quad   0x0f2ea8320a8f4e3a, 0x0ecfbeda0e2d7368, 0x022f352603f14b6e, 0x0718137e0a9c07c3
        .quad   0x0c2cf9620afe3452, 0x0cb6a1df0ca08941, 0x01a0413f03eeecca, 0x0148eb5d08dde0a3
        .quad   0x0890a060078d3668, 0x04f644920d393fc2, 0x041b07c206eb9609, 0x0813addb04799c47
        .quad   0x0149055702ff5747, 0x04b2ceab0096c980, 0x0be27d460d5b349d, 0x03633a7f0a4131bd
        .quad   0x03de9df2061e346c, 0x074ca8f006fb0ccb, 0x01a8884500a6556b, 0x0aaaddef02c49ed5
        .quad   0x0ec81c710e643d5b, 0x073285580ac541e2, 0x04b751f700b997aa, 0x02f793bb0a3e54b9
        .quad   0x0e5489e9092c00b6, 0x0762d707072f69c7, 0x04d333b307581e05, 0x0f0c0f560bb4c9ff
        .quad   0x043abe190ac88e7d, 0x04267f41039168ba, 0x02db2fca0d8bc122, 0x02c752730b5eacb5
        .quad   0x0c05eafd0f542ac7, 0x0999e0a20ada994c, 0x07d348a0025bbc03, 0x02802f7f04b41519
        .quad   0x09505aed087895c3, 0x0f6aeef108523141, 0x0a3353bf0d0bd979, 0x0b66706e042d950a
        .quad   0x03f5cb430d291095, 0x055394f30564076c, 0x0c418e7100161e83, 0x09035413008fa970
        .quad   0x02a0cb3c0bf286fe, 0x09f48cbf068bebce, 0x0031860c0b7ed75a, 0x0bcc65a608cae148
        .quad   0x056af10802b61ffb, 0x04ac4faa02fd15da, 0x075121ab0fe79fa9, 0x08923214093e39ef
        .quad   0x09a16e1c0daacc60, 0x09b7918209569f98, 0x07ff4171013d9421, 0x01a1f0c208505d21
        .quad   0x001b37d505c5707f, 0x02fad0ef087366a8, 0x0a31091e09fe6c77, 0x0a04dd030d11f43b
        .quad   0x0ad0b8f70ea0e542, 0x065b44a00fd9aa19, 0x044822b30a689677, 0x053d26d10e161cc1
        .quad   0x02c8af56096e524b, 0x082c959b08305f18, 0x007ab5380b8b3c57, 0x0c8a364a05556f27
        .quad   0x0bde84150f89459b, 0x0f8890d10329e955, 0x0bceb5cf097fca07, 0x0e9fc4b4071b35e5
        .quad   0x07d0196b0fb475fe, 0x06d9d1ca04267648, 0x0872e1c003bc69c8, 0x093f1dc40d245a27
        .quad   0x0b7a0bc307c71f6b, 0x069000b50c9d4595, 0x06eaf2190452676e, 0x0e3473ef02d43458
        .quad   0x082655a7032ae964, 0x01e236d30deabd98, 0x0315518d00abc509, 0x029b432602fa06d4
        .quad   0x0809267304974542, 0x05c87fb003d2a938, 0x0b355a3d0e2c7dd8, 0x07034bbd06c146b2
        .quad   0x0a2f429c0b588e25, 0x0c55f71300e4d7fd, 0x0ea72d150e152897, 0x0c4f1ed5077fffc7
        .quad   0x05170b3d0e39f5e3, 0x020dc1440a641303, 0x0602b3bc0597ccc6, 0x07d1ddf9003a7e7a
        .quad   0x0a12c1510a16c37e, 0x0e0b6f350933a1f1, 0x0b9d63ee0ae3399a, 0x028c2add06e501e9
        .quad   0x04b34bd50428afcb, 0x0ed1f3d508321ae8, 0x0dcfb788091f604c, 0x0385bb760aeb3ee9
        .quad   0x06a9b3cf07dd4e78, 0x0b9bc90d039f5b34, 0x0586415c05a8d235, 0x0b063fcf070ec629
        .quad   0x03023ddc06527d68, 0x0211afdd0744b620, 0x0a371bd203537a3e, 0x0d2ea1930bace945
        .quad   0x026b378405a138e9, 0x0cfe22a204dcb0fc, 0x0bd4e9150a5ed9e5, 0x022524760cbfe455
        .quad   0x0b66d31c0e0dd2dc, 0x0b09fd750a3802e9, 0x08b21fbf0440c05e, 0x0cc6b43501bdf93e
        .quad   0x052597ca00e72d20, 0x0e415d950410d059, 0x07bd986a030d329d, 0x0f9809bc09dfb238
        .quad   0x00c67de50f0e7992, 0x0ff8a62b04b3135b, 0x04bf6954089aa300, 0x0ba0d4aa0cadcf46
        .quad   0x0186ed7b04253ca3, 0x02bc8919035b32c1, 0x03dad74a0e6eacf9, 0x05cf8f5301570a15
        .quad   0x060609ef03e20de5, 0x0ded69b20b68db80, 0x082222260769ee19, 0x04e5ae000aea05b8
        .quad   0x068620c70852186c, 0x0d926ed60f696740, 0x03d745410307e724, 0x016125d302925fb0
        .quad   0x03c7a152075d16be, 0x092daa19006350cf, 0x0ec40ba70c8de855, 0x03ee173506cc94ad
        .quad   0x0033a8ac0328545a, 0x08f397cc02c4b8b5, 0x09801c6c081810a4, 0x0f9673240f9986ad
        .quad   0x0f81f7b602a2d402, 0x0e21dcf60f8e3d68, 0x0ca481cb06e922b2, 0x070e9fc20b1c9106
        .quad   0x0576f9b602026477, 0x0aeb96f8090a9cc0, 0x05e34528076e8c38, 0x00ef16c90442713b
        .quad   0x010ac93303171766, 0x0281162b05174f4c, 0x079b2c4b092caa8c, 0x06334c110195267c
        .quad   0x0d7de67f084890e2, 0x0897d39f074f85dd, 0x0f234584058fe7cc, 0x081380b40345f15b
        .quad   0x01ff653e06b2eb09, 0x05aaca2b0fb3cb71, 0x0ba6454b07076afa, 0x05c27aa004fb5726
        .quad   0x0089ef6c04175682, 0x020883d50b399fe2, 0x02d7b72c0fd83d05, 0x0b2dbb010a306355
        .quad   0x056a278604c18ac6, 0x0e2d3723070a6161, 0x057140790d2d3dcb, 0x0256497c047f9deb
        .quad   0x0fe18b1d0d24ff78, 0x06e3a73701cb2850, 0x0ceb68c8026af92b, 0x0fdfaac208470af6
        .quad   0x065baf280be735f1, 0x02f9c56b02fa1bb9, 0x08817c0602628406, 0x0d541a1a0ee2d5a3
        .quad   0x05dd9819076e717a, 0x06db5b6c06dd6c31, 0x0176e6d802a0d0b4, 0x01896967012037f2
        .quad   0x0a624e0506128108, 0x0b0ce8ee007498c3, 0x0e5a54ac079c329d, 0x0e7f10ab03f1e4d1
        .quad   0x0d64889e00500793, 0x01b97f35004249d1, 0x0d15961a03eab225, 0x0f3b161a0ab43dfa
        .quad   0x01eac16b031297b2, 0x0feec8a40365ad68, 0x02e7d47b032347a4, 0x007c5cc606af32d4
        .quad   0x05bb11c60450710a, 0x0fd1aff3013494c6, 0x0d5665de0d69c7d2, 0x0c9907550284dcbb
        .quad   0x02d2a12e018b9c88, 0x0ca01acf0f7d146c, 0x00804036066e882e, 0x0cdd657b066e1348
        .quad   0x0f410270090e55a0, 0x07dde98f0920c4b4, 0x035baab702620fc2, 0x0f9591990687e1e1
        .quad   0x06fed3670e575741, 0x0c80ddc70fe733f7, 0x082c812e05713923, 0x07bb59de0487f884
        .quad   0x0fe1785f08752bc8, 0x098fb8c7011610d2, 0x03a0f636058fee04, 0x01dbb48207efb5e0
        .quad   0x073b26d80d3660d0, 0x0a2b0910083ef37f, 0x065bd57504731c29, 0x07ad8b0401aa1ca0
        .quad   0x064387070562fa7c, 0x0fb39f47010e6d5b, 0x074b3864094c60b2, 0x06f7941b0c04026b
        .quad   0x0b10e9e60ab85cb4, 0x09970c840c230ce6, 0x0ad73a600ccb433b, 0x0c5f21e00e949ad8
        .quad   0x0c632a9902365281, 0x05b8d82b0027f0f0, 0x03514b080667cef2, 0x0d8d7dfa0b3b899f
        .quad   0x0a12536f01069d99, 0x06b8b2d404dbb996, 0x043cc05201d3073e, 0x0a5028fb0f45fcd9
        .quad   0x0744face0411c986, 0x0f81c63c0add16ad, 0x0da6ae1302e2c554, 0x000eb78000d95bb3
        .quad   0x04b1c2c9094a51b6, 0x0c91a9ed093c3d93, 0x0e9dfc5d0a22216b, 0x035276190a50bc0d
        .quad   0x079ce1d9005f9bc7, 0x0cfaecba07cfef2d, 0x07cbc440061b668d, 0x0620b05f025c4af7
        .quad   0x0184cd0a078c829d, 0x072af972045a1fc1, 0x0b78ad260d1c79fe, 0x03693a1f02192cf6
        .quad   0x09e9e2ab05314587, 0x0bbdd8c00841013c, 0x04a68d0b0607cc8e, 0x0d2890c40dd85c46
        .quad   0x007c90ca000cf87e, 0x04e2458208e32440, 0x0dd51b22080c1a95, 0x028afcfc0334aa4b
        .quad   0x0c58288d0f39c2c4, 0x0334df4501f635f6, 0x0f88ed94073436a9, 0x0bd18973072e81bd
        .quad   0x0fcfcc4c057f2c7c, 0x0d0ec3150f7683fc, 0x0dd7e703095f309f, 0x0c84a46403d1a184
        .quad   0x08d37ba20b730450, 0x0f941c2e0c08df27, 0x0973318a048b9ba1, 0x0ae98ce00b34404c
        .quad   0x0956da6709c1c177, 0x0067ece404c6c729, 0x0c63f67400de340d, 0x06827d350ca1f946
        .quad   0x09139c46094e30a3, 0x0828ed0f0445d7b8, 0x08564e420e12cdd3, 0x0dab6f83017156bc
        .quad   0x0d1f78ae039e55f1, 0x0d9dffc50ca170d3, 0x0d3c971b06bf2016, 0x0cc6ab270186bc34
        .quad   0x05dddb9e0009c42c, 0x0331747b0fb07d01, 0x078aea9f09932549, 0x0a06ceb107506b20
        .quad   0x0520343c0572a062, 0x0a32bc80082f6bfa, 0x0f1891d803ee9e3b, 0x0f4b3bd70f720bc2
        .quad   0x0853eec6032cfa2b, 0x0d55f5bb0c5fcd5c, 0x056123da00041dd1, 0x0fbf698607a281a7
        .quad   0x0c085bd800e91ac5, 0x0e00ce1900ce4f0e, 0x087256160bed0f0b, 0x042898180304ae57
        .quad   0x067d83040e5e294f, 0x00dc1b40048f9c04, 0x08d2f4590e29f481, 0x0cf77f860e863d89
        .quad   0x00b6f5400ce90d1a, 0x0dc720580d87d468, 0x09157dd3025b3856, 0x0884b31c046fbd0a
        .quad   0x0c3b149f0ae489bb, 0x0012c56a05964b3b, 0x01e54b720ae461e3, 0x0992d72806a10bbd
        .quad   0x0d99064503d7ebd7, 0x037cf8ec02d58cc0, 0x0a9834e90432d87e, 0x04248b550c050e52
        .quad   0x0a56016a0ca8534a, 0x0fe542f70c2cff43, 0x04326a31067f7a5b, 0x048acce10b635bb3
        .quad   0x0db222120509dd3a, 0x0f8567410509cb46, 0x0a3657290aea4a34, 0x0d0959ff070c008a
        .quad   0x003a60090c6ec3d0, 0x0e090fa10238e669, 0x05196b760028d600, 0x0bb660b002ee8655
        .quad   0x0db83bf40855e959, 0x0a0716d701aa029b, 0x0629fdd304504a4c, 0x039df0dd02f75c3b
        .quad   0x0b9b378a0cd93d38, 0x034ccfd50a505c1e, 0x01802c9b0f9f28df, 0x0f7a94be08a4c99d
        .quad   0x03082a2d0e155745, 0x0d3397930606490b, 0x0aada9d90853201a, 0x05d6fe7206c9e290
        .quad   0x0f7555fe00a7e54e, 0x0633b24d091a468f, 0x0f67903a0a6af4a8, 0x08ca9bde0f0637a0
        .quad   0x0402c8d0033835a8, 0x0a653b2a0dc32fde, 0x09dbeb2b0933f7b4, 0x0f06524e0f6de857
        .quad   0x0ab87a4b0478fb4e, 0x0d2278760a1573c0, 0x0199631f01c9ec64, 0x03df024b015a365d
        .quad   0x0bbcab4b010f78a4, 0x056a5e7a0e0070db, 0x04a8fa4e0d370a46, 0x0486ab350e62c370
        .quad   0x09de7add045538ae, 0x00291637075b5814, 0x0393b04c0dd64f1f, 0x055831cb02780486
        .quad   0x0bf365a40d71514e, 0x016f252c086d0003, 0x01642a57053dd877, 0x0a26d0bc0bf988be
        .quad   0x0a34ef29077ae5e6, 0x0427b7d20055cf95, 0x0640e0a30d06ee34, 0x09d9a4710a44e042
        .quad   0x08ff53a30bc28fea, 0x0829d874064e75d2, 0x06bf58bb0b60fea2, 0x06484bab0279e534
        .quad   0x0452dae50eb71b38, 0x093edb490ceb8444, 0x029a5f850582e464, 0x042dab570d3d8489
        .quad   0x0518020b0735bd3c, 0x0b91649403fc6ebc, 0x048c47df07d49e7d, 0x053bf6710ade422f
        .quad   0x01e1ed600b35f381, 0x041986bd0b68259f, 0x0e19f3040eb3b9db, 0x0acd07260e9d268b
        .quad   0x0add181b0f8dd9d0, 0x0e35dccc07ebd1be, 0x014b1101038adab8, 0x01c0b37b015bf8a6
        .quad   0x0c14c8e300237be3, 0x01e7dc090fece5e5, 0x0b327fd000a91743, 0x0ea2fa2c00bc0db2
        .quad   0x0e5eeac80622bf78, 0x0e37e1a50e0ca596, 0x049b2fe500a871b6, 0x02fca34600d13086
        .quad   0x08c9aab30df42949, 0x0e0b021d031ea653, 0x08def2960472439b, 0x05e2721b08d62fff
        .quad   0x06363c91059ed959, 0x0573e06c0bab1bb9, 0x0bdd3bdc0023c12d, 0x0a0f83a4098163da
        .quad   0x0c74c9aa08d798bf, 0x00aff27b09eabfe3, 0x0874ebda0bc434bd, 0x03d5247207b83438
        .quad   0x0164c0130d04d462, 0x084bd15c0054f726, 0x04c1144d067b3871, 0x07e3ebe401fd74f5
        .quad   0x04d82d3803d571c4, 0x027ff00803a76fa6, 0x05ec436203f47fc4, 0x0b22378b0611fa06
        .quad   0x08a4bb6a0420407b, 0x081c9d570f658c5a, 0x0006dd7b01f08b6e, 0x0523e546089bcefc
        .quad   0x06afa6ca0717d2f3, 0x041e59f40260862e, 0x05479ddc056dc4a2, 0x0c4ab48b00f2022f
        .quad   0x0f27b002032eaf53, 0x0bf6edc50f4ec374, 0x075bb8150df2d712, 0x098225920fbf9888
        .quad   0x0145aa4c02774590, 0x0e93c2c9002501a2, 0x024e12e70b9a36db, 0x06c1119900a6d691
        .quad   0x0756c0de0279af4d, 0x08c546380b757322, 0x0bd63ceb01948786, 0x00557c1c0010aeec
        .quad   0x0429f72c011d5d1d, 0x083db8ce0a1c2c89, 0x0f43ad2104e030f4, 0x0caa96e608000029
        .quad   0x0e2a0da706e07a3a, 0x008e8f4f06317280, 0x04e022bc0ebaf6e9, 0x05aeeaa80b2c71ad
        .quad   0x0cb24f670191abbb, 0x05dbe3c70f6bcc15, 0x012b2d7d000a230c, 0x00acc59408217309
        .quad   0x0abb16cf0112b688, 0x0dc941190b41355e, 0x07d899f307670e5a, 0x0d8e2ff500aef133
        .quad   0x032c6833070de90a, 0x03db2a4a004d389d, 0x0ae962da0fadb608, 0x0c0bd3d20eac8875
        .quad   0x031d402f0e09bb90, 0x09091111069fcd6e, 0x05a636310190ce54, 0x070262f9029c4d8a
        .quad   0x03e877190814b6ab, 0x0d54e00802eef3a7, 0x0457715f0fbe279f, 0x0872ac1009d18970
        .quad   0x06a3af2000b8157e, 0x06371345088f5a5d, 0x07f7195f0ff076f9, 0x00066db30057261f
        .quad   0x0793006102fee071, 0x0fd0cf9b01737037, 0x0ceb75cc0bddef63, 0x0a19814c0f6000c4
        .quad   0x0882a8040cd7361c, 0x0d6033d70ddc757d, 0x043f2ea204391ec5, 0x0c060b0501109b1b
        .quad   0x0301eb650da2c564, 0x0de5fcbe05da5eee, 0x0176c23d0f8782a6, 0x0c1228d909c64260
        .quad   0x06019ac602bcaca7, 0x081b2cd00b94b00c, 0x0ab20c6705aa9735, 0x0f265b4b0f048366
        .quad   0x0a09141b0966b117, 0x022fb09508119693, 0x01f8117b0c128340, 0x0cc413ff01a2239e
        .quad   0x01394fb90ade98d3, 0x05d6e28b0c9a3e69, 0x0f7411b60f7fb1d2, 0x025093770910d824
        .quad   0x0455306f026f0a57, 0x04e62699009fdefc, 0x04cd03b70c695849, 0x0361f55601d3881d
        .quad   0x0059f7080b2552fb, 0x0df024b3040e6f5c, 0x09f127d20686b79d, 0x0fcbf3d20272127b
        .quad   0x091fc03c0c8ba60a, 0x01294e4108492db6, 0x0f595f4d01acc88b, 0x081ce1e20b204011
        .quad   0x04d241ee061a59f8, 0x07e7539603a4fd56, 0x032eb8f1048e76bc, 0x05d8f7150e519fa4
        .quad   0x0ee077a607e78fbd, 0x0ec101510faec2c9, 0x024bdaa10f3a41e6, 0x0412679a0bd32ed3
        .quad   0x0764caec0636ba27, 0x01b0d1dd0460a560, 0x0e9af4e105c911d2, 0x06000e1a04d90cc1
        .quad   0x0cb8563a060da9e8, 0x0c72c5670e4e4bf8, 0x0f779a35010b636c, 0x019b4c450130bbdf
        .quad   0x0ff9ea9307d1b849, 0x041994b201d026f7, 0x0b1de894042953cd, 0x04a5ec630c005dd0
        .quad   0x094b4a2c084cd7fd, 0x081b0a2f04e1c1aa, 0x03bb4e0d0bd11741, 0x057367050cb096ab
        .quad   0x04585c7e08edba83, 0x00f4a94a066311b8, 0x0af8e4b309234494, 0x0c0ee9b2023fe897
        .quad   0x0f882d3707cc8cd7, 0x03cd26a101dca9d4, 0x06ff64c4075434e5, 0x0eefe0d90797a626
        .quad   0x0f07cd7d00b982d8, 0x0a2a8bf9078d3ec8, 0x079bfe770d4d5feb, 0x078e6385021724cd
        .quad   0x0c0d211f0e194005, 0x0755cf260a5bf46f, 0x07a8517c04015e2b, 0x02c67baa081e2de5
        .quad   0x083c22bf02777df6, 0x04a1166c0d329dfd, 0x05c58a8c05eda3c0, 0x001f76da0c45e1b0
        .quad   0x003f8d9c0b5d7771, 0x08b461d8088810a7, 0x0514a1d403d429a2, 0x0f095500093b52cd
        .quad   0x078dcff602121888, 0x01a84ff60a5a6dc2, 0x0e1a449b034d9fe0, 0x0c39606d098cc3e9
        .quad   0x0517159d06357a6b, 0x005a14370297500d, 0x0e42020b0d99733b, 0x0d0bf93e0dbe1b7b
        .quad   0x0cda64780d426206, 0x02cb979e09a6d34f, 0x0c251ef309c8b527, 0x080106260ddcaa78
        .quad   0x0c9189d00c27c4e0, 0x031cd2f40a788f8a, 0x0d315fa008f24cb0, 0x0dea3bb70da363ae
        .quad   0x036411ec08451276, 0x0fe20f010112bf9b, 0x0e03c37606fca828, 0x01cdc1950f770e67
        .quad   0x096b384f02e5597f, 0x0485ad8908fa60fd, 0x061375930cdaca15, 0x0d89e6990e4fdadb
        .quad   0x0ce964d50f2c3664, 0x0bdad40201993ac3, 0x06566304004723a2, 0x00c4d2e20893b8e2
        .quad   0x0e103e51090c41d6, 0x0a516a5004ea6aaa, 0x085bb9d6004089a8, 0x0aa764e30126b218
        .quad   0x0f4da76f0b9821ea, 0x0b633171039adff7, 0x0f5a1f670f6a6600, 0x0a78e26a0a4f1ab7
        .quad   0x0e77ab370d6d4f3c, 0x0222aaa00bb7c3f4, 0x02626d0f094dc56a, 0x08854beb04fb8f68
        .quad   0x0275224a033412af, 0x027fb7f202f1e91f, 0x025732930c2adb75, 0x00a957850aaeed31
        .quad   0x0f2ca97b09e9df91, 0x0dd83e260c41b1a4, 0x07cbba9903f8a801, 0x0c3b07b10696bc08
        .quad   0x0a97cc8d08928462, 0x03f32e6a0ef66970, 0x0cdf19a005155a9b, 0x087049f60a80ef25
        .quad   0x038f963404504a05, 0x05b4294d0073d7ab, 0x071997a60176ff57, 0x03a6908301fddf8c
        .quad   0x0d4dd32e099398d3, 0x0918fa7e0263c72a, 0x0252f1f50d4f3bfe, 0x01474b2600c9b8a4
        .quad   0x019724f80d0a21c0, 0x04959c430f595bd4, 0x0b278c1b0ad9a3cf, 0x04503a240239615c
        .quad   0x01f5616d086e4438, 0x01685afa03150b7b, 0x09cdbd1304afcfdc, 0x04e990fe078ba81e
        .quad   0x08cdb6c001cf6204, 0x07e4003e0fce11bb, 0x0d56b27b0f787e1d, 0x037596c80771f84e
        .quad   0x0dbe3cb80488b136, 0x01baa78c0d1bd918, 0x071e2ab9043717b6, 0x0a1d6cd60e8c87e6
        .quad   0x0d5fce8c0088cec7, 0x0e6ee8ca07ea35cb, 0x0e3e74fc0eb0a3db, 0x0eb3a9860203dc29
        .quad   0x07b953140bed0510, 0x060aee820cafb82e, 0x08573e300187817d, 0x0049d6cd015fd9b5
        .quad   0x0ed213c10bba5357, 0x0affe767060c30ec, 0x01eef155008a8c50, 0x0ca6cb0e096844c8
        .quad   0x07599b0e022e924e, 0x06944a3708ec247d, 0x080903e1020285ba, 0x00f580960e81de96
        .quad   0x097f95be0054a947, 0x069cdb4f02beba7e, 0x0bcc3ab304a0fd86, 0x0928a7d902bd25c8
        .quad   0x0bf89dd30c6361c0, 0x0911b0e106e73828, 0x05f296b80089657d, 0x0f989dfa06d3b443
        .quad   0x06f426b6034fa042, 0x0b6b1750045ac7a8, 0x0404908a008f4c59, 0x0e2913970c0d007c
        .quad   0x00eb0f3c09d08840, 0x005b0bc506513b59, 0x02e4d4d90318e3b0, 0x0573ed6b0f816cbb
        .quad   0x0c80f78d018aedbb, 0x0d4dc6990d3893fa, 0x0970fdd20e824aed, 0x0463667607e7dcb9
        .quad   0x0506634309a867ee, 0x08c3dd260e0c1d65, 0x09068e660d85e60e, 0x0a23f3ff003b2dc9
        .quad   0x0b70f6f000db491f, 0x05e7cd4f0251b317, 0x00d89f470da1d2ed, 0x0bab0b2201153c8a
        .quad   0x094f97e60badc274, 0x002dc62e0f371dcd, 0x0dd8d60103c45a63, 0x06e6e9d408ec1b24
        .quad   0x0c72eab40d635719, 0x08099078013e1310, 0x091e59030704ceae, 0x06f17f070f4e98fb
        .quad   0x02df3973099a4135, 0x08941ea60592a426, 0x07f1febf022aecf1, 0x0a84406e0c5bc141
        .quad   0x0a0c091f066a0922, 0x0cc74a5b06245fad, 0x0350163a04f4de8a, 0x0161ccf80171b008
        .quad   0x012e9fe807334db3, 0x010b824f07268b65, 0x0fdb80ca0ef571bf, 0x080fe46808b49bdb
        .quad   0x04a4b66703b3e5f9, 0x014d96ce0c45bcb9, 0x00f68af0044fcde2, 0x029e12ef017ed764
        .quad   0x0164625a0060ca6b, 0x0f88fdff069366a0, 0x0ba62eca03974ca0, 0x018f99110ebc578d
        .quad   0x0b8c81a608e08d5a, 0x09b529090b2066b9, 0x0cd3d0590cfe4d8f, 0x08ab488008490609
        .quad   0x09b7cb040dc0b3fa, 0x0fc73b040c2de3d7, 0x01ab9c5d089ca3a2, 0x08fa2ef70da2373b
        .quad   0x0f8f79040ee94fd4, 0x07ecfe250cae18a0, 0x0b6a4d96058ecb22, 0x07955950037d75ce
        .quad   0x03ebf14604c87edb, 0x01500452054f40af, 0x0331de530081925a, 0x0d5047ca0679b3b8
        .quad   0x0db56aeb004c3d06, 0x0514b041066c2698, 0x01cff6b307e28bcb, 0x01bc95990b5cd13b
        .quad   0x0bf327d30bc09ea7, 0x0abf83c70130cd8d, 0x0fcd2ccf06e9c7a9, 0x0ff342130c8cd3a2
        .quad   0x0ae4115000e7d8bf, 0x0f4278090d0820fc, 0x0893cf1d01e09ac2, 0x0378dcc30e346d6d
        .quad   0x026e372c08cd2342, 0x0bd77e8a046d20ba, 0x0f4367a40df96f8b, 0x05df65960ab55853
        .quad   0x0d792a4d06b7e521, 0x016c45d60e13c8d5, 0x0261668509771510, 0x032804ee098a66ec
        .quad   0x0c45f61e092875eb, 0x07756b840f284efc, 0x02c17c7909460c6e, 0x06c52e3b09fce0a9
        .quad   0x09f2397c0b898630, 0x06494b910159cfb8, 0x070921cd00488e01, 0x03d3274d0e468216
        .quad   0x0f58340706cec343, 0x0827ffb103f66a09, 0x0c65a924057e4a07, 0x06a8ff2c035569ff
        .quad   0x0f027e990f675a0c, 0x0a5cc48c0f287aee, 0x047cae60048ecd19, 0x035d8aa308f62b75
        .quad   0x0c941d4c0d0287ca, 0x0f8fed1d006628ed, 0x04465b0906b83aa2, 0x09f40979022fe2e7
        .quad   0x0fd0ea960e1758eb, 0x01c2e6ab0cf2ee22, 0x0c309e2d0c285a2b, 0x0317134b09d747fe
        .quad   0x02a856750412a937, 0x06fb73400d7db852, 0x0f888925007b9019, 0x067b954b0267ef50
        .quad   0x0bed23c00cdbc86b, 0x06395c710058a2f7, 0x001bde69038071cf, 0x07c3b225077a5b29
        .quad   0x01a0c3990336c171, 0x0740bfb10cae5cd5, 0x0e667cd60021610b, 0x025049e20856d3f3
        .quad   0x013ef4e706be87d8, 0x0f4a19530d19047b, 0x06ca9657045fa8b8, 0x05e530710f517a97
        .quad   0x00f3a09702272f9e, 0x0e323be00c58dd23, 0x061bde6601f11b8d, 0x0dce21f508d9cf7b
        .quad   0x0daf90110d8945df, 0x06f99f9d0a5707ec, 0x0ba651800e9e267a, 0x0e20861d0fda5d65
        .quad   0x09f2e3000a844efc, 0x032c532f04cacce4, 0x03b664540a67ca5a, 0x04611c2d0b0b322c
        .quad   0x05af453402a8fd1b, 0x0d09d1aa06e09a1d, 0x0ccf10fd02bd679b, 0x08e89b4505fbd68a
        .quad   0x0e13d9f80418c82b, 0x03a2f8a00674bbcb, 0x0a876fba0469e1d8, 0x0c0901a408778b0d
        .quad   0x00ebbc420541c4d1, 0x02db54df009aaa31, 0x086735f3064efef8, 0x03094c5a0e49a0eb
        .quad   0x021941f40301ccd9, 0x0df7c2b809d6141b, 0x0d69292b0cb5505f, 0x0d753a650942cae8
        .quad   0x0cfc09460bbcf19a, 0x0f8014a705260cbb, 0x00addb130c4f7606, 0x07a96555047bafd8
        .quad   0x0ba90fe601b0b87d, 0x008767b10e485045, 0x06d000b7041ee802, 0x069fed0a05d8fc60
        .quad   0x0f53a53e02a31536, 0x0964fb7c01e06c3c, 0x053d0b3701e0020a, 0x0e981b060a26e3fa
        .quad   0x015555490411a656, 0x030bd340058cb428, 0x026c5b890963ab51, 0x07ffa8bd021d0529
        .quad   0x074c4c3f0d88ac1c, 0x0b0ad4ec07b62c3e, 0x0072967d0cbbe1ac, 0x012ff3da034cfbf8
        .quad   0x08babd2b030d2bbe, 0x0e03faab045e700d, 0x032ffb0407955451, 0x010957b800b9686b
        .quad   0x01ff42440dd7caec, 0x07c2329e01d0915b, 0x0d8a6fb9098237a0, 0x017f2e6609287ff1
        .quad   0x0d742c990219d756, 0x0b7b9ca3045ab667, 0x0518c2f20c7a9743, 0x09e9a6e30d035cef
        .quad   0x0038baf20c493e91, 0x06f078cf0bc705e2, 0x02b96bc804a87dea, 0x0704431d0a0d2fda
        .quad   0x0ca66b2c081590f7, 0x05fd37550fd39b18, 0x0f746b0f042528c4, 0x0ce5a3cb0c7a25f7
        .quad   0x0a5e30cd0ca0f6ee, 0x070bbeca0571b050, 0x09020e2a09b800b2, 0x0973ac3d06be8c92
        .quad   0x03635b0303c25d49, 0x003373730c14deda, 0x0c2dcb5e0df1055a, 0x039e16a503a236f2
        .quad   0x00669b2a0f29da39, 0x09eed6ae006ed595, 0x0ba9fcb10bf64b50, 0x0c9aa5f200650c44
        .quad   0x03c9596802d59a9a, 0x05c7651008bff363, 0x0ea5cd8603986a9b, 0x0c55e8ec09fb476c
        .quad   0x07e0a9060628804f, 0x05f8a29e03eb42ac, 0x044fd06e0dd436b2, 0x05f58f73099a03f4
        .quad   0x074d260602bb1467, 0x06737930063c97dc, 0x07a0c6cf04e87618, 0x058c78940e3291b8
        .quad   0x03f5270401b5af1a, 0x0b3a660f035943c5, 0x0f3ccc17011b4b61, 0x05eebb5e0d828c4a
        .quad   0x000696d900a874be, 0x06a929f20ad0a7d9, 0x0a1c305e0a28b9c2, 0x0829e6110f090ec0
        .quad   0x042952dc0cdc3134, 0x0037f2ca0feda14e, 0x0a109fd80a554d5d, 0x0b9a8c000d36ab8b
        .quad   0x014bdf180dc6f2ab, 0x041bef080ab7f1b5, 0x0961a5ef0d4378af, 0x09b3ea4107b9ab70
        .quad   0x0beeb99d0f175362, 0x0c00c5ef02787f80, 0x09c44de10bb85ccf, 0x07cfe62d0d7e13af
        .quad   0x0fb245c50c20c6c3, 0x0de02f7201dd0fe3, 0x0d85880703fc167b, 0x03be0bf40789cd03
        .quad   0x0f50a2b50b89f064, 0x060ef838073bf672, 0x0cc4f6ac0983fa48, 0x086b452409b25845
        .quad   0x02e1ec5c0b3a7664, 0x08d2e40f0b0a5442, 0x026b898d0b2c608d, 0x008121c10d9ff573
        .quad   0x00a0525c0a51629a, 0x01c9e40a00c01233, 0x00122ed70336cf1a, 0x07a399cb075d4822
        .quad   0x0a849a3f0a20ba74, 0x03471d810cb612fe, 0x0c5afcf802bc2caa, 0x02bb81d101d31f11
        .quad   0x0f1a18230af74557, 0x0f38b9a9005b1bc7, 0x0d11f4010d6b9c23, 0x043cd2230fc8f982
        .quad   0x0dcb5e89001b4530, 0x0f011e5c002602dd, 0x0cf7d1b80b47258a, 0x08069b1f045ad408
        .quad   0x06d7675907c361a5, 0x09588c9a01b33680, 0x03b322800ef4db48, 0x0ddaf0f00f99c147
        .quad   0x07e8c6b6049d5887, 0x03691598046f07e8, 0x0123876a0102de89, 0x0981f47c02c63153
        .quad   0x0c775cc800a56607, 0x05ac914500e38506, 0x099e8b9c03308c86, 0x07358f4e09a9ed3c
        .quad   0x0580d17c0da93810, 0x0dc00787040aedc5, 0x02a2cc050e14bc2b, 0x0773cbf00c38d3f8
        .quad   0x0b7a2419027f031b, 0x0fd97d4708a1be2d, 0x030767ca02be355b, 0x0fda185509c27906
        .quad   0x0c55377604e51637, 0x0979516b0922fd65, 0x0f1c5bd70fa0f5b7, 0x094db84f06023121
        .quad   0x074d88910433e0ea, 0x0b3d766000a372fe, 0x0fb254200af42c48, 0x08156da60413bcda
        .quad   0x0189d1430b288b1a, 0x066d823406db412b, 0x077b7a130abd0324, 0x02013f2602a05162
        .quad   0x04b10284047456c3, 0x0ed80c5f01caa312, 0x02c5054900135daf, 0x0cce873f0568641c
        .quad   0x0a734fe70e7d472f, 0x04623bc208f586ff, 0x0ff3eb990d4914d6, 0x0cb3f940069dc926
        .quad   0x0991e06106946498, 0x09f2fda400d475be, 0x08b1fba6074b8a5e, 0x0082470404b2c9cf
        .quad   0x01b42d8003716d00, 0x04192fb80c19b3ee, 0x019fd593007e5bd0, 0x00b4c5e3058151bb
        .quad   0x0a2062aa0c83bad4, 0x0c8b66930ca61f0a, 0x03ba6cd30b61b974, 0x0745a2470caf3e58
        .quad   0x0eb689a508858e5a, 0x00feecf106eb6c6d, 0x0adaff970a523450, 0x05ae1cd400873c47
        .quad   0x0dbe72d00c734dbe, 0x05d2c0da0b07f60a, 0x068c1d7e03bdf202, 0x004e7c1b0cb1b966
        .quad   0x081f54d008bd78da, 0x0627c898004712c1, 0x004202390b1f900a, 0x0e5c738101360bc7
        .quad   0x0cf35bbc01785dbe, 0x0b076aa408b9de14, 0x01cfc49d00775362, 0x035a0a4c01a1f93d
        .quad   0x06ec822d03c92876, 0x029b56c80d6592f1, 0x0a7642450f3310cf, 0x0b36a7970aa92e32
        .quad   0x0db90faf0b6cc58c, 0x095bb4a10618436d, 0x09ed0bd00036f0cb, 0x054588a60b187449
        .quad   0x079fbac703c82c61, 0x0aebc3da04d59f58, 0x0d9ae465063af0b2, 0x0b1af3b3013b38eb
        .quad   0x008b0b0501f460e5, 0x0dd65ab4063da3bd, 0x026e54a302a3f341, 0x0bd75b460052b661
        .quad   0x063ea2cd07964608, 0x0f99ea1802d6e2e7, 0x095ccc2e0cfae0a8, 0x0dac4335028e8b05
        .quad   0x083ac9bf0721a4e9, 0x031d0ab402c9d8ec, 0x0b4d8c6e08125360, 0x06fd69060c77128a
        .quad   0x0d7584dd064f474f, 0x0456e619012521a3, 0x0484d1810443540b, 0x09de8cb3037ba597
        .quad   0x069fcf0c08786600, 0x03ec2524022fd850, 0x071eba9609ffa475, 0x0ffb66230c36f04a
        .quad   0x043a740b07adb76d, 0x02a698e3004c94ff, 0x0de3249306b96d53, 0x002d0e1608bc1c81
        .quad   0x024e7de0095afbbe, 0x08259cc20085c379, 0x0e5c09c90d6038cb, 0x0e2b25df00cb306a
        .quad   0x0a539a820a082f74, 0x07db97ec071d3ada, 0x06b2fcf207f9acfa, 0x068e7fa10a1f8077
        .quad   0x08fbb66b055f4cda, 0x0d665461063a9d91, 0x05fd8cfe05fb11ca, 0x01c39cda0d132089
        .quad   0x0b79246408159453, 0x08a2d0f40d0b864d, 0x031e8b6a070d167a, 0x04580e3a00725943
        .quad   0x01b9033a017bab1b, 0x0e402d35085df85d, 0x05585a600a5cd8af, 0x0d1bca640176bff7
        .quad   0x04f050900cc3f7b4, 0x0ad5cdc00fbf3c50, 0x0bb5c2ba0f98872d, 0x064978d906535955
        .quad   0x03f0cb2107f890c7, 0x08de463200a7328b, 0x09896c130a7fc605, 0x0d5680060ec10939
        .quad   0x0c86737006eae184, 0x017910d00fe1ca24, 0x0d09ff2c04adfd9e, 0x011c179603c4fa73
        .quad   0x0849384107dc7a0c, 0x061e536905417b10, 0x0b7218f606d56b9c, 0x07af4ade06905279
        .quad   0x01e7411b06c1b134, 0x08e0f5c80bcfa2f7, 0x0975af7409f2f29a, 0x09378b780e3dce85
        .quad   0x090875310cd0331b, 0x0fc061f202b3b761, 0x0dd7cad3047d2bc2, 0x089aec3f01dbfb26
        .quad   0x08c88c1f0bbacb14, 0x0b591f980cc3f145, 0x0fae94cf021a791e, 0x041d98030e8e92c6
        .quad   0x0620752101b7a860, 0x076c17ff037d16c9, 0x0fcfc2ba08a5636b, 0x0b12a00c00640f26
        .quad   0x02cd400f0eb469aa, 0x0aa7f78f023ad13c, 0x0d9014e707da83b1, 0x01d5edf8095d2691
        .quad   0x072757930b487478, 0x0483251e0dc83460, 0x04d4bbe3003a52bd, 0x0e2742ba0398308d
        .quad   0x0ab5a2ce08c88301, 0x05209b1d00fc5802, 0x032d9e290b09cf4d, 0x0f1a136a0a71b8f5
        .quad   0x0dc7712d00368a1b, 0x0554e38f0983df5d, 0x0d6648c60bf64294, 0x07c7f7980cfd061b
        .quad   0x02d801ff0084855e, 0x0d3e584308a26bd3, 0x0e6abebf0ecc8f57, 0x042f62bc034a5176
        .quad   0x0705380f0b7ac9c6, 0x0c74dfa80d8cbb6c, 0x057e643100a423a1, 0x08386ddd06b79ab3
        .quad   0x0e1b3bd60af24f0e, 0x038b7a800c860696, 0x00b7969a08307b7a, 0x00afed480962de88
        .quad   0x08e43bc60f6df999, 0x0f857b810a4e1ccb, 0x071de7e40da393b3, 0x0f84339e0c84c840

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
