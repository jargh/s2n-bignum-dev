// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Montgomery inverse modulo p_256 = 2^256 - 2^224 + 2^192 + 2^96 - 1
// Input x[4]; output z[4]
//
// extern void bignum_montinv_p256(uint64_t z[static 4],
//                                 const uint64_t x[static 4]);
//
// If the 4-digit input x is coprime to p_256, i.e. is not divisible
// by it, returns z < p_256 such that x * z == 2^512 (mod p_256). This
// is effectively "Montgomery inverse" because if we consider x and z as
// Montgomery forms of X and Z, i.e. x == 2^256 * X and z == 2^256 * Z
// (both mod p_256) then X * Z == 1 (mod p_256). That is, this function
// gives the analog of the modular inverse bignum_inv_p256 but with both
// input and output in the Montgomery domain. Note that x does not need
// to be reduced modulo p_256, but the output always is. If the input
// is divisible (i.e. is 0 or p_256), then there can be no solution to
// the congruence x * z == 2^512 (mod p_256), and z = 0 is returned.
//
// Standard ARM ABI: X0 = z, X1 = x
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_montinv_p256)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_montinv_p256)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_montinv_p256)
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_montinv_p256_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_montinv_p256_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_montinv_p256_alt)

        .text
        .balign 4

#define res x20
#define i x21

#define NSPACE 80

#define divstep() \
        tst x5, #0x1 __LF \
        eor x6, x4, x1, asr #63 __LF \
        asr x0, x5, #1 __LF \
        csel x6, x6, xzr, ne __LF \
        add x7, x1, #0x1 __LF \
        ccmp x1, xzr, #0xa, ne __LF \
        sub x5, x0, x6 __LF \
        csneg x1, x7, x1, lt __LF \
        csel x4, x4, x0, lt

S2N_BN_SYMBOL(bignum_montinv_p256):
S2N_BN_SYMBOL(bignum_montinv_p256_alt):
        CFI_START

        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x22)
        CFI_DEC_SP(NSPACE)

// Save the return pointer
        mov     res, x0

// Load the input x and reduce it modulo p, as g
        ldp     x2, x3, [x1, #0]
        ldp     x4, x5, [x1, #16]
        mov     x11, #0xffffffffffffffff
        subs    x11, x2, x11
        mov     x12, #0xffffffff
        sbcs    x12, x3, x12
        sbcs    x13, x4, xzr
        mov     x14, #0xffffffff00000001
        sbcs    x14, x5, x14
        csel    x2, x11, x2, cs
        csel    x3, x12, x3, cs
        csel    x4, x13, x4, cs
        csel    x5, x14, x5, cs

// The radix-2^30 limbs of f and g, paired as (f_i | g_i << 32)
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
        mov     x12, #0x3f
        ubfx    x0, x3, #26, #30
        orr     x0, x12, x0, lsl #32
        str     x0, [sp, #24]
        extr    x0, x4, x3, #56
        and     x0, x0, #0x3fffffff
        lsl     x0, x0, #32
        str     x0, [sp, #32]
        ubfx    x0, x4, #22, #30
        lsl     x0, x0, #32
        str     x0, [sp, #40]
        mov     x12, #0x1000
        extr    x0, x5, x4, #52
        and     x0, x0, #0x3fffffff
        orr     x0, x12, x0, lsl #32
        str     x0, [sp, #48]
        mov     x12, #0x3fffc000
        ubfx    x0, x5, #18, #30
        orr     x0, x12, x0, lsl #32
        str     x0, [sp, #56]
        mov     x12, #0xffff
        ubfx    x0, x5, #48, #16
        orr     x0, x12, x0, lsl #32
        str     x0, [sp, #64]
        str     xzr, [sp, #72]
        ldp     q0, q1, [sp, #0]
        ldp     q2, q3, [sp, #32]
        ldr     q4, [sp, #64]

// The limbs of u = 0 and v = 2^512 mod p
        mov     x0, #0x300000000
        fmov    d5, x0
        mov     x0, #0x3ffffff000000000
        fmov    d6, x0
        movz    x0, #0xfeff, lsl #32
        movk    x0, #0x3fff, lsl #48
        mov     v6.d[1], x0
        movz    x0, #0xfeff, lsl #32
        movk    x0, #0x3fff, lsl #48
        fmov    d7, x0
        mov     x0, #0x3fffffff00000000
        mov     v7.d[1], x0
        movz    x0, #0xdfff, lsl #32
        movk    x0, #0x3fff, lsl #48
        fmov    d16, x0
        movz    x0, #0x3fff, lsl #32
        movk    x0, #0x1, lsl #48
        mov     v16.d[1], x0
        movi    v17.2d, #0

// The first batch: f = p, g = x, c = 0 (d = 1), the constants for
// the hand-over and side work: 2^30, 1/f0 mod 2^32 and g0
        and     x3, x2, #0x3fffffff
        lsr     x8, x2, #30
        mov     x19, #0x40000000
        movz    x2, #0xffff, lsl #0
        movk    x2, #0xbfff, lsl #16
        mov     x1, xzr
        mov     x4, #0x1fffffff
        orr     x5, x3, #0x4000000000000000

// Batch 1 (20 steps)
        mov     x9, #0x1
        mul     w9, w3, w9
        sub     w22, w8, w9
        divstep()
        divstep()
        divstep()
        divstep()
        divstep()
        divstep()
        divstep()
        divstep()
        divstep()
        divstep()
        divstep()
        divstep()
        divstep()
        divstep()
        divstep()
        divstep()
        divstep()
        divstep()
        divstep()
        divstep()
        mov     i, #19

// Main loop: hand-over, then the next batch with the side work and
// the NEON update by the previous matrix

Lbignum_montinv_p256_loop:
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
        divstep()
        and     w12, w12, #0x3fffffff
        orr     w12, w12, #1
        and     w13, w13, #0x3fffffff
        divstep()
        mov     w14, #1
        msub    w15, w12, w12, w14
        madd    w15, w12, w15, w12
        divstep()
        msub    w16, w12, w15, w14
        madd    w15, w15, w16, w15
        msub    w16, w12, w15, w14
        divstep()
        madd    w15, w15, w16, w15
        msub    w12, w12, w15, w14
        madd    w12, w15, w12, w15
        divstep()
        lsl     w14, w10, #30
        msub    w14, w8, w3, w14
        mul     w14, w14, w2
        divstep()
        lsl     w15, w11, #30
        msub    w15, w9, w3, w15
        mul     w15, w15, w2
        divstep()
        orr     x16, x14, x15, lsl #32
        mov     w17, w8
        orr     x17, x17, x9, lsl #32
        divstep()
        fmov    d18, x16
        mov     v18.d[1], x17
        sxtw    x14, w14
        divstep()
        ldr     w16, [sp, #8]
        madd    x10, x14, x16, x10
        ldr     w16, [sp, #12]
        smull   v19.2d, v18.2s, v0.s[0]
        smlal2  v19.2d, v18.4s, v0.s[1]
        smull   v20.2d, v18.2s, v0.s[2]
        smlal2  v20.2d, v18.4s, v0.s[3]
        ssra    v20.2d, v19.2d, #30
        divstep()
        madd    x10, x8, x16, x10
        ldr     w16, [sp, #16]
        mul     x14, x14, x16
        smull   v19.2d, v18.2s, v1.s[0]
        smlal2  v19.2d, v18.4s, v1.s[1]
        ssra    v19.2d, v20.2d, #30
        uzp1    v0.4s, v20.4s, v19.4s
        shl     v0.4s, v0.4s, #2
        divstep()
        ldr     w16, [sp, #20]
        madd    x8, x8, x16, x14
        add     x8, x10, x8, lsl #30
        ushr    v0.4s, v0.4s, #2
        smull   v20.2d, v18.2s, v1.s[2]
        smlal2  v20.2d, v18.4s, v1.s[3]
        ssra    v20.2d, v19.2d, #30
        smull   v19.2d, v18.2s, v2.s[0]
        divstep()
        lsr     x8, x8, #30
        sxtw    x10, w15
        ldr     w14, [sp, #8]
        smlal2  v19.2d, v18.4s, v2.s[1]
        ssra    v19.2d, v20.2d, #30
        uzp1    v1.4s, v20.4s, v19.4s
        shl     v1.4s, v1.4s, #2
        ushr    v1.4s, v1.4s, #2
        divstep()
        madd    x11, x10, x14, x11
        ldr     w14, [sp, #12]
        madd    x11, x9, x14, x11
        smull   v20.2d, v18.2s, v2.s[2]
        smlal2  v20.2d, v18.4s, v2.s[3]
        ssra    v20.2d, v19.2d, #30
        smull   v19.2d, v18.2s, v3.s[0]
        smlal2  v19.2d, v18.4s, v3.s[1]
        divstep()
        ldr     w14, [sp, #16]
        mul     x10, x10, x14
        ldr     w14, [sp, #20]
        ssra    v19.2d, v20.2d, #30
        uzp1    v2.4s, v20.4s, v19.4s
        shl     v2.4s, v2.4s, #2
        ushr    v2.4s, v2.4s, #2
        divstep()
        madd    x9, x9, x14, x10
        add     x9, x11, x9, lsl #30
        lsr     x9, x9, #30
        smull   v20.2d, v18.2s, v3.s[2]
        smlal2  v20.2d, v18.4s, v3.s[3]
        ssra    v20.2d, v19.2d, #30
        smull   v19.2d, v18.2s, v4.s[0]
        smlal2  v19.2d, v18.4s, v4.s[1]
        divstep()
        mul     w10, w13, w12
        mul     w10, w10, w8
        sub     w22, w9, w10
        ssra    v19.2d, v20.2d, #30
        uzp1    v3.4s, v20.4s, v19.4s
        shl     v3.4s, v3.4s, #2
        ushr    v3.4s, v3.4s, #2
        smull   v20.2d, v18.2s, v4.s[2]
        divstep()
        mov     w2, w12
        mov     w3, w13
        smlal2  v20.2d, v18.4s, v4.s[3]
        ssra    v20.2d, v19.2d, #30
        sshr    v19.2d, v20.2d, #30
        shl     v21.2d, v19.2d, #30
        sub     v20.2d, v20.2d, v21.2d
        divstep()
        uzp1    v4.4s, v20.4s, v19.4s
        smull   v19.2d, v18.2s, v5.s[0]
        smlal2  v19.2d, v18.4s, v5.s[1]
        shl     v20.2d, v19.2d, #34
        ushr    v20.2d, v20.2d, #34
        divstep()
        sub     v19.2d, v19.2d, v20.2d
        smull   v21.2d, v18.2s, v5.s[2]
        smlal2  v21.2d, v18.4s, v5.s[3]
        ssra    v21.2d, v19.2d, #30
        smull   v19.2d, v18.2s, v6.s[0]
        divstep()
        smlal2  v19.2d, v18.4s, v6.s[1]
        ssra    v19.2d, v21.2d, #30
        uzp1    v5.4s, v21.4s, v19.4s
        shl     v5.4s, v5.4s, #2
        ushr    v5.4s, v5.4s, #2
        divstep()
        smull   v21.2d, v18.2s, v6.s[2]
        smlal2  v21.2d, v18.4s, v6.s[3]
        shl     v22.2d, v20.2d, #6
        add     v21.2d, v21.2d, v22.2d
        ssra    v21.2d, v19.2d, #30
        divstep()
        smull   v19.2d, v18.2s, v7.s[0]
        smlal2  v19.2d, v18.4s, v7.s[1]
        ssra    v19.2d, v21.2d, #30
        uzp1    v6.4s, v21.4s, v19.4s
        shl     v6.4s, v6.4s, #2
        divstep()
        ushr    v6.4s, v6.4s, #2
        smull   v21.2d, v18.2s, v7.s[2]
        smlal2  v21.2d, v18.4s, v7.s[3]
        ssra    v21.2d, v19.2d, #30
        smull   v19.2d, v18.2s, v16.s[0]
        divstep()
        smlal2  v19.2d, v18.4s, v16.s[1]
        shl     v22.2d, v20.2d, #12
        add     v19.2d, v19.2d, v22.2d
        ssra    v19.2d, v21.2d, #30
        divstep()
        uzp1    v7.4s, v21.4s, v19.4s
        shl     v7.4s, v7.4s, #2
        ushr    v7.4s, v7.4s, #2
        smull   v21.2d, v18.2s, v16.s[2]
        smlal2  v21.2d, v18.4s, v16.s[3]
        divstep()
        shl     v22.2d, v20.2d, #14
        sub     v21.2d, v21.2d, v22.2d
        ssra    v21.2d, v19.2d, #30
        smull   v19.2d, v18.2s, v17.s[0]
        smlal2  v19.2d, v18.4s, v17.s[1]
        divstep()
        shl     v20.2d, v20.2d, #16
        add     v19.2d, v19.2d, v20.2d
        ssra    v19.2d, v21.2d, #30
        uzp1    v16.4s, v21.4s, v19.4s
        shl     v16.4s, v16.4s, #2
        divstep()
        ushr    v16.4s, v16.4s, #2
        smull   v20.2d, v18.2s, v17.s[2]
        smlal2  v20.2d, v18.4s, v17.s[3]
        ssra    v20.2d, v19.2d, #30
        sshr    v19.2d, v20.2d, #30
        divstep()
        shl     v21.2d, v19.2d, #30
        sub     v20.2d, v20.2d, v21.2d
        uzp1    v17.4s, v20.4s, v19.4s
        str     q0, [sp, #0]
        str     q1, [sp, #16]
        divstep()
        subs    i, i, #1
        bne     Lbignum_montinv_p256_loop

// The last matrix row, negated if the final f is -1, then the last
// update of u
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
        fmov    d18, x9
        mov     v18.d[1], x8
        smull   v19.2d, v18.2s, v5.s[0]
        smlal2  v19.2d, v18.4s, v5.s[1]
        shl     v20.2d, v19.2d, #34
        ushr    v20.2d, v20.2d, #34
        sub     v19.2d, v19.2d, v20.2d
        smull   v21.2d, v18.2s, v5.s[2]
        smlal2  v21.2d, v18.4s, v5.s[3]
        ssra    v21.2d, v19.2d, #30
        smull   v19.2d, v18.2s, v6.s[0]
        smlal2  v19.2d, v18.4s, v6.s[1]
        ssra    v19.2d, v21.2d, #30
        uzp1    v5.4s, v21.4s, v19.4s
        shl     v5.4s, v5.4s, #2
        ushr    v5.4s, v5.4s, #2
        smull   v21.2d, v18.2s, v6.s[2]
        smlal2  v21.2d, v18.4s, v6.s[3]
        shl     v22.2d, v20.2d, #6
        add     v21.2d, v21.2d, v22.2d
        ssra    v21.2d, v19.2d, #30
        smull   v19.2d, v18.2s, v7.s[0]
        smlal2  v19.2d, v18.4s, v7.s[1]
        ssra    v19.2d, v21.2d, #30
        uzp1    v6.4s, v21.4s, v19.4s
        shl     v6.4s, v6.4s, #2
        ushr    v6.4s, v6.4s, #2
        smull   v21.2d, v18.2s, v7.s[2]
        smlal2  v21.2d, v18.4s, v7.s[3]
        ssra    v21.2d, v19.2d, #30
        smull   v19.2d, v18.2s, v16.s[0]
        smlal2  v19.2d, v18.4s, v16.s[1]
        shl     v22.2d, v20.2d, #12
        add     v19.2d, v19.2d, v22.2d
        ssra    v19.2d, v21.2d, #30
        uzp1    v7.4s, v21.4s, v19.4s
        shl     v7.4s, v7.4s, #2
        ushr    v7.4s, v7.4s, #2
        smull   v21.2d, v18.2s, v16.s[2]
        smlal2  v21.2d, v18.4s, v16.s[3]
        shl     v22.2d, v20.2d, #14
        sub     v21.2d, v21.2d, v22.2d
        ssra    v21.2d, v19.2d, #30
        smull   v19.2d, v18.2s, v17.s[0]
        smlal2  v19.2d, v18.4s, v17.s[1]
        shl     v20.2d, v20.2d, #16
        add     v19.2d, v19.2d, v20.2d
        ssra    v19.2d, v21.2d, #30
        uzp1    v16.4s, v21.4s, v19.4s
        shl     v16.4s, v16.4s, #2
        ushr    v16.4s, v16.4s, #2
        smull   v20.2d, v18.2s, v17.s[2]
        smlal2  v20.2d, v18.4s, v17.s[3]
        ssra    v20.2d, v19.2d, #30
        sshr    v19.2d, v20.2d, #30
        shl     v21.2d, v19.2d, #30
        sub     v20.2d, v20.2d, v21.2d
        uzp1    v17.4s, v20.4s, v19.4s
        stp     q5, q6, [sp, #0]
        stp     q7, q16, [sp, #32]
        str     q17, [sp, #64]

// u as 5 words from its limbs (the top one signed)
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
        sxtw    x0, w0
        asr     x1, x0, #63
        lsl     x12, x0, #14
        extr    x0, x1, x0, #50
        adds    x6, x6, x12

// Add 2^5 p to make it positive, then reduce modulo p
        mov     x12, #0xffffffffffffffe0
        adds    x2, x2, x12
        mov     x12, #0x1fffffffff
        adcs    x3, x3, x12
        mov     x12, xzr
        adcs    x4, x4, x12
        movz    x12, #0x20, lsl #0
        movk    x12, #0xffe0, lsl #32
        movk    x12, #0xffff, lsl #48
        adcs    x5, x5, x12
        mov     x12, #0x1f
        adc     x6, x6, x12
        mov     x12, x6
        mov     x6, xzr
        mov     x13, x12
        mov     x14, xzr
        mov     x0, #0xffffffff00000000
        mul     x1, x12, x0
        umulh   x15, x12, x0
        adds    x14, x14, x1
        adc     x15, x15, xzr
        mov     x0, #0xffffffffffffffff
        mul     x1, x12, x0
        umulh   x16, x12, x0
        adds    x15, x15, x1
        adc     x16, x16, xzr
        mov     x0, #0xfffffffe
        mul     x1, x12, x0
        umulh   x17, x12, x0
        adds    x16, x16, x1
        adc     x17, x17, xzr
        adds    x2, x2, x13
        adcs    x3, x3, x14
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adc     x6, x6, x17
        mov     x12, x6
        mov     x6, xzr
        mov     x13, x12
        mov     x14, xzr
        mov     x0, #0xffffffff00000000
        mul     x1, x12, x0
        umulh   x15, x12, x0
        adds    x14, x14, x1
        adc     x15, x15, xzr
        mov     x0, #0xffffffffffffffff
        mul     x1, x12, x0
        umulh   x16, x12, x0
        adds    x15, x15, x1
        adc     x16, x16, xzr
        mov     x0, #0xfffffffe
        mul     x1, x12, x0
        umulh   x17, x12, x0
        adds    x16, x16, x1
        adc     x17, x17, xzr
        adds    x2, x2, x13
        adcs    x3, x3, x14
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adc     x6, x6, x17
        mov     x12, #0xffffffffffffffff
        subs    x12, x2, x12
        mov     x13, #0xffffffff
        sbcs    x13, x3, x13
        sbcs    x14, x4, xzr
        mov     x15, #0xffffffff00000001
        sbcs    x15, x5, x15
        csel    x2, x12, x2, cs
        csel    x3, x13, x3, cs
        csel    x4, x14, x4, cs
        csel    x5, x15, x5, cs

// Store the result
        stp     x2, x3, [res, #0]
        stp     x4, x5, [res, #16]

        CFI_INC_SP(NSPACE)
        CFI_POP2(x21,x22)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_montinv_p256)
S2N_BN_SIZE_DIRECTIVE(bignum_montinv_p256_alt)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
