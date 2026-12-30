// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Modular inverse modulo p_521 =  2^521 - 1
// Input x[9]; output z[9]
//
// extern void bignum_inv_p521(uint64_t z[static 9],const uint64_t x[static 9]);
//
// Assuming the 9-digit input x is coprime to p_521, i.e. is not divisible
// by it, returns z < p_521 such that x * z == 1 (mod p_521). Note that
// x does not need to be reduced modulo p_521, but the output always is.
//
// Standard ARM ABI: X0 = z, X1 = x
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_inv_p521)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_inv_p521)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_inv_p521)
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_inv_p521_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_inv_p521_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_inv_p521_alt)

        .text
        .balign 4

#define res x20
#define i x21

#define NSPACE 144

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

S2N_BN_SYMBOL(bignum_inv_p521):
S2N_BN_SYMBOL(bignum_inv_p521_alt):
        CFI_START

        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x22)
        CFI_DEC_SP(NSPACE)

// Save the return pointer
        mov     res, x0

// Load the input x and reduce it modulo p, as g
        ldp     x2, x3, [x1, #0]
        ldp     x4, x5, [x1, #16]
        ldp     x6, x7, [x1, #32]
        ldp     x8, x9, [x1, #48]
        ldr     x10, [x1, #64]
        lsr     x11, x10, #9
        and     x10, x10, #0x1ff
        mov     x12, x11
        mov     x13, xzr
        adds    x2, x2, x12
        adcs    x3, x3, x13
        adcs    x4, x4, xzr
        adcs    x5, x5, xzr
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adc     x10, x10, xzr
        mov     x11, #0xffffffffffffffff
        subs    x11, x2, x11
        mov     x12, #0xffffffffffffffff
        sbcs    x12, x3, x12
        mov     x13, #0xffffffffffffffff
        sbcs    x13, x4, x13
        mov     x14, #0xffffffffffffffff
        sbcs    x14, x5, x14
        mov     x15, #0xffffffffffffffff
        sbcs    x15, x6, x15
        mov     x16, #0xffffffffffffffff
        sbcs    x16, x7, x16
        mov     x17, #0xffffffffffffffff
        sbcs    x17, x8, x17
        mov     x0, #0xffffffffffffffff
        sbcs    x0, x9, x0
        mov     x1, #0x1ff
        sbcs    x1, x10, x1
        csel    x2, x11, x2, cs
        csel    x3, x12, x3, cs
        csel    x4, x13, x4, cs
        csel    x5, x14, x5, cs
        csel    x6, x15, x6, cs
        csel    x7, x16, x7, cs
        csel    x8, x17, x8, cs
        csel    x9, x0, x9, cs
        csel    x10, x1, x10, cs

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
        ubfx    x0, x5, #18, #30
        orr     x0, x13, x0, lsl #32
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
        extr    x0, x9, x8, #36
        and     x0, x0, #0x3fffffff
        orr     x0, x13, x0, lsl #32
        str     x0, [sp, #112]
        ubfx    x0, x9, #2, #30
        orr     x0, x13, x0, lsl #32
        str     x0, [sp, #120]
        ubfx    x0, x9, #32, #30
        orr     x0, x13, x0, lsl #32
        str     x0, [sp, #128]
        mov     x12, #0x7ff
        extr    x0, x10, x9, #62
        and     x0, x0, #0x3fffffff
        orr     x0, x12, x0, lsl #32
        str     x0, [sp, #136]
        ldp     q0, q1, [sp, #0]
        ldp     q2, q3, [sp, #32]
        ldp     q4, q5, [sp, #64]
        ldp     q6, q7, [sp, #96]
        ldr     q16, [sp, #128]

// The limbs of u = 0 and v = 1
        mov     x0, #0x100000000
        fmov    d17, x0
        movi    v18.2d, #0
        movi    v19.2d, #0
        movi    v20.2d, #0
        movi    v21.2d, #0
        movi    v22.2d, #0
        movi    v23.2d, #0
        movi    v24.2d, #0
        movi    v25.2d, #0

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

// Batch 1 (1 steps)
        mov     x9, #0x1
        mul     w9, w3, w9
        sub     w22, w8, w9
        divstep()
        mov     i, #40

// Main loop: hand-over, then the next batch with the side work and
// the NEON update by the previous matrix

Lbignum_inv_p521_loop:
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
        fmov    d26, x16
        mov     v26.d[1], x17
        sxtw    x14, w14
        divstep()
        ldr     w16, [sp, #8]
        madd    x10, x14, x16, x10
        ldr     w16, [sp, #12]
        smull   v27.2d, v26.2s, v0.s[0]
        smlal2  v27.2d, v26.4s, v0.s[1]
        smull   v28.2d, v26.2s, v0.s[2]
        smlal2  v28.2d, v26.4s, v0.s[3]
        ssra    v28.2d, v27.2d, #30
        smull   v27.2d, v26.2s, v1.s[0]
        smlal2  v27.2d, v26.4s, v1.s[1]
        ssra    v27.2d, v28.2d, #30
        divstep()
        madd    x10, x8, x16, x10
        ldr     w16, [sp, #16]
        mul     x14, x14, x16
        uzp1    v0.4s, v28.4s, v27.4s
        shl     v0.4s, v0.4s, #2
        ushr    v0.4s, v0.4s, #2
        smull   v28.2d, v26.2s, v1.s[2]
        smlal2  v28.2d, v26.4s, v1.s[3]
        ssra    v28.2d, v27.2d, #30
        smull   v27.2d, v26.2s, v2.s[0]
        smlal2  v27.2d, v26.4s, v2.s[1]
        divstep()
        ldr     w16, [sp, #20]
        madd    x8, x8, x16, x14
        add     x8, x10, x8, lsl #30
        ssra    v27.2d, v28.2d, #30
        uzp1    v1.4s, v28.4s, v27.4s
        shl     v1.4s, v1.4s, #2
        ushr    v1.4s, v1.4s, #2
        smull   v28.2d, v26.2s, v2.s[2]
        smlal2  v28.2d, v26.4s, v2.s[3]
        ssra    v28.2d, v27.2d, #30
        smull   v27.2d, v26.2s, v3.s[0]
        divstep()
        lsr     x8, x8, #30
        sxtw    x10, w15
        ldr     w14, [sp, #8]
        smlal2  v27.2d, v26.4s, v3.s[1]
        ssra    v27.2d, v28.2d, #30
        uzp1    v2.4s, v28.4s, v27.4s
        shl     v2.4s, v2.4s, #2
        ushr    v2.4s, v2.4s, #2
        smull   v28.2d, v26.2s, v3.s[2]
        smlal2  v28.2d, v26.4s, v3.s[3]
        ssra    v28.2d, v27.2d, #30
        divstep()
        madd    x11, x10, x14, x11
        ldr     w14, [sp, #12]
        madd    x11, x9, x14, x11
        smull   v27.2d, v26.2s, v4.s[0]
        smlal2  v27.2d, v26.4s, v4.s[1]
        ssra    v27.2d, v28.2d, #30
        uzp1    v3.4s, v28.4s, v27.4s
        shl     v3.4s, v3.4s, #2
        ushr    v3.4s, v3.4s, #2
        smull   v28.2d, v26.2s, v4.s[2]
        smlal2  v28.2d, v26.4s, v4.s[3]
        divstep()
        ldr     w14, [sp, #16]
        mul     x10, x10, x14
        ldr     w14, [sp, #20]
        ssra    v28.2d, v27.2d, #30
        smull   v27.2d, v26.2s, v5.s[0]
        smlal2  v27.2d, v26.4s, v5.s[1]
        ssra    v27.2d, v28.2d, #30
        uzp1    v4.4s, v28.4s, v27.4s
        shl     v4.4s, v4.4s, #2
        ushr    v4.4s, v4.4s, #2
        smull   v28.2d, v26.2s, v5.s[2]
        divstep()
        madd    x9, x9, x14, x10
        add     x9, x11, x9, lsl #30
        lsr     x9, x9, #30
        smlal2  v28.2d, v26.4s, v5.s[3]
        ssra    v28.2d, v27.2d, #30
        smull   v27.2d, v26.2s, v6.s[0]
        smlal2  v27.2d, v26.4s, v6.s[1]
        ssra    v27.2d, v28.2d, #30
        uzp1    v5.4s, v28.4s, v27.4s
        shl     v5.4s, v5.4s, #2
        ushr    v5.4s, v5.4s, #2
        divstep()
        mul     w10, w13, w12
        mul     w10, w10, w8
        sub     w22, w9, w10
        smull   v28.2d, v26.2s, v6.s[2]
        smlal2  v28.2d, v26.4s, v6.s[3]
        ssra    v28.2d, v27.2d, #30
        smull   v27.2d, v26.2s, v7.s[0]
        smlal2  v27.2d, v26.4s, v7.s[1]
        ssra    v27.2d, v28.2d, #30
        uzp1    v6.4s, v28.4s, v27.4s
        shl     v6.4s, v6.4s, #2
        divstep()
        mov     w2, w12
        mov     w3, w13
        ushr    v6.4s, v6.4s, #2
        smull   v28.2d, v26.2s, v7.s[2]
        smlal2  v28.2d, v26.4s, v7.s[3]
        ssra    v28.2d, v27.2d, #30
        smull   v27.2d, v26.2s, v16.s[0]
        smlal2  v27.2d, v26.4s, v16.s[1]
        ssra    v27.2d, v28.2d, #30
        uzp1    v7.4s, v28.4s, v27.4s
        divstep()
        shl     v7.4s, v7.4s, #2
        ushr    v7.4s, v7.4s, #2
        smull   v28.2d, v26.2s, v16.s[2]
        smlal2  v28.2d, v26.4s, v16.s[3]
        ssra    v28.2d, v27.2d, #30
        sshr    v27.2d, v28.2d, #30
        shl     v29.2d, v27.2d, #30
        sub     v28.2d, v28.2d, v29.2d
        divstep()
        uzp1    v16.4s, v28.4s, v27.4s
        smull   v27.2d, v26.2s, v17.s[0]
        smlal2  v27.2d, v26.4s, v17.s[1]
        shl     v28.2d, v27.2d, #34
        ushr    v28.2d, v28.2d, #34
        sub     v27.2d, v27.2d, v28.2d
        smull   v29.2d, v26.2s, v17.s[2]
        smlal2  v29.2d, v26.4s, v17.s[3]
        ssra    v29.2d, v27.2d, #30
        divstep()
        smull   v27.2d, v26.2s, v18.s[0]
        smlal2  v27.2d, v26.4s, v18.s[1]
        ssra    v27.2d, v29.2d, #30
        uzp1    v17.4s, v29.4s, v27.4s
        shl     v17.4s, v17.4s, #2
        ushr    v17.4s, v17.4s, #2
        smull   v29.2d, v26.2s, v18.s[2]
        smlal2  v29.2d, v26.4s, v18.s[3]
        divstep()
        ssra    v29.2d, v27.2d, #30
        smull   v27.2d, v26.2s, v19.s[0]
        smlal2  v27.2d, v26.4s, v19.s[1]
        ssra    v27.2d, v29.2d, #30
        uzp1    v18.4s, v29.4s, v27.4s
        shl     v18.4s, v18.4s, #2
        ushr    v18.4s, v18.4s, #2
        smull   v29.2d, v26.2s, v19.s[2]
        divstep()
        smlal2  v29.2d, v26.4s, v19.s[3]
        ssra    v29.2d, v27.2d, #30
        smull   v27.2d, v26.2s, v20.s[0]
        smlal2  v27.2d, v26.4s, v20.s[1]
        ssra    v27.2d, v29.2d, #30
        uzp1    v19.4s, v29.4s, v27.4s
        shl     v19.4s, v19.4s, #2
        ushr    v19.4s, v19.4s, #2
        divstep()
        smull   v29.2d, v26.2s, v20.s[2]
        smlal2  v29.2d, v26.4s, v20.s[3]
        ssra    v29.2d, v27.2d, #30
        smull   v27.2d, v26.2s, v21.s[0]
        smlal2  v27.2d, v26.4s, v21.s[1]
        ssra    v27.2d, v29.2d, #30
        uzp1    v20.4s, v29.4s, v27.4s
        shl     v20.4s, v20.4s, #2
        divstep()
        ushr    v20.4s, v20.4s, #2
        smull   v29.2d, v26.2s, v21.s[2]
        smlal2  v29.2d, v26.4s, v21.s[3]
        ssra    v29.2d, v27.2d, #30
        smull   v27.2d, v26.2s, v22.s[0]
        smlal2  v27.2d, v26.4s, v22.s[1]
        ssra    v27.2d, v29.2d, #30
        uzp1    v21.4s, v29.4s, v27.4s
        divstep()
        shl     v21.4s, v21.4s, #2
        ushr    v21.4s, v21.4s, #2
        smull   v29.2d, v26.2s, v22.s[2]
        smlal2  v29.2d, v26.4s, v22.s[3]
        ssra    v29.2d, v27.2d, #30
        smull   v27.2d, v26.2s, v23.s[0]
        smlal2  v27.2d, v26.4s, v23.s[1]
        ssra    v27.2d, v29.2d, #30
        divstep()
        uzp1    v22.4s, v29.4s, v27.4s
        shl     v22.4s, v22.4s, #2
        ushr    v22.4s, v22.4s, #2
        smull   v29.2d, v26.2s, v23.s[2]
        smlal2  v29.2d, v26.4s, v23.s[3]
        ssra    v29.2d, v27.2d, #30
        smull   v27.2d, v26.2s, v24.s[0]
        smlal2  v27.2d, v26.4s, v24.s[1]
        divstep()
        ssra    v27.2d, v29.2d, #30
        uzp1    v23.4s, v29.4s, v27.4s
        shl     v23.4s, v23.4s, #2
        ushr    v23.4s, v23.4s, #2
        smull   v29.2d, v26.2s, v24.s[2]
        smlal2  v29.2d, v26.4s, v24.s[3]
        ssra    v29.2d, v27.2d, #30
        smull   v27.2d, v26.2s, v25.s[0]
        divstep()
        smlal2  v27.2d, v26.4s, v25.s[1]
        ssra    v27.2d, v29.2d, #30
        uzp1    v24.4s, v29.4s, v27.4s
        shl     v24.4s, v24.4s, #2
        ushr    v24.4s, v24.4s, #2
        smull   v29.2d, v26.2s, v25.s[2]
        smlal2  v29.2d, v26.4s, v25.s[3]
        shl     v28.2d, v28.2d, #11
        divstep()
        add     v29.2d, v29.2d, v28.2d
        ssra    v29.2d, v27.2d, #30
        sshr    v27.2d, v29.2d, #30
        shl     v28.2d, v27.2d, #30
        sub     v28.2d, v29.2d, v28.2d
        uzp1    v25.4s, v28.4s, v27.4s
        str     q0, [sp, #0]
        str     q1, [sp, #16]
        divstep()
        subs    i, i, #1
        bne     Lbignum_inv_p521_loop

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
        fmov    d26, x9
        mov     v26.d[1], x8
        smull   v27.2d, v26.2s, v17.s[0]
        smlal2  v27.2d, v26.4s, v17.s[1]
        shl     v28.2d, v27.2d, #34
        ushr    v28.2d, v28.2d, #34
        sub     v27.2d, v27.2d, v28.2d
        smull   v29.2d, v26.2s, v17.s[2]
        smlal2  v29.2d, v26.4s, v17.s[3]
        ssra    v29.2d, v27.2d, #30
        smull   v27.2d, v26.2s, v18.s[0]
        smlal2  v27.2d, v26.4s, v18.s[1]
        ssra    v27.2d, v29.2d, #30
        uzp1    v17.4s, v29.4s, v27.4s
        shl     v17.4s, v17.4s, #2
        ushr    v17.4s, v17.4s, #2
        smull   v29.2d, v26.2s, v18.s[2]
        smlal2  v29.2d, v26.4s, v18.s[3]
        ssra    v29.2d, v27.2d, #30
        smull   v27.2d, v26.2s, v19.s[0]
        smlal2  v27.2d, v26.4s, v19.s[1]
        ssra    v27.2d, v29.2d, #30
        uzp1    v18.4s, v29.4s, v27.4s
        shl     v18.4s, v18.4s, #2
        ushr    v18.4s, v18.4s, #2
        smull   v29.2d, v26.2s, v19.s[2]
        smlal2  v29.2d, v26.4s, v19.s[3]
        ssra    v29.2d, v27.2d, #30
        smull   v27.2d, v26.2s, v20.s[0]
        smlal2  v27.2d, v26.4s, v20.s[1]
        ssra    v27.2d, v29.2d, #30
        uzp1    v19.4s, v29.4s, v27.4s
        shl     v19.4s, v19.4s, #2
        ushr    v19.4s, v19.4s, #2
        smull   v29.2d, v26.2s, v20.s[2]
        smlal2  v29.2d, v26.4s, v20.s[3]
        ssra    v29.2d, v27.2d, #30
        smull   v27.2d, v26.2s, v21.s[0]
        smlal2  v27.2d, v26.4s, v21.s[1]
        ssra    v27.2d, v29.2d, #30
        uzp1    v20.4s, v29.4s, v27.4s
        shl     v20.4s, v20.4s, #2
        ushr    v20.4s, v20.4s, #2
        smull   v29.2d, v26.2s, v21.s[2]
        smlal2  v29.2d, v26.4s, v21.s[3]
        ssra    v29.2d, v27.2d, #30
        smull   v27.2d, v26.2s, v22.s[0]
        smlal2  v27.2d, v26.4s, v22.s[1]
        ssra    v27.2d, v29.2d, #30
        uzp1    v21.4s, v29.4s, v27.4s
        shl     v21.4s, v21.4s, #2
        ushr    v21.4s, v21.4s, #2
        smull   v29.2d, v26.2s, v22.s[2]
        smlal2  v29.2d, v26.4s, v22.s[3]
        ssra    v29.2d, v27.2d, #30
        smull   v27.2d, v26.2s, v23.s[0]
        smlal2  v27.2d, v26.4s, v23.s[1]
        ssra    v27.2d, v29.2d, #30
        uzp1    v22.4s, v29.4s, v27.4s
        shl     v22.4s, v22.4s, #2
        ushr    v22.4s, v22.4s, #2
        smull   v29.2d, v26.2s, v23.s[2]
        smlal2  v29.2d, v26.4s, v23.s[3]
        ssra    v29.2d, v27.2d, #30
        smull   v27.2d, v26.2s, v24.s[0]
        smlal2  v27.2d, v26.4s, v24.s[1]
        ssra    v27.2d, v29.2d, #30
        uzp1    v23.4s, v29.4s, v27.4s
        shl     v23.4s, v23.4s, #2
        ushr    v23.4s, v23.4s, #2
        smull   v29.2d, v26.2s, v24.s[2]
        smlal2  v29.2d, v26.4s, v24.s[3]
        ssra    v29.2d, v27.2d, #30
        smull   v27.2d, v26.2s, v25.s[0]
        smlal2  v27.2d, v26.4s, v25.s[1]
        ssra    v27.2d, v29.2d, #30
        uzp1    v24.4s, v29.4s, v27.4s
        shl     v24.4s, v24.4s, #2
        ushr    v24.4s, v24.4s, #2
        smull   v29.2d, v26.2s, v25.s[2]
        smlal2  v29.2d, v26.4s, v25.s[3]
        shl     v28.2d, v28.2d, #11
        add     v29.2d, v29.2d, v28.2d
        ssra    v29.2d, v27.2d, #30
        sshr    v27.2d, v29.2d, #30
        shl     v28.2d, v27.2d, #30
        sub     v28.2d, v29.2d, v28.2d
        uzp1    v25.4s, v28.4s, v27.4s
        stp     q17, q18, [sp, #0]
        stp     q19, q20, [sp, #32]
        stp     q21, q22, [sp, #64]
        stp     q23, q24, [sp, #96]
        str     q25, [sp, #128]

// u as 9 words from its limbs (the top one signed)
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
        orr     x9, x9, x0, lsl #2
        ldr     w0, [sp, #128]
        orr     x9, x9, x0, lsl #32
        ldr     w0, [sp, #136]
        sxtw    x0, w0
        orr     x9, x9, x0, lsl #62
        asr     x10, x0, #2

// Add 2^6 p to make it positive, then reduce modulo p
        mov     x12, #0xffffffffffffffc0
        adds    x2, x2, x12
        mov     x12, #0xffffffffffffffff
        adcs    x3, x3, x12
        mov     x12, #0xffffffffffffffff
        adcs    x4, x4, x12
        mov     x12, #0xffffffffffffffff
        adcs    x5, x5, x12
        mov     x12, #0xffffffffffffffff
        adcs    x6, x6, x12
        mov     x12, #0xffffffffffffffff
        adcs    x7, x7, x12
        mov     x12, #0xffffffffffffffff
        adcs    x8, x8, x12
        mov     x12, #0xffffffffffffffff
        adcs    x9, x9, x12
        mov     x12, #0x7fff
        adc     x10, x10, x12
        lsr     x12, x10, #9
        and     x10, x10, #0x1ff
        mov     x13, x12
        mov     x14, xzr
        adds    x2, x2, x13
        adcs    x3, x3, x14
        adcs    x4, x4, xzr
        adcs    x5, x5, xzr
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adc     x10, x10, xzr
        mov     x12, #0xffffffffffffffff
        subs    x12, x2, x12
        mov     x13, #0xffffffffffffffff
        sbcs    x13, x3, x13
        mov     x14, #0xffffffffffffffff
        sbcs    x14, x4, x14
        mov     x15, #0xffffffffffffffff
        sbcs    x15, x5, x15
        mov     x16, #0xffffffffffffffff
        sbcs    x16, x6, x16
        mov     x17, #0xffffffffffffffff
        sbcs    x17, x7, x17
        mov     x0, #0xffffffffffffffff
        sbcs    x0, x8, x0
        mov     x1, #0xffffffffffffffff
        sbcs    x1, x9, x1
        mov     x11, #0x1ff
        sbcs    x11, x10, x11
        csel    x2, x12, x2, cs
        csel    x3, x13, x3, cs
        csel    x4, x14, x4, cs
        csel    x5, x15, x5, cs
        csel    x6, x16, x6, cs
        csel    x7, x17, x7, cs
        csel    x8, x0, x8, cs
        csel    x9, x1, x9, cs
        csel    x10, x11, x10, cs

// Store the result
        stp     x2, x3, [res, #0]
        stp     x4, x5, [res, #16]
        stp     x6, x7, [res, #32]
        stp     x8, x9, [res, #48]
        str     x10, [res, #64]

        CFI_INC_SP(NSPACE)
        CFI_POP2(x21,x22)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_inv_p521)
S2N_BN_SIZE_DIRECTIVE(bignum_inv_p521_alt)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
