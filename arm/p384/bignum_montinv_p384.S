// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Montgomery inverse modulo p_384 = 2^384 - 2^128 - 2^96 + 2^32 - 1
// Input x[6]; output z[6]
//
// extern void bignum_montinv_p384(uint64_t z[static 6],
//                                 const uint64_t x[static 6]);
//
// If the 6-digit input x is coprime to p_384, i.e. is not divisible
// by it, returns z < p_384 such that x * z == 2^768 (mod p_384). This
// is effectively "Montgomery inverse" because if we consider x and z as
// Montgomery forms of X and Z, i.e. x == 2^384 * X and z == 2^384 * Z
// (both mod p_384) then X * Z == 1 (mod p_384). That is, this function
// gives the analog of the modular inverse bignum_inv_p384 but with both
// input and output in the Montgomery domain. Note that x does not need
// to be reduced modulo p_384, but the output always is. If the input
// is divisible (i.e. is 0 or p_384), then there can be no solution to
// the congruence x * z == 2^768 (mod p_384), and z = 0 is returned.
//
// Standard ARM ABI: X0 = z, X1 = x
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_montinv_p384)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_montinv_p384)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_montinv_p384)
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_montinv_p384_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_montinv_p384_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_montinv_p384_alt)

        .text
        .balign 4

// This uses batches of 59 half-delta divsteps (15 batches for the 885
// divsteps needed for 384-bit inputs), with the arithmetic on f, g, u and v
// done in NEON in radix 2^30, overlapped with the next batch. The
// vector registers hold FG_r = (f_2r,g_2r,f_2r+1,g_2r+1) for r < 7 in
// v0-v6 and UV_r likewise in v7,v16-v21; each
// limb is in [0,2^30) except the top one, which is signed.

// Used for the return pointer, loop counter and d = 2 * delta (dreg)

#define res x20
#define i x21
#define dreg x22

// Stack layout: words 0 and 1 of f and g at sp and sp+16, then a buffer
// for limbs at sp+32 (NSPACE is more than this needs)

#define NSPACE 256

// A single half-delta divstep, with d = 2 * delta in x1 as (d-1)/2,
// f and g packed with matrix entries in x4 and x5 as in the divstep59
// of the other inverses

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

S2N_BN_SYMBOL(bignum_montinv_p384):
S2N_BN_SYMBOL(bignum_montinv_p384_alt):
        CFI_START

// Save registers and make room for temporaries

        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x22)
        CFI_PUSH2(x23,x24)
        CFI_DEC_SP(NSPACE)

// Save the return pointer
        mov     res, x0

// Load the input x and reduce it modulo p, as g
        ldp     x2, x3, [x1, #0]
        ldp     x4, x5, [x1, #16]
        ldp     x6, x7, [x1, #32]
        mov     x11, #0xffffffff
        subs    x11, x2, x11
        mov     x12, #0xffffffff00000000
        sbcs    x12, x3, x12
        mov     x13, #0xfffffffffffffffe
        sbcs    x13, x4, x13
        mov     x14, #0xffffffffffffffff
        sbcs    x14, x5, x14
        mov     x15, #0xffffffffffffffff
        sbcs    x15, x6, x15
        mov     x16, #0xffffffffffffffff
        sbcs    x16, x7, x16
        csel    x2, x11, x2, cs
        csel    x3, x12, x3, cs
        csel    x4, x13, x4, cs
        csel    x5, x14, x5, cs
        csel    x6, x15, x6, cs
        csel    x7, x16, x7, cs

// Words 0 and 1 of f = p and g for the digit computations
        mov     x0, #0xffffffff
        stp     x0, x2, [sp, #0]
        mov     x0, #0xffffffff00000000
        stp     x0, x3, [sp, #16]

// The radix-2^30 limbs of f and g, paired as (f_i | g_i << 32)
        mov     x13, #0x3fffffff
        ubfx    x0, x2, #0, #30
        orr     x0, x13, x0, lsl #32
        str     x0, [sp, #32]
        mov     x12, #0x3
        ubfx    x0, x2, #30, #30
        orr     x0, x12, x0, lsl #32
        str     x0, [sp, #40]
        extr    x0, x3, x2, #60
        and     x0, x0, #0x3fffffff
        lsl     x0, x0, #32
        str     x0, [sp, #48]
        mov     x12, #0x3fffffc0
        ubfx    x0, x3, #26, #30
        orr     x0, x12, x0, lsl #32
        str     x0, [sp, #56]
        movz    x12, #0xfeff, lsl #0
        movk    x12, #0x3fff, lsl #16
        extr    x0, x4, x3, #56
        and     x0, x0, #0x3fffffff
        orr     x0, x12, x0, lsl #32
        str     x0, [sp, #64]
        ubfx    x0, x4, #22, #30
        orr     x0, x13, x0, lsl #32
        str     x0, [sp, #72]
        extr    x0, x5, x4, #52
        and     x0, x0, #0x3fffffff
        orr     x0, x13, x0, lsl #32
        str     x0, [sp, #80]
        ubfx    x0, x5, #18, #30
        orr     x0, x13, x0, lsl #32
        str     x0, [sp, #88]
        extr    x0, x6, x5, #48
        and     x0, x0, #0x3fffffff
        orr     x0, x13, x0, lsl #32
        str     x0, [sp, #96]
        ubfx    x0, x6, #14, #30
        orr     x0, x13, x0, lsl #32
        str     x0, [sp, #104]
        extr    x0, x7, x6, #44
        and     x0, x0, #0x3fffffff
        orr     x0, x13, x0, lsl #32
        str     x0, [sp, #112]
        ubfx    x0, x7, #10, #30
        orr     x0, x13, x0, lsl #32
        str     x0, [sp, #120]
        mov     x12, #0xffffff
        ubfx    x0, x7, #40, #24
        orr     x0, x12, x0, lsl #32
        str     x0, [sp, #128]
        str     xzr, [sp, #136]
        add     x0, sp, #32
        ldp     q0, q1, [x0, #0]
        ldp     q2, q3, [x0, #32]
        ldp     q4, q5, [x0, #64]
        ldr     q6, [x0, #96]

// The limbs of u = 0 and v = 2^768 mod p
        mov     x0, #0x100000000
        fmov    d7, x0
        mov     x0, #0x3ffffff800000000
        mov     v7.d[1], x0
        mov     x0, #0xf00000000
        fmov    d16, x0
        mov     x0, #0x8000000000
        mov     v16.d[1], x0
        mov     x0, xzr
        fmov    d17, x0
        mov     x0, #0x3ffff80000000000
        mov     v17.d[1], x0
        mov     x0, #0xfff00000000
        fmov    d18, x0
        mov     x0, #0x800000000000
        mov     v18.d[1], x0
        mov     x0, #0x1000000000000
        fmov    d19, x0
        movi    v20.2d, #0
        movi    v21.2d, #0

// Constants for the Montgomery multipliers: k0, k1 = (c^-1 mod 2^60)
// in radix 2^30 and the large coefficient of c
        movz    x0, #0x1, lsl #0
        movk    x0, #0x4, lsl #32
        fmov    d31, x0

// The first batch of divsteps, with d = 1, f = p and g
        mov     x1, #1
        mov     x3, x2
        mov     x2, #0xffffffff
        asr     x1, x1, #1
        mov     x17, #0x80000
        add     x17, x17, x17, lsl #21
        ubfx    x4, x2, #1, #19
        orr     x4, x4, #0xffffff0000000000
        and     x5, x3, #0xfffff
        orr     x5, x5, #0xc000000000000000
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
        add     x8, x4, #0x80, lsl #12
        sbfx    x8, x8, #20, #21
        add     x9, x4, x17
        asr     x9, x9, #41
        add     x10, x5, #0x100, lsl #12
        sbfx    x10, x10, #21, #21
        add     x11, x5, x17, lsl #1
        asr     x11, x11, #42
        mul     x6, x8, x2
        mul     x7, x9, x3
        mul     x2, x10, x2
        mul     x3, x11, x3
        add     x4, x6, x7
        add     x5, x2, x3
        asr     x2, x4, #20
        asr     x3, x5, #20
        ubfx    x4, x2, #1, #19
        orr     x4, x4, #0xffffff0000000000
        and     x5, x3, #0xfffff
        orr     x5, x5, #0xc000000000000000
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
        add     x12, x4, #0x80, lsl #12
        sbfx    x12, x12, #20, #21
        add     x13, x4, x17
        asr     x13, x13, #41
        add     x14, x5, #0x100, lsl #12
        sbfx    x14, x14, #21, #21
        add     x15, x5, x17, lsl #1
        asr     x15, x15, #42
        mul     x6, x12, x2
        mul     x7, x13, x3
        mul     x2, x14, x2
        mul     x3, x15, x3
        add     x4, x6, x7
        add     x5, x2, x3
        asr     x2, x4, #20
        asr     x3, x5, #20
        ubfx    x4, x2, #1, #19
        orr     x4, x4, #0xffffff0000000000
        and     x5, x3, #0xfffff
        orr     x5, x5, #0xc000000000000000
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
        mul     x2, x12, x8
        mul     x3, x12, x9
        mul     x6, x14, x8
        mul     x7, x14, x9
        madd    x8, x13, x10, x2
        madd    x9, x13, x11, x3
        madd    x16, x15, x10, x6
        madd    x17, x15, x11, x7
        divstep()
        divstep()
        divstep()
        divstep()
        divstep()
        divstep()
        divstep()
        divstep()
        divstep()
        add     x12, x4, #0x80, lsl #12
        sbfx    x12, x12, #21, #21
        mov     x15, #0x80000
        add     x15, x15, x15, lsl #21
        add     x13, x4, x15
        asr     x13, x13, #42
        add     x14, x5, #0x100, lsl #12
        sbfx    x14, x14, #22, #21
        add     x15, x5, x15, lsl #1
        asr     x15, x15, #43
        mneg    x2, x12, x8
        mneg    x3, x12, x9
        mneg    x4, x14, x8
        mneg    x5, x14, x9
        msub    x10, x13, x16, x2
        msub    x11, x13, x17, x3
        msub    x12, x15, x16, x4
        msub    x13, x15, x17, x5
        adc     x1, x1, x1
        mov     dreg, x1
        mov     i, #14

// Main loop: the update with the previous matrix in NEON and the next
// batch of divsteps; first the matrix into vector registers and the
// low words of the new f and g, the inputs of the batch

Lbignum_montinv_p384_loop:
        fmov    d22, x10
        mov     v22.d[1], x12
        fmov    d23, x11
        mov     v23.d[1], x13
        ldp     x6, x7, [sp, #0]
        ldp     x8, x9, [sp, #16]
        cmp     x10, xzr
        csetm   x14, mi
        cneg    x10, x10, mi
        cmp     x11, xzr
        csetm   x15, mi
        cneg    x11, x11, mi
        cmp     x12, xzr
        csetm   x16, mi
        cneg    x12, x12, mi
        cmp     x13, xzr
        csetm   x17, mi
        cneg    x13, x13, mi
        and     x4, x10, x14
        and     x0, x11, x15
        add     x4, x4, x0
        and     x5, x12, x16
        and     x0, x13, x17
        add     x5, x5, x0
        eor     x1, x6, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x4, x4, x0
        adc     x2, xzr, x1
        eor     x1, x7, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x4, x4, x0
        adc     x2, x2, x1
        eor     x1, x6, x16
        mul     x0, x1, x12
        umulh   x1, x1, x12
        adds    x5, x5, x0
        adc     x3, xzr, x1
        eor     x1, x7, x17
        mul     x0, x1, x13
        umulh   x1, x1, x13
        adds    x5, x5, x0
        adc     x3, x3, x1
        eor     x1, x8, x14
        mul     x0, x1, x10
        add     x2, x2, x0
        eor     x1, x9, x15
        mul     x0, x1, x11
        add     x2, x2, x0
        eor     x1, x8, x16
        mul     x0, x1, x12
        add     x3, x3, x0
        eor     x1, x9, x17
        mul     x0, x1, x13
        add     x3, x3, x0
        extr    x2, x2, x4, #59
        extr    x3, x3, x5, #59
        stp     x2, x3, [sp, #0]
        mov     x1, dreg
        asr     x1, x1, #1
        mov     x17, #0x80000
        add     x17, x17, x17, lsl #21
        ubfx    x4, x2, #1, #19
        orr     x4, x4, #0xffffff0000000000
        and     x5, x3, #0xfffff
        orr     x5, x5, #0xc000000000000000
        uzp1    v24.4s, v22.4s, v23.4s
        shl     v24.4s, v24.4s, #1
        shl     v24.4s, v24.4s, #2
        divstep()
        ushr    v24.4s, v24.4s, #2
        sshr    v22.2d, v22.2d, #29
        sshr    v23.2d, v23.2d, #29
        divstep()
        uzp1    v22.4s, v22.4s, v23.4s
        smull   v23.2d, v24.2s, v0.s[0]
        smlal2  v23.2d, v24.4s, v0.s[1]
        smull   v25.2d, v24.2s, v0.s[2]
        divstep()
        smlal2  v25.2d, v24.4s, v0.s[3]
        smlal   v25.2d, v22.2s, v0.s[0]
        smlal2  v25.2d, v22.4s, v0.s[1]
        divstep()
        ssra    v25.2d, v23.2d, #30
        smull   v23.2d, v24.2s, v1.s[0]
        smlal2  v23.2d, v24.4s, v1.s[1]
        divstep()
        smlal   v23.2d, v22.2s, v0.s[2]
        smlal2  v23.2d, v22.4s, v0.s[3]
        ssra    v23.2d, v25.2d, #30
        smull   v25.2d, v24.2s, v1.s[2]
        divstep()
        smlal2  v25.2d, v24.4s, v1.s[3]
        smlal   v25.2d, v22.2s, v1.s[0]
        smlal2  v25.2d, v22.4s, v1.s[1]
        divstep()
        ssra    v25.2d, v23.2d, #30
        uzp1    v0.4s, v23.4s, v25.4s
        shl     v0.4s, v0.4s, #2
        ushr    v0.4s, v0.4s, #2
        divstep()
        smull   v23.2d, v24.2s, v2.s[0]
        smlal2  v23.2d, v24.4s, v2.s[1]
        smlal   v23.2d, v22.2s, v1.s[2]
        divstep()
        smlal2  v23.2d, v22.4s, v1.s[3]
        ssra    v23.2d, v25.2d, #30
        smull   v25.2d, v24.2s, v2.s[2]
        smlal2  v25.2d, v24.4s, v2.s[3]
        divstep()
        smlal   v25.2d, v22.2s, v2.s[0]
        smlal2  v25.2d, v22.4s, v2.s[1]
        ssra    v25.2d, v23.2d, #30
        divstep()
        uzp1    v1.4s, v23.4s, v25.4s
        shl     v1.4s, v1.4s, #2
        ushr    v1.4s, v1.4s, #2
        divstep()
        smull   v26.2d, v24.2s, v3.s[0]
        smlal2  v26.2d, v24.4s, v3.s[1]
        smlal   v26.2d, v22.2s, v2.s[2]
        smlal2  v26.2d, v22.4s, v2.s[3]
        divstep()
        ssra    v26.2d, v25.2d, #30
        shl     v23.2d, v23.2d, #34
        ushr    v23.2d, v23.2d, #38
        divstep()
        sli     v23.2d, v25.2d, #26
        sli     v23.2d, v26.2d, #56
        str     q23, [sp, #16]
        smull   v23.2d, v24.2s, v3.s[2]
        divstep()
        smlal2  v23.2d, v24.4s, v3.s[3]
        smlal   v23.2d, v22.2s, v3.s[0]
        smlal2  v23.2d, v22.4s, v3.s[1]
        divstep()
        ssra    v23.2d, v26.2d, #30
        uzp1    v2.4s, v26.4s, v23.4s
        shl     v2.4s, v2.4s, #2
        ushr    v2.4s, v2.4s, #2
        divstep()
        smull   v25.2d, v24.2s, v4.s[0]
        smlal2  v25.2d, v24.4s, v4.s[1]
        smlal   v25.2d, v22.2s, v3.s[2]
        divstep()
        smlal2  v25.2d, v22.4s, v3.s[3]
        ssra    v25.2d, v23.2d, #30
        smull   v23.2d, v24.2s, v4.s[2]
        smlal2  v23.2d, v24.4s, v4.s[3]
        divstep()
        smlal   v23.2d, v22.2s, v4.s[0]
        smlal2  v23.2d, v22.4s, v4.s[1]
        ssra    v23.2d, v25.2d, #30
        divstep()
        uzp1    v3.4s, v25.4s, v23.4s
        shl     v3.4s, v3.4s, #2
        ushr    v3.4s, v3.4s, #2
        add     x8, x4, #0x80, lsl #12
        sbfx    x8, x8, #20, #21
        add     x9, x4, x17
        asr     x9, x9, #41
        add     x10, x5, #0x100, lsl #12
        sbfx    x10, x10, #21, #21
        add     x11, x5, x17, lsl #1
        asr     x11, x11, #42
        mul     x6, x8, x2
        mul     x7, x9, x3
        mul     x2, x10, x2
        mul     x3, x11, x3
        add     x4, x6, x7
        add     x5, x2, x3
        asr     x2, x4, #20
        asr     x3, x5, #20
        ubfx    x4, x2, #1, #19
        orr     x4, x4, #0xffffff0000000000
        and     x5, x3, #0xfffff
        orr     x5, x5, #0xc000000000000000
        smull   v25.2d, v24.2s, v5.s[0]
        smlal2  v25.2d, v24.4s, v5.s[1]
        smlal   v25.2d, v22.2s, v4.s[2]
        smlal2  v25.2d, v22.4s, v4.s[3]
        ssra    v25.2d, v23.2d, #30
        smull   v23.2d, v24.2s, v5.s[2]
        smlal2  v23.2d, v24.4s, v5.s[3]
        smlal   v23.2d, v22.2s, v5.s[0]
        divstep()
        smlal2  v23.2d, v22.4s, v5.s[1]
        ssra    v23.2d, v25.2d, #30
        uzp1    v4.4s, v25.4s, v23.4s
        divstep()
        shl     v4.4s, v4.4s, #2
        ushr    v4.4s, v4.4s, #2
        smull   v25.2d, v24.2s, v6.s[0]
        smlal2  v25.2d, v24.4s, v6.s[1]
        divstep()
        smlal   v25.2d, v22.2s, v5.s[2]
        smlal2  v25.2d, v22.4s, v5.s[3]
        ssra    v25.2d, v23.2d, #30
        divstep()
        smull   v23.2d, v24.2s, v6.s[2]
        smlal2  v23.2d, v24.4s, v6.s[3]
        smlal   v23.2d, v22.2s, v6.s[0]
        smlal2  v23.2d, v22.4s, v6.s[1]
        divstep()
        ssra    v23.2d, v25.2d, #30
        uzp1    v5.4s, v25.4s, v23.4s
        shl     v5.4s, v5.4s, #2
        divstep()
        ushr    v5.4s, v5.4s, #2
        smull   v25.2d, v22.2s, v6.s[2]
        smlal2  v25.2d, v22.4s, v6.s[3]
        ssra    v25.2d, v23.2d, #30
        divstep()
        sshr    v23.2d, v25.2d, #30
        shl     v26.2d, v23.2d, #30
        sub     v25.2d, v25.2d, v26.2d
        divstep()
        uzp1    v6.4s, v25.4s, v23.4s
        smull   v23.2d, v24.2s, v7.s[0]
        smlal2  v23.2d, v24.4s, v7.s[1]
        smull   v25.2d, v24.2s, v7.s[2]
        divstep()
        smlal2  v25.2d, v24.4s, v7.s[3]
        smlal   v25.2d, v22.2s, v7.s[0]
        smlal2  v25.2d, v22.4s, v7.s[1]
        divstep()
        shl     v26.2d, v23.2d, #34
        ushr    v26.2d, v26.2d, #34
        sshr    v27.2d, v23.2d, #30
        divstep()
        add     v27.2d, v25.2d, v27.2d
        shl     v27.2d, v27.2d, #34
        ushr    v27.2d, v27.2d, #34
        xtn     v26.2s, v26.2d
        divstep()
        xtn     v27.2s, v27.2d
        umull   v28.2d, v26.2s, v31.s[0]
        shl     v29.2d, v28.2d, #34
        divstep()
        ushr    v29.2d, v29.2d, #34
        umull   v26.2d, v26.2s, v31.s[1]
        usra    v26.2d, v28.2d, #30
        umull   v27.2d, v27.2s, v31.s[0]
        divstep()
        add     v26.2d, v26.2d, v27.2d
        shl     v26.2d, v26.2d, #34
        ushr    v26.2d, v26.2d, #34
        divstep()
        sub     v23.2d, v23.2d, v29.2d
        shl     v27.2d, v29.2d, #2
        add     v25.2d, v25.2d, v27.2d
        sub     v25.2d, v25.2d, v26.2d
        divstep()
        ssra    v25.2d, v23.2d, #30
        smull   v23.2d, v24.2s, v16.s[0]
        smlal2  v23.2d, v24.4s, v16.s[1]
        divstep()
        smlal   v23.2d, v22.2s, v7.s[2]
        smlal2  v23.2d, v22.4s, v7.s[3]
        shl     v27.2d, v26.2d, #2
        divstep()
        add     v23.2d, v23.2d, v27.2d
        ssra    v23.2d, v25.2d, #30
        smull   v25.2d, v24.2s, v16.s[2]
        smlal2  v25.2d, v24.4s, v16.s[3]
        divstep()
        smlal   v25.2d, v22.2s, v16.s[0]
        smlal2  v25.2d, v22.4s, v16.s[1]
        shl     v27.2d, v29.2d, #6
        divstep()
        sub     v25.2d, v25.2d, v27.2d
        ssra    v25.2d, v23.2d, #30
        uzp1    v7.4s, v23.4s, v25.4s
        shl     v7.4s, v7.4s, #2
        add     x12, x4, #0x80, lsl #12
        sbfx    x12, x12, #20, #21
        add     x13, x4, x17
        asr     x13, x13, #41
        add     x14, x5, #0x100, lsl #12
        sbfx    x14, x14, #21, #21
        add     x15, x5, x17, lsl #1
        asr     x15, x15, #42
        mul     x6, x12, x2
        mul     x7, x13, x3
        mul     x2, x14, x2
        mul     x3, x15, x3
        add     x4, x6, x7
        add     x5, x2, x3
        asr     x2, x4, #20
        asr     x3, x5, #20
        ubfx    x4, x2, #1, #19
        orr     x4, x4, #0xffffff0000000000
        and     x5, x3, #0xfffff
        orr     x5, x5, #0xc000000000000000
        ushr    v7.4s, v7.4s, #2
        smull   v23.2d, v24.2s, v17.s[0]
        smlal2  v23.2d, v24.4s, v17.s[1]
        smlal   v23.2d, v22.2s, v16.s[2]
        smlal2  v23.2d, v22.4s, v16.s[3]
        shl     v27.2d, v29.2d, #8
        sub     v23.2d, v23.2d, v27.2d
        divstep()
        shl     v27.2d, v26.2d, #6
        sub     v23.2d, v23.2d, v27.2d
        ssra    v23.2d, v25.2d, #30
        smull   v25.2d, v24.2s, v17.s[2]
        divstep()
        smlal2  v25.2d, v24.4s, v17.s[3]
        smlal   v25.2d, v22.2s, v17.s[0]
        smlal2  v25.2d, v22.4s, v17.s[1]
        divstep()
        shl     v27.2d, v26.2d, #8
        sub     v25.2d, v25.2d, v27.2d
        ssra    v25.2d, v23.2d, #30
        uzp1    v16.4s, v23.4s, v25.4s
        divstep()
        shl     v16.4s, v16.4s, #2
        ushr    v16.4s, v16.4s, #2
        smull   v23.2d, v24.2s, v18.s[0]
        divstep()
        smlal2  v23.2d, v24.4s, v18.s[1]
        smlal   v23.2d, v22.2s, v17.s[2]
        smlal2  v23.2d, v22.4s, v17.s[3]
        ssra    v23.2d, v25.2d, #30
        divstep()
        smull   v25.2d, v24.2s, v18.s[2]
        smlal2  v25.2d, v24.4s, v18.s[3]
        smlal   v25.2d, v22.2s, v18.s[0]
        divstep()
        smlal2  v25.2d, v22.4s, v18.s[1]
        ssra    v25.2d, v23.2d, #30
        uzp1    v17.4s, v23.4s, v25.4s
        divstep()
        shl     v17.4s, v17.4s, #2
        ushr    v17.4s, v17.4s, #2
        smull   v23.2d, v24.2s, v19.s[0]
        smlal2  v23.2d, v24.4s, v19.s[1]
        divstep()
        smlal   v23.2d, v22.2s, v18.s[2]
        smlal2  v23.2d, v22.4s, v18.s[3]
        ssra    v23.2d, v25.2d, #30
        divstep()
        smull   v25.2d, v24.2s, v19.s[2]
        smlal2  v25.2d, v24.4s, v19.s[3]
        smlal   v25.2d, v22.2s, v19.s[0]
        smlal2  v25.2d, v22.4s, v19.s[1]
        mul     x2, x12, x8
        mul     x3, x12, x9
        mul     x6, x14, x8
        mul     x7, x14, x9
        madd    x8, x13, x10, x2
        madd    x9, x13, x11, x3
        madd    x16, x15, x10, x6
        madd    x17, x15, x11, x7
        ssra    v25.2d, v23.2d, #30
        uzp1    v18.4s, v23.4s, v25.4s
        shl     v18.4s, v18.4s, #2
        divstep()
        ushr    v18.4s, v18.4s, #2
        smull   v23.2d, v24.2s, v20.s[0]
        smlal2  v23.2d, v24.4s, v20.s[1]
        divstep()
        smlal   v23.2d, v22.2s, v19.s[2]
        smlal2  v23.2d, v22.4s, v19.s[3]
        ssra    v23.2d, v25.2d, #30
        smull   v25.2d, v24.2s, v20.s[2]
        divstep()
        smlal2  v25.2d, v24.4s, v20.s[3]
        smlal   v25.2d, v22.2s, v20.s[0]
        smlal2  v25.2d, v22.4s, v20.s[1]
        divstep()
        ssra    v25.2d, v23.2d, #30
        uzp1    v19.4s, v23.4s, v25.4s
        shl     v19.4s, v19.4s, #2
        ushr    v19.4s, v19.4s, #2
        divstep()
        smull   v23.2d, v24.2s, v21.s[0]
        smlal2  v23.2d, v24.4s, v21.s[1]
        smlal   v23.2d, v22.2s, v20.s[2]
        divstep()
        smlal2  v23.2d, v22.4s, v20.s[3]
        shl     v27.2d, v29.2d, #24
        add     v23.2d, v23.2d, v27.2d
        divstep()
        ssra    v23.2d, v25.2d, #30
        smull   v25.2d, v24.2s, v21.s[2]
        smlal2  v25.2d, v24.4s, v21.s[3]
        smlal   v25.2d, v22.2s, v21.s[0]
        divstep()
        smlal2  v25.2d, v22.4s, v21.s[1]
        shl     v24.2d, v26.2d, #24
        add     v25.2d, v25.2d, v24.2d
        divstep()
        ssra    v25.2d, v23.2d, #30
        uzp1    v20.4s, v23.4s, v25.4s
        shl     v20.4s, v20.4s, #2
        ushr    v20.4s, v20.4s, #2
        add     x12, x4, #0x80, lsl #12
        sbfx    x12, x12, #21, #21
        mov     x15, #0x80000
        add     x15, x15, x15, lsl #21
        add     x13, x4, x15
        asr     x13, x13, #42
        add     x14, x5, #0x100, lsl #12
        sbfx    x14, x14, #22, #21
        add     x15, x5, x15, lsl #1
        asr     x15, x15, #43
        mneg    x2, x12, x8
        mneg    x3, x12, x9
        mneg    x4, x14, x8
        mneg    x5, x14, x9
        msub    x10, x13, x16, x2
        msub    x11, x13, x17, x3
        msub    x12, x15, x16, x4
        msub    x13, x15, x17, x5
        adc     x1, x1, x1
        smull   v23.2d, v22.2s, v21.s[2]
        smlal2  v23.2d, v22.4s, v21.s[3]
        ssra    v23.2d, v25.2d, #30
        sshr    v22.2d, v23.2d, #30
        shl     v24.2d, v22.2d, #30
        sub     v23.2d, v23.2d, v24.2d
        uzp1    v21.4s, v23.4s, v22.4s
        mov     dreg, x1
        subs    i, i, #1
        bne     Lbignum_montinv_p384_loop

// The sign of the final f = +-1 from the low words, and the
// first row of the last matrix negated accordingly
        ldp     x6, x7, [sp, #0]
        mul     x0, x6, x10
        madd    x1, x7, x11, x0
        asr     x0, x1, #63
        eor     x10, x10, x0
        sub     x10, x10, x0
        eor     x11, x11, x0
        sub     x11, x11, x0

// The last update of u and v (v is not needed)
        fmov    d22, x10
        mov     v22.d[1], x12
        fmov    d23, x11
        mov     v23.d[1], x13
        uzp1    v24.4s, v22.4s, v23.4s
        shl     v24.4s, v24.4s, #1
        shl     v24.4s, v24.4s, #2
        ushr    v24.4s, v24.4s, #2
        sshr    v22.2d, v22.2d, #29
        sshr    v23.2d, v23.2d, #29
        uzp1    v22.4s, v22.4s, v23.4s
        smull   v23.2d, v24.2s, v7.s[0]
        smlal2  v23.2d, v24.4s, v7.s[1]
        smull   v25.2d, v24.2s, v7.s[2]
        smlal2  v25.2d, v24.4s, v7.s[3]
        smlal   v25.2d, v22.2s, v7.s[0]
        smlal2  v25.2d, v22.4s, v7.s[1]
        shl     v26.2d, v23.2d, #34
        ushr    v26.2d, v26.2d, #34
        sshr    v27.2d, v23.2d, #30
        add     v27.2d, v25.2d, v27.2d
        shl     v27.2d, v27.2d, #34
        ushr    v27.2d, v27.2d, #34
        xtn     v26.2s, v26.2d
        xtn     v27.2s, v27.2d
        umull   v28.2d, v26.2s, v31.s[0]
        shl     v29.2d, v28.2d, #34
        ushr    v29.2d, v29.2d, #34
        umull   v26.2d, v26.2s, v31.s[1]
        usra    v26.2d, v28.2d, #30
        umull   v27.2d, v27.2s, v31.s[0]
        add     v26.2d, v26.2d, v27.2d
        shl     v26.2d, v26.2d, #34
        ushr    v26.2d, v26.2d, #34
        sub     v23.2d, v23.2d, v29.2d
        shl     v27.2d, v29.2d, #2
        add     v25.2d, v25.2d, v27.2d
        sub     v25.2d, v25.2d, v26.2d
        ssra    v25.2d, v23.2d, #30
        smull   v23.2d, v24.2s, v16.s[0]
        smlal2  v23.2d, v24.4s, v16.s[1]
        smlal   v23.2d, v22.2s, v7.s[2]
        smlal2  v23.2d, v22.4s, v7.s[3]
        shl     v27.2d, v26.2d, #2
        add     v23.2d, v23.2d, v27.2d
        ssra    v23.2d, v25.2d, #30
        smull   v25.2d, v24.2s, v16.s[2]
        smlal2  v25.2d, v24.4s, v16.s[3]
        smlal   v25.2d, v22.2s, v16.s[0]
        smlal2  v25.2d, v22.4s, v16.s[1]
        shl     v27.2d, v29.2d, #6
        sub     v25.2d, v25.2d, v27.2d
        ssra    v25.2d, v23.2d, #30
        uzp1    v7.4s, v23.4s, v25.4s
        shl     v7.4s, v7.4s, #2
        ushr    v7.4s, v7.4s, #2
        smull   v23.2d, v24.2s, v17.s[0]
        smlal2  v23.2d, v24.4s, v17.s[1]
        smlal   v23.2d, v22.2s, v16.s[2]
        smlal2  v23.2d, v22.4s, v16.s[3]
        shl     v27.2d, v29.2d, #8
        sub     v23.2d, v23.2d, v27.2d
        shl     v27.2d, v26.2d, #6
        sub     v23.2d, v23.2d, v27.2d
        ssra    v23.2d, v25.2d, #30
        smull   v25.2d, v24.2s, v17.s[2]
        smlal2  v25.2d, v24.4s, v17.s[3]
        smlal   v25.2d, v22.2s, v17.s[0]
        smlal2  v25.2d, v22.4s, v17.s[1]
        shl     v27.2d, v26.2d, #8
        sub     v25.2d, v25.2d, v27.2d
        ssra    v25.2d, v23.2d, #30
        uzp1    v16.4s, v23.4s, v25.4s
        shl     v16.4s, v16.4s, #2
        ushr    v16.4s, v16.4s, #2
        smull   v23.2d, v24.2s, v18.s[0]
        smlal2  v23.2d, v24.4s, v18.s[1]
        smlal   v23.2d, v22.2s, v17.s[2]
        smlal2  v23.2d, v22.4s, v17.s[3]
        ssra    v23.2d, v25.2d, #30
        smull   v25.2d, v24.2s, v18.s[2]
        smlal2  v25.2d, v24.4s, v18.s[3]
        smlal   v25.2d, v22.2s, v18.s[0]
        smlal2  v25.2d, v22.4s, v18.s[1]
        ssra    v25.2d, v23.2d, #30
        uzp1    v17.4s, v23.4s, v25.4s
        shl     v17.4s, v17.4s, #2
        ushr    v17.4s, v17.4s, #2
        smull   v23.2d, v24.2s, v19.s[0]
        smlal2  v23.2d, v24.4s, v19.s[1]
        smlal   v23.2d, v22.2s, v18.s[2]
        smlal2  v23.2d, v22.4s, v18.s[3]
        ssra    v23.2d, v25.2d, #30
        smull   v25.2d, v24.2s, v19.s[2]
        smlal2  v25.2d, v24.4s, v19.s[3]
        smlal   v25.2d, v22.2s, v19.s[0]
        smlal2  v25.2d, v22.4s, v19.s[1]
        ssra    v25.2d, v23.2d, #30
        uzp1    v18.4s, v23.4s, v25.4s
        shl     v18.4s, v18.4s, #2
        ushr    v18.4s, v18.4s, #2
        smull   v23.2d, v24.2s, v20.s[0]
        smlal2  v23.2d, v24.4s, v20.s[1]
        smlal   v23.2d, v22.2s, v19.s[2]
        smlal2  v23.2d, v22.4s, v19.s[3]
        ssra    v23.2d, v25.2d, #30
        smull   v25.2d, v24.2s, v20.s[2]
        smlal2  v25.2d, v24.4s, v20.s[3]
        smlal   v25.2d, v22.2s, v20.s[0]
        smlal2  v25.2d, v22.4s, v20.s[1]
        ssra    v25.2d, v23.2d, #30
        uzp1    v19.4s, v23.4s, v25.4s
        shl     v19.4s, v19.4s, #2
        ushr    v19.4s, v19.4s, #2
        smull   v23.2d, v24.2s, v21.s[0]
        smlal2  v23.2d, v24.4s, v21.s[1]
        smlal   v23.2d, v22.2s, v20.s[2]
        smlal2  v23.2d, v22.4s, v20.s[3]
        shl     v27.2d, v29.2d, #24
        add     v23.2d, v23.2d, v27.2d
        ssra    v23.2d, v25.2d, #30
        smull   v25.2d, v24.2s, v21.s[2]
        smlal2  v25.2d, v24.4s, v21.s[3]
        smlal   v25.2d, v22.2s, v21.s[0]
        smlal2  v25.2d, v22.4s, v21.s[1]
        shl     v24.2d, v26.2d, #24
        add     v25.2d, v25.2d, v24.2d
        ssra    v25.2d, v23.2d, #30
        uzp1    v20.4s, v23.4s, v25.4s
        shl     v20.4s, v20.4s, #2
        ushr    v20.4s, v20.4s, #2
        smull   v23.2d, v22.2s, v21.s[2]
        smlal2  v23.2d, v22.4s, v21.s[3]
        ssra    v23.2d, v25.2d, #30
        sshr    v22.2d, v23.2d, #30
        shl     v24.2d, v22.2d, #30
        sub     v23.2d, v23.2d, v24.2d
        uzp1    v21.4s, v23.4s, v22.4s
        add     x0, sp, #32
        stp     q7, q16, [x0, #0]
        stp     q17, q18, [x0, #32]
        stp     q19, q20, [x0, #64]
        str     q21, [x0, #96]

// u as 7 words from its limbs (the top one signed)
        ldr     w0, [sp, #32]
        lsl     x2, x0, #0
        ldr     w0, [sp, #40]
        orr     x2, x2, x0, lsl #30
        ldr     w0, [sp, #48]
        orr     x2, x2, x0, lsl #60
        ldr     w0, [sp, #48]
        lsr     x3, x0, #4
        ldr     w0, [sp, #56]
        orr     x3, x3, x0, lsl #26
        ldr     w0, [sp, #64]
        orr     x3, x3, x0, lsl #56
        ldr     w0, [sp, #64]
        lsr     x4, x0, #8
        ldr     w0, [sp, #72]
        orr     x4, x4, x0, lsl #22
        ldr     w0, [sp, #80]
        orr     x4, x4, x0, lsl #52
        ldr     w0, [sp, #80]
        lsr     x5, x0, #12
        ldr     w0, [sp, #88]
        orr     x5, x5, x0, lsl #18
        ldr     w0, [sp, #96]
        orr     x5, x5, x0, lsl #48
        ldr     w0, [sp, #96]
        lsr     x6, x0, #16
        ldr     w0, [sp, #104]
        orr     x6, x6, x0, lsl #14
        ldr     w0, [sp, #112]
        orr     x6, x6, x0, lsl #44
        ldr     w0, [sp, #112]
        lsr     x7, x0, #20
        ldr     w0, [sp, #120]
        orr     x7, x7, x0, lsl #10
        ldr     w0, [sp, #128]
        orr     x7, x7, x0, lsl #40
        ldr     w0, [sp, #128]
        lsr     x8, x0, #24
        ldr     w0, [sp, #136]
        sxtw    x0, w0
        asr     x1, x0, #63
        lsl     x12, x0, #6
        extr    x0, x1, x0, #58
        adds    x8, x8, x12

// Add 2^5 p to make it positive, then reduce modulo p
        mov     x12, #0x1fffffffe0
        adds    x2, x2, x12
        mov     x12, #0xffffffe000000000
        adcs    x3, x3, x12
        mov     x12, #0xffffffffffffffdf
        adcs    x4, x4, x12
        mov     x12, #0xffffffffffffffff
        adcs    x5, x5, x12
        mov     x12, #0xffffffffffffffff
        adcs    x6, x6, x12
        mov     x12, #0xffffffffffffffff
        adcs    x7, x7, x12
        mov     x12, #0x1f
        adc     x8, x8, x12
        mov     x12, x8
        mov     x8, xzr
        mov     x17, #0xffffffff00000001
        mul     x13, x12, x17
        umulh   x14, x12, x17
        mov     x17, #0xffffffff
        mul     x0, x12, x17
        umulh   x15, x12, x17
        adds    x14, x14, x0
        adc     x15, x15, xzr
        adds    x15, x15, x12
        cset    x16, cs
        adds    x2, x2, x13
        adcs    x3, x3, x14
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adc     x8, x8, xzr
        mov     x12, x8
        mov     x8, xzr
        mov     x17, #0xffffffff00000001
        mul     x13, x12, x17
        umulh   x14, x12, x17
        mov     x17, #0xffffffff
        mul     x0, x12, x17
        umulh   x15, x12, x17
        adds    x14, x14, x0
        adc     x15, x15, xzr
        adds    x15, x15, x12
        cset    x16, cs
        adds    x2, x2, x13
        adcs    x3, x3, x14
        adcs    x4, x4, x15
        adcs    x5, x5, x16
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adc     x8, x8, xzr
        mov     x12, #0xffffffff
        subs    x12, x2, x12
        mov     x13, #0xffffffff00000000
        sbcs    x13, x3, x13
        mov     x14, #0xfffffffffffffffe
        sbcs    x14, x4, x14
        mov     x15, #0xffffffffffffffff
        sbcs    x15, x5, x15
        mov     x16, #0xffffffffffffffff
        sbcs    x16, x6, x16
        mov     x17, #0xffffffffffffffff
        sbcs    x17, x7, x17
        csel    x2, x12, x2, cs
        csel    x3, x13, x3, cs
        csel    x4, x14, x4, cs
        csel    x5, x15, x5, cs
        csel    x6, x16, x6, cs
        csel    x7, x17, x7, cs

// Store the result
        stp     x2, x3, [res, #0]
        stp     x4, x5, [res, #16]
        stp     x6, x7, [res, #32]

// Restore stack and registers

        CFI_INC_SP(NSPACE)
        CFI_POP2(x23,x24)
        CFI_POP2(x21,x22)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_montinv_p384)
S2N_BN_SIZE_DIRECTIVE(bignum_montinv_p384_alt)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
