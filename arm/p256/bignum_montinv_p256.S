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

// This uses batches of 59 half-delta divsteps (10 batches for the 590
// divsteps needed for 256-bit inputs), with the arithmetic on f, g, u and v
// done in NEON in radix 2^30, overlapped with the next batch. The
// vector registers hold FG_r = (f_2r,g_2r,f_2r+1,g_2r+1) for r < 5 in
// v0-v4 and UV_r likewise in v5-v7,v16,v17; each
// limb is in [0,2^30) except the top one, which is signed.

// Used for the return pointer, loop counter and d = 2 * delta (dreg)

#define res x20
#define i x21
#define dreg x22

// Stack layout: words 0 and 1 of f and g at sp and sp+16, then a buffer
// for limbs at sp+32 (NSPACE is more than this needs)

#define NSPACE 160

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

S2N_BN_SYMBOL(bignum_montinv_p256):
S2N_BN_SYMBOL(bignum_montinv_p256_alt):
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

// Words 0 and 1 of f = p and g for the digit computations
        mov     x0, #0xffffffffffffffff
        stp     x0, x2, [sp, #0]
        mov     x0, #0xffffffff
        stp     x0, x3, [sp, #16]

// The radix-2^30 limbs of f and g, paired as (f_i | g_i << 32)
        mov     x13, #0x3fffffff
        ubfx    x0, x2, #0, #30
        orr     x0, x13, x0, lsl #32
        str     x0, [sp, #32]
        ubfx    x0, x2, #30, #30
        orr     x0, x13, x0, lsl #32
        str     x0, [sp, #40]
        extr    x0, x3, x2, #60
        and     x0, x0, #0x3fffffff
        orr     x0, x13, x0, lsl #32
        str     x0, [sp, #48]
        mov     x12, #0x3f
        ubfx    x0, x3, #26, #30
        orr     x0, x12, x0, lsl #32
        str     x0, [sp, #56]
        extr    x0, x4, x3, #56
        and     x0, x0, #0x3fffffff
        lsl     x0, x0, #32
        str     x0, [sp, #64]
        ubfx    x0, x4, #22, #30
        lsl     x0, x0, #32
        str     x0, [sp, #72]
        mov     x12, #0x1000
        extr    x0, x5, x4, #52
        and     x0, x0, #0x3fffffff
        orr     x0, x12, x0, lsl #32
        str     x0, [sp, #80]
        mov     x12, #0x3fffc000
        ubfx    x0, x5, #18, #30
        orr     x0, x12, x0, lsl #32
        str     x0, [sp, #88]
        mov     x12, #0xffff
        ubfx    x0, x5, #48, #16
        orr     x0, x12, x0, lsl #32
        str     x0, [sp, #96]
        str     xzr, [sp, #104]
        add     x0, sp, #32
        ldp     q0, q1, [x0, #0]
        ldp     q2, q3, [x0, #32]
        ldr     q4, [x0, #64]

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

// The first batch of divsteps, with d = 1, f = p and g
        mov     x1, #1
        mov     x3, x2
        mov     x2, #0xffffffffffffffff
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
        mov     i, #9

// Main loop: the update with the previous matrix in NEON and the next
// batch of divsteps; first the matrix into vector registers and the
// low words of the new f and g, the inputs of the batch

Lbignum_montinv_p256_loop:
        fmov    d18, x10
        mov     v18.d[1], x12
        fmov    d19, x11
        mov     v19.d[1], x13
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
        uzp1    v20.4s, v18.4s, v19.4s
        shl     v20.4s, v20.4s, #1
        divstep()
        shl     v20.4s, v20.4s, #2
        ushr    v20.4s, v20.4s, #2
        divstep()
        sshr    v18.2d, v18.2d, #29
        sshr    v19.2d, v19.2d, #29
        uzp1    v18.4s, v18.4s, v19.4s
        divstep()
        smull   v19.2d, v20.2s, v0.s[0]
        smlal2  v19.2d, v20.4s, v0.s[1]
        divstep()
        smull   v21.2d, v20.2s, v0.s[2]
        smlal2  v21.2d, v20.4s, v0.s[3]
        smlal   v21.2d, v18.2s, v0.s[0]
        divstep()
        smlal2  v21.2d, v18.4s, v0.s[1]
        ssra    v21.2d, v19.2d, #30
        divstep()
        smull   v19.2d, v20.2s, v1.s[0]
        smlal2  v19.2d, v20.4s, v1.s[1]
        smlal   v19.2d, v18.2s, v0.s[2]
        divstep()
        smlal2  v19.2d, v18.4s, v0.s[3]
        ssra    v19.2d, v21.2d, #30
        divstep()
        smull   v21.2d, v20.2s, v1.s[2]
        smlal2  v21.2d, v20.4s, v1.s[3]
        smlal   v21.2d, v18.2s, v1.s[0]
        divstep()
        smlal2  v21.2d, v18.4s, v1.s[1]
        ssra    v21.2d, v19.2d, #30
        divstep()
        uzp1    v0.4s, v19.4s, v21.4s
        shl     v0.4s, v0.4s, #2
        ushr    v0.4s, v0.4s, #2
        divstep()
        smull   v19.2d, v20.2s, v2.s[0]
        smlal2  v19.2d, v20.4s, v2.s[1]
        divstep()
        smlal   v19.2d, v18.2s, v1.s[2]
        smlal2  v19.2d, v18.4s, v1.s[3]
        ssra    v19.2d, v21.2d, #30
        divstep()
        smull   v21.2d, v20.2s, v2.s[2]
        smlal2  v21.2d, v20.4s, v2.s[3]
        divstep()
        smlal   v21.2d, v18.2s, v2.s[0]
        smlal2  v21.2d, v18.4s, v2.s[1]
        ssra    v21.2d, v19.2d, #30
        divstep()
        uzp1    v1.4s, v19.4s, v21.4s
        shl     v1.4s, v1.4s, #2
        divstep()
        ushr    v1.4s, v1.4s, #2
        smull   v22.2d, v20.2s, v3.s[0]
        smlal2  v22.2d, v20.4s, v3.s[1]
        divstep()
        smlal   v22.2d, v18.2s, v2.s[2]
        smlal2  v22.2d, v18.4s, v2.s[3]
        divstep()
        ssra    v22.2d, v21.2d, #30
        shl     v19.2d, v19.2d, #34
        ushr    v19.2d, v19.2d, #38
        divstep()
        sli     v19.2d, v21.2d, #26
        sli     v19.2d, v22.2d, #56
        divstep()
        str     q19, [sp, #16]
        smull   v19.2d, v20.2s, v3.s[2]
        smlal2  v19.2d, v20.4s, v3.s[3]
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
        smlal   v19.2d, v18.2s, v3.s[0]
        smlal2  v19.2d, v18.4s, v3.s[1]
        ssra    v19.2d, v22.2d, #30
        uzp1    v2.4s, v22.4s, v19.4s
        shl     v2.4s, v2.4s, #2
        divstep()
        ushr    v2.4s, v2.4s, #2
        smull   v21.2d, v20.2s, v4.s[0]
        smlal2  v21.2d, v20.4s, v4.s[1]
        divstep()
        smlal   v21.2d, v18.2s, v3.s[2]
        smlal2  v21.2d, v18.4s, v3.s[3]
        divstep()
        ssra    v21.2d, v19.2d, #30
        smull   v19.2d, v20.2s, v4.s[2]
        smlal2  v19.2d, v20.4s, v4.s[3]
        divstep()
        smlal   v19.2d, v18.2s, v4.s[0]
        smlal2  v19.2d, v18.4s, v4.s[1]
        divstep()
        ssra    v19.2d, v21.2d, #30
        uzp1    v3.4s, v21.4s, v19.4s
        shl     v3.4s, v3.4s, #2
        divstep()
        ushr    v3.4s, v3.4s, #2
        smull   v21.2d, v18.2s, v4.s[2]
        divstep()
        smlal2  v21.2d, v18.4s, v4.s[3]
        ssra    v21.2d, v19.2d, #30
        sshr    v19.2d, v21.2d, #30
        divstep()
        shl     v22.2d, v19.2d, #30
        sub     v21.2d, v21.2d, v22.2d
        divstep()
        uzp1    v4.4s, v21.4s, v19.4s
        smull   v19.2d, v20.2s, v5.s[0]
        smlal2  v19.2d, v20.4s, v5.s[1]
        divstep()
        smull   v21.2d, v20.2s, v5.s[2]
        smlal2  v21.2d, v20.4s, v5.s[3]
        divstep()
        smlal   v21.2d, v18.2s, v5.s[0]
        smlal2  v21.2d, v18.4s, v5.s[1]
        shl     v22.2d, v19.2d, #34
        divstep()
        ushr    v22.2d, v22.2d, #34
        sshr    v23.2d, v19.2d, #30
        divstep()
        add     v23.2d, v21.2d, v23.2d
        shl     v23.2d, v23.2d, #34
        ushr    v23.2d, v23.2d, #34
        divstep()
        sub     v19.2d, v19.2d, v22.2d
        sub     v21.2d, v21.2d, v23.2d
        divstep()
        ssra    v21.2d, v19.2d, #30
        smull   v19.2d, v20.2s, v6.s[0]
        smlal2  v19.2d, v20.4s, v6.s[1]
        divstep()
        smlal   v19.2d, v18.2s, v5.s[2]
        smlal2  v19.2d, v18.4s, v5.s[3]
        divstep()
        ssra    v19.2d, v21.2d, #30
        smull   v21.2d, v20.2s, v6.s[2]
        smlal2  v21.2d, v20.4s, v6.s[3]
        divstep()
        smlal   v21.2d, v18.2s, v6.s[0]
        smlal2  v21.2d, v18.4s, v6.s[1]
        divstep()
        shl     v24.2d, v22.2d, #6
        add     v21.2d, v21.2d, v24.2d
        ssra    v21.2d, v19.2d, #30
        divstep()
        uzp1    v5.4s, v19.4s, v21.4s
        shl     v5.4s, v5.4s, #2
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
        ushr    v5.4s, v5.4s, #2
        smull   v19.2d, v20.2s, v7.s[0]
        smlal2  v19.2d, v20.4s, v7.s[1]
        smlal   v19.2d, v18.2s, v6.s[2]
        smlal2  v19.2d, v18.4s, v6.s[3]
        shl     v24.2d, v23.2d, #6
        divstep()
        add     v19.2d, v19.2d, v24.2d
        ssra    v19.2d, v21.2d, #30
        smull   v21.2d, v20.2s, v7.s[2]
        divstep()
        smlal2  v21.2d, v20.4s, v7.s[3]
        smlal   v21.2d, v18.2s, v7.s[0]
        divstep()
        smlal2  v21.2d, v18.4s, v7.s[1]
        ssra    v21.2d, v19.2d, #30
        uzp1    v6.4s, v19.4s, v21.4s
        divstep()
        shl     v6.4s, v6.4s, #2
        ushr    v6.4s, v6.4s, #2
        divstep()
        smull   v19.2d, v20.2s, v16.s[0]
        smlal2  v19.2d, v20.4s, v16.s[1]
        smlal   v19.2d, v18.2s, v7.s[2]
        divstep()
        smlal2  v19.2d, v18.4s, v7.s[3]
        shl     v24.2d, v22.2d, #12
        divstep()
        add     v19.2d, v19.2d, v24.2d
        ssra    v19.2d, v21.2d, #30
        smull   v21.2d, v20.2s, v16.s[2]
        divstep()
        smlal2  v21.2d, v20.4s, v16.s[3]
        smlal   v21.2d, v18.2s, v16.s[0]
        divstep()
        smlal2  v21.2d, v18.4s, v16.s[1]
        shl     v24.2d, v22.2d, #14
        sub     v21.2d, v21.2d, v24.2d
        divstep()
        shl     v24.2d, v23.2d, #12
        add     v21.2d, v21.2d, v24.2d
        mul     x2, x12, x8
        mul     x3, x12, x9
        mul     x6, x14, x8
        mul     x7, x14, x9
        madd    x8, x13, x10, x2
        madd    x9, x13, x11, x3
        madd    x16, x15, x10, x6
        madd    x17, x15, x11, x7
        ssra    v21.2d, v19.2d, #30
        uzp1    v7.4s, v19.4s, v21.4s
        divstep()
        shl     v7.4s, v7.4s, #2
        ushr    v7.4s, v7.4s, #2
        smull   v19.2d, v20.2s, v17.s[0]
        divstep()
        smlal2  v19.2d, v20.4s, v17.s[1]
        smlal   v19.2d, v18.2s, v16.s[2]
        divstep()
        smlal2  v19.2d, v18.4s, v16.s[3]
        shl     v22.2d, v22.2d, #16
        add     v19.2d, v19.2d, v22.2d
        divstep()
        shl     v22.2d, v23.2d, #14
        sub     v19.2d, v19.2d, v22.2d
        divstep()
        ssra    v19.2d, v21.2d, #30
        smull   v21.2d, v20.2s, v17.s[2]
        smlal2  v21.2d, v20.4s, v17.s[3]
        divstep()
        smlal   v21.2d, v18.2s, v17.s[0]
        smlal2  v21.2d, v18.4s, v17.s[1]
        divstep()
        shl     v20.2d, v23.2d, #16
        add     v21.2d, v21.2d, v20.2d
        ssra    v21.2d, v19.2d, #30
        divstep()
        uzp1    v16.4s, v19.4s, v21.4s
        shl     v16.4s, v16.4s, #2
        divstep()
        ushr    v16.4s, v16.4s, #2
        smull   v19.2d, v18.2s, v17.s[2]
        smlal2  v19.2d, v18.4s, v17.s[3]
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
        ssra    v19.2d, v21.2d, #30
        sshr    v18.2d, v19.2d, #30
        shl     v20.2d, v18.2d, #30
        sub     v19.2d, v19.2d, v20.2d
        uzp1    v17.4s, v19.4s, v18.4s
        mov     dreg, x1
        subs    i, i, #1
        bne     Lbignum_montinv_p256_loop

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
        fmov    d18, x10
        mov     v18.d[1], x12
        fmov    d19, x11
        mov     v19.d[1], x13
        uzp1    v20.4s, v18.4s, v19.4s
        shl     v20.4s, v20.4s, #1
        shl     v20.4s, v20.4s, #2
        ushr    v20.4s, v20.4s, #2
        sshr    v18.2d, v18.2d, #29
        sshr    v19.2d, v19.2d, #29
        uzp1    v18.4s, v18.4s, v19.4s
        smull   v19.2d, v20.2s, v5.s[0]
        smlal2  v19.2d, v20.4s, v5.s[1]
        smull   v21.2d, v20.2s, v5.s[2]
        smlal2  v21.2d, v20.4s, v5.s[3]
        smlal   v21.2d, v18.2s, v5.s[0]
        smlal2  v21.2d, v18.4s, v5.s[1]
        shl     v22.2d, v19.2d, #34
        ushr    v22.2d, v22.2d, #34
        sshr    v23.2d, v19.2d, #30
        add     v23.2d, v21.2d, v23.2d
        shl     v23.2d, v23.2d, #34
        ushr    v23.2d, v23.2d, #34
        sub     v19.2d, v19.2d, v22.2d
        sub     v21.2d, v21.2d, v23.2d
        ssra    v21.2d, v19.2d, #30
        smull   v19.2d, v20.2s, v6.s[0]
        smlal2  v19.2d, v20.4s, v6.s[1]
        smlal   v19.2d, v18.2s, v5.s[2]
        smlal2  v19.2d, v18.4s, v5.s[3]
        ssra    v19.2d, v21.2d, #30
        smull   v21.2d, v20.2s, v6.s[2]
        smlal2  v21.2d, v20.4s, v6.s[3]
        smlal   v21.2d, v18.2s, v6.s[0]
        smlal2  v21.2d, v18.4s, v6.s[1]
        shl     v24.2d, v22.2d, #6
        add     v21.2d, v21.2d, v24.2d
        ssra    v21.2d, v19.2d, #30
        uzp1    v5.4s, v19.4s, v21.4s
        shl     v5.4s, v5.4s, #2
        ushr    v5.4s, v5.4s, #2
        smull   v19.2d, v20.2s, v7.s[0]
        smlal2  v19.2d, v20.4s, v7.s[1]
        smlal   v19.2d, v18.2s, v6.s[2]
        smlal2  v19.2d, v18.4s, v6.s[3]
        shl     v24.2d, v23.2d, #6
        add     v19.2d, v19.2d, v24.2d
        ssra    v19.2d, v21.2d, #30
        smull   v21.2d, v20.2s, v7.s[2]
        smlal2  v21.2d, v20.4s, v7.s[3]
        smlal   v21.2d, v18.2s, v7.s[0]
        smlal2  v21.2d, v18.4s, v7.s[1]
        ssra    v21.2d, v19.2d, #30
        uzp1    v6.4s, v19.4s, v21.4s
        shl     v6.4s, v6.4s, #2
        ushr    v6.4s, v6.4s, #2
        smull   v19.2d, v20.2s, v16.s[0]
        smlal2  v19.2d, v20.4s, v16.s[1]
        smlal   v19.2d, v18.2s, v7.s[2]
        smlal2  v19.2d, v18.4s, v7.s[3]
        shl     v24.2d, v22.2d, #12
        add     v19.2d, v19.2d, v24.2d
        ssra    v19.2d, v21.2d, #30
        smull   v21.2d, v20.2s, v16.s[2]
        smlal2  v21.2d, v20.4s, v16.s[3]
        smlal   v21.2d, v18.2s, v16.s[0]
        smlal2  v21.2d, v18.4s, v16.s[1]
        shl     v24.2d, v22.2d, #14
        sub     v21.2d, v21.2d, v24.2d
        shl     v24.2d, v23.2d, #12
        add     v21.2d, v21.2d, v24.2d
        ssra    v21.2d, v19.2d, #30
        uzp1    v7.4s, v19.4s, v21.4s
        shl     v7.4s, v7.4s, #2
        ushr    v7.4s, v7.4s, #2
        smull   v19.2d, v20.2s, v17.s[0]
        smlal2  v19.2d, v20.4s, v17.s[1]
        smlal   v19.2d, v18.2s, v16.s[2]
        smlal2  v19.2d, v18.4s, v16.s[3]
        shl     v22.2d, v22.2d, #16
        add     v19.2d, v19.2d, v22.2d
        shl     v22.2d, v23.2d, #14
        sub     v19.2d, v19.2d, v22.2d
        ssra    v19.2d, v21.2d, #30
        smull   v21.2d, v20.2s, v17.s[2]
        smlal2  v21.2d, v20.4s, v17.s[3]
        smlal   v21.2d, v18.2s, v17.s[0]
        smlal2  v21.2d, v18.4s, v17.s[1]
        shl     v20.2d, v23.2d, #16
        add     v21.2d, v21.2d, v20.2d
        ssra    v21.2d, v19.2d, #30
        uzp1    v16.4s, v19.4s, v21.4s
        shl     v16.4s, v16.4s, #2
        ushr    v16.4s, v16.4s, #2
        smull   v19.2d, v18.2s, v17.s[2]
        smlal2  v19.2d, v18.4s, v17.s[3]
        ssra    v19.2d, v21.2d, #30
        sshr    v18.2d, v19.2d, #30
        shl     v20.2d, v18.2d, #30
        sub     v19.2d, v19.2d, v20.2d
        uzp1    v17.4s, v19.4s, v18.4s
        add     x0, sp, #32
        stp     q5, q6, [x0, #0]
        stp     q7, q16, [x0, #32]
        str     q17, [x0, #64]

// u as 5 words from its limbs (the top one signed)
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
        sxtw    x0, w0
        asr     x1, x0, #63
        lsl     x12, x0, #14
        extr    x0, x1, x0, #50
        adds    x6, x6, x12

// Add 2^4 p to make it positive, then reduce modulo p
        mov     x12, #0xfffffffffffffff0
        adds    x2, x2, x12
        mov     x12, #0xfffffffff
        adcs    x3, x3, x12
        mov     x12, xzr
        adcs    x4, x4, x12
        movz    x12, #0x10, lsl #0
        movk    x12, #0xfff0, lsl #32
        movk    x12, #0xffff, lsl #48
        adcs    x5, x5, x12
        mov     x12, #0xf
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

// Restore stack and registers

        CFI_INC_SP(NSPACE)
        CFI_POP2(x23,x24)
        CFI_POP2(x21,x22)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_montinv_p256)
S2N_BN_SIZE_DIRECTIVE(bignum_montinv_p256_alt)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
