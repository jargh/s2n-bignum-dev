// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Multiply modulo p_448, z := (x * y) mod p_448
// Inputs x[7], y[7]; output z[7]
//
//    extern void bignum_mul_p448(uint64_t z[static 7],
//                                const uint64_t x[static 7],
//                                const uint64_t y[static 7]);
//
// Standard ARM ABI: X0 = z, X1 = x, X2 = y
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_mul_p448)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_mul_p448)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_mul_p448)
        .text
        .balign 4

S2N_BN_SYMBOL(bignum_mul_p448):
        CFI_START

// Save registers and make room for temporaries

        CFI_PUSH2N(x19,x20,128)
        CFI_STACKSAVE2X(x21,x22,16,24)
        CFI_STACKSAVE2X(x23,x24,32,40)

// Main computation
//
// This version is aimed at cores like Neoverse N1 where the scalar multiplier
// is relatively slow, so the 14-word product uses one level of Karatsuba
// with a 4+3 word split. Writing x = 2^256 * xh + xl and y = 2^256 * yh + yl,
//
//   x * y = L + 2^256 * (L + H + (xh - xl) * (yl - yh)) + 2^512 * H
//
// where L = xl * yl (4x4 words) and H = xh * yh (3x3 words). The middle
// product is computed as M = |xh - xl| * |yl - yh| (4x4 words) with its
// sign kept as a mask, by the "arbitrary-degree Karatsuba" (ADK) method:
// the four diagonal products a[i] * b[i] plus the six products
// (a[i] - a[j]) * (b[j] - b[i]) of signed differences, i < j. The two
// magnitudes and the sign are kept on the stack, since the registers are
// needed for H in the meantime. L and H are schoolbook products whose
// partial products are accumulated diagonal by diagonal. All 16 products
// of L and 6 of the 9 products of H are computed using NEON, two at a time
// on the same diagonal, from 32-bit pieces as in bignum_emontredc_8n except
// that the low half is formed with sli. The scalar multiplier is used only
// for the 10 products of M and the other 3 of H, 26 mul and umulh
// instructions rather than the 98 of a 7x7 schoolbook multiplication. The
// products are computed in the order H, M, L, and the 14-word product is
// L[0..3] + 2^256 * U with U = (H + 2^256 * H) +/- M + (L + L[4..7]).
//
// The product 2^448 * h + l is then reduced using the special form of
// p_448 = 2^448 - 2^224 - 1. With theta = 2^224, 2^448 == theta + 1
// (mod p_448), so writing h = c + theta * d with c, d < 2^224,
// 2^448 * h == h + theta * d + rot(h), where rot(h) = d + theta * c is h
// rotated by 224 bits, formed with lsr and orr. Three carry chains compute
// s = l + h + rot(h) + theta * d = 2^448 * e + t with e <= 3. To shorten
// the final dependency chain, t + e * (theta + 1) and
// t + (e + 1) * (theta + 1) are formed side by side. The latter carries
// out of 448 bits exactly when t + e * (theta + 1) >= p_448, and the carry
// selects which of the two, modulo 2^448, is the fully reduced result.
// This works for any inputs < 2^448, whether or not they are reduced
// mod p_448.
//
// The scalar instructions appear in the natural order of this description,
// with the NEON instructions interleaved among them, and the register
// allocation is arbitrary.

        ldp     x3, x4, [x1]
        ldr     q0, [x1, #32]
        ldp     x5, x6, [x1, #16]
        ldr     q1, [x2, #32]
        ldp     x7, x8, [x1, #32]
        ext     v2.16b, v1.16b, v1.16b, #8
        ldr     x9, [x1, #48]
        uzp2    v3.4s, v2.4s, v0.4s
        ldp     x10, x11, [x2]
        xtn     v4.2s, v0.2d
        ldp     x12, x13, [x2, #16]
        xtn     v2.2s, v2.2d
        ldp     x14, x15, [x2, #32]
        umull   v5.2d, v4.2s, v2.2s
        ldr     x16, [x2, #48]
        umull   v4.2d, v4.2s, v3.2s
        subs    x3, x7, x3
        uzp2    v6.4s, v0.4s, v0.4s
        sbcs    x4, x8, x4
        movi    v7.2d, #0xffffffff
        sbcs    x5, x9, x5
        usra    v4.2d, v5.2d, #32
        sbcs    x6, xzr, x6
        umull   v3.2d, v6.2s, v3.2s
        csetm   x7, cc
        and     v16.16b, v4.16b, v7.16b
        eor     x3, x3, x7
        umlal   v16.2d, v6.2s, v2.2s
        eor     x4, x4, x7
        usra    v3.2d, v4.2d, #32
        eor     x5, x5, x7
        sli     v5.2d, v16.2d, #32
        eor     x6, x6, x7
        usra    v3.2d, v16.2d, #32
        subs    x3, x3, x7
        ldr     q2, [x1, #40]
        sbcs    x4, x4, x7
        ldr     q4, [x2, #40]
        sbcs    x5, x5, x7
        ext     v4.16b, v4.16b, v4.16b, #8
        sbc     x6, x6, x7
        uzp2    v6.4s, v4.4s, v2.4s
        subs    x8, x10, x14
        xtn     v16.2s, v2.2d
        sbcs    x9, x11, x15
        xtn     v4.2s, v4.2d
        sbcs    x10, x12, x16
        umull   v17.2d, v16.2s, v4.2s
        sbcs    x11, x13, xzr
        umull   v16.2d, v16.2s, v6.2s
        csetm   x12, cc
        uzp2    v2.4s, v2.4s, v2.4s
        eor     x8, x8, x12
        usra    v16.2d, v17.2d, #32
        eor     x9, x9, x12
        umull   v6.2d, v2.2s, v6.2s
        eor     x10, x10, x12
        and     v18.16b, v16.16b, v7.16b
        eor     x11, x11, x12
        umlal   v18.2d, v2.2s, v4.2s
        subs    x8, x8, x12
        usra    v6.2d, v16.2d, #32
        sbcs    x9, x9, x12
        sli     v17.2d, v18.2d, #32
        sbcs    x10, x10, x12
        usra    v6.2d, v18.2d, #32
        sbc     x11, x11, x12
        uzp2    v2.4s, v1.4s, v0.4s
        eor     x7, x7, x12
        xtn     v4.2s, v0.2d
        stp     x3, x4, [sp, #48]
        xtn     v1.2s, v1.2d
        stp     x5, x6, [sp, #64]
        umull   v16.2d, v4.2s, v1.2s
        stp     x8, x9, [sp, #80]
        umull   v4.2d, v4.2s, v2.2s
        stp     x10, x11, [sp, #96]
        uzp2    v0.4s, v0.4s, v0.4s
        str     x7, [sp, #112]
        usra    v4.2d, v16.2d, #32
        ldr     x3, [x1, #32]
        umull   v2.2d, v0.2s, v2.2s
        ldr     x4, [x2, #48]
        and     v18.16b, v4.16b, v7.16b
        mul     x5, x3, x4
        umlal   v18.2d, v0.2s, v1.2s
        umulh   x3, x3, x4
        usra    v2.2d, v4.2d, #32
        ldr     x4, [x1, #48]
        sli     v16.2d, v18.2d, #32
        ldr     x6, [x2, #32]
        usra    v2.2d, v18.2d, #32
        mul     x7, x4, x6
        ldr     q0, [x1]
        umulh   x4, x4, x6
        ldr     q1, [x2, #16]
        adds    x5, x5, x7
        ext     v4.16b, v1.16b, v1.16b, #8
        adcs    x3, x3, x4
        uzp2    v18.4s, v4.4s, v0.4s
        adc     x4, xzr, xzr
        xtn     v19.2s, v0.2d
        mov     x6, v5.d[0]
        xtn     v20.2s, v4.2d
        mov     x7, v3.d[0]
        umull   v21.2d, v19.2s, v20.2s
        adds    x5, x5, x7
        umull   v19.2d, v19.2s, v18.2s
        mov     x7, v17.d[0]
        uzp2    v22.4s, v0.4s, v0.4s
        mov     x8, v6.d[0]
        usra    v19.2d, v21.2d, #32
        adcs    x3, x3, x7
        umull   v18.2d, v22.2s, v18.2s
        adcs    x4, x4, x8
        and     v23.16b, v19.16b, v7.16b
        adc     x7, xzr, xzr
        umlal   v23.2d, v22.2s, v20.2s
        mov     x8, v5.d[1]
        usra    v18.2d, v19.2d, #32
        mov     x9, v3.d[1]
        sli     v21.2d, v23.2d, #32
        adds    x6, x6, x8
        usra    v18.2d, v23.2d, #32
        adcs    x5, x5, x9
        ldr     q3, [x1, #16]
        mov     x8, v17.d[1]
        ldr     q5, [x2]
        mov     x9, v6.d[1]
        ext     v6.16b, v5.16b, v5.16b, #8
        adcs    x3, x3, x8
        uzp2    v17.4s, v6.4s, v3.4s
        adcs    x4, x4, x9
        xtn     v19.2s, v3.2d
        adc     x7, x7, xzr
        xtn     v20.2s, v6.2d
        mov     x8, v16.d[0]
        umull   v22.2d, v19.2s, v20.2s
        mov     x9, v2.d[0]
        umull   v19.2d, v19.2s, v17.2s
        adds    x6, x6, x9
        uzp2    v23.4s, v3.4s, v3.4s
        mov     x9, v16.d[1]
        usra    v19.2d, v22.2d, #32
        mov     x10, v2.d[1]
        umull   v2.2d, v23.2s, v17.2s
        adcs    x5, x5, x9
        and     v16.16b, v19.16b, v7.16b
        adcs    x3, x3, x10
        umlal   v16.2d, v23.2s, v20.2s
        ldr     x1, [x1, #48]
        usra    v2.2d, v19.2d, #32
        ldr     x2, [x2, #48]
        sli     v22.2d, v16.2d, #32
        mul     x9, x1, x2
        usra    v2.2d, v16.2d, #32
        umulh   x1, x1, x2
        uzp2    v16.4s, v1.4s, v0.4s
        adcs    x2, x4, x9
        xtn     v17.2s, v0.2d
        adc     x1, x7, x1
        xtn     v19.2s, v1.2d
        adds    x4, x2, x8
        umull   v20.2d, v17.2s, v19.2s
        adcs    x7, x1, x6
        umull   v17.2d, v17.2s, v16.2s
        adcs    x9, xzr, x5
        uzp2    v23.4s, v0.4s, v0.4s
        adcs    x10, xzr, x3
        usra    v17.2d, v20.2d, #32
        adcs    x2, xzr, x2
        umull   v16.2d, v23.2s, v16.2s
        adc     x1, xzr, x1
        and     v24.16b, v17.16b, v7.16b
        ldp     x11, x12, [sp, #48]
        umlal   v24.2d, v23.2s, v19.2s
        ldp     x13, x14, [sp, #80]
        usra    v16.2d, v17.2d, #32
        mul     x15, x11, x13
        sli     v20.2d, v24.2d, #32
        umulh   x11, x11, x13
        usra    v16.2d, v24.2d, #32
        mul     x13, x12, x14
        uzp2    v17.4s, v5.4s, v3.4s
        umulh   x12, x12, x14
        xtn     v19.2s, v3.2d
        ldp     x14, x16, [sp, #64]
        xtn     v23.2s, v5.2d
        ldp     x17, x19, [sp, #96]
        umull   v24.2d, v19.2s, v23.2s
        mul     x20, x14, x17
        umull   v19.2d, v19.2s, v17.2s
        umulh   x14, x14, x17
        uzp2    v25.4s, v3.4s, v3.4s
        mul     x17, x16, x19
        usra    v19.2d, v24.2d, #32
        umulh   x16, x16, x19
        umull   v17.2d, v25.2s, v17.2s
        adds    x11, x11, x13
        and     v26.16b, v19.16b, v7.16b
        adcs    x12, x12, x20
        umlal   v26.2d, v25.2s, v23.2s
        adcs    x13, x14, x17
        usra    v17.2d, v19.2d, #32
        adc     x14, x16, xzr
        sli     v24.2d, v26.2d, #32
        adds    x16, x11, x15
        usra    v17.2d, v26.2d, #32
        adcs    x11, x12, x11
        uzp2    v19.4s, v6.4s, v0.4s
        adcs    x12, x13, x12
        xtn     v23.2s, v0.2d
        adcs    x13, x14, x13
        xtn     v6.2s, v6.2d
        adc     x14, x14, xzr
        umull   v25.2d, v23.2s, v6.2s
        adds    x17, x11, x15
        umull   v23.2d, v23.2s, v19.2s
        adcs    x19, x12, x16
        uzp2    v26.4s, v0.4s, v0.4s
        adcs    x11, x13, x11
        usra    v23.2d, v25.2d, #32
        adcs    x12, x14, x12
        umull   v19.2d, v26.2s, v19.2s
        adcs    x13, x13, xzr
        and     v27.16b, v23.16b, v7.16b
        adc     x14, x14, xzr
        umlal   v27.2d, v26.2s, v6.2s
        ldp     x20, x21, [sp, #48]
        usra    v19.2d, v23.2d, #32
        ldp     x22, x23, [sp, #80]
        sli     v25.2d, v27.2d, #32
        subs    x20, x20, x21
        usra    v19.2d, v27.2d, #32
        cneg    x20, x20, cc
        uzp2    v6.4s, v4.4s, v3.4s
        csetm   x21, cc
        xtn     v23.2s, v3.2d
        subs    x22, x23, x22
        xtn     v4.2s, v4.2d
        cneg    x22, x22, cc
        umull   v26.2d, v23.2s, v4.2s
        mul     x23, x20, x22
        umull   v23.2d, v23.2s, v6.2s
        umulh   x20, x20, x22
        uzp2    v27.4s, v3.4s, v3.4s
        cinv    x21, x21, cc
        usra    v23.2d, v26.2d, #32
        eor     x20, x20, x21
        umull   v6.2d, v27.2s, v6.2s
        eor     x22, x23, x21
        and     v28.16b, v23.16b, v7.16b
        cmn     x21, #1
        umlal   v28.2d, v27.2s, v4.2s
        adcs    x16, x16, x22
        usra    v6.2d, v23.2d, #32
        adcs    x17, x17, x20
        sli     v26.2d, v28.2d, #32
        adcs    x19, x19, x21
        usra    v6.2d, v28.2d, #32
        adcs    x11, x11, x21
        uzp2    v4.4s, v5.4s, v0.4s
        adcs    x12, x12, x21
        xtn     v23.2s, v0.2d
        adcs    x13, x13, x21
        xtn     v5.2s, v5.2d
        adc     x14, x14, x21
        umull   v27.2d, v23.2s, v5.2s
        ldr     x20, [sp, #48]
        umull   v23.2d, v23.2s, v4.2s
        ldr     x21, [sp, #64]
        uzp2    v0.4s, v0.4s, v0.4s
        ldr     x22, [sp, #80]
        usra    v23.2d, v27.2d, #32
        ldr     x23, [sp, #96]
        umull   v4.2d, v0.2s, v4.2s
        subs    x20, x20, x21
        and     v28.16b, v23.16b, v7.16b
        cneg    x20, x20, cc
        umlal   v28.2d, v0.2s, v5.2s
        csetm   x21, cc
        usra    v4.2d, v23.2d, #32
        subs    x22, x23, x22
        sli     v27.2d, v28.2d, #32
        cneg    x22, x22, cc
        usra    v4.2d, v28.2d, #32
        mul     x23, x20, x22
        uzp2    v0.4s, v1.4s, v3.4s
        umulh   x20, x20, x22
        xtn     v5.2s, v3.2d
        cinv    x21, x21, cc
        xtn     v1.2s, v1.2d
        eor     x20, x20, x21
        umull   v23.2d, v5.2s, v1.2s
        eor     x22, x23, x21
        umull   v5.2d, v5.2s, v0.2s
        cmn     x21, #1
        uzp2    v3.4s, v3.4s, v3.4s
        adcs    x17, x17, x22
        usra    v5.2d, v23.2d, #32
        adcs    x19, x19, x20
        umull   v0.2d, v3.2s, v0.2s
        adcs    x11, x11, x21
        and     v7.16b, v5.16b, v7.16b
        adcs    x12, x12, x21
        umlal   v7.2d, v3.2s, v1.2s
        adcs    x13, x13, x21
        usra    v0.2d, v5.2d, #32
        adc     x14, x14, x21
        sli     v23.2d, v7.2d, #32
        ldr     x20, [sp, #48]
        usra    v0.2d, v7.2d, #32
        ldr     x21, [sp, #72]
        ldr     x22, [sp, #80]
        ldr     x23, [sp, #104]
        subs    x20, x20, x21
        cneg    x20, x20, cc
        csetm   x21, cc
        subs    x22, x23, x22
        cneg    x22, x22, cc
        mul     x23, x20, x22
        umulh   x20, x20, x22
        cinv    x21, x21, cc
        eor     x20, x20, x21
        eor     x22, x23, x21
        cmn     x21, #1
        adcs    x19, x19, x22
        adcs    x11, x11, x20
        adcs    x12, x12, x21
        adcs    x13, x13, x21
        adc     x14, x14, x21
        ldr     x20, [sp, #56]
        ldr     x21, [sp, #64]
        ldr     x22, [sp, #88]
        ldr     x23, [sp, #96]
        subs    x20, x20, x21
        cneg    x20, x20, cc
        csetm   x21, cc
        subs    x22, x23, x22
        cneg    x22, x22, cc
        mul     x23, x20, x22
        umulh   x20, x20, x22
        cinv    x21, x21, cc
        eor     x20, x20, x21
        eor     x22, x23, x21
        cmn     x21, #1
        adcs    x19, x19, x22
        adcs    x11, x11, x20
        adcs    x12, x12, x21
        adcs    x13, x13, x21
        adc     x14, x14, x21
        ldr     x20, [sp, #56]
        ldr     x21, [sp, #72]
        ldr     x22, [sp, #88]
        ldr     x23, [sp, #104]
        subs    x20, x20, x21
        cneg    x20, x20, cc
        csetm   x21, cc
        subs    x22, x23, x22
        cneg    x22, x22, cc
        mul     x23, x20, x22
        umulh   x20, x20, x22
        cinv    x21, x21, cc
        eor     x20, x20, x21
        eor     x22, x23, x21
        cmn     x21, #1
        adcs    x11, x11, x22
        adcs    x12, x12, x20
        adcs    x13, x13, x21
        adc     x14, x14, x21
        ldp     x20, x21, [sp, #64]
        ldp     x22, x23, [sp, #96]
        subs    x20, x20, x21
        cneg    x20, x20, cc
        csetm   x21, cc
        subs    x22, x23, x22
        cneg    x22, x22, cc
        mul     x23, x20, x22
        umulh   x20, x20, x22
        cinv    x21, x21, cc
        eor     x20, x20, x21
        eor     x22, x23, x21
        cmn     x21, #1
        adcs    x12, x12, x22
        adcs    x13, x13, x20
        adc     x14, x14, x21
        ldr     x20, [sp, #112]
        cmn     x20, #1
        eor     x15, x15, x20
        adcs    x8, x8, x15
        eor     x15, x16, x20
        adcs    x6, x6, x15
        eor     x15, x17, x20
        adcs    x5, x5, x15
        eor     x15, x19, x20
        adcs    x3, x3, x15
        eor     x11, x11, x20
        adcs    x4, x4, x11
        eor     x11, x12, x20
        adcs    x7, x7, x11
        eor     x11, x13, x20
        adcs    x9, x9, x11
        eor     x11, x14, x20
        adcs    x10, x10, x11
        adcs    x2, x2, x20
        adc     x1, x1, x20
        mov     x11, v21.d[0]
        mov     x12, v18.d[0]
        mov     x13, v22.d[1]
        mov     x14, v2.d[1]
        adds    x11, x11, x13
        adcs    x12, x12, x14
        adc     x13, xzr, xzr
        mov     x14, v20.d[0]
        mov     x15, v16.d[0]
        adds    x11, x11, x15
        mov     x15, v20.d[1]
        mov     x16, v16.d[1]
        adcs    x12, x12, x15
        adcs    x13, x13, x16
        adc     x15, xzr, xzr
        mov     x16, v24.d[0]
        mov     x17, v17.d[0]
        adds    x14, x14, x16
        adcs    x11, x11, x17
        mov     x16, v24.d[1]
        mov     x17, v17.d[1]
        adcs    x12, x12, x16
        adcs    x13, x13, x17
        adcs    x15, x15, xzr
        adc     x16, xzr, xzr
        mov     x17, v25.d[0]
        mov     x19, v19.d[0]
        adds    x14, x14, x19
        mov     x19, v21.d[1]
        mov     x20, v18.d[1]
        adcs    x11, x11, x19
        adcs    x12, x12, x20
        mov     x19, v26.d[0]
        mov     x20, v6.d[0]
        adcs    x13, x13, x19
        adcs    x15, x15, x20
        adc     x16, x16, xzr
        mov     x19, v25.d[1]
        mov     x20, v19.d[1]
        adds    x17, x17, x19
        adcs    x14, x14, x20
        mov     x19, v22.d[0]
        mov     x20, v2.d[0]
        adcs    x11, x11, x19
        adcs    x12, x12, x20
        mov     x19, v26.d[1]
        mov     x20, v6.d[1]
        adcs    x13, x13, x19
        adcs    x15, x15, x20
        adc     x16, x16, xzr
        mov     x19, v27.d[0]
        mov     x20, v4.d[0]
        adds    x17, x17, x20
        mov     x20, v27.d[1]
        mov     x21, v4.d[1]
        adcs    x14, x14, x20
        adcs    x11, x11, x21
        mov     x20, v23.d[0]
        mov     x21, v0.d[0]
        adcs    x12, x12, x20
        adcs    x13, x13, x21
        mov     x20, v23.d[1]
        mov     x21, v0.d[1]
        adcs    x15, x15, x20
        adc     x16, x16, x21
        adds    x20, x12, x19
        adcs    x21, x13, x17
        adcs    x22, x15, x14
        adcs    x23, x16, x11
        adcs    x12, xzr, x12
        adcs    x13, xzr, x13
        adcs    x15, xzr, x15
        adcs    x16, xzr, x16
        adc     x24, xzr, xzr
        adds    x8, x8, x20
        adcs    x6, x6, x21
        adcs    x5, x5, x22
        adcs    x3, x3, x23
        adcs    x4, x4, x12
        adcs    x7, x7, x13
        adcs    x9, x9, x15
        adcs    x10, x10, x16
        adcs    x2, x2, x24
        adc     x1, x1, xzr
        lsr     x12, x9, #32
        orr     x12, x12, x10, lsl #32
        lsr     x13, x10, #32
        orr     x13, x13, x2, lsl #32
        lsr     x15, x2, #32
        orr     x15, x15, x1, lsl #32
        lsr     x16, x1, #32
        orr     x16, x16, x3, lsl #32
        lsr     x20, x3, #32
        orr     x20, x20, x4, lsl #32
        lsr     x21, x4, #32
        orr     x21, x21, x7, lsl #32
        lsr     x22, x7, #32
        orr     x22, x22, x9, lsl #32
        and     x23, x9, #0xffffffff00000000
        adds    x3, x19, x3
        adcs    x4, x17, x4
        adcs    x7, x14, x7
        adcs    x9, x11, x9
        adcs    x8, x8, x10
        adcs    x6, x6, x2
        adcs    x5, x5, x1
        adc     x11, xzr, xzr
        adds    x3, x3, x12
        adcs    x4, x4, x13
        adcs    x7, x7, x15
        adcs    x9, x9, x16
        adcs    x8, x8, x20
        adcs    x6, x6, x21
        adcs    x5, x5, x22
        adc     x11, x11, xzr
        adds    x9, x9, x23
        adcs    x8, x8, x10
        adcs    x2, x6, x2
        adcs    x1, x5, x1
        adc     x5, x11, xzr
        add     x6, x5, #1
        lsl     x10, x5, #32
        lsl     x11, x6, #32
        adds    x5, x3, x5
        adcs    x12, x4, xzr
        adcs    x13, x7, xzr
        adcs    x10, x9, x10
        adcs    x14, x8, xzr
        adcs    x15, x2, xzr
        adc     x16, x1, xzr
        adds    x3, x3, x6
        adcs    x4, x4, xzr
        adcs    x6, x7, xzr
        adcs    x7, x9, x11
        adcs    x8, x8, xzr
        adcs    x2, x2, xzr
        adcs    x1, x1, xzr
        csel    x3, x3, x5, cs
        csel    x4, x4, x12, cs
        csel    x5, x6, x13, cs
        csel    x6, x7, x10, cs
        csel    x7, x8, x14, cs
        csel    x2, x2, x15, cs
        csel    x1, x1, x16, cs
        stp     x3, x4, [x0]
        stp     x5, x6, [x0, #16]
        stp     x7, x2, [x0, #32]
        str     x1, [x0, #48]

// Restore registers and deallocate temporaries

        CFI_STACKLOAD2(x23,x24,32)
        CFI_STACKLOAD2(x21,x22,16)
        CFI_POP2N(x19,x20,128)

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_mul_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
