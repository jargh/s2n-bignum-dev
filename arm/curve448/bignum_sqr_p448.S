// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Square modulo p_448, z := (x^2) mod p_448
// Input x[7]; output z[7]
//
//    extern void bignum_sqr_p448(uint64_t z[static 7],
//                                const uint64_t x[static 7]);
//
// Standard ARM ABI: X0 = z, X1 = x
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_sqr_p448)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_sqr_p448)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_sqr_p448)
        .text
        .balign 4

S2N_BN_SYMBOL(bignum_sqr_p448):
        CFI_START

// Save registers

        CFI_PUSH2N(x19,x20,48)
        CFI_STACKSAVE2X(x21,x22,16,24)
        CFI_STACKSAVE2X(x23,x24,32,40)

// Main computation
//
// This version is aimed at cores like Neoverse N1 where the scalar multiplier
// is relatively slow. The 14-word square is formed as 2 * c + d, where d is
// the sum of the diagonal products x[i]^2 and c the sum of the 21 cross
// products x[i] * x[j], i < j. The seven squares are computed using NEON,
// two at a time, from 32-bit pieces as in bignum_ksqr_16_32, and so are the
// six cross products x[i] * x[i+1] next to the diagonal, again two at a
// time, from 32-bit pieces as in bignum_emontredc_8n except that the low
// half is formed with sli. The other 15 cross products use the scalar
// multiplier, accumulated diagonal by diagonal. Then c is doubled with a
// carry chain and d is added.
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

        ldr     x3, [x1]
        ldr     x4, [x1, #48]
        movi    v0.2d, #0xffffffff
        mul     x5, x3, x4
        ldr     q1, [x1]
        umulh   x3, x3, x4
        ldr     q2, [x1, #8]
        ldr     x4, [x1]
        uzp2    v3.4s, v2.4s, v1.4s
        ldr     x6, [x1, #40]
        xtn     v4.2s, v1.2d
        mul     x7, x4, x6
        xtn     v2.2s, v2.2d
        umulh   x4, x4, x6
        umull   v5.2d, v4.2s, v2.2s
        adds    x4, x5, x4
        umull   v4.2d, v4.2s, v3.2s
        ldr     x5, [x1, #8]
        uzp2    v1.4s, v1.4s, v1.4s
        ldr     x6, [x1, #48]
        usra    v4.2d, v5.2d, #32
        mul     x8, x5, x6
        umull   v3.2d, v1.2s, v3.2s
        umulh   x5, x5, x6
        and     v6.16b, v4.16b, v0.16b
        adcs    x3, x3, x8
        umlal   v6.2d, v1.2s, v2.2s
        adcs    x5, xzr, x5
        usra    v3.2d, v4.2d, #32
        adc     x6, xzr, xzr
        sli     v5.2d, v6.2d, #32
        ldr     x8, [x1]
        usra    v3.2d, v6.2d, #32
        ldr     x9, [x1, #32]
        ldr     q1, [x1, #16]
        mul     x10, x8, x9
        ldr     q2, [x1, #24]
        umulh   x8, x8, x9
        uzp2    v4.4s, v2.4s, v1.4s
        adds    x7, x7, x8
        xtn     v6.2s, v1.2d
        ldr     x8, [x1, #8]
        xtn     v2.2s, v2.2d
        ldr     x9, [x1, #40]
        umull   v7.2d, v6.2s, v2.2s
        mul     x11, x8, x9
        umull   v6.2d, v6.2s, v4.2s
        umulh   x8, x8, x9
        uzp2    v1.4s, v1.4s, v1.4s
        adcs    x4, x4, x11
        usra    v6.2d, v7.2d, #32
        adcs    x3, x3, x8
        umull   v4.2d, v1.2s, v4.2s
        ldr     x8, [x1, #16]
        and     v16.16b, v6.16b, v0.16b
        ldr     x9, [x1, #48]
        umlal   v16.2d, v1.2s, v2.2s
        mul     x11, x8, x9
        usra    v4.2d, v6.2d, #32
        umulh   x8, x8, x9
        sli     v7.2d, v16.2d, #32
        adcs    x5, x5, x11
        usra    v4.2d, v16.2d, #32
        adcs    x6, x6, x8
        ldr     q1, [x1, #32]
        adc     x8, xzr, xzr
        ldr     q2, [x1, #40]
        ldr     x9, [x1]
        uzp2    v6.4s, v2.4s, v1.4s
        ldr     x11, [x1, #24]
        xtn     v16.2s, v1.2d
        mul     x12, x9, x11
        xtn     v2.2s, v2.2d
        umulh   x9, x9, x11
        umull   v17.2d, v16.2s, v2.2s
        adds    x9, x10, x9
        umull   v16.2d, v16.2s, v6.2s
        ldr     x10, [x1, #8]
        uzp2    v1.4s, v1.4s, v1.4s
        ldr     x11, [x1, #32]
        usra    v16.2d, v17.2d, #32
        mul     x13, x10, x11
        umull   v6.2d, v1.2s, v6.2s
        umulh   x10, x10, x11
        and     v18.16b, v16.16b, v0.16b
        adcs    x7, x7, x13
        umlal   v18.2d, v1.2s, v2.2s
        adcs    x4, x4, x10
        usra    v6.2d, v16.2d, #32
        ldr     x10, [x1, #16]
        sli     v17.2d, v18.2d, #32
        ldr     x11, [x1, #40]
        usra    v6.2d, v18.2d, #32
        mul     x13, x10, x11
        ldr     q1, [x1]
        umulh   x10, x10, x11
        ext     v2.16b, v1.16b, v1.16b, #8
        adcs    x3, x3, x13
        shrn    v16.2s, v1.2d, #32
        adcs    x5, x5, x10
        zip1    v1.2s, v1.2s, v2.2s
        ldr     x10, [x1, #24]
        umull   v2.2d, v16.2s, v16.2s
        ldr     x11, [x1, #48]
        umull   v16.2d, v16.2s, v1.2s
        mul     x13, x10, x11
        umull   v1.2d, v1.2s, v1.2s
        umulh   x10, x10, x11
        mov     v18.16b, v16.16b
        adcs    x6, x6, x13
        usra    v18.2d, v1.2d, #32
        adcs    x8, x8, x10
        and     v19.16b, v18.16b, v0.16b
        adc     x10, xzr, xzr
        add     v16.2d, v19.2d, v16.2d
        ldr     x11, [x1]
        usra    v2.2d, v16.2d, #32
        ldr     x13, [x1, #16]
        sli     v1.2d, v16.2d, #32
        mul     x14, x11, x13
        usra    v2.2d, v18.2d, #32
        umulh   x11, x11, x13
        ldr     q16, [x1, #16]
        adds    x11, x12, x11
        ext     v18.16b, v16.16b, v16.16b, #8
        ldr     x12, [x1, #8]
        shrn    v19.2s, v16.2d, #32
        ldr     x13, [x1, #24]
        zip1    v16.2s, v16.2s, v18.2s
        mul     x15, x12, x13
        umull   v18.2d, v19.2s, v19.2s
        umulh   x12, x12, x13
        umull   v19.2d, v19.2s, v16.2s
        adcs    x9, x9, x15
        umull   v16.2d, v16.2s, v16.2s
        adcs    x7, x7, x12
        mov     v20.16b, v19.16b
        ldr     x12, [x1, #16]
        usra    v20.2d, v16.2d, #32
        ldr     x13, [x1, #32]
        and     v21.16b, v20.16b, v0.16b
        mul     x15, x12, x13
        add     v19.2d, v21.2d, v19.2d
        umulh   x12, x12, x13
        usra    v18.2d, v19.2d, #32
        adcs    x4, x4, x15
        sli     v16.2d, v19.2d, #32
        adcs    x3, x3, x12
        usra    v18.2d, v20.2d, #32
        ldr     x12, [x1, #24]
        ldr     q19, [x1, #32]
        ldr     x13, [x1, #40]
        ext     v20.16b, v19.16b, v19.16b, #8
        mul     x15, x12, x13
        shrn    v21.2s, v19.2d, #32
        umulh   x12, x12, x13
        zip1    v19.2s, v19.2s, v20.2s
        adcs    x5, x5, x15
        umull   v20.2d, v21.2s, v21.2s
        adcs    x6, x6, x12
        umull   v21.2d, v21.2s, v19.2s
        ldr     x12, [x1, #32]
        umull   v19.2d, v19.2s, v19.2s
        ldr     x13, [x1, #48]
        mov     v22.16b, v21.16b
        mul     x15, x12, x13
        usra    v22.2d, v19.2d, #32
        umulh   x12, x12, x13
        and     v23.16b, v22.16b, v0.16b
        adcs    x8, x8, x15
        add     v21.2d, v23.2d, v21.2d
        adcs    x10, x10, x12
        usra    v20.2d, v21.2d, #32
        adc     x12, xzr, xzr
        sli     v19.2d, v21.2d, #32
        mov     x13, v5.d[0]
        usra    v20.2d, v22.2d, #32
        mov     x15, v3.d[0]
        ldr     d21, [x1, #48]
        adds    x1, x14, x15
        ext     v22.16b, v21.16b, v21.16b, #8
        mov     x14, v5.d[1]
        shrn    v5.2s, v21.2d, #32
        mov     x15, v3.d[1]
        zip1    v3.2s, v21.2s, v22.2s
        adcs    x11, x11, x14
        umull   v21.2d, v5.2s, v5.2s
        adcs    x9, x9, x15
        umull   v5.2d, v5.2s, v3.2s
        mov     x14, v7.d[0]
        umull   v3.2d, v3.2s, v3.2s
        mov     x15, v4.d[0]
        mov     v22.16b, v5.16b
        adcs    x7, x7, x14
        usra    v22.2d, v3.2d, #32
        adcs    x4, x4, x15
        and     v0.16b, v22.16b, v0.16b
        mov     x14, v7.d[1]
        add     v0.2d, v0.2d, v5.2d
        mov     x15, v4.d[1]
        usra    v21.2d, v0.2d, #32
        adcs    x3, x3, x14
        sli     v3.2d, v0.2d, #32
        adcs    x5, x5, x15
        usra    v21.2d, v22.2d, #32
        mov     x14, v17.d[0]
        mov     x15, v6.d[0]
        adcs    x6, x6, x14
        adcs    x8, x8, x15
        mov     x14, v17.d[1]
        mov     x15, v6.d[1]
        adcs    x10, x10, x14
        adc     x12, x12, x15
        adds    x13, x13, x13
        adcs    x1, x1, x1
        adcs    x11, x11, x11
        adcs    x9, x9, x9
        adcs    x7, x7, x7
        adcs    x4, x4, x4
        adcs    x3, x3, x3
        adcs    x5, x5, x5
        adcs    x6, x6, x6
        adcs    x8, x8, x8
        adcs    x10, x10, x10
        adcs    x12, x12, x12
        adc     x14, xzr, xzr
        mov     x15, v1.d[0]
        mov     x16, v2.d[0]
        adds    x13, x16, x13
        mov     x16, v1.d[1]
        adcs    x1, x16, x1
        mov     x16, v2.d[1]
        adcs    x11, x16, x11
        mov     x16, v16.d[0]
        adcs    x9, x16, x9
        mov     x16, v18.d[0]
        adcs    x7, x16, x7
        mov     x16, v16.d[1]
        adcs    x4, x16, x4
        mov     x16, v18.d[1]
        adcs    x3, x16, x3
        mov     x16, v19.d[0]
        adcs    x5, x16, x5
        mov     x16, v20.d[0]
        adcs    x6, x16, x6
        mov     x16, v19.d[1]
        adcs    x8, x16, x8
        mov     x16, v20.d[1]
        adcs    x10, x16, x10
        mov     x16, v3.d[0]
        adcs    x12, x16, x12
        mov     x16, v21.d[0]
        adc     x14, x16, x14
        lsr     x16, x8, #32
        orr     x16, x16, x10, lsl #32
        lsr     x17, x10, #32
        orr     x17, x17, x12, lsl #32
        lsr     x19, x12, #32
        orr     x19, x19, x14, lsl #32
        lsr     x20, x14, #32
        orr     x20, x20, x3, lsl #32
        lsr     x21, x3, #32
        orr     x21, x21, x5, lsl #32
        lsr     x22, x5, #32
        orr     x22, x22, x6, lsl #32
        lsr     x23, x6, #32
        orr     x23, x23, x8, lsl #32
        and     x24, x8, #0xffffffff00000000
        adds    x3, x15, x3
        adcs    x5, x13, x5
        adcs    x1, x1, x6
        adcs    x6, x11, x8
        adcs    x8, x9, x10
        adcs    x7, x7, x12
        adcs    x4, x4, x14
        adc     x9, xzr, xzr
        adds    x3, x3, x16
        adcs    x5, x5, x17
        adcs    x1, x1, x19
        adcs    x6, x6, x20
        adcs    x8, x8, x21
        adcs    x7, x7, x22
        adcs    x4, x4, x23
        adc     x9, x9, xzr
        adds    x6, x6, x24
        adcs    x8, x8, x10
        adcs    x7, x7, x12
        adcs    x4, x4, x14
        adc     x9, x9, xzr
        add     x10, x9, #1
        lsl     x11, x9, #32
        lsl     x12, x10, #32
        adds    x9, x3, x9
        adcs    x13, x5, xzr
        adcs    x14, x1, xzr
        adcs    x11, x6, x11
        adcs    x15, x8, xzr
        adcs    x16, x7, xzr
        adc     x17, x4, xzr
        adds    x3, x3, x10
        adcs    x5, x5, xzr
        adcs    x1, x1, xzr
        adcs    x6, x6, x12
        adcs    x8, x8, xzr
        adcs    x7, x7, xzr
        adcs    x4, x4, xzr
        csel    x3, x3, x9, cs
        csel    x5, x5, x13, cs
        csel    x1, x1, x14, cs
        csel    x6, x6, x11, cs
        csel    x8, x8, x15, cs
        csel    x7, x7, x16, cs
        csel    x4, x4, x17, cs
        stp     x3, x5, [x0]
        stp     x1, x6, [x0, #16]
        stp     x8, x7, [x0, #32]
        str     x4, [x0, #48]

// Restore registers

        CFI_STACKLOAD2(x23,x24,32)
        CFI_STACKLOAD2(x21,x22,16)
        CFI_POP2N(x19,x20,48)

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_sqr_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
