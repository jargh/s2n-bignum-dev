// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// The x448 function for curve448
// Inputs scalar[7], point[7]; output res[7]
//
// extern void curve448_x448_alt
//   (uint64_t res[static 7],const uint64_t scalar[static 7],
//    const uint64_t point[static 7]);
//
// Given a scalar n and the X coordinate of an input point P = (X,Y) on
// curve448 (Y can live in any extension field of characteristic p_448),
// this returns the X coordinate of n * P = (X, Y), or 0 when n * P is the
// point at infinity. Both n and X inputs are first slightly modified/mangled
// as specified in the relevant RFC (https://www.rfc-editor.org/rfc/rfc7748);
// in particular the lower two bits of n are set to zero and bit 447 is set,
// and X is implicitly reduced modulo p_448. Does not implement the zero-check
// specified in Section 6.2.
//
// Standard ARM ABI: X0 = res, X1 = scalar, X2 = point
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(curve448_x448_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(curve448_x448_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(curve448_x448_alt)

        .text
        .balign 4

// Stack layout (offsets from sp in the main code). The ladder state is
// in radix 2^56 (8 limbs of 64-bit words, only weakly normalized: each
// limb may exceed 2^56 slightly) in a block pointed to by x0 throughout:
//
//   sp + 0     mul/sqr scratch (128 bytes)
//   sp + 128   temporaries bb, t, e, p, g2, s2 (64 bytes each)
//   sp + 512   (= x0) xn, zn, xm, zm, x1 (the input point), s, d, aa
//   sp + 1024  R-buffer for the NEON multiplication (320 bytes)
//   sp + 1344  copy of the scalar (7 words); x1 points to it in the loop
//   sp + 1400  saved output pointer
//   sp + 1408  7-word zn, then its inverse
//
// The local subroutine for the inverse uses 304 bytes below sp.

#define NSPACE 1472

S2N_BN_SYMBOL(curve448_x448_alt):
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

// Save the output pointer and copy the scalar without mangling: the
// special handling of bits 447, 1 and 0 is explicit in the structure
// below.

        str     x0, [sp, #1400]
        ldp     x3, x4, [x1]
        ldp     x5, x6, [x1, #16]
        ldp     x7, x8, [x1, #32]
        ldr     x9, [x1, #48]
        add     x10, sp, #1344
        stp     x3, x4, [x10]
        stp     x5, x6, [x10, #16]
        stp     x7, x8, [x10, #32]
        str     x9, [x10, #48]

// Convert the point x coordinate to radix 2^56 without reducing it
// modulo p_448 (all values are only weakly reduced); set (xm,zm) = (x,1)
// and (xn,zn) = (x,1), then double (xn,zn) in place to handle bit 447.

        add     x0, sp, #512
        ldp     x3, x4, [x2]
        ldp     x5, x6, [x2, #16]
        ldp     x7, x8, [x2, #32]
        ldr     x9, [x2, #48]
        and     x10, x3, #0xffffffffffffff
        extr    x3, x4, x3, #56
        and     x3, x3, #0xffffffffffffff
        extr    x4, x5, x4, #48
        and     x4, x4, #0xffffffffffffff
        extr    x5, x6, x5, #40
        and     x5, x5, #0xffffffffffffff
        extr    x6, x7, x6, #32
        and     x6, x6, #0xffffffffffffff
        extr    x7, x8, x7, #24
        and     x7, x7, #0xffffffffffffff
        extr    x8, x9, x8, #16
        and     x8, x8, #0xffffffffffffff
        lsr     x9, x9, #8
        stp     x10, x3, [x0, #256]
        stp     x4, x5, [x0, #272]
        stp     x6, x7, [x0, #288]
        stp     x8, x9, [x0, #304]
        ldp     x3, x4, [x0, #256]
        ldp     x5, x6, [x0, #272]
        ldp     x7, x8, [x0, #288]
        ldp     x9, x10, [x0, #304]
        stp     x3, x4, [x0, #128]
        stp     x5, x6, [x0, #144]
        stp     x7, x8, [x0, #160]
        stp     x9, x10, [x0, #176]
        stp     x3, x4, [x0]
        stp     x5, x6, [x0, #16]
        stp     x7, x8, [x0, #32]
        stp     x9, x10, [x0, #48]
        mov     x3, #1
        stp     x3, xzr, [x0, #192]
        stp     xzr, xzr, [x0, #208]
        stp     xzr, xzr, [x0, #224]
        stp     xzr, xzr, [x0, #240]
        stp     x3, xzr, [x0, #64]
        stp     xzr, xzr, [x0, #80]
        stp     xzr, xzr, [x0, #96]
        stp     xzr, xzr, [x0, #112]
        CFI_BL(Lcurve448_x448_alt_double)

// The main loop over unmodified bits from i = 446, ..., i = 2 (inclusive),
// with i in x19 and the previous bit ("swap") in x20, starting as bit 447 = 1.
// Each step is a Montgomery ladder step for bit i in the "flipped" form of
// the x86 code: with cond = (bit i != swap),
//
//   sm = xm + zm, dm = xm - zm, sn = xn + zn, dn = xn - zn
//   s = if cond then sm else sn, d = if cond then dm else dn
//   dmsn = dm * sn, dnsm = sm * dn                    (NEON, one pair)
//   g2 = (dmsn - dnsm)^2, xm' = (dmsn + dnsm)^2       (NEON, one pair)
//   aa = s^2, bb = d^2, p = aa - bb, e = 39082 * p + bb,
//   xn' = aa * bb, zn' = p * e, zm' = x1 * g2         (scalar)
//
// The NEON code works on pairs of field elements in radix 2^28 (16 limbs,
// one element in each 64-bit lane), the scalar code on radix 2^56, and the
// two instruction streams are interleaved.

        mov     x19, #446
        mov     x20, #1
        add     x1, sp, #1344

Lcurve448_x448_alt_scalarloop:

        lsr     x2, x19, #6
        movi    v0.2d, #0xffffffff
        ldr     x2, [x1, x2, lsl #3]
        lsr     x2, x2, x19
        ushr    v0.2d, v0.2d, #4
        and     x2, x2, #0x1
        cmp     x2, x20
        mov     x20, x2
        mov     x2, #0x1fffffffffffffe
        mov     x3, #0x1fffffffffffffc
        ldp     x4, x5, [x0]
        ldp     x6, x7, [x0, #64]
        ldp     x8, x9, [x0, #128]
        ldp     x10, x11, [x0, #192]
        add     x12, x4, x6
        add     x13, x8, x10
        add     x4, x4, x2
        sub     x4, x4, x6
        add     x6, x8, x2
        sub     x6, x6, x10
        csel    x8, x13, x12, ne
        csel    x10, x6, x4, ne
        and     x14, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        and     x15, x6, #0xffffffffffffff
        lsr     x6, x6, #56
        add     x16, x5, x7
        add     x17, x9, x11
        add     x5, x5, x2
        sub     x5, x5, x7
        add     x7, x9, x2
        sub     x7, x7, x11
        csel    x9, x17, x16, ne
        csel    x11, x7, x5, ne
        add     x4, x5, x4
        and     x5, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x6, x7, x6
        and     x7, x6, #0xffffffffffffff
        lsr     x6, x6, #56
        stp     x8, x9, [x0, #320]
        stp     x10, x11, [x0, #384]
        stp     x12, x16, [sp, #192]
        ldr     q1, [sp, #192]
        stp     x13, x17, [sp, #256]
        ldr     q2, [sp, #256]
        trn1    v3.2d, v1.2d, v2.2d
        and     v4.16b, v3.16b, v0.16b
        ushr    v3.2d, v3.2d, #28
        uzp1    v3.4s, v4.4s, v3.4s
        trn2    v1.2d, v1.2d, v2.2d
        and     v2.16b, v1.16b, v0.16b
        ushr    v1.2d, v1.2d, #28
        uzp1    v1.4s, v2.4s, v1.4s
        ldp     x8, x9, [x0, #16]
        ldp     x10, x11, [x0, #80]
        ldp     x12, x13, [x0, #144]
        ldp     x16, x17, [x0, #208]
        add     x21, x8, x10
        add     x22, x12, x16
        add     x8, x8, x2
        sub     x8, x8, x10
        add     x10, x12, x2
        sub     x10, x10, x16
        csel    x12, x22, x21, ne
        csel    x16, x10, x8, ne
        add     x4, x8, x4
        and     x8, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x6, x10, x6
        and     x10, x6, #0xffffffffffffff
        lsr     x6, x6, #56
        add     x23, x9, x11
        add     x24, x13, x17
        add     x9, x9, x2
        sub     x9, x9, x11
        add     x11, x13, x2
        sub     x11, x11, x17
        csel    x13, x24, x23, ne
        csel    x17, x11, x9, ne
        add     x4, x9, x4
        and     x9, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x6, x11, x6
        and     x11, x6, #0xffffffffffffff
        lsr     x6, x6, #56
        stp     x12, x13, [x0, #336]
        stp     x16, x17, [x0, #400]
        stp     x21, x23, [sp, #208]
        ldr     q2, [sp, #208]
        stp     x22, x24, [sp, #272]
        ldr     q4, [sp, #272]
        trn1    v5.2d, v2.2d, v4.2d
        and     v6.16b, v5.16b, v0.16b
        ushr    v5.2d, v5.2d, #28
        uzp1    v5.4s, v6.4s, v5.4s
        trn2    v2.2d, v2.2d, v4.2d
        and     v4.16b, v2.16b, v0.16b
        ushr    v2.2d, v2.2d, #28
        uzp1    v2.4s, v4.4s, v2.4s
        stp     x8, x9, [sp, #336]
        stp     x10, x11, [sp, #400]
        ldp     x8, x9, [x0, #32]
        ldp     x10, x11, [x0, #96]
        ldp     x12, x13, [x0, #160]
        ldp     x16, x17, [x0, #224]
        add     x21, x8, x10
        add     x22, x12, x16
        add     x8, x8, x3
        sub     x8, x8, x10
        add     x3, x12, x3
        sub     x3, x3, x16
        csel    x10, x22, x21, ne
        csel    x12, x3, x8, ne
        add     x4, x8, x4
        and     x8, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x3, x3, x6
        and     x6, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        add     x16, x9, x11
        add     x23, x13, x17
        add     x9, x9, x2
        sub     x9, x9, x11
        add     x11, x13, x2
        sub     x11, x11, x17
        csel    x13, x23, x16, ne
        csel    x17, x11, x9, ne
        add     x4, x9, x4
        and     x9, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x3, x11, x3
        and     x11, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        stp     x10, x13, [x0, #352]
        stp     x12, x17, [x0, #416]
        stp     x21, x16, [sp, #224]
        ldr     q4, [sp, #224]
        stp     x22, x23, [sp, #288]
        ldr     q6, [sp, #288]
        trn1    v7.2d, v4.2d, v6.2d
        and     v8.16b, v7.16b, v0.16b
        ushr    v7.2d, v7.2d, #28
        uzp1    v7.4s, v8.4s, v7.4s
        trn2    v4.2d, v4.2d, v6.2d
        and     v6.16b, v4.16b, v0.16b
        ushr    v4.2d, v4.2d, #28
        uzp1    v4.4s, v6.4s, v4.4s
        ldp     x10, x12, [x0, #48]
        ldp     x13, x16, [x0, #112]
        ldp     x17, x21, [x0, #176]
        ldp     x22, x23, [x0, #240]
        add     x24, x10, x13
        add     x25, x17, x22
        add     x10, x10, x2
        sub     x10, x10, x13
        add     x13, x17, x2
        sub     x13, x13, x22
        csel    x17, x25, x24, ne
        csel    x22, x13, x10, ne
        add     x4, x10, x4
        and     x10, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x3, x13, x3
        and     x13, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        add     x26, x12, x16
        add     x27, x21, x23
        add     x12, x12, x2
        sub     x12, x12, x16
        add     x2, x21, x2
        sub     x2, x2, x23
        csel    x16, x27, x26, ne
        csel    x21, x2, x12, ne
        add     x4, x12, x4
        and     x12, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x2, x2, x3
        and     x3, x2, #0xffffffffffffff
        lsr     x2, x2, #56
        stp     x17, x16, [x0, #368]
        stp     x22, x21, [x0, #432]
        stp     x24, x26, [sp, #240]
        ldr     q6, [sp, #240]
        stp     x25, x27, [sp, #304]
        ldr     q8, [sp, #304]
        trn1    v9.2d, v6.2d, v8.2d
        and     v10.16b, v9.16b, v0.16b
        ushr    v9.2d, v9.2d, #28
        uzp1    v9.4s, v10.4s, v9.4s
        trn2    v6.2d, v6.2d, v8.2d
        and     v8.16b, v6.16b, v0.16b
        ushr    v6.2d, v6.2d, #28
        uzp1    v6.4s, v8.4s, v6.4s
        stp     x10, x12, [sp, #368]
        stp     x13, x3, [sp, #432]
        add     x3, x14, x4
        stp     x3, x5, [sp, #320]
        add     x3, x8, x4
        stp     x3, x9, [sp, #352]
        add     x3, x15, x2
        stp     x3, x7, [sp, #384]
        ldr     q8, [sp, #384]
        ldr     q10, [sp, #320]
        trn1    v11.2d, v8.2d, v10.2d
        and     v12.16b, v11.16b, v0.16b
        ushr    v11.2d, v11.2d, #28
        uzp1    v11.4s, v12.4s, v11.4s
        trn2    v8.2d, v8.2d, v10.2d
        and     v10.16b, v8.16b, v0.16b
        ushr    v8.2d, v8.2d, #28
        uzp1    v8.4s, v10.4s, v8.4s
        ldr     q10, [sp, #400]
        ldr     q12, [sp, #336]
        trn1    v13.2d, v10.2d, v12.2d
        and     v14.16b, v13.16b, v0.16b
        ushr    v13.2d, v13.2d, #28
        uzp1    v13.4s, v14.4s, v13.4s
        trn2    v10.2d, v10.2d, v12.2d
        and     v12.16b, v10.16b, v0.16b
        ushr    v10.2d, v10.2d, #28
        uzp1    v10.4s, v12.4s, v10.4s
        add     x2, x6, x2
        stp     x2, x11, [sp, #416]
        ldr     q12, [sp, #416]
        ldr     q14, [sp, #352]
        trn1    v15.2d, v12.2d, v14.2d
        and     v16.16b, v15.16b, v0.16b
        ushr    v15.2d, v15.2d, #28
        uzp1    v15.4s, v16.4s, v15.4s
        trn2    v12.2d, v12.2d, v14.2d
        and     v14.16b, v12.16b, v0.16b
        ushr    v12.2d, v12.2d, #28
        uzp1    v12.4s, v14.4s, v12.4s
        ldr     q14, [sp, #432]
        ldr     q16, [sp, #368]
        trn1    v17.2d, v14.2d, v16.2d
        and     v18.16b, v17.16b, v0.16b
        ushr    v17.2d, v17.2d, #28
        uzp1    v17.4s, v18.4s, v17.4s
        trn2    v14.2d, v14.2d, v16.2d
        and     v0.16b, v14.16b, v0.16b
        ushr    v14.2d, v14.2d, #28
        uzp1    v0.4s, v0.4s, v14.4s
        add     x2, sp, #1152
        add     v14.4s, v11.4s, v15.4s
        add     v16.4s, v8.4s, v12.4s
        add     v18.4s, v13.4s, v17.4s
        add     v19.4s, v10.4s, v0.4s
        add     v20.4s, v14.4s, v15.4s
        add     v21.4s, v16.4s, v12.4s
        add     v22.4s, v18.4s, v17.4s
        add     v23.4s, v19.4s, v0.4s
        stp     q11, q8, [x2, #-112]
        stp     q13, q10, [x2, #-80]
        stp     q15, q12, [x2, #-48]
        stp     q17, q0, [x2, #-16]
        stp     q14, q16, [x2, #32]
        ldp     x3, x4, [x0, #320]
        ldp     x5, x6, [x0, #336]
        stp     q18, q19, [x2, #64]
        ldp     x7, x8, [x0, #352]
        stp     q20, q21, [x2, #112]
        ldp     x9, x10, [x0, #368]
        add     x11, x3, x7
        stp     q22, q23, [x2, #144]
        add     x12, x4, x8
        add     x13, x5, x9
        ldur    q0, [x2, #-112]
        add     x14, x6, x10
        lsl     x15, x3, #1
        umull   v8.2d, v3.2s, v0.2s
        lsl     x16, x4, #1
        umull2  v10.2d, v3.4s, v0.4s
        lsl     x17, x5, #1
        lsl     x6, x6, #1
        umlal   v10.2d, v1.2s, v0.2s
        lsl     x21, x7, #1
        lsl     x22, x8, #1
        umull2  v11.2d, v1.4s, v0.4s
        lsl     x23, x9, #1
        umlal   v11.2d, v5.2s, v0.2s
        lsl     x10, x10, #1
        lsl     x24, x11, #1
        umull2  v12.2d, v5.4s, v0.4s
        lsl     x25, x12, #1
        lsl     x26, x13, #1
        umlal   v12.2d, v2.2s, v0.2s
        lsl     x27, x14, #1
        ldur    q0, [x2, #-48]
        stp     x11, x12, [sp, #0]
        stp     x13, x14, [sp, #16]
        umull   v13.2d, v7.2s, v0.2s
        stp     x24, x25, [sp, #32]
        stp     x26, x27, [sp, #48]
        umlal2  v8.2d, v2.4s, v0.4s
        stp     x15, x16, [sp, #64]
        stp     x17, x6, [sp, #80]
        umull2  v14.2d, v7.4s, v0.4s
        stp     x21, x22, [sp, #96]
        umlal   v14.2d, v4.2s, v0.2s
        stp     x23, x10, [sp, #112]
        mul     x14, x3, x3
        umull2  v15.2d, v4.4s, v0.4s
        umulh   x3, x3, x3
        mul     x15, x4, x6
        umlal   v15.2d, v9.2s, v0.2s
        umulh   x4, x4, x6
        umull2  v16.2d, v9.4s, v0.4s
        subs    x6, x14, x15
        sbc     x4, x3, x4
        umlal   v16.2d, v6.2s, v0.2s
        mul     x15, x5, x5
        umulh   x5, x5, x5
        ldr     q0, [x2, #0]
        subs    x6, x6, x15
        umlal2  v8.2d, v3.4s, v0.4s
        sbc     x4, x4, x5
        mul     x5, x12, x27
        umlal   v8.2d, v1.2s, v0.2s
        umulh   x12, x12, x27
        mul     x15, x13, x13
        umlal2  v10.2d, v1.4s, v0.4s
        umulh   x13, x13, x13
        adds    x5, x5, x15
        umlal   v10.2d, v5.2s, v0.2s
        adc     x12, x12, x13
        umlal2  v11.2d, v5.4s, v0.4s
        adds    x6, x6, x5
        adc     x4, x4, x12
        umlal   v11.2d, v2.2s, v0.2s
        subs    x5, x5, x14
        sbc     x3, x12, x3
        umlal   v16.2d, v7.2s, v0.2s
        mul     x12, x11, x11
        umlal2  v12.2d, v2.4s, v0.4s
        umulh   x11, x11, x11
        adds    x5, x5, x12
        ldr     q0, [x2, #80]
        adc     x3, x3, x11
        mul     x11, x7, x7
        umlal2  v13.2d, v7.4s, v0.4s
        umulh   x7, x7, x7
        umlal   v13.2d, v4.2s, v0.2s
        adds    x6, x6, x11
        adc     x4, x4, x7
        umlal2  v14.2d, v4.4s, v0.4s
        mul     x7, x8, x10
        umulh   x8, x8, x10
        umlal   v14.2d, v9.2s, v0.2s
        adds    x5, x5, x7
        umlal2  v15.2d, v9.4s, v0.4s
        adc     x3, x3, x8
        mul     x7, x9, x9
        umlal   v15.2d, v6.2s, v0.2s
        umulh   x8, x9, x9
        adds    x5, x5, x7
        umlal2  v16.2d, v6.4s, v0.4s
        adc     x3, x3, x8
        and     x7, x6, #0xffffffffffffff
        ldur    q0, [x2, #-16]
        extr    x4, x4, x6, #56
        umlal2  v8.2d, v1.4s, v0.4s
        and     x6, x5, #0xffffffffffffff
        extr    x3, x3, x5, #56
        umlal   v8.2d, v5.2s, v0.2s
        ldp     x5, x8, [x0, #320]
        ldp     x8, x9, [sp, #64]
        umlal2  v10.2d, v5.4s, v0.4s
        mul     x8, x5, x9
        umlal   v10.2d, v2.2s, v0.2s
        umulh   x5, x5, x9
        ldp     x9, x10, [x0, #336]
        umlal   v15.2d, v7.2s, v0.2s
        ldp     x10, x11, [sp, #80]
        mul     x10, x9, x11
        umlal2  v11.2d, v2.4s, v0.4s
        umulh   x9, x9, x11
        umlal2  v16.2d, v7.4s, v0.4s
        subs    x10, x8, x10
        sbc     x9, x5, x9
        umlal   v16.2d, v4.2s, v0.2s
        ldp     x11, x12, [sp, #16]
        ldp     x12, x13, [sp, #48]
        ldr     q0, [x2, #64]
        mul     x12, x11, x13
        umulh   x11, x11, x13
        umlal2  v13.2d, v4.4s, v0.4s
        adds    x10, x10, x12
        umlal   v13.2d, v9.2s, v0.2s
        adc     x9, x9, x11
        subs    x8, x12, x8
        umlal2  v14.2d, v9.4s, v0.4s
        sbc     x5, x11, x5
        ldp     x11, x12, [sp, #0]
        umlal   v14.2d, v6.2s, v0.2s
        ldp     x12, x13, [sp, #32]
        umlal2  v15.2d, v6.4s, v0.4s
        mul     x12, x11, x13
        umulh   x11, x11, x13
        ldur    q0, [x2, #-32]
        adds    x8, x8, x12
        adc     x5, x5, x11
        umlal2  v8.2d, v5.4s, v0.4s
        ldp     x11, x12, [x0, #352]
        umlal   v8.2d, v2.2s, v0.2s
        ldp     x12, x13, [sp, #96]
        mul     x12, x11, x13
        umlal   v14.2d, v7.2s, v0.2s
        umulh   x11, x11, x13
        adds    x10, x10, x12
        umlal2  v10.2d, v2.4s, v0.4s
        adc     x9, x9, x11
        ldp     x11, x12, [x0, #368]
        umlal2  v15.2d, v7.4s, v0.4s
        ldp     x12, x13, [sp, #112]
        umlal   v15.2d, v4.2s, v0.2s
        mul     x12, x11, x13
        umulh   x11, x11, x13
        umlal2  v16.2d, v4.4s, v0.4s
        adds    x8, x8, x12
        adc     x5, x5, x11
        umlal   v16.2d, v9.2s, v0.2s
        adds    x4, x10, x4
        ldr     q0, [x2, #48]
        adc     x9, x9, xzr
        and     x10, x4, #0xffffffffffffff
        umlal2  v13.2d, v9.4s, v0.4s
        extr    x4, x9, x4, #56
        adds    x3, x8, x3
        umlal   v13.2d, v6.2s, v0.2s
        adc     x5, x5, xzr
        umlal2  v14.2d, v6.4s, v0.4s
        and     x8, x3, #0xffffffffffffff
        extr    x3, x5, x3, #56
        ldr     q0, [x2, #32]
        ldp     x5, x9, [x0, #320]
        ldp     x11, x12, [sp, #80]
        umlal2  v13.2d, v6.4s, v0.4s
        mul     x12, x5, x11
        umulh   x5, x5, x11
        ldur    q0, [x2, #-96]
        mul     x11, x9, x9
        umlal   v10.2d, v3.2s, v0.2s
        umulh   x9, x9, x9
        adds    x11, x12, x11
        umlal2  v11.2d, v3.4s, v0.4s
        adc     x5, x5, x9
        ldp     x9, x12, [x0, #336]
        umlal   v11.2d, v1.2s, v0.2s
        mul     x9, x12, x12
        umlal2  v12.2d, v1.4s, v0.4s
        umulh   x12, x12, x12
        subs    x9, x11, x9
        umlal   v12.2d, v5.2s, v0.2s
        sbc     x12, x5, x12
        ldp     x13, x14, [sp, #16]
        ldur    q0, [x2, #-80]
        mul     x13, x14, x14
        umlal   v11.2d, v3.2s, v0.2s
        umulh   x14, x14, x14
        adds    x9, x9, x13
        umlal2  v12.2d, v3.4s, v0.4s
        adc     x12, x12, x14
        subs    x11, x13, x11
        umlal   v12.2d, v1.2s, v0.2s
        sbc     x5, x14, x5
        ldur    q0, [x2, #-64]
        ldp     x13, x14, [sp, #0]
        ldp     x15, x16, [sp, #48]
        umlal   v12.2d, v3.2s, v0.2s
        mul     x16, x13, x15
        umulh   x13, x13, x15
        add     v0.2d, v13.2d, v8.2d
        adds    x11, x11, x16
        adc     x5, x5, x13
        add     v13.2d, v14.2d, v10.2d
        mul     x13, x14, x14
        add     v14.2d, v15.2d, v11.2d
        umulh   x14, x14, x14
        adds    x11, x11, x13
        add     v15.2d, v16.2d, v12.2d
        adc     x5, x5, x14
        ldp     x13, x14, [x0, #352]
        ldr     q16, [x2, #32]
        ldp     x15, x16, [sp, #112]
        add     v17.4s, v3.4s, v7.4s
        mul     x16, x13, x15
        umulh   x13, x13, x15
        add     v18.4s, v1.4s, v4.4s
        adds    x9, x9, x16
        adc     x12, x12, x13
        add     v19.4s, v5.4s, v9.4s
        mul     x13, x14, x14
        add     v20.4s, v2.4s, v6.4s
        umulh   x14, x14, x14
        adds    x9, x9, x13
        umull   v21.2d, v17.2s, v16.2s
        adc     x12, x12, x14
        ldp     x13, x14, [x0, #368]
        umull2  v22.2d, v17.4s, v16.4s
        mul     x13, x14, x14
        umulh   x14, x14, x14
        umlal   v22.2d, v18.2s, v16.2s
        adds    x11, x11, x13
        umull2  v23.2d, v18.4s, v16.4s
        adc     x5, x5, x14
        adds    x4, x9, x4
        umlal   v23.2d, v19.2s, v16.2s
        adc     x9, x12, xzr
        and     x12, x4, #0xffffffffffffff
        umull2  v24.2d, v19.4s, v16.4s
        extr    x4, x9, x4, #56
        umlal   v24.2d, v20.2s, v16.2s
        adds    x3, x11, x3
        adc     x5, x5, xzr
        ldr     q16, [x2, #160]
        and     x9, x3, #0xffffffffffffff
        extr    x3, x5, x3, #56
        umlal2  v21.2d, v17.4s, v16.4s
        ldp     x5, x11, [x0, #320]
        umlal   v21.2d, v18.2s, v16.2s
        ldp     x13, x14, [sp, #80]
        mul     x15, x5, x14
        umlal2  v22.2d, v18.4s, v16.4s
        umulh   x5, x5, x14
        mul     x14, x11, x13
        umlal   v22.2d, v19.2s, v16.2s
        umulh   x11, x11, x13
        adds    x13, x15, x14
        umlal2  v23.2d, v19.4s, v16.4s
        adc     x5, x5, x11
        umlal   v23.2d, v20.2s, v16.2s
        ldp     x11, x14, [sp, #0]
        ldp     x15, x16, [sp, #48]
        umlal2  v24.2d, v20.4s, v16.4s
        mul     x17, x11, x16
        umulh   x11, x11, x16
        ldr     q16, [x2, #144]
        mul     x16, x14, x15
        umlal2  v21.2d, v18.4s, v16.4s
        umulh   x14, x14, x15
        adds    x15, x17, x16
        umlal   v21.2d, v19.2s, v16.2s
        adc     x11, x11, x14
        subs    x14, x15, x13
        umlal2  v22.2d, v19.4s, v16.4s
        sbc     x11, x11, x5
        umlal   v22.2d, v20.2s, v16.2s
        ldp     x15, x16, [x0, #352]
        ldp     x17, x21, [sp, #112]
        umlal2  v23.2d, v20.4s, v16.4s
        mul     x22, x15, x21
        umulh   x15, x15, x21
        ldr     q16, [x2, #128]
        adds    x13, x13, x22
        umlal2  v21.2d, v19.4s, v16.4s
        adc     x5, x5, x15
        mul     x15, x16, x17
        umlal   v21.2d, v20.2s, v16.2s
        umulh   x16, x16, x17
        adds    x13, x13, x15
        umlal2  v22.2d, v20.4s, v16.4s
        adc     x5, x5, x16
        adds    x4, x13, x4
        ldr     q16, [x2, #112]
        adc     x5, x5, xzr
        umlal2  v21.2d, v20.4s, v16.4s
        and     x13, x4, #0xffffffffffffff
        extr    x4, x5, x4, #56
        ldr     q16, [x2, #48]
        stp     x12, x13, [x0, #464]
        adds    x3, x14, x3
        umlal   v22.2d, v17.2s, v16.2s
        adc     x5, x11, xzr
        umlal2  v23.2d, v17.4s, v16.4s
        and     x11, x3, #0xffffffffffffff
        extr    x3, x5, x3, #56
        umlal   v23.2d, v18.2s, v16.2s
        stp     x9, x11, [x0, #496]
        add     x4, x6, x4
        umlal2  v24.2d, v18.4s, v16.4s
        add     x4, x4, x3
        umlal   v24.2d, v19.2s, v16.2s
        add     x3, x7, x3
        and     x5, x4, #0xffffffffffffff
        ldr     q16, [x2, #64]
        lsr     x4, x4, #56
        add     x4, x8, x4
        umlal   v23.2d, v17.2s, v16.2s
        and     x6, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        umlal2  v24.2d, v17.4s, v16.4s
        add     x3, x10, x3
        umlal   v24.2d, v18.2s, v16.2s
        stp     x6, x3, [x0, #448]
        stp     x5, x4, [x0, #480]
        ldr     q16, [x2, #80]
        ldp     x3, x4, [x0, #384]
        ldp     x5, x6, [x0, #400]
        umlal   v24.2d, v17.2s, v16.2s
        ldp     x7, x8, [x0, #416]
        sub     v8.2d, v21.2d, v8.2d
        ldp     x9, x10, [x0, #432]
        add     x11, x3, x7
        sub     v10.2d, v22.2d, v10.2d
        add     x12, x4, x8
        add     x13, x5, x9
        sub     v11.2d, v23.2d, v11.2d
        add     x14, x6, x10
        sub     v12.2d, v24.2d, v12.2d
        lsl     x15, x3, #1
        lsl     x16, x4, #1
        ldur    q16, [x2, #-104]
        lsl     x17, x5, #1
        lsl     x6, x6, #1
        umull   v21.2d, v3.2s, v16.2s
        lsl     x21, x7, #1
        lsl     x22, x8, #1
        umull2  v22.2d, v3.4s, v16.4s
        lsl     x23, x9, #1
        umlal   v22.2d, v1.2s, v16.2s
        lsl     x10, x10, #1
        lsl     x24, x11, #1
        umull2  v23.2d, v1.4s, v16.4s
        lsl     x25, x12, #1
        lsl     x26, x13, #1
        umlal   v23.2d, v5.2s, v16.2s
        lsl     x27, x14, #1
        umull2  v24.2d, v5.4s, v16.4s
        stp     x11, x12, [sp, #0]
        stp     x13, x14, [sp, #16]
        umlal   v24.2d, v2.2s, v16.2s
        stp     x24, x25, [sp, #32]
        stp     x26, x27, [sp, #48]
        ldur    q16, [x2, #-40]
        stp     x15, x16, [sp, #64]
        umull   v25.2d, v7.2s, v16.2s
        stp     x17, x6, [sp, #80]
        stp     x21, x22, [sp, #96]
        umlal2  v21.2d, v2.4s, v16.4s
        stp     x23, x10, [sp, #112]
        mul     x14, x3, x3
        umull2  v26.2d, v7.4s, v16.4s
        umulh   x3, x3, x3
        umlal   v26.2d, v4.2s, v16.2s
        mul     x15, x4, x6
        umulh   x4, x4, x6
        umull2  v27.2d, v4.4s, v16.4s
        subs    x6, x14, x15
        sbc     x4, x3, x4
        umlal   v27.2d, v9.2s, v16.2s
        mul     x15, x5, x5
        umulh   x5, x5, x5
        umull2  v28.2d, v9.4s, v16.4s
        subs    x6, x6, x15
        umlal   v28.2d, v6.2s, v16.2s
        sbc     x4, x4, x5
        mul     x5, x12, x27
        ldur    q16, [x2, #-120]
        umulh   x12, x12, x27
        mul     x15, x13, x13
        umlal2  v21.2d, v3.4s, v16.4s
        umulh   x13, x13, x13
        umlal2  v22.2d, v1.4s, v16.4s
        adds    x5, x5, x15
        adc     x12, x12, x13
        umlal2  v23.2d, v5.4s, v16.4s
        adds    x6, x6, x5
        adc     x4, x4, x12
        umlal2  v24.2d, v2.4s, v16.4s
        subs    x5, x5, x14
        ldur    q16, [x2, #-56]
        sbc     x3, x12, x3
        mul     x12, x11, x11
        umlal2  v25.2d, v7.4s, v16.4s
        umulh   x11, x11, x11
        adds    x5, x5, x12
        umlal2  v26.2d, v4.4s, v16.4s
        adc     x3, x3, x11
        mul     x11, x7, x7
        umlal2  v27.2d, v9.4s, v16.4s
        umulh   x7, x7, x7
        umlal   v24.2d, v3.2s, v16.2s
        adds    x6, x6, x11
        adc     x4, x4, x7
        umlal2  v28.2d, v6.4s, v16.4s
        mul     x7, x8, x10
        umulh   x8, x8, x10
        ldur    q16, [x2, #8]
        adds    x5, x5, x7
        umlal   v21.2d, v1.2s, v16.2s
        adc     x3, x3, x8
        mul     x7, x9, x9
        umlal   v22.2d, v5.2s, v16.2s
        umulh   x8, x9, x9
        adds    x5, x5, x7
        umlal   v23.2d, v2.2s, v16.2s
        adc     x3, x3, x8
        umlal   v28.2d, v7.2s, v16.2s
        and     x7, x6, #0xffffffffffffff
        extr    x4, x4, x6, #56
        ldur    q16, [x2, #88]
        and     x6, x5, #0xffffffffffffff
        extr    x3, x3, x5, #56
        umlal   v25.2d, v4.2s, v16.2s
        ldp     x5, x8, [x0, #384]
        ldp     x8, x9, [sp, #64]
        umlal   v26.2d, v9.2s, v16.2s
        mul     x8, x5, x9
        umlal   v27.2d, v6.2s, v16.2s
        umulh   x5, x5, x9
        ldp     x9, x10, [x0, #400]
        ldur    q16, [x2, #-8]
        ldp     x10, x11, [sp, #80]
        mul     x10, x9, x11
        umlal2  v21.2d, v1.4s, v16.4s
        umulh   x9, x9, x11
        umlal   v21.2d, v5.2s, v16.2s
        subs    x10, x8, x10
        sbc     x9, x5, x9
        umlal2  v22.2d, v5.4s, v16.4s
        ldp     x11, x12, [sp, #16]
        ldp     x12, x13, [sp, #48]
        umlal   v22.2d, v2.2s, v16.2s
        mul     x12, x11, x13
        umlal   v27.2d, v7.2s, v16.2s
        umulh   x11, x11, x13
        adds    x10, x10, x12
        umlal2  v23.2d, v2.4s, v16.4s
        adc     x9, x9, x11
        subs    x8, x12, x8
        umlal2  v28.2d, v7.4s, v16.4s
        sbc     x5, x11, x5
        ldp     x11, x12, [sp, #0]
        umlal   v28.2d, v4.2s, v16.2s
        ldp     x12, x13, [sp, #32]
        ldur    q16, [x2, #72]
        mul     x12, x11, x13
        umulh   x11, x11, x13
        umlal2  v25.2d, v4.4s, v16.4s
        adds    x8, x8, x12
        adc     x5, x5, x11
        umlal   v25.2d, v9.2s, v16.2s
        ldp     x11, x12, [x0, #416]
        umlal2  v26.2d, v9.4s, v16.4s
        ldp     x12, x13, [sp, #96]
        mul     x12, x11, x13
        umlal   v26.2d, v6.2s, v16.2s
        umulh   x11, x11, x13
        adds    x10, x10, x12
        umlal2  v27.2d, v6.4s, v16.4s
        adc     x9, x9, x11
        ldur    q16, [x2, #-24]
        ldp     x11, x12, [x0, #432]
        ldp     x12, x13, [sp, #112]
        umlal2  v21.2d, v5.4s, v16.4s
        mul     x12, x11, x13
        umulh   x11, x11, x13
        umlal   v21.2d, v2.2s, v16.2s
        adds    x8, x8, x12
        umlal   v26.2d, v7.2s, v16.2s
        adc     x5, x5, x11
        adds    x4, x10, x4
        umlal2  v22.2d, v2.4s, v16.4s
        adc     x9, x9, xzr
        and     x10, x4, #0xffffffffffffff
        umlal2  v27.2d, v7.4s, v16.4s
        extr    x4, x9, x4, #56
        adds    x3, x8, x3
        umlal   v27.2d, v4.2s, v16.2s
        adc     x5, x5, xzr
        umlal2  v28.2d, v4.4s, v16.4s
        and     x8, x3, #0xffffffffffffff
        extr    x3, x5, x3, #56
        umlal   v28.2d, v9.2s, v16.2s
        ldp     x5, x9, [x0, #384]
        ldp     x11, x12, [sp, #80]
        ldur    q2, [x2, #56]
        mul     x12, x5, x11
        umlal2  v25.2d, v9.4s, v2.4s
        umulh   x5, x5, x11
        mul     x11, x9, x9
        umlal   v25.2d, v6.2s, v2.2s
        umulh   x9, x9, x9
        adds    x11, x12, x11
        umlal2  v26.2d, v6.4s, v2.4s
        adc     x5, x5, x9
        ldur    q2, [x2, #40]
        ldp     x9, x12, [x0, #400]
        mul     x9, x12, x12
        umlal2  v25.2d, v6.4s, v2.4s
        umulh   x12, x12, x12
        subs    x9, x11, x9
        ldur    q2, [x2, #-88]
        sbc     x12, x5, x12
        ldp     x13, x14, [sp, #16]
        umlal   v22.2d, v3.2s, v2.2s
        mul     x13, x14, x14
        umlal2  v23.2d, v3.4s, v2.4s
        umulh   x14, x14, x14
        adds    x9, x9, x13
        umlal   v23.2d, v1.2s, v2.2s
        adc     x12, x12, x14
        subs    x11, x13, x11
        umlal2  v24.2d, v1.4s, v2.4s
        sbc     x5, x14, x5
        umlal   v24.2d, v5.2s, v2.2s
        ldp     x13, x14, [sp, #0]
        ldp     x15, x16, [sp, #48]
        ldur    q2, [x2, #-72]
        mul     x16, x13, x15
        umulh   x13, x13, x15
        umlal   v23.2d, v3.2s, v2.2s
        adds    x11, x11, x16
        umlal2  v24.2d, v3.4s, v2.4s
        adc     x5, x5, x13
        mul     x13, x14, x14
        umlal   v24.2d, v1.2s, v2.2s
        umulh   x14, x14, x14
        adds    x11, x11, x13
        add     v1.2d, v25.2d, v21.2d
        adc     x5, x5, x14
        ldp     x13, x14, [x0, #416]
        add     v2.2d, v26.2d, v22.2d
        ldp     x15, x16, [sp, #112]
        add     v3.2d, v27.2d, v23.2d
        mul     x16, x13, x15
        umulh   x13, x13, x15
        add     v4.2d, v28.2d, v24.2d
        adds    x9, x9, x16
        adc     x12, x12, x13
        ldur    q5, [x2, #40]
        mul     x13, x14, x14
        umull   v6.2d, v17.2s, v5.2s
        umulh   x14, x14, x14
        adds    x9, x9, x13
        umull2  v7.2d, v17.4s, v5.4s
        adc     x12, x12, x14
        ldp     x13, x14, [x0, #432]
        umlal   v7.2d, v18.2s, v5.2s
        mul     x13, x14, x14
        umull2  v9.2d, v18.4s, v5.4s
        umulh   x14, x14, x14
        adds    x11, x11, x13
        umlal   v9.2d, v19.2s, v5.2s
        adc     x5, x5, x14
        adds    x4, x9, x4
        umull2  v16.2d, v19.4s, v5.4s
        adc     x9, x12, xzr
        umlal   v16.2d, v20.2s, v5.2s
        and     x12, x4, #0xffffffffffffff
        extr    x4, x9, x4, #56
        ldur    q5, [x2, #24]
        adds    x3, x11, x3
        adc     x5, x5, xzr
        umlal2  v6.2d, v17.4s, v5.4s
        and     x9, x3, #0xffffffffffffff
        extr    x3, x5, x3, #56
        umlal2  v7.2d, v18.4s, v5.4s
        ldp     x5, x11, [x0, #384]
        umlal2  v9.2d, v19.4s, v5.4s
        ldp     x13, x14, [sp, #80]
        mul     x15, x5, x14
        umlal2  v16.2d, v20.4s, v5.4s
        umulh   x5, x5, x14
        mul     x14, x11, x13
        ldur    q5, [x2, #168]
        umulh   x11, x11, x13
        umlal   v6.2d, v18.2s, v5.2s
        adds    x13, x15, x14
        adc     x5, x5, x11
        umlal   v7.2d, v19.2s, v5.2s
        ldp     x11, x14, [sp, #0]
        ldp     x15, x16, [sp, #48]
        umlal   v9.2d, v20.2s, v5.2s
        mul     x17, x11, x16
        ldur    q5, [x2, #152]
        umulh   x11, x11, x16
        mul     x16, x14, x15
        umlal2  v6.2d, v18.4s, v5.4s
        umulh   x14, x14, x15
        adds    x15, x17, x16
        umlal   v6.2d, v19.2s, v5.2s
        adc     x11, x11, x14
        subs    x14, x15, x13
        umlal2  v7.2d, v19.4s, v5.4s
        sbc     x11, x11, x5
        umlal   v7.2d, v20.2s, v5.2s
        ldp     x15, x16, [x0, #416]
        ldp     x17, x21, [sp, #112]
        umlal2  v9.2d, v20.4s, v5.4s
        mul     x22, x15, x21
        umulh   x15, x15, x21
        ldur    q5, [x2, #136]
        adds    x13, x13, x22
        umlal2  v6.2d, v19.4s, v5.4s
        adc     x5, x5, x15
        mul     x15, x16, x17
        umlal   v6.2d, v20.2s, v5.2s
        umulh   x16, x16, x17
        adds    x13, x13, x15
        umlal2  v7.2d, v20.4s, v5.4s
        adc     x5, x5, x16
        ldur    q5, [x2, #120]
        adds    x4, x13, x4
        adc     x5, x5, xzr
        umlal2  v6.2d, v20.4s, v5.4s
        and     x13, x4, #0xffffffffffffff
        extr    x4, x5, x4, #56
        ldur    q5, [x2, #56]
        stp     x12, x13, [sp, #144]
        adds    x3, x14, x3
        umlal   v7.2d, v17.2s, v5.2s
        adc     x5, x11, xzr
        umlal2  v9.2d, v17.4s, v5.4s
        and     x11, x3, #0xffffffffffffff
        extr    x3, x5, x3, #56
        umlal   v9.2d, v18.2s, v5.2s
        stp     x9, x11, [sp, #176]
        add     x4, x6, x4
        umlal2  v16.2d, v18.4s, v5.4s
        add     x4, x4, x3
        umlal   v16.2d, v19.2s, v5.2s
        add     x3, x7, x3
        and     x5, x4, #0xffffffffffffff
        ldur    q5, [x2, #72]
        lsr     x4, x4, #56
        add     x4, x8, x4
        umlal   v9.2d, v17.2s, v5.2s
        and     x6, x3, #0xffffffffffffff
        umlal2  v16.2d, v17.4s, v5.4s
        lsr     x3, x3, #56
        add     x3, x10, x3
        umlal   v16.2d, v18.2s, v5.2s
        stp     x6, x3, [sp, #128]
        stp     x5, x4, [sp, #160]
        ldur    q5, [x2, #88]
        mov     x2, #0x1fffffffffffffe
        umlal   v16.2d, v17.2s, v5.2s
        mov     x3, #0x1fffffffffffffc
        ldp     x4, x5, [x0, #448]
        sub     v5.2d, v6.2d, v21.2d
        ldp     x6, x7, [sp, #128]
        add     x4, x4, x2
        sub     v6.2d, v7.2d, v22.2d
        sub     x4, x4, x6
        add     x5, x5, x2
        sub     v7.2d, v9.2d, v23.2d
        sub     x5, x5, x7
        sub     v9.2d, v16.2d, v24.2d
        stp     x4, x5, [sp, #448]
        ldp     x4, x5, [x0, #464]
        movi    v16.2d, #0xffffffff
        ldp     x6, x7, [sp, #144]
        add     x4, x4, x2
        ushr    v16.2d, v16.2d, #4
        sub     x4, x4, x6
        usra    v1.2d, v0.2d, #28
        add     x5, x5, x2
        sub     x5, x5, x7
        and     v0.16b, v0.16b, v16.16b
        stp     x4, x5, [sp, #464]
        ldp     x4, x5, [x0, #480]
        usra    v5.2d, v8.2d, #28
        ldp     x6, x7, [sp, #160]
        and     v8.16b, v8.16b, v16.16b
        add     x3, x4, x3
        sub     x3, x3, x6
        usra    v13.2d, v1.2d, #28
        add     x4, x5, x2
        sub     x4, x4, x7
        and     v1.16b, v1.16b, v16.16b
        stp     x3, x4, [sp, #480]
        ldp     x3, x4, [x0, #496]
        usra    v10.2d, v5.2d, #28
        ldp     x5, x6, [sp, #176]
        and     v5.16b, v5.16b, v16.16b
        add     x3, x3, x2
        sub     x3, x3, x5
        usra    v2.2d, v13.2d, #28
        add     x2, x4, x2
        sub     x2, x2, x6
        and     v13.16b, v13.16b, v16.16b
        stp     x3, x2, [sp, #496]
        usra    v6.2d, v10.2d, #28
        mov     x2, #39082
        ldp     x3, x4, [sp, #448]
        and     v10.16b, v10.16b, v16.16b
        ldp     x5, x6, [sp, #128]
        mul     x7, x3, x2
        usra    v14.2d, v2.2d, #28
        umulh   x3, x3, x2
        and     v2.16b, v2.16b, v16.16b
        adds    x5, x7, x5
        adc     x3, x3, xzr
        usra    v11.2d, v6.2d, #28
        and     x7, x5, #0xffffffffffffff
        extr    x3, x3, x5, #56
        and     v6.16b, v6.16b, v16.16b
        mul     x5, x4, x2
        umulh   x4, x4, x2
        usra    v3.2d, v14.2d, #28
        adds    x5, x5, x6
        and     v14.16b, v14.16b, v16.16b
        adc     x4, x4, xzr
        adds    x3, x5, x3
        usra    v7.2d, v11.2d, #28
        adc     x4, x4, xzr
        and     x5, x3, #0xffffffffffffff
        and     v11.16b, v11.16b, v16.16b
        extr    x3, x4, x3, #56
        usra    v15.2d, v3.2d, #28
        ldp     x4, x6, [sp, #464]
        ldp     x8, x9, [sp, #144]
        and     v3.16b, v3.16b, v16.16b
        mul     x10, x4, x2
        umulh   x4, x4, x2
        usra    v12.2d, v7.2d, #28
        adds    x8, x10, x8
        and     v7.16b, v7.16b, v16.16b
        adc     x4, x4, xzr
        adds    x3, x8, x3
        usra    v4.2d, v15.2d, #28
        adc     x4, x4, xzr
        and     x8, x3, #0xffffffffffffff
        and     v15.16b, v15.16b, v16.16b
        extr    x3, x4, x3, #56
        mul     x4, x6, x2
        usra    v9.2d, v12.2d, #28
        umulh   x6, x6, x2
        and     v12.16b, v12.16b, v16.16b
        adds    x4, x4, x9
        adc     x6, x6, xzr
        usra    v8.2d, v4.2d, #28
        adds    x3, x4, x3
        adc     x4, x6, xzr
        usra    v8.2d, v9.2d, #28
        and     x6, x3, #0xffffffffffffff
        usra    v0.2d, v9.2d, #28
        extr    x3, x4, x3, #56
        stp     x8, x6, [x0, #400]
        and     v4.16b, v4.16b, v16.16b
        ldp     x4, x6, [sp, #480]
        ldp     x8, x9, [sp, #160]
        and     v9.16b, v9.16b, v16.16b
        mul     x10, x4, x2
        usra    v1.2d, v0.2d, #28
        umulh   x4, x4, x2
        adds    x8, x10, x8
        and     v0.16b, v0.16b, v16.16b
        adc     x4, x4, xzr
        adds    x3, x8, x3
        usra    v5.2d, v8.2d, #28
        adc     x4, x4, xzr
        and     v8.16b, v8.16b, v16.16b
        and     x8, x3, #0xffffffffffffff
        extr    x3, x4, x3, #56
        movi    v16.2d, #0xffffffffffffffff
        mul     x4, x6, x2
        umulh   x6, x6, x2
        ushr    v17.4s, v16.4s, #4
        adds    x4, x4, x9
        adc     x6, x6, xzr
        shl     v17.4s, v17.4s, #1
        adds    x3, x4, x3
        ushr    v16.4s, v16.4s, #5
        adc     x4, x6, xzr
        and     x6, x3, #0xffffffffffffff
        shl     v16.4s, v16.4s, #2
        extr    x3, x4, x3, #56
        ldp     x4, x9, [sp, #496]
        zip1    v16.2d, v16.2d, v17.2d
        ldp     x10, x11, [sp, #176]
        uzp1    v0.4s, v0.4s, v1.4s
        mul     x12, x4, x2
        umulh   x4, x4, x2
        uzp1    v1.4s, v13.4s, v2.4s
        adds    x10, x12, x10
        adc     x4, x4, xzr
        uzp1    v2.4s, v14.4s, v3.4s
        adds    x3, x10, x3
        uzp1    v3.4s, v15.4s, v4.4s
        adc     x4, x4, xzr
        and     x10, x3, #0xffffffffffffff
        uzp1    v4.4s, v8.4s, v5.4s
        extr    x3, x4, x3, #56
        mul     x4, x9, x2
        uzp1    v5.4s, v10.4s, v6.4s
        umulh   x2, x9, x2
        adds    x4, x4, x11
        uzp1    v6.4s, v11.4s, v7.4s
        adc     x2, x2, xzr
        uzp1    v7.4s, v12.4s, v9.4s
        adds    x3, x4, x3
        adc     x2, x2, xzr
        rev64   v8.4s, v0.4s
        and     x4, x3, #0xffffffffffffff
        extr    x2, x2, x3, #56
        add     v9.4s, v0.4s, v17.4s
        stp     x10, x4, [x0, #432]
        sub     v9.4s, v9.4s, v8.4s
        add     x3, x7, x2
        add     x2, x8, x2
        add     v0.4s, v0.4s, v8.4s
        stp     x3, x5, [x0, #384]
        stp     x2, x6, [x0, #416]
        trn1    v0.4s, v9.4s, v0.4s
        ldp     x2, x3, [x0, #448]
        rev64   v8.4s, v1.4s
        ldp     x4, x5, [x0, #464]
        ldp     x6, x7, [x0, #480]
        add     v9.4s, v1.4s, v17.4s
        ldp     x8, x9, [x0, #496]
        ldp     x10, x11, [sp, #128]
        sub     v9.4s, v9.4s, v8.4s
        ldp     x12, x13, [sp, #144]
        ldp     x14, x15, [sp, #160]
        add     v1.4s, v1.4s, v8.4s
        ldp     x16, x17, [sp, #176]
        trn1    v1.4s, v9.4s, v1.4s
        add     x21, x2, x6
        add     x22, x3, x7
        rev64   v8.4s, v2.4s
        add     x23, x4, x8
        add     x24, x5, x9
        add     v9.4s, v2.4s, v17.4s
        add     x25, x10, x14
        sub     v9.4s, v9.4s, v8.4s
        add     x26, x11, x15
        add     x27, x12, x16
        add     v2.4s, v2.4s, v8.4s
        add     x28, x13, x17
        stp     x21, x22, [sp, #0]
        trn1    v2.4s, v9.4s, v2.4s
        stp     x23, x24, [sp, #16]
        rev64   v8.4s, v3.4s
        stp     x25, x26, [sp, #32]
        stp     x27, x28, [sp, #48]
        add     v9.4s, v3.4s, v17.4s
        mul     x29, x2, x10
        umulh   x2, x2, x10
        sub     v9.4s, v9.4s, v8.4s
        mul     x10, x3, x13
        add     v3.4s, v3.4s, v8.4s
        umulh   x3, x3, x13
        subs    x10, x29, x10
        trn1    v3.4s, v9.4s, v3.4s
        sbc     x3, x2, x3
        mul     x13, x4, x12
        rev64   v8.4s, v4.4s
        umulh   x4, x4, x12
        subs    x10, x10, x13
        add     v9.4s, v4.4s, v16.4s
        sbc     x3, x3, x4
        sub     v9.4s, v9.4s, v8.4s
        mul     x4, x5, x11
        umulh   x5, x5, x11
        add     v4.4s, v4.4s, v8.4s
        subs    x4, x10, x4
        sbc     x3, x3, x5
        trn1    v4.4s, v9.4s, v4.4s
        mul     x5, x22, x28
        rev64   v8.4s, v5.4s
        umulh   x10, x22, x28
        mul     x11, x23, x27
        add     v9.4s, v5.4s, v17.4s
        umulh   x12, x23, x27
        adds    x5, x5, x11
        sub     v9.4s, v9.4s, v8.4s
        adc     x10, x10, x12
        add     v5.4s, v5.4s, v8.4s
        mul     x11, x24, x26
        umulh   x12, x24, x26
        trn1    v5.4s, v9.4s, v5.4s
        adds    x5, x5, x11
        adc     x10, x10, x12
        rev64   v8.4s, v6.4s
        adds    x4, x4, x5
        adc     x3, x3, x10
        add     v9.4s, v6.4s, v17.4s
        subs    x5, x5, x29
        sub     v9.4s, v9.4s, v8.4s
        sbc     x2, x10, x2
        mul     x10, x21, x25
        add     v6.4s, v6.4s, v8.4s
        umulh   x11, x21, x25
        adds    x5, x5, x10
        trn1    v6.4s, v9.4s, v6.4s
        adc     x2, x2, x11
        rev64   v8.4s, v7.4s
        mul     x10, x6, x14
        umulh   x6, x6, x14
        add     v9.4s, v7.4s, v17.4s
        adds    x4, x4, x10
        adc     x3, x3, x6
        sub     v9.4s, v9.4s, v8.4s
        mul     x6, x7, x17
        add     v7.4s, v7.4s, v8.4s
        umulh   x7, x7, x17
        adds    x5, x5, x6
        trn1    v7.4s, v9.4s, v7.4s
        adc     x2, x2, x7
        mul     x6, x8, x16
        movi    v8.2d, #0xffffffffffffffff
        umulh   x7, x8, x16
        adds    x5, x5, x6
        ushr    v8.4s, v8.4s, #4
        adc     x2, x2, x7
        ushr    v9.4s, v0.4s, #28
        mul     x6, x9, x15
        umulh   x7, x9, x15
        ushr    v10.4s, v1.4s, #28
        adds    x5, x5, x6
        adc     x2, x2, x7
        ushr    v11.4s, v2.4s, #28
        and     x6, x4, #0xffffffffffffff
        ushr    v12.4s, v3.4s, #28
        extr    x3, x3, x4, #56
        and     x4, x5, #0xffffffffffffff
        ushr    v13.4s, v4.4s, #28
        extr    x2, x2, x5, #56
        ldp     x5, x7, [x0, #448]
        ushr    v14.4s, v5.4s, #28
        ldp     x8, x9, [sp, #128]
        ushr    v15.4s, v6.4s, #28
        mul     x10, x5, x9
        umulh   x5, x5, x9
        ushr    v16.4s, v7.4s, #28
        mul     x9, x7, x8
        umulh   x7, x7, x8
        and     v0.16b, v0.16b, v8.16b
        adds    x8, x10, x9
        and     v1.16b, v1.16b, v8.16b
        adc     x5, x5, x7
        ldp     x7, x9, [x0, #464]
        and     v2.16b, v2.16b, v8.16b
        ldp     x10, x11, [sp, #144]
        mul     x12, x7, x11
        and     v3.16b, v3.16b, v8.16b
        umulh   x7, x7, x11
        subs    x11, x8, x12
        and     v4.16b, v4.16b, v8.16b
        sbc     x7, x5, x7
        and     v5.16b, v5.16b, v8.16b
        mul     x12, x9, x10
        umulh   x9, x9, x10
        and     v6.16b, v6.16b, v8.16b
        subs    x10, x11, x12
        sbc     x7, x7, x9
        and     v7.16b, v7.16b, v8.16b
        ldp     x9, x11, [sp, #16]
        ext     v8.16b, v16.16b, v9.16b, #8
        ldp     x12, x13, [sp, #48]
        mul     x14, x9, x13
        add     v0.4s, v0.4s, v8.4s
        umulh   x9, x9, x13
        mul     x13, x11, x12
        ext     v8.16b, v9.16b, v10.16b, #8
        umulh   x11, x11, x12
        add     v1.4s, v1.4s, v8.4s
        adds    x12, x14, x13
        adc     x9, x9, x11
        ext     v8.16b, v10.16b, v11.16b, #8
        adds    x10, x10, x12
        adc     x7, x7, x9
        add     v2.4s, v2.4s, v8.4s
        subs    x8, x12, x8
        sbc     x5, x9, x5
        ext     v8.16b, v11.16b, v12.16b, #8
        ldp     x9, x11, [sp, #0]
        add     v3.4s, v3.4s, v8.4s
        ldp     x12, x13, [sp, #32]
        mul     x14, x9, x13
        add     v8.4s, v12.4s, v16.4s
        umulh   x9, x9, x13
        adds    x8, x8, x14
        ext     v8.16b, v8.16b, v13.16b, #8
        adc     x5, x5, x9
        add     v4.4s, v4.4s, v8.4s
        mul     x9, x11, x12
        umulh   x11, x11, x12
        ext     v8.16b, v13.16b, v14.16b, #8
        adds    x8, x8, x9
        adc     x5, x5, x11
        add     v5.4s, v5.4s, v8.4s
        ldp     x9, x11, [x0, #480]
        ext     v8.16b, v14.16b, v15.16b, #8
        ldp     x12, x13, [sp, #160]
        mul     x14, x9, x13
        add     v6.4s, v6.4s, v8.4s
        umulh   x9, x9, x13
        adds    x10, x10, x14
        ext     v8.16b, v15.16b, v16.16b, #8
        adc     x7, x7, x9
        mul     x9, x11, x12
        add     v7.4s, v7.4s, v8.4s
        umulh   x11, x11, x12
        add     v8.4s, v0.4s, v4.4s
        adds    x9, x10, x9
        adc     x7, x7, x11
        add     v9.4s, v1.4s, v5.4s
        ldp     x10, x11, [x0, #496]
        ldp     x12, x13, [sp, #176]
        add     v10.4s, v2.4s, v6.4s
        mul     x14, x10, x13
        add     v11.4s, v3.4s, v7.4s
        umulh   x10, x10, x13
        adds    x8, x8, x14
        umull2  v12.2d, v8.4s, v11.4s
        adc     x5, x5, x10
        mul     x10, x11, x12
        umull2  v13.2d, v8.4s, v11.4s
        umulh   x11, x11, x12
        umlal   v12.2d, v9.2s, v11.2s
        adds    x8, x8, x10
        adc     x5, x5, x11
        umlal   v13.2d, v9.2s, v11.2s
        adds    x3, x9, x3
        adc     x7, x7, xzr
        umull2  v14.2d, v9.4s, v11.4s
        and     x9, x3, #0xffffffffffffff
        extr    x3, x7, x3, #56
        umull2  v15.2d, v9.4s, v11.4s
        adds    x2, x8, x2
        umlal   v14.2d, v10.2s, v11.2s
        adc     x5, x5, xzr
        and     x7, x2, #0xffffffffffffff
        umlal   v15.2d, v10.2s, v11.2s
        extr    x2, x5, x2, #56
        ldp     x5, x8, [x0, #448]
        umull2  v16.2d, v10.4s, v11.4s
        ldp     x10, x11, [sp, #144]
        umull2  v17.2d, v10.4s, v11.4s
        ldp     x12, x13, [sp, #128]
        ldp     x14, x15, [x0, #464]
        umull   v18.2d, v8.2s, v11.2s
        mul     x16, x5, x10
        umulh   x5, x5, x10
        umlal2  v12.2d, v9.4s, v10.4s
        mul     x10, x8, x13
        umlal2  v13.2d, v9.4s, v10.4s
        umulh   x8, x8, x13
        adds    x10, x16, x10
        umlal   v17.2d, v8.2s, v10.2s
        adc     x5, x5, x8
        mul     x8, x14, x12
        umlal2  v18.2d, v8.4s, v10.4s
        umulh   x12, x14, x12
        umlal   v18.2d, v9.2s, v10.2s
        adds    x8, x10, x8
        adc     x5, x5, x12
        umlal2  v13.2d, v4.4s, v7.4s
        mul     x10, x15, x11
        umulh   x11, x15, x11
        umlal   v13.2d, v5.2s, v7.2s
        subs    x10, x8, x10
        sbc     x11, x5, x11
        umlal2  v15.2d, v5.4s, v7.4s
        ldp     x12, x13, [sp, #16]
        umlal   v15.2d, v6.2s, v7.2s
        ldp     x14, x15, [sp, #48]
        mul     x16, x13, x15
        umlal2  v17.2d, v6.4s, v7.4s
        umulh   x13, x13, x15
        adds    x10, x10, x16
        umull   v19.2d, v4.2s, v7.2s
        adc     x11, x11, x13
        umlal2  v13.2d, v5.4s, v6.4s
        subs    x8, x16, x8
        sbc     x5, x13, x5
        umlal   v16.2d, v4.2s, v6.2s
        ldp     x13, x15, [sp, #0]
        ldp     x16, x17, [sp, #32]
        umlal2  v19.2d, v4.4s, v6.4s
        mul     x21, x13, x14
        umlal   v19.2d, v5.2s, v6.2s
        umulh   x13, x13, x14
        adds    x8, x8, x21
        umlal   v14.2d, v4.2s, v5.2s
        adc     x5, x5, x13
        mul     x13, x15, x17
        umlal2  v16.2d, v4.4s, v5.4s
        umulh   x14, x15, x17
        adds    x8, x8, x13
        umlal   v15.2d, v8.2s, v9.2s
        adc     x5, x5, x14
        umlal2  v17.2d, v8.4s, v9.4s
        mul     x13, x12, x16
        umulh   x12, x12, x16
        umlal   v19.2d, v0.2s, v3.2s
        adds    x8, x8, x13
        adc     x5, x5, x12
        umlsl2  v12.2d, v0.4s, v3.4s
        ldp     x12, x13, [x0, #480]
        umlsl   v12.2d, v1.2s, v3.2s
        ldp     x14, x15, [sp, #176]
        ldp     x16, x17, [sp, #160]
        umlsl2  v14.2d, v1.4s, v3.4s
        ldp     x21, x22, [x0, #496]
        mul     x23, x12, x14
        umlsl   v14.2d, v2.2s, v3.2s
        umulh   x12, x12, x14
        umlsl2  v16.2d, v2.4s, v3.4s
        adds    x10, x10, x23
        adc     x11, x11, x12
        umlsl   v18.2d, v0.2s, v3.2s
        mul     x12, x13, x17
        umulh   x13, x13, x17
        umlal   v16.2d, v0.2s, v2.2s
        adds    x10, x10, x12
        adc     x11, x11, x13
        umlal2  v19.2d, v0.4s, v2.4s
        mul     x12, x21, x16
        umlal   v19.2d, v1.2s, v2.2s
        umulh   x13, x21, x16
        adds    x10, x10, x12
        umlsl2  v12.2d, v1.4s, v2.4s
        adc     x11, x11, x13
        mul     x12, x22, x15
        umlsl   v17.2d, v0.2s, v2.2s
        umulh   x13, x22, x15
        umlsl2  v18.2d, v0.4s, v2.4s
        adds    x8, x8, x12
        adc     x5, x5, x13
        umlsl   v18.2d, v1.2s, v2.2s
        adds    x3, x10, x3
        adc     x10, x11, xzr
        umlal   v14.2d, v0.2s, v1.2s
        and     x11, x3, #0xffffffffffffff
        umlal2  v16.2d, v0.4s, v1.4s
        extr    x3, x10, x3, #56
        adds    x2, x8, x2
        umlsl   v15.2d, v0.2s, v1.2s
        adc     x5, x5, xzr
        and     x8, x2, #0xffffffffffffff
        umlsl2  v17.2d, v0.4s, v1.4s
        extr    x2, x5, x2, #56
        add     v12.2d, v12.2d, v12.2d
        ldp     x5, x10, [x0, #448]
        ldp     x12, x13, [sp, #144]
        add     v13.2d, v13.2d, v13.2d
        ldp     x14, x15, [x0, #464]
        ldp     x16, x17, [sp, #128]
        add     v14.2d, v14.2d, v14.2d
        mul     x21, x5, x13
        umulh   x5, x5, x13
        add     v15.2d, v15.2d, v15.2d
        mul     x13, x10, x12
        add     v16.2d, v16.2d, v16.2d
        umulh   x10, x10, x12
        adds    x12, x21, x13
        add     v17.2d, v17.2d, v17.2d
        adc     x5, x5, x10
        mul     x10, x14, x17
        add     v18.2d, v18.2d, v18.2d
        umulh   x13, x14, x17
        add     v19.2d, v19.2d, v19.2d
        adds    x10, x12, x10
        adc     x5, x5, x13
        umlal   v12.2d, v0.2s, v0.2s
        mul     x12, x15, x16
        umulh   x13, x15, x16
        umlal   v12.2d, v10.2s, v10.2s
        adds    x10, x10, x12
        umlal   v13.2d, v10.2s, v10.2s
        adc     x5, x5, x13
        ldp     x12, x13, [sp, #0]
        umlal   v12.2d, v4.2s, v4.2s
        ldp     x14, x15, [sp, #48]
        ldp     x16, x17, [sp, #16]
        umlal   v13.2d, v6.2s, v6.2s
        ldp     x21, x22, [sp, #32]
        mul     x23, x12, x15
        umlal   v13.2d, v8.2s, v8.2s
        umulh   x12, x12, x15
        umlal2  v14.2d, v0.4s, v0.4s
        mul     x15, x13, x14
        umulh   x13, x13, x14
        umlal2  v14.2d, v10.4s, v10.4s
        adds    x14, x23, x15
        adc     x12, x12, x13
        umlal2  v15.2d, v10.4s, v10.4s
        mul     x13, x16, x22
        umlal2  v14.2d, v4.4s, v4.4s
        umulh   x15, x16, x22
        adds    x13, x14, x13
        umlal2  v15.2d, v6.4s, v6.4s
        adc     x12, x12, x15
        mul     x14, x17, x21
        umlal2  v15.2d, v8.4s, v8.4s
        umulh   x15, x17, x21
        umlal   v16.2d, v1.2s, v1.2s
        adds    x13, x13, x14
        adc     x12, x12, x15
        umlal   v16.2d, v11.2s, v11.2s
        subs    x13, x13, x10
        sbc     x12, x12, x5
        umlal   v17.2d, v11.2s, v11.2s
        ldp     x14, x15, [x0, #480]
        ldp     x16, x17, [sp, #176]
        umlal   v16.2d, v5.2s, v5.2s
        ldp     x21, x22, [x0, #496]
        umlal   v17.2d, v7.2s, v7.2s
        ldp     x23, x24, [sp, #160]
        mul     x25, x14, x17
        umlal   v17.2d, v9.2s, v9.2s
        umulh   x14, x14, x17
        adds    x10, x10, x25
        umlal2  v19.2d, v1.4s, v1.4s
        adc     x5, x5, x14
        umlal2  v19.2d, v11.4s, v11.4s
        mul     x14, x15, x16
        umulh   x15, x15, x16
        umlal2  v18.2d, v11.4s, v11.4s
        adds    x10, x10, x14
        adc     x5, x5, x15
        umlal2  v19.2d, v5.4s, v5.4s
        mul     x14, x21, x24
        umlal2  v18.2d, v7.4s, v7.4s
        umulh   x15, x21, x24
        adds    x10, x10, x14
        umlal2  v18.2d, v9.4s, v9.4s
        adc     x5, x5, x15
        mul     x14, x22, x23
        umlsl   v13.2d, v0.2s, v0.2s
        umulh   x15, x22, x23
        umlsl   v12.2d, v2.2s, v2.2s
        adds    x10, x10, x14
        adc     x5, x5, x15
        umlsl2  v15.2d, v0.4s, v0.4s
        adds    x3, x10, x3
        adc     x5, x5, xzr
        umlsl2  v14.2d, v2.4s, v2.4s
        and     x10, x3, #0xffffffffffffff
        extr    x3, x5, x3, #56
        umlsl   v17.2d, v1.2s, v1.2s
        stp     x11, x10, [x0, #16]
        umlsl   v16.2d, v3.2s, v3.2s
        adds    x2, x13, x2
        adc     x5, x12, xzr
        umlsl2  v18.2d, v1.4s, v1.4s
        and     x10, x2, #0xffffffffffffff
        extr    x2, x5, x2, #56
        umlsl2  v19.2d, v3.4s, v3.4s
        stp     x8, x10, [x0, #48]
        ext     v20.16b, v11.16b, v11.16b, #8
        add     x3, x4, x3
        add     x3, x3, x2
        umull   v21.2d, v9.2s, v20.2s
        add     x2, x6, x2
        and     x4, x3, #0xffffffffffffff
        umull   v22.2d, v9.2s, v20.2s
        lsr     x3, x3, #56
        umull   v23.2d, v10.2s, v20.2s
        add     x3, x7, x3
        and     x5, x2, #0xffffffffffffff
        umull   v24.2d, v10.2s, v20.2s
        lsr     x2, x2, #56
        add     x2, x9, x2
        umull   v25.2d, v11.2s, v20.2s
        stp     x5, x2, [x0]
        stp     x4, x3, [x0, #32]
        umull   v26.2d, v11.2s, v20.2s
        ldp     x2, x3, [sp, #448]
        umull   v20.2d, v8.2s, v20.2s
        ldp     x4, x5, [sp, #464]
        ldp     x6, x7, [sp, #480]
        ext     v11.16b, v10.16b, v11.16b, #8
        ldp     x8, x9, [sp, #496]
        ldp     x10, x11, [x0, #384]
        umlal2  v21.2d, v9.4s, v11.4s
        ldp     x12, x13, [x0, #400]
        umlal2  v22.2d, v9.4s, v11.4s
        ldp     x14, x15, [x0, #416]
        ldp     x16, x17, [x0, #432]
        umlal   v21.2d, v10.2s, v11.2s
        add     x21, x2, x6
        add     x22, x3, x7
        umlal   v22.2d, v10.2s, v11.2s
        add     x23, x4, x8
        umlal2  v23.2d, v10.4s, v11.4s
        add     x24, x5, x9
        add     x25, x10, x14
        umlal2  v24.2d, v10.4s, v11.4s
        add     x26, x11, x15
        add     x27, x12, x16
        umlal   v26.2d, v8.2s, v11.2s
        add     x28, x13, x17
        stp     x21, x22, [sp, #0]
        umlal2  v20.2d, v8.4s, v11.4s
        stp     x23, x24, [sp, #16]
        umlal   v20.2d, v9.2s, v11.2s
        stp     x25, x26, [sp, #32]
        stp     x27, x28, [sp, #48]
        ext     v11.16b, v4.16b, v5.16b, #8
        mul     x29, x2, x10
        umulh   x2, x2, x10
        umlal   v21.2d, v4.2s, v11.2s
        mul     x10, x3, x13
        umlal2  v23.2d, v4.4s, v11.4s
        umulh   x3, x3, x13
        subs    x10, x29, x10
        ext     v11.16b, v7.16b, v7.16b, #8
        sbc     x3, x2, x3
        mul     x13, x4, x12
        umlal   v22.2d, v5.2s, v11.2s
        umulh   x4, x4, x12
        umlal   v24.2d, v6.2s, v11.2s
        subs    x10, x10, x13
        sbc     x3, x3, x4
        umlal   v26.2d, v7.2s, v11.2s
        mul     x4, x5, x11
        umulh   x5, x5, x11
        umull   v11.2d, v4.2s, v11.2s
        subs    x4, x10, x4
        sbc     x3, x3, x5
        ext     v7.16b, v6.16b, v7.16b, #8
        mul     x5, x22, x28
        umlal2  v22.2d, v5.4s, v7.4s
        umulh   x10, x22, x28
        mul     x11, x23, x27
        umlal   v22.2d, v6.2s, v7.2s
        umulh   x12, x23, x27
        adds    x5, x5, x11
        umlal2  v24.2d, v6.4s, v7.4s
        adc     x10, x10, x12
        umlal   v25.2d, v4.2s, v7.2s
        mul     x11, x24, x26
        umulh   x12, x24, x26
        umlal2  v11.2d, v4.4s, v7.4s
        adds    x5, x5, x11
        adc     x10, x10, x12
        umlal   v11.2d, v5.2s, v7.2s
        adds    x4, x4, x5
        ext     v7.16b, v8.16b, v9.16b, #8
        adc     x3, x3, x10
        subs    x5, x5, x29
        umlal   v22.2d, v8.2s, v7.2s
        sbc     x2, x10, x2
        mul     x10, x21, x25
        umlal2  v24.2d, v8.4s, v7.4s
        umulh   x11, x21, x25
        ext     v6.16b, v5.16b, v6.16b, #8
        adds    x5, x5, x10
        adc     x2, x2, x11
        umlal   v23.2d, v4.2s, v6.2s
        mul     x10, x6, x14
        umulh   x6, x6, x14
        umlal2  v25.2d, v4.4s, v6.4s
        adds    x4, x4, x10
        adc     x3, x3, x6
        umlal   v25.2d, v5.2s, v6.2s
        mul     x6, x7, x17
        umlal2  v11.2d, v5.4s, v6.4s
        umulh   x7, x7, x17
        adds    x5, x5, x6
        ext     v5.16b, v9.16b, v10.16b, #8
        adc     x2, x2, x7
        mul     x6, x8, x16
        umlal   v24.2d, v8.2s, v5.2s
        umulh   x7, x8, x16
        umlal2  v26.2d, v8.4s, v5.4s
        adds    x5, x5, x6
        adc     x2, x2, x7
        umlal   v26.2d, v9.2s, v5.2s
        mul     x6, x9, x15
        umulh   x7, x9, x15
        umlal2  v20.2d, v9.4s, v5.4s
        adds    x5, x5, x6
        ext     v5.16b, v0.16b, v1.16b, #8
        adc     x2, x2, x7
        and     x6, x4, #0xffffffffffffff
        umlal   v21.2d, v0.2s, v5.2s
        extr    x3, x3, x4, #56
        and     x4, x5, #0xffffffffffffff
        umlal2  v23.2d, v0.4s, v5.4s
        extr    x2, x2, x5, #56
        ldp     x5, x7, [sp, #448]
        umlsl   v22.2d, v0.2s, v5.2s
        ldp     x8, x9, [x0, #384]
        umlsl2  v24.2d, v0.4s, v5.4s
        mul     x10, x5, x9
        umulh   x5, x5, x9
        ext     v4.16b, v3.16b, v4.16b, #8
        mul     x9, x7, x8
        umulh   x7, x7, x8
        umlal   v11.2d, v0.2s, v4.2s
        adds    x8, x10, x9
        umlsl   v21.2d, v1.2s, v4.2s
        adc     x5, x5, x7
        ldp     x7, x9, [sp, #464]
        umlsl   v23.2d, v2.2s, v4.2s
        ldp     x10, x11, [x0, #400]
        mul     x12, x7, x11
        umlsl   v25.2d, v3.2s, v4.2s
        umulh   x7, x7, x11
        umlsl   v20.2d, v0.2s, v4.2s
        subs    x11, x8, x12
        sbc     x7, x5, x7
        ext     v3.16b, v2.16b, v3.16b, #8
        mul     x12, x9, x10
        umulh   x9, x9, x10
        umlal   v25.2d, v0.2s, v3.2s
        subs    x10, x11, x12
        sbc     x7, x7, x9
        umlal2  v11.2d, v0.4s, v3.4s
        ldp     x9, x11, [sp, #16]
        umlal   v11.2d, v1.2s, v3.2s
        ldp     x12, x13, [sp, #48]
        mul     x14, x9, x13
        umlsl2  v21.2d, v1.4s, v3.4s
        umulh   x9, x9, x13
        mul     x13, x11, x12
        umlsl   v21.2d, v2.2s, v3.2s
        umulh   x11, x11, x12
        umlsl2  v23.2d, v2.4s, v3.4s
        adds    x12, x14, x13
        adc     x9, x9, x11
        umlsl   v26.2d, v0.2s, v3.2s
        adds    x10, x10, x12
        adc     x7, x7, x9
        umlsl2  v20.2d, v0.4s, v3.4s
        subs    x8, x12, x8
        umlsl   v20.2d, v1.2s, v3.2s
        sbc     x5, x9, x5
        ldp     x9, x11, [sp, #0]
        ext     v2.16b, v1.16b, v2.16b, #8
        ldp     x12, x13, [sp, #32]
        mul     x14, x9, x13
        umlal   v23.2d, v0.2s, v2.2s
        umulh   x9, x9, x13
        umlal2  v25.2d, v0.4s, v2.4s
        adds    x8, x8, x14
        adc     x5, x5, x9
        umlal   v25.2d, v1.2s, v2.2s
        mul     x9, x11, x12
        umulh   x11, x11, x12
        umlal2  v11.2d, v1.4s, v2.4s
        adds    x8, x8, x9
        adc     x5, x5, x11
        umlsl   v24.2d, v0.2s, v2.2s
        ldp     x9, x11, [sp, #480]
        umlsl2  v26.2d, v0.4s, v2.4s
        ldp     x12, x13, [x0, #416]
        mul     x14, x9, x13
        umlsl   v26.2d, v1.2s, v2.2s
        umulh   x9, x9, x13
        adds    x10, x10, x14
        umlsl2  v20.2d, v1.4s, v2.4s
        adc     x7, x7, x9
        add     v0.2d, v21.2d, v21.2d
        mul     x9, x11, x12
        umulh   x11, x11, x12
        add     v1.2d, v22.2d, v22.2d
        adds    x9, x10, x9
        adc     x7, x7, x11
        add     v2.2d, v23.2d, v23.2d
        ldp     x10, x11, [sp, #496]
        add     v3.2d, v24.2d, v24.2d
        ldp     x12, x13, [x0, #432]
        mul     x14, x10, x13
        add     v4.2d, v25.2d, v25.2d
        umulh   x10, x10, x13
        adds    x8, x8, x14
        add     v5.2d, v26.2d, v26.2d
        adc     x5, x5, x10
        mul     x10, x11, x12
        add     v6.2d, v20.2d, v20.2d
        umulh   x11, x11, x12
        add     v7.2d, v11.2d, v11.2d
        adds    x8, x8, x10
        adc     x5, x5, x11
        movi    v8.2d, #0xffffffff
        adds    x3, x9, x3
        adc     x7, x7, xzr
        ushr    v8.2d, v8.2d, #4
        and     x9, x3, #0xffffffffffffff
        usra    v0.2d, v12.2d, #28
        extr    x3, x7, x3, #56
        adds    x2, x8, x2
        and     v9.16b, v12.16b, v8.16b
        adc     x5, x5, xzr
        and     x7, x2, #0xffffffffffffff
        usra    v1.2d, v13.2d, #28
        extr    x2, x5, x2, #56
        and     v10.16b, v13.16b, v8.16b
        ldp     x5, x8, [sp, #448]
        ldp     x10, x11, [x0, #400]
        usra    v14.2d, v0.2d, #28
        ldp     x12, x13, [x0, #384]
        ldp     x14, x15, [sp, #464]
        and     v0.16b, v0.16b, v8.16b
        mul     x16, x5, x10
        umulh   x5, x5, x10
        usra    v15.2d, v1.2d, #28
        mul     x10, x8, x13
        and     v1.16b, v1.16b, v8.16b
        umulh   x8, x8, x13
        adds    x10, x16, x10
        usra    v2.2d, v14.2d, #28
        adc     x5, x5, x8
        mul     x8, x14, x12
        and     v11.16b, v14.16b, v8.16b
        umulh   x12, x14, x12
        usra    v3.2d, v15.2d, #28
        adds    x8, x10, x8
        adc     x5, x5, x12
        and     v12.16b, v15.16b, v8.16b
        mul     x10, x15, x11
        umulh   x11, x15, x11
        usra    v16.2d, v2.2d, #28
        subs    x10, x8, x10
        and     v2.16b, v2.16b, v8.16b
        sbc     x11, x5, x11
        ldp     x12, x13, [sp, #16]
        usra    v17.2d, v3.2d, #28
        ldp     x14, x15, [sp, #48]
        mul     x16, x13, x15
        and     v3.16b, v3.16b, v8.16b
        umulh   x13, x13, x15
        adds    x10, x10, x16
        usra    v4.2d, v16.2d, #28
        adc     x11, x11, x13
        and     v13.16b, v16.16b, v8.16b
        subs    x8, x16, x8
        sbc     x5, x13, x5
        usra    v5.2d, v17.2d, #28
        ldp     x13, x15, [sp, #0]
        ldp     x16, x17, [sp, #32]
        and     v14.16b, v17.16b, v8.16b
        mul     x21, x13, x14
        usra    v19.2d, v4.2d, #28
        umulh   x13, x13, x14
        adds    x8, x8, x21
        and     v4.16b, v4.16b, v8.16b
        adc     x5, x5, x13
        mul     x13, x15, x17
        usra    v18.2d, v5.2d, #28
        umulh   x14, x15, x17
        and     v5.16b, v5.16b, v8.16b
        adds    x8, x8, x13
        adc     x5, x5, x14
        usra    v7.2d, v19.2d, #28
        mul     x13, x12, x16
        umulh   x12, x12, x16
        and     v15.16b, v19.16b, v8.16b
        adds    x8, x8, x13
        usra    v6.2d, v18.2d, #28
        adc     x5, x5, x12
        ldp     x12, x13, [sp, #480]
        and     v16.16b, v18.16b, v8.16b
        ldp     x14, x15, [x0, #432]
        ldp     x16, x17, [x0, #416]
        usra    v10.2d, v7.2d, #28
        ldp     x21, x22, [sp, #496]
        mul     x23, x12, x14
        usra    v10.2d, v6.2d, #28
        umulh   x12, x12, x14
        usra    v9.2d, v6.2d, #28
        adds    x10, x10, x23
        adc     x11, x11, x12
        and     v7.16b, v7.16b, v8.16b
        mul     x12, x13, x17
        umulh   x13, x13, x17
        and     v6.16b, v6.16b, v8.16b
        adds    x10, x10, x12
        usra    v0.2d, v9.2d, #28
        adc     x11, x11, x13
        mul     x12, x21, x16
        and     v9.16b, v9.16b, v8.16b
        umulh   x13, x21, x16
        adds    x10, x10, x12
        usra    v1.2d, v10.2d, #28
        adc     x11, x11, x13
        and     v8.16b, v10.16b, v8.16b
        mul     x12, x22, x15
        umulh   x13, x22, x15
        sli     v9.2d, v0.2d, #28
        adds    x8, x8, x12
        adc     x5, x5, x13
        sli     v11.2d, v2.2d, #28
        adds    x3, x10, x3
        adc     x10, x11, xzr
        sli     v13.2d, v4.2d, #28
        and     x11, x3, #0xffffffffffffff
        sli     v15.2d, v7.2d, #28
        extr    x3, x10, x3, #56
        adds    x2, x8, x2
        sli     v8.2d, v1.2d, #28
        adc     x5, x5, xzr
        and     x8, x2, #0xffffffffffffff
        sli     v12.2d, v3.2d, #28
        extr    x2, x5, x2, #56
        sli     v14.2d, v5.2d, #28
        ldp     x5, x10, [sp, #448]
        ldp     x12, x13, [x0, #400]
        sli     v16.2d, v6.2d, #28
        ldp     x14, x15, [sp, #464]
        ldp     x16, x17, [x0, #384]
        trn1    v0.2d, v9.2d, v11.2d
        mul     x21, x5, x13
        trn1    v1.2d, v13.2d, v15.2d
        umulh   x5, x5, x13
        mul     x13, x10, x12
        trn1    v2.2d, v8.2d, v12.2d
        umulh   x10, x10, x12
        adds    x12, x21, x13
        trn1    v3.2d, v14.2d, v16.2d
        adc     x5, x5, x10
        mul     x10, x14, x17
        stp     q0, q1, [sp, #192]
        umulh   x13, x14, x17
        stp     q2, q3, [sp, #224]
        adds    x10, x12, x10
        adc     x5, x5, x13
        trn2    v0.2d, v9.2d, v11.2d
        mul     x12, x15, x16
        umulh   x13, x15, x16
        trn2    v1.2d, v13.2d, v15.2d
        adds    x10, x10, x12
        trn2    v2.2d, v8.2d, v12.2d
        adc     x5, x5, x13
        ldp     x12, x13, [sp, #0]
        trn2    v3.2d, v14.2d, v16.2d
        ldp     x14, x15, [sp, #48]
        ldp     x16, x17, [sp, #16]
        stp     q0, q1, [x0, #128]
        ldp     x21, x22, [sp, #32]
        stp     q2, q3, [x0, #160]
        mul     x23, x12, x15
        umulh   x12, x12, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x23, x15
        adc     x12, x12, x13
        mul     x13, x16, x22
        umulh   x15, x16, x22
        adds    x13, x14, x13
        adc     x12, x12, x15
        mul     x14, x17, x21
        umulh   x15, x17, x21
        adds    x13, x13, x14
        adc     x12, x12, x15
        subs    x13, x13, x10
        sbc     x12, x12, x5
        ldp     x14, x15, [sp, #480]
        ldp     x16, x17, [x0, #432]
        ldp     x21, x22, [sp, #496]
        ldp     x23, x24, [x0, #416]
        mul     x25, x14, x17
        umulh   x14, x14, x17
        adds    x10, x10, x25
        adc     x5, x5, x14
        mul     x14, x15, x16
        umulh   x15, x15, x16
        adds    x10, x10, x14
        adc     x5, x5, x15
        mul     x14, x21, x24
        umulh   x15, x21, x24
        adds    x10, x10, x14
        adc     x5, x5, x15
        mul     x14, x22, x23
        umulh   x15, x22, x23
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
        ldp     x2, x3, [x0, #256]
        ldp     x4, x5, [x0, #272]
        ldp     x6, x7, [x0, #288]
        ldp     x8, x9, [x0, #304]
        ldp     x10, x11, [sp, #192]
        ldp     x12, x13, [sp, #208]
        ldp     x14, x15, [sp, #224]
        ldp     x16, x17, [sp, #240]
        add     x21, x2, x6
        add     x22, x3, x7
        add     x23, x4, x8
        add     x24, x5, x9
        add     x25, x10, x14
        add     x26, x11, x15
        add     x27, x12, x16
        add     x28, x13, x17
        stp     x21, x22, [sp, #0]
        stp     x23, x24, [sp, #16]
        stp     x25, x26, [sp, #32]
        stp     x27, x28, [sp, #48]
        mul     x29, x2, x10
        umulh   x2, x2, x10
        mul     x10, x3, x13
        umulh   x3, x3, x13
        subs    x10, x29, x10
        sbc     x3, x2, x3
        mul     x13, x4, x12
        umulh   x4, x4, x12
        subs    x10, x10, x13
        sbc     x3, x3, x4
        mul     x4, x5, x11
        umulh   x5, x5, x11
        subs    x4, x10, x4
        sbc     x3, x3, x5
        mul     x5, x22, x28
        umulh   x10, x22, x28
        mul     x11, x23, x27
        umulh   x12, x23, x27
        adds    x5, x5, x11
        adc     x10, x10, x12
        mul     x11, x24, x26
        umulh   x12, x24, x26
        adds    x5, x5, x11
        adc     x10, x10, x12
        adds    x4, x4, x5
        adc     x3, x3, x10
        subs    x5, x5, x29
        sbc     x2, x10, x2
        mul     x10, x21, x25
        umulh   x11, x21, x25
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
        ldp     x5, x7, [x0, #256]
        ldp     x8, x9, [sp, #192]
        mul     x10, x5, x9
        umulh   x5, x5, x9
        mul     x9, x7, x8
        umulh   x7, x7, x8
        adds    x8, x10, x9
        adc     x5, x5, x7
        ldp     x7, x9, [x0, #272]
        ldp     x10, x11, [sp, #208]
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
        ldp     x9, x11, [x0, #288]
        ldp     x12, x13, [sp, #224]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        adds    x10, x10, x14
        adc     x7, x7, x9
        mul     x9, x11, x12
        umulh   x11, x11, x12
        adds    x9, x10, x9
        adc     x7, x7, x11
        ldp     x10, x11, [x0, #304]
        ldp     x12, x13, [sp, #240]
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
        ldp     x5, x8, [x0, #256]
        ldp     x10, x11, [sp, #208]
        ldp     x12, x13, [sp, #192]
        ldp     x14, x15, [x0, #272]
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
        mul     x21, x13, x14
        umulh   x13, x13, x14
        adds    x8, x8, x21
        adc     x5, x5, x13
        mul     x13, x15, x17
        umulh   x14, x15, x17
        adds    x8, x8, x13
        adc     x5, x5, x14
        mul     x13, x12, x16
        umulh   x12, x12, x16
        adds    x8, x8, x13
        adc     x5, x5, x12
        ldp     x12, x13, [x0, #288]
        ldp     x14, x15, [sp, #240]
        ldp     x16, x17, [sp, #224]
        ldp     x21, x22, [x0, #304]
        mul     x23, x12, x14
        umulh   x12, x12, x14
        adds    x10, x10, x23
        adc     x11, x11, x12
        mul     x12, x13, x17
        umulh   x13, x13, x17
        adds    x10, x10, x12
        adc     x11, x11, x13
        mul     x12, x21, x16
        umulh   x13, x21, x16
        adds    x10, x10, x12
        adc     x11, x11, x13
        mul     x12, x22, x15
        umulh   x13, x22, x15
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
        ldp     x5, x10, [x0, #256]
        ldp     x12, x13, [sp, #208]
        ldp     x14, x15, [x0, #272]
        ldp     x16, x17, [sp, #192]
        mul     x21, x5, x13
        umulh   x5, x5, x13
        mul     x13, x10, x12
        umulh   x10, x10, x12
        adds    x12, x21, x13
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
        ldp     x21, x22, [sp, #32]
        mul     x23, x12, x15
        umulh   x12, x12, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x23, x15
        adc     x12, x12, x13
        mul     x13, x16, x22
        umulh   x15, x16, x22
        adds    x13, x14, x13
        adc     x12, x12, x15
        mul     x14, x17, x21
        umulh   x15, x17, x21
        adds    x13, x13, x14
        adc     x12, x12, x15
        subs    x13, x13, x10
        sbc     x12, x12, x5
        ldp     x14, x15, [x0, #288]
        ldp     x16, x17, [sp, #240]
        ldp     x21, x22, [x0, #304]
        ldp     x23, x24, [sp, #224]
        mul     x25, x14, x17
        umulh   x14, x14, x17
        adds    x10, x10, x25
        adc     x5, x5, x14
        mul     x14, x15, x16
        umulh   x15, x15, x16
        adds    x10, x10, x14
        adc     x5, x5, x15
        mul     x14, x21, x24
        umulh   x15, x21, x24
        adds    x10, x10, x14
        adc     x5, x5, x15
        mul     x14, x22, x23
        umulh   x15, x22, x23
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

        sub     x19, x19, #1
        cmp     x19, #2
        bcs     Lcurve448_x448_alt_scalarloop

// Multiplex into (xn,zn) and do two pure doublings for the zeroed
// lowest two bits of the scalar.

        cmp     x20, xzr
        ldp     x2, x3, [x0, #128]
        ldp     x4, x5, [x0]
        csel    x2, x2, x4, ne
        csel    x3, x3, x5, ne
        stp     x2, x3, [x0]
        ldp     x2, x3, [x0, #144]
        ldp     x4, x5, [x0, #16]
        csel    x2, x2, x4, ne
        csel    x3, x3, x5, ne
        stp     x2, x3, [x0, #16]
        ldp     x2, x3, [x0, #160]
        ldp     x4, x5, [x0, #32]
        csel    x2, x2, x4, ne
        csel    x3, x3, x5, ne
        stp     x2, x3, [x0, #32]
        ldp     x2, x3, [x0, #176]
        ldp     x4, x5, [x0, #48]
        csel    x2, x2, x4, ne
        csel    x3, x3, x5, ne
        stp     x2, x3, [x0, #48]
        ldp     x2, x3, [x0, #192]
        ldp     x4, x5, [x0, #64]
        csel    x2, x2, x4, ne
        csel    x3, x3, x5, ne
        stp     x2, x3, [x0, #64]
        ldp     x2, x3, [x0, #208]
        ldp     x4, x5, [x0, #80]
        csel    x2, x2, x4, ne
        csel    x3, x3, x5, ne
        stp     x2, x3, [x0, #80]
        ldp     x2, x3, [x0, #224]
        ldp     x4, x5, [x0, #96]
        csel    x2, x2, x4, ne
        csel    x3, x3, x5, ne
        stp     x2, x3, [x0, #96]
        ldp     x2, x3, [x0, #240]
        ldp     x4, x5, [x0, #112]
        csel    x2, x2, x4, ne
        csel    x3, x3, x5, ne
        stp     x2, x3, [x0, #112]
        CFI_BL(Lcurve448_x448_alt_double)
        CFI_BL(Lcurve448_x448_alt_double)

// Convert zn to a 7-word (not necessarily reduced) value and invert it

        ldp     x2, x3, [x0, #64]
        ldp     x4, x5, [x0, #80]
        ldp     x6, x7, [x0, #96]
        ldp     x8, x9, [x0, #112]
        lsr     x10, x9, #56
        mov     x11, #0x100000000
        adds    x2, x2, x3, lsl #56
        lsr     x3, x3, #8
        lsl     x12, x4, #48
        adcs    x3, x3, x12
        lsr     x4, x4, #16
        lsl     x12, x5, #40
        adcs    x4, x4, x12
        lsr     x5, x5, #24
        lsl     x12, x6, #32
        adcs    x5, x5, x12
        lsr     x6, x6, #32
        lsl     x12, x7, #24
        adcs    x6, x6, x12
        lsr     x7, x7, #40
        lsl     x12, x8, #16
        adcs    x7, x7, x12
        lsr     x8, x8, #48
        lsl     x9, x9, #8
        adcs    x8, x8, x9
        adc     x9, x10, xzr
        lsl     x10, x9, #32
        adds    x2, x2, x9
        adcs    x3, x3, xzr
        adcs    x4, x4, xzr
        adcs    x5, x5, x10
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adcs    x8, x8, xzr
        csel    x9, x11, xzr, cs
        adcs    x2, x2, xzr
        adcs    x3, x3, xzr
        adcs    x4, x4, xzr
        adc     x5, x5, x9
        add     x9, sp, #1408
        stp     x2, x3, [x9]
        stp     x4, x5, [x9, #16]
        stp     x6, x7, [x9, #32]
        str     x8, [x9, #48]
        add     x0, sp, #1408
        add     x1, sp, #1408
        CFI_BL(Lcurve448_x448_alt_bignum_inv_p448)

// The result is xn * (1/zn), fully reduced. In the degenerate case
// zn = 0 (mod p_448) the inverse gives 0, the correct result for the
// point at infinity.

        add     x0, sp, #512
        add     x2, sp, #1408
        ldp     x3, x4, [x2]
        ldp     x5, x6, [x2, #16]
        ldp     x7, x8, [x2, #32]
        ldr     x2, [x2, #48]
        and     x9, x3, #0xffffffffffffff
        extr    x3, x4, x3, #56
        and     x3, x3, #0xffffffffffffff
        extr    x4, x5, x4, #48
        and     x4, x4, #0xffffffffffffff
        extr    x5, x6, x5, #40
        and     x5, x5, #0xffffffffffffff
        extr    x6, x7, x6, #32
        and     x6, x6, #0xffffffffffffff
        extr    x7, x8, x7, #24
        and     x7, x7, #0xffffffffffffff
        extr    x8, x2, x8, #16
        and     x8, x8, #0xffffffffffffff
        lsr     x2, x2, #8
        stp     x9, x3, [sp, #128]
        stp     x4, x5, [sp, #144]
        stp     x6, x7, [sp, #160]
        stp     x8, x2, [sp, #176]
        ldp     x2, x3, [x0]
        ldp     x4, x5, [x0, #16]
        ldp     x6, x7, [x0, #32]
        ldp     x8, x9, [x0, #48]
        ldp     x10, x11, [sp, #128]
        ldp     x12, x13, [sp, #144]
        ldp     x14, x15, [sp, #160]
        ldp     x16, x17, [sp, #176]
        add     x21, x2, x6
        add     x22, x3, x7
        add     x23, x4, x8
        add     x24, x5, x9
        add     x25, x10, x14
        add     x26, x11, x15
        add     x27, x12, x16
        add     x28, x13, x17
        stp     x21, x22, [sp, #0]
        stp     x23, x24, [sp, #16]
        stp     x25, x26, [sp, #32]
        stp     x27, x28, [sp, #48]
        mul     x29, x2, x10
        umulh   x2, x2, x10
        mul     x10, x3, x13
        umulh   x3, x3, x13
        subs    x10, x29, x10
        sbc     x3, x2, x3
        mul     x13, x4, x12
        umulh   x4, x4, x12
        subs    x10, x10, x13
        sbc     x3, x3, x4
        mul     x4, x5, x11
        umulh   x5, x5, x11
        subs    x4, x10, x4
        sbc     x3, x3, x5
        mul     x5, x22, x28
        umulh   x10, x22, x28
        mul     x11, x23, x27
        umulh   x12, x23, x27
        adds    x5, x5, x11
        adc     x10, x10, x12
        mul     x11, x24, x26
        umulh   x12, x24, x26
        adds    x5, x5, x11
        adc     x10, x10, x12
        adds    x4, x4, x5
        adc     x3, x3, x10
        subs    x5, x5, x29
        sbc     x2, x10, x2
        mul     x10, x21, x25
        umulh   x11, x21, x25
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
        ldp     x5, x7, [x0]
        ldp     x8, x9, [sp, #128]
        mul     x10, x5, x9
        umulh   x5, x5, x9
        mul     x9, x7, x8
        umulh   x7, x7, x8
        adds    x8, x10, x9
        adc     x5, x5, x7
        ldp     x7, x9, [x0, #16]
        ldp     x10, x11, [sp, #144]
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
        ldp     x9, x11, [x0, #32]
        ldp     x12, x13, [sp, #160]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        adds    x10, x10, x14
        adc     x7, x7, x9
        mul     x9, x11, x12
        umulh   x11, x11, x12
        adds    x9, x10, x9
        adc     x7, x7, x11
        ldp     x10, x11, [x0, #48]
        ldp     x12, x13, [sp, #176]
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
        ldp     x5, x8, [x0]
        ldp     x10, x11, [sp, #144]
        ldp     x12, x13, [sp, #128]
        ldp     x14, x15, [x0, #16]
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
        mul     x21, x13, x14
        umulh   x13, x13, x14
        adds    x8, x8, x21
        adc     x5, x5, x13
        mul     x13, x15, x17
        umulh   x14, x15, x17
        adds    x8, x8, x13
        adc     x5, x5, x14
        mul     x13, x12, x16
        umulh   x12, x12, x16
        adds    x8, x8, x13
        adc     x5, x5, x12
        ldp     x12, x13, [x0, #32]
        ldp     x14, x15, [sp, #176]
        ldp     x16, x17, [sp, #160]
        ldp     x21, x22, [x0, #48]
        mul     x23, x12, x14
        umulh   x12, x12, x14
        adds    x10, x10, x23
        adc     x11, x11, x12
        mul     x12, x13, x17
        umulh   x13, x13, x17
        adds    x10, x10, x12
        adc     x11, x11, x13
        mul     x12, x21, x16
        umulh   x13, x21, x16
        adds    x10, x10, x12
        adc     x11, x11, x13
        mul     x12, x22, x15
        umulh   x13, x22, x15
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
        ldp     x5, x10, [x0]
        ldp     x12, x13, [sp, #144]
        ldp     x14, x15, [x0, #16]
        ldp     x16, x17, [sp, #128]
        mul     x21, x5, x13
        umulh   x5, x5, x13
        mul     x13, x10, x12
        umulh   x10, x10, x12
        adds    x12, x21, x13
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
        ldp     x21, x22, [sp, #32]
        mul     x23, x12, x15
        umulh   x12, x12, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x23, x15
        adc     x12, x12, x13
        mul     x13, x16, x22
        umulh   x15, x16, x22
        adds    x13, x14, x13
        adc     x12, x12, x15
        mul     x14, x17, x21
        umulh   x15, x17, x21
        adds    x13, x13, x14
        adc     x12, x12, x15
        subs    x13, x13, x10
        sbc     x12, x12, x5
        ldp     x14, x15, [x0, #32]
        ldp     x16, x17, [sp, #176]
        ldp     x21, x22, [x0, #48]
        ldp     x23, x24, [sp, #160]
        mul     x25, x14, x17
        umulh   x14, x14, x17
        adds    x10, x10, x25
        adc     x5, x5, x14
        mul     x14, x15, x16
        umulh   x15, x15, x16
        adds    x10, x10, x14
        adc     x5, x5, x15
        mul     x14, x21, x24
        umulh   x15, x21, x24
        adds    x10, x10, x14
        adc     x5, x5, x15
        mul     x14, x22, x23
        umulh   x15, x22, x23
        adds    x10, x10, x14
        adc     x5, x5, x15
        adds    x3, x10, x3
        adc     x5, x5, xzr
        and     x10, x3, #0xffffffffffffff
        extr    x3, x5, x3, #56
        stp     x11, x10, [sp, #208]
        adds    x2, x13, x2
        adc     x5, x12, xzr
        and     x10, x2, #0xffffffffffffff
        extr    x2, x5, x2, #56
        stp     x8, x10, [sp, #240]
        add     x3, x4, x3
        add     x3, x3, x2
        add     x2, x6, x2
        and     x4, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        add     x3, x7, x3
        and     x5, x2, #0xffffffffffffff
        lsr     x2, x2, #56
        add     x2, x9, x2
        stp     x5, x2, [sp, #192]
        stp     x4, x3, [sp, #224]
        ldp     x2, x3, [sp, #192]
        ldp     x4, x5, [sp, #208]
        ldp     x6, x7, [sp, #224]
        ldp     x8, x9, [sp, #240]
        lsr     x10, x9, #56
        mov     x11, #0x100000000
        adds    x2, x2, x3, lsl #56
        lsr     x3, x3, #8
        lsl     x12, x4, #48
        adcs    x3, x3, x12
        lsr     x4, x4, #16
        lsl     x12, x5, #40
        adcs    x4, x4, x12
        lsr     x5, x5, #24
        lsl     x12, x6, #32
        adcs    x5, x5, x12
        lsr     x6, x6, #32
        lsl     x12, x7, #24
        adcs    x6, x6, x12
        lsr     x7, x7, #40
        lsl     x12, x8, #16
        adcs    x7, x7, x12
        lsr     x8, x8, #48
        lsl     x9, x9, #8
        adcs    x8, x8, x9
        adc     x9, x10, xzr
        lsl     x10, x9, #32
        adds    x2, x2, x9
        adcs    x3, x3, xzr
        adcs    x4, x4, xzr
        adcs    x5, x5, x10
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adcs    x8, x8, xzr
        csel    x9, x11, xzr, cs
        adcs    x2, x2, xzr
        adcs    x3, x3, xzr
        adcs    x4, x4, xzr
        adc     x5, x5, x9
        mov     x9, #0xffffffffffffffff
        mov     x10, #0xfffffffeffffffff
        subs    x11, x2, x9
        sbcs    x12, x3, x9
        sbcs    x13, x4, x9
        sbcs    x10, x5, x10
        sbcs    x14, x6, x9
        sbcs    x15, x7, x9
        sbcs    x9, x8, x9
        csel    x2, x2, x11, cc
        csel    x3, x3, x12, cc
        csel    x4, x4, x13, cc
        csel    x5, x5, x10, cc
        csel    x6, x6, x14, cc
        csel    x7, x7, x15, cc
        csel    x8, x8, x9, cc
        ldr     x9, [sp, #1400]
        stp     x2, x3, [x9]
        stp     x4, x5, [x9, #16]
        stp     x6, x7, [x9, #32]
        str     x8, [x9, #48]

// Restore stack and registers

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

S2N_BN_SIZE_DIRECTIVE(curve448_x448_alt)

// Local subroutine: in-place doubling (xn,zn) := 2 * (xn,zn) of the
// radix-2^56 values at x0 and x0 + 64, using the caller's temporaries
// at sp + 0 ... sp + 511 and x0 + 320 ... x0 + 511:
//
//   s = xn + zn, d = xn - zn, aa = s^2, bb = d^2, p = aa - bb,
//   e = 39082 * p + bb, xn' = aa * bb, zn' = p * e

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lcurve448_x448_alt_double)

Lcurve448_x448_alt_double:
        CFI_START
        mov     x2, #0x1fffffffffffffe
        mov     x3, #0x1fffffffffffffc
        ldp     x4, x5, [x0]
        ldp     x6, x7, [x0, #64]
        add     x8, x4, x6
        add     x4, x4, x2
        sub     x4, x4, x6
        add     x6, x5, x7
        add     x5, x5, x2
        sub     x5, x5, x7
        stp     x8, x6, [x0, #320]
        stp     x4, x5, [x0, #384]
        ldp     x4, x5, [x0, #16]
        ldp     x6, x7, [x0, #80]
        add     x8, x4, x6
        add     x4, x4, x2
        sub     x4, x4, x6
        add     x6, x5, x7
        add     x5, x5, x2
        sub     x5, x5, x7
        stp     x8, x6, [x0, #336]
        stp     x4, x5, [x0, #400]
        ldp     x4, x5, [x0, #32]
        ldp     x6, x7, [x0, #96]
        add     x8, x4, x6
        add     x3, x4, x3
        sub     x3, x3, x6
        add     x4, x5, x7
        add     x5, x5, x2
        sub     x5, x5, x7
        stp     x8, x4, [x0, #352]
        stp     x3, x5, [x0, #416]
        ldp     x3, x4, [x0, #48]
        ldp     x5, x6, [x0, #112]
        add     x7, x3, x5
        add     x3, x3, x2
        sub     x3, x3, x5
        add     x5, x4, x6
        add     x2, x4, x2
        sub     x2, x2, x6
        stp     x7, x5, [x0, #368]
        stp     x3, x2, [x0, #432]
        ldp     x2, x3, [x0, #320]
        ldp     x4, x5, [x0, #336]
        ldp     x6, x7, [x0, #352]
        ldp     x8, x9, [x0, #368]
        add     x10, x2, x6
        add     x11, x3, x7
        add     x12, x4, x8
        add     x13, x5, x9
        lsl     x14, x2, #1
        lsl     x15, x3, #1
        lsl     x16, x4, #1
        lsl     x5, x5, #1
        lsl     x17, x6, #1
        lsl     x21, x7, #1
        lsl     x22, x8, #1
        lsl     x9, x9, #1
        lsl     x23, x10, #1
        lsl     x24, x11, #1
        lsl     x25, x12, #1
        lsl     x26, x13, #1
        stp     x10, x11, [sp, #0]
        stp     x12, x13, [sp, #16]
        stp     x23, x24, [sp, #32]
        stp     x25, x26, [sp, #48]
        stp     x14, x15, [sp, #64]
        stp     x16, x5, [sp, #80]
        stp     x17, x21, [sp, #96]
        stp     x22, x9, [sp, #112]
        mul     x13, x2, x2
        umulh   x2, x2, x2
        mul     x14, x3, x5
        umulh   x3, x3, x5
        subs    x5, x13, x14
        sbc     x3, x2, x3
        mul     x14, x4, x4
        umulh   x4, x4, x4
        subs    x5, x5, x14
        sbc     x3, x3, x4
        mul     x4, x11, x26
        umulh   x11, x11, x26
        mul     x14, x12, x12
        umulh   x12, x12, x12
        adds    x4, x4, x14
        adc     x11, x11, x12
        adds    x5, x5, x4
        adc     x3, x3, x11
        subs    x4, x4, x13
        sbc     x2, x11, x2
        mul     x11, x10, x10
        umulh   x10, x10, x10
        adds    x4, x4, x11
        adc     x2, x2, x10
        mul     x10, x6, x6
        umulh   x6, x6, x6
        adds    x5, x5, x10
        adc     x3, x3, x6
        mul     x6, x7, x9
        umulh   x7, x7, x9
        adds    x4, x4, x6
        adc     x2, x2, x7
        mul     x6, x8, x8
        umulh   x7, x8, x8
        adds    x4, x4, x6
        adc     x2, x2, x7
        and     x6, x5, #0xffffffffffffff
        extr    x3, x3, x5, #56
        and     x5, x4, #0xffffffffffffff
        extr    x2, x2, x4, #56
        ldp     x4, x7, [x0, #320]
        ldp     x7, x8, [sp, #64]
        mul     x7, x4, x8
        umulh   x4, x4, x8
        ldp     x8, x9, [x0, #336]
        ldp     x9, x10, [sp, #80]
        mul     x9, x8, x10
        umulh   x8, x8, x10
        subs    x9, x7, x9
        sbc     x8, x4, x8
        ldp     x10, x11, [sp, #16]
        ldp     x11, x12, [sp, #48]
        mul     x11, x10, x12
        umulh   x10, x10, x12
        adds    x9, x9, x11
        adc     x8, x8, x10
        subs    x7, x11, x7
        sbc     x4, x10, x4
        ldp     x10, x11, [sp, #0]
        ldp     x11, x12, [sp, #32]
        mul     x11, x10, x12
        umulh   x10, x10, x12
        adds    x7, x7, x11
        adc     x4, x4, x10
        ldp     x10, x11, [x0, #352]
        ldp     x11, x12, [sp, #96]
        mul     x11, x10, x12
        umulh   x10, x10, x12
        adds    x9, x9, x11
        adc     x8, x8, x10
        ldp     x10, x11, [x0, #368]
        ldp     x11, x12, [sp, #112]
        mul     x11, x10, x12
        umulh   x10, x10, x12
        adds    x7, x7, x11
        adc     x4, x4, x10
        adds    x3, x9, x3
        adc     x8, x8, xzr
        and     x9, x3, #0xffffffffffffff
        extr    x3, x8, x3, #56
        adds    x2, x7, x2
        adc     x4, x4, xzr
        and     x7, x2, #0xffffffffffffff
        extr    x2, x4, x2, #56
        ldp     x4, x8, [x0, #320]
        ldp     x10, x11, [sp, #80]
        mul     x11, x4, x10
        umulh   x4, x4, x10
        mul     x10, x8, x8
        umulh   x8, x8, x8
        adds    x10, x11, x10
        adc     x4, x4, x8
        ldp     x8, x11, [x0, #336]
        mul     x8, x11, x11
        umulh   x11, x11, x11
        subs    x8, x10, x8
        sbc     x11, x4, x11
        ldp     x12, x13, [sp, #16]
        mul     x12, x13, x13
        umulh   x13, x13, x13
        adds    x8, x8, x12
        adc     x11, x11, x13
        subs    x10, x12, x10
        sbc     x4, x13, x4
        ldp     x12, x13, [sp, #0]
        ldp     x14, x15, [sp, #48]
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x10, x10, x15
        adc     x4, x4, x12
        mul     x12, x13, x13
        umulh   x13, x13, x13
        adds    x10, x10, x12
        adc     x4, x4, x13
        ldp     x12, x13, [x0, #352]
        ldp     x14, x15, [sp, #112]
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x8, x8, x15
        adc     x11, x11, x12
        mul     x12, x13, x13
        umulh   x13, x13, x13
        adds    x8, x8, x12
        adc     x11, x11, x13
        ldp     x12, x13, [x0, #368]
        mul     x12, x13, x13
        umulh   x13, x13, x13
        adds    x10, x10, x12
        adc     x4, x4, x13
        adds    x3, x8, x3
        adc     x8, x11, xzr
        and     x11, x3, #0xffffffffffffff
        extr    x3, x8, x3, #56
        adds    x2, x10, x2
        adc     x4, x4, xzr
        and     x8, x2, #0xffffffffffffff
        extr    x2, x4, x2, #56
        ldp     x4, x10, [x0, #320]
        ldp     x12, x13, [sp, #80]
        mul     x14, x4, x13
        umulh   x4, x4, x13
        mul     x13, x10, x12
        umulh   x10, x10, x12
        adds    x12, x14, x13
        adc     x4, x4, x10
        ldp     x10, x13, [sp, #0]
        ldp     x14, x15, [sp, #48]
        mul     x16, x10, x15
        umulh   x10, x10, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x16, x15
        adc     x10, x10, x13
        subs    x13, x14, x12
        sbc     x10, x10, x4
        ldp     x14, x15, [x0, #352]
        ldp     x16, x17, [sp, #112]
        mul     x21, x14, x17
        umulh   x14, x14, x17
        adds    x12, x12, x21
        adc     x4, x4, x14
        mul     x14, x15, x16
        umulh   x15, x15, x16
        adds    x12, x12, x14
        adc     x4, x4, x15
        adds    x3, x12, x3
        adc     x4, x4, xzr
        and     x12, x3, #0xffffffffffffff
        extr    x3, x4, x3, #56
        stp     x11, x12, [x0, #464]
        adds    x2, x13, x2
        adc     x4, x10, xzr
        and     x10, x2, #0xffffffffffffff
        extr    x2, x4, x2, #56
        stp     x8, x10, [x0, #496]
        add     x3, x5, x3
        add     x3, x3, x2
        add     x2, x6, x2
        and     x4, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        add     x3, x7, x3
        and     x5, x2, #0xffffffffffffff
        lsr     x2, x2, #56
        add     x2, x9, x2
        stp     x5, x2, [x0, #448]
        stp     x4, x3, [x0, #480]
        ldp     x2, x3, [x0, #384]
        ldp     x4, x5, [x0, #400]
        ldp     x6, x7, [x0, #416]
        ldp     x8, x9, [x0, #432]
        add     x10, x2, x6
        add     x11, x3, x7
        add     x12, x4, x8
        add     x13, x5, x9
        lsl     x14, x2, #1
        lsl     x15, x3, #1
        lsl     x16, x4, #1
        lsl     x5, x5, #1
        lsl     x17, x6, #1
        lsl     x21, x7, #1
        lsl     x22, x8, #1
        lsl     x9, x9, #1
        lsl     x23, x10, #1
        lsl     x24, x11, #1
        lsl     x25, x12, #1
        lsl     x26, x13, #1
        stp     x10, x11, [sp, #0]
        stp     x12, x13, [sp, #16]
        stp     x23, x24, [sp, #32]
        stp     x25, x26, [sp, #48]
        stp     x14, x15, [sp, #64]
        stp     x16, x5, [sp, #80]
        stp     x17, x21, [sp, #96]
        stp     x22, x9, [sp, #112]
        mul     x13, x2, x2
        umulh   x2, x2, x2
        mul     x14, x3, x5
        umulh   x3, x3, x5
        subs    x5, x13, x14
        sbc     x3, x2, x3
        mul     x14, x4, x4
        umulh   x4, x4, x4
        subs    x5, x5, x14
        sbc     x3, x3, x4
        mul     x4, x11, x26
        umulh   x11, x11, x26
        mul     x14, x12, x12
        umulh   x12, x12, x12
        adds    x4, x4, x14
        adc     x11, x11, x12
        adds    x5, x5, x4
        adc     x3, x3, x11
        subs    x4, x4, x13
        sbc     x2, x11, x2
        mul     x11, x10, x10
        umulh   x10, x10, x10
        adds    x4, x4, x11
        adc     x2, x2, x10
        mul     x10, x6, x6
        umulh   x6, x6, x6
        adds    x5, x5, x10
        adc     x3, x3, x6
        mul     x6, x7, x9
        umulh   x7, x7, x9
        adds    x4, x4, x6
        adc     x2, x2, x7
        mul     x6, x8, x8
        umulh   x7, x8, x8
        adds    x4, x4, x6
        adc     x2, x2, x7
        and     x6, x5, #0xffffffffffffff
        extr    x3, x3, x5, #56
        and     x5, x4, #0xffffffffffffff
        extr    x2, x2, x4, #56
        ldp     x4, x7, [x0, #384]
        ldp     x7, x8, [sp, #64]
        mul     x7, x4, x8
        umulh   x4, x4, x8
        ldp     x8, x9, [x0, #400]
        ldp     x9, x10, [sp, #80]
        mul     x9, x8, x10
        umulh   x8, x8, x10
        subs    x9, x7, x9
        sbc     x8, x4, x8
        ldp     x10, x11, [sp, #16]
        ldp     x11, x12, [sp, #48]
        mul     x11, x10, x12
        umulh   x10, x10, x12
        adds    x9, x9, x11
        adc     x8, x8, x10
        subs    x7, x11, x7
        sbc     x4, x10, x4
        ldp     x10, x11, [sp, #0]
        ldp     x11, x12, [sp, #32]
        mul     x11, x10, x12
        umulh   x10, x10, x12
        adds    x7, x7, x11
        adc     x4, x4, x10
        ldp     x10, x11, [x0, #416]
        ldp     x11, x12, [sp, #96]
        mul     x11, x10, x12
        umulh   x10, x10, x12
        adds    x9, x9, x11
        adc     x8, x8, x10
        ldp     x10, x11, [x0, #432]
        ldp     x11, x12, [sp, #112]
        mul     x11, x10, x12
        umulh   x10, x10, x12
        adds    x7, x7, x11
        adc     x4, x4, x10
        adds    x3, x9, x3
        adc     x8, x8, xzr
        and     x9, x3, #0xffffffffffffff
        extr    x3, x8, x3, #56
        adds    x2, x7, x2
        adc     x4, x4, xzr
        and     x7, x2, #0xffffffffffffff
        extr    x2, x4, x2, #56
        ldp     x4, x8, [x0, #384]
        ldp     x10, x11, [sp, #80]
        mul     x11, x4, x10
        umulh   x4, x4, x10
        mul     x10, x8, x8
        umulh   x8, x8, x8
        adds    x10, x11, x10
        adc     x4, x4, x8
        ldp     x8, x11, [x0, #400]
        mul     x8, x11, x11
        umulh   x11, x11, x11
        subs    x8, x10, x8
        sbc     x11, x4, x11
        ldp     x12, x13, [sp, #16]
        mul     x12, x13, x13
        umulh   x13, x13, x13
        adds    x8, x8, x12
        adc     x11, x11, x13
        subs    x10, x12, x10
        sbc     x4, x13, x4
        ldp     x12, x13, [sp, #0]
        ldp     x14, x15, [sp, #48]
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x10, x10, x15
        adc     x4, x4, x12
        mul     x12, x13, x13
        umulh   x13, x13, x13
        adds    x10, x10, x12
        adc     x4, x4, x13
        ldp     x12, x13, [x0, #416]
        ldp     x14, x15, [sp, #112]
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x8, x8, x15
        adc     x11, x11, x12
        mul     x12, x13, x13
        umulh   x13, x13, x13
        adds    x8, x8, x12
        adc     x11, x11, x13
        ldp     x12, x13, [x0, #432]
        mul     x12, x13, x13
        umulh   x13, x13, x13
        adds    x10, x10, x12
        adc     x4, x4, x13
        adds    x3, x8, x3
        adc     x8, x11, xzr
        and     x11, x3, #0xffffffffffffff
        extr    x3, x8, x3, #56
        adds    x2, x10, x2
        adc     x4, x4, xzr
        and     x8, x2, #0xffffffffffffff
        extr    x2, x4, x2, #56
        ldp     x4, x10, [x0, #384]
        ldp     x12, x13, [sp, #80]
        mul     x14, x4, x13
        umulh   x4, x4, x13
        mul     x13, x10, x12
        umulh   x10, x10, x12
        adds    x12, x14, x13
        adc     x4, x4, x10
        ldp     x10, x13, [sp, #0]
        ldp     x14, x15, [sp, #48]
        mul     x16, x10, x15
        umulh   x10, x10, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x16, x15
        adc     x10, x10, x13
        subs    x13, x14, x12
        sbc     x10, x10, x4
        ldp     x14, x15, [x0, #416]
        ldp     x16, x17, [sp, #112]
        mul     x21, x14, x17
        umulh   x14, x14, x17
        adds    x12, x12, x21
        adc     x4, x4, x14
        mul     x14, x15, x16
        umulh   x15, x15, x16
        adds    x12, x12, x14
        adc     x4, x4, x15
        adds    x3, x12, x3
        adc     x4, x4, xzr
        and     x12, x3, #0xffffffffffffff
        extr    x3, x4, x3, #56
        stp     x11, x12, [sp, #144]
        adds    x2, x13, x2
        adc     x4, x10, xzr
        and     x10, x2, #0xffffffffffffff
        extr    x2, x4, x2, #56
        stp     x8, x10, [sp, #176]
        add     x3, x5, x3
        add     x3, x3, x2
        add     x2, x6, x2
        and     x4, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        add     x3, x7, x3
        and     x5, x2, #0xffffffffffffff
        lsr     x2, x2, #56
        add     x2, x9, x2
        stp     x5, x2, [sp, #128]
        stp     x4, x3, [sp, #160]
        mov     x2, #0x1fffffffffffffe
        mov     x3, #0x1fffffffffffffc
        ldp     x4, x5, [x0, #448]
        ldp     x6, x7, [sp, #128]
        add     x4, x4, x2
        sub     x4, x4, x6
        add     x5, x5, x2
        sub     x5, x5, x7
        stp     x4, x5, [sp, #448]
        ldp     x4, x5, [x0, #464]
        ldp     x6, x7, [sp, #144]
        add     x4, x4, x2
        sub     x4, x4, x6
        add     x5, x5, x2
        sub     x5, x5, x7
        stp     x4, x5, [sp, #464]
        ldp     x4, x5, [x0, #480]
        ldp     x6, x7, [sp, #160]
        add     x3, x4, x3
        sub     x3, x3, x6
        add     x4, x5, x2
        sub     x4, x4, x7
        stp     x3, x4, [sp, #480]
        ldp     x3, x4, [x0, #496]
        ldp     x5, x6, [sp, #176]
        add     x3, x3, x2
        sub     x3, x3, x5
        add     x2, x4, x2
        sub     x2, x2, x6
        stp     x3, x2, [sp, #496]
        mov     x2, #39082
        ldp     x3, x4, [sp, #448]
        ldp     x5, x6, [sp, #128]
        mul     x7, x3, x2
        umulh   x3, x3, x2
        adds    x5, x7, x5
        adc     x3, x3, xzr
        and     x7, x5, #0xffffffffffffff
        extr    x3, x3, x5, #56
        mul     x5, x4, x2
        umulh   x4, x4, x2
        adds    x5, x5, x6
        adc     x4, x4, xzr
        adds    x3, x5, x3
        adc     x4, x4, xzr
        and     x5, x3, #0xffffffffffffff
        extr    x3, x4, x3, #56
        ldp     x4, x6, [sp, #464]
        ldp     x8, x9, [sp, #144]
        mul     x10, x4, x2
        umulh   x4, x4, x2
        adds    x8, x10, x8
        adc     x4, x4, xzr
        adds    x3, x8, x3
        adc     x4, x4, xzr
        and     x8, x3, #0xffffffffffffff
        extr    x3, x4, x3, #56
        mul     x4, x6, x2
        umulh   x6, x6, x2
        adds    x4, x4, x9
        adc     x6, x6, xzr
        adds    x3, x4, x3
        adc     x4, x6, xzr
        and     x6, x3, #0xffffffffffffff
        extr    x3, x4, x3, #56
        stp     x8, x6, [x0, #400]
        ldp     x4, x6, [sp, #480]
        ldp     x8, x9, [sp, #160]
        mul     x10, x4, x2
        umulh   x4, x4, x2
        adds    x8, x10, x8
        adc     x4, x4, xzr
        adds    x3, x8, x3
        adc     x4, x4, xzr
        and     x8, x3, #0xffffffffffffff
        extr    x3, x4, x3, #56
        mul     x4, x6, x2
        umulh   x6, x6, x2
        adds    x4, x4, x9
        adc     x6, x6, xzr
        adds    x3, x4, x3
        adc     x4, x6, xzr
        and     x6, x3, #0xffffffffffffff
        extr    x3, x4, x3, #56
        ldp     x4, x9, [sp, #496]
        ldp     x10, x11, [sp, #176]
        mul     x12, x4, x2
        umulh   x4, x4, x2
        adds    x10, x12, x10
        adc     x4, x4, xzr
        adds    x3, x10, x3
        adc     x4, x4, xzr
        and     x10, x3, #0xffffffffffffff
        extr    x3, x4, x3, #56
        mul     x4, x9, x2
        umulh   x2, x9, x2
        adds    x4, x4, x11
        adc     x2, x2, xzr
        adds    x3, x4, x3
        adc     x2, x2, xzr
        and     x4, x3, #0xffffffffffffff
        extr    x2, x2, x3, #56
        stp     x10, x4, [x0, #432]
        add     x3, x7, x2
        add     x2, x8, x2
        stp     x3, x5, [x0, #384]
        stp     x2, x6, [x0, #416]
        ldp     x2, x3, [x0, #448]
        ldp     x4, x5, [x0, #464]
        ldp     x6, x7, [x0, #480]
        ldp     x8, x9, [x0, #496]
        ldp     x10, x11, [sp, #128]
        ldp     x12, x13, [sp, #144]
        ldp     x14, x15, [sp, #160]
        ldp     x16, x17, [sp, #176]
        add     x21, x2, x6
        add     x22, x3, x7
        add     x23, x4, x8
        add     x24, x5, x9
        add     x25, x10, x14
        add     x26, x11, x15
        add     x27, x12, x16
        add     x28, x13, x17
        stp     x21, x22, [sp, #0]
        stp     x23, x24, [sp, #16]
        stp     x25, x26, [sp, #32]
        stp     x27, x28, [sp, #48]
        mul     x29, x2, x10
        umulh   x2, x2, x10
        mul     x10, x3, x13
        umulh   x3, x3, x13
        subs    x10, x29, x10
        sbc     x3, x2, x3
        mul     x13, x4, x12
        umulh   x4, x4, x12
        subs    x10, x10, x13
        sbc     x3, x3, x4
        mul     x4, x5, x11
        umulh   x5, x5, x11
        subs    x4, x10, x4
        sbc     x3, x3, x5
        mul     x5, x22, x28
        umulh   x10, x22, x28
        mul     x11, x23, x27
        umulh   x12, x23, x27
        adds    x5, x5, x11
        adc     x10, x10, x12
        mul     x11, x24, x26
        umulh   x12, x24, x26
        adds    x5, x5, x11
        adc     x10, x10, x12
        adds    x4, x4, x5
        adc     x3, x3, x10
        subs    x5, x5, x29
        sbc     x2, x10, x2
        mul     x10, x21, x25
        umulh   x11, x21, x25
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
        ldp     x5, x7, [x0, #448]
        ldp     x8, x9, [sp, #128]
        mul     x10, x5, x9
        umulh   x5, x5, x9
        mul     x9, x7, x8
        umulh   x7, x7, x8
        adds    x8, x10, x9
        adc     x5, x5, x7
        ldp     x7, x9, [x0, #464]
        ldp     x10, x11, [sp, #144]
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
        ldp     x9, x11, [x0, #480]
        ldp     x12, x13, [sp, #160]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        adds    x10, x10, x14
        adc     x7, x7, x9
        mul     x9, x11, x12
        umulh   x11, x11, x12
        adds    x9, x10, x9
        adc     x7, x7, x11
        ldp     x10, x11, [x0, #496]
        ldp     x12, x13, [sp, #176]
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
        ldp     x5, x8, [x0, #448]
        ldp     x10, x11, [sp, #144]
        ldp     x12, x13, [sp, #128]
        ldp     x14, x15, [x0, #464]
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
        mul     x21, x13, x14
        umulh   x13, x13, x14
        adds    x8, x8, x21
        adc     x5, x5, x13
        mul     x13, x15, x17
        umulh   x14, x15, x17
        adds    x8, x8, x13
        adc     x5, x5, x14
        mul     x13, x12, x16
        umulh   x12, x12, x16
        adds    x8, x8, x13
        adc     x5, x5, x12
        ldp     x12, x13, [x0, #480]
        ldp     x14, x15, [sp, #176]
        ldp     x16, x17, [sp, #160]
        ldp     x21, x22, [x0, #496]
        mul     x23, x12, x14
        umulh   x12, x12, x14
        adds    x10, x10, x23
        adc     x11, x11, x12
        mul     x12, x13, x17
        umulh   x13, x13, x17
        adds    x10, x10, x12
        adc     x11, x11, x13
        mul     x12, x21, x16
        umulh   x13, x21, x16
        adds    x10, x10, x12
        adc     x11, x11, x13
        mul     x12, x22, x15
        umulh   x13, x22, x15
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
        ldp     x5, x10, [x0, #448]
        ldp     x12, x13, [sp, #144]
        ldp     x14, x15, [x0, #464]
        ldp     x16, x17, [sp, #128]
        mul     x21, x5, x13
        umulh   x5, x5, x13
        mul     x13, x10, x12
        umulh   x10, x10, x12
        adds    x12, x21, x13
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
        ldp     x21, x22, [sp, #32]
        mul     x23, x12, x15
        umulh   x12, x12, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x23, x15
        adc     x12, x12, x13
        mul     x13, x16, x22
        umulh   x15, x16, x22
        adds    x13, x14, x13
        adc     x12, x12, x15
        mul     x14, x17, x21
        umulh   x15, x17, x21
        adds    x13, x13, x14
        adc     x12, x12, x15
        subs    x13, x13, x10
        sbc     x12, x12, x5
        ldp     x14, x15, [x0, #480]
        ldp     x16, x17, [sp, #176]
        ldp     x21, x22, [x0, #496]
        ldp     x23, x24, [sp, #160]
        mul     x25, x14, x17
        umulh   x14, x14, x17
        adds    x10, x10, x25
        adc     x5, x5, x14
        mul     x14, x15, x16
        umulh   x15, x15, x16
        adds    x10, x10, x14
        adc     x5, x5, x15
        mul     x14, x21, x24
        umulh   x15, x21, x24
        adds    x10, x10, x14
        adc     x5, x5, x15
        mul     x14, x22, x23
        umulh   x15, x22, x23
        adds    x10, x10, x14
        adc     x5, x5, x15
        adds    x3, x10, x3
        adc     x5, x5, xzr
        and     x10, x3, #0xffffffffffffff
        extr    x3, x5, x3, #56
        stp     x11, x10, [x0, #16]
        adds    x2, x13, x2
        adc     x5, x12, xzr
        and     x10, x2, #0xffffffffffffff
        extr    x2, x5, x2, #56
        stp     x8, x10, [x0, #48]
        add     x3, x4, x3
        add     x3, x3, x2
        add     x2, x6, x2
        and     x4, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        add     x3, x7, x3
        and     x5, x2, #0xffffffffffffff
        lsr     x2, x2, #56
        add     x2, x9, x2
        stp     x5, x2, [x0]
        stp     x4, x3, [x0, #32]
        ldp     x2, x3, [sp, #448]
        ldp     x4, x5, [sp, #464]
        ldp     x6, x7, [sp, #480]
        ldp     x8, x9, [sp, #496]
        ldp     x10, x11, [x0, #384]
        ldp     x12, x13, [x0, #400]
        ldp     x14, x15, [x0, #416]
        ldp     x16, x17, [x0, #432]
        add     x21, x2, x6
        add     x22, x3, x7
        add     x23, x4, x8
        add     x24, x5, x9
        add     x25, x10, x14
        add     x26, x11, x15
        add     x27, x12, x16
        add     x28, x13, x17
        stp     x21, x22, [sp, #0]
        stp     x23, x24, [sp, #16]
        stp     x25, x26, [sp, #32]
        stp     x27, x28, [sp, #48]
        mul     x29, x2, x10
        umulh   x2, x2, x10
        mul     x10, x3, x13
        umulh   x3, x3, x13
        subs    x10, x29, x10
        sbc     x3, x2, x3
        mul     x13, x4, x12
        umulh   x4, x4, x12
        subs    x10, x10, x13
        sbc     x3, x3, x4
        mul     x4, x5, x11
        umulh   x5, x5, x11
        subs    x4, x10, x4
        sbc     x3, x3, x5
        mul     x5, x22, x28
        umulh   x10, x22, x28
        mul     x11, x23, x27
        umulh   x12, x23, x27
        adds    x5, x5, x11
        adc     x10, x10, x12
        mul     x11, x24, x26
        umulh   x12, x24, x26
        adds    x5, x5, x11
        adc     x10, x10, x12
        adds    x4, x4, x5
        adc     x3, x3, x10
        subs    x5, x5, x29
        sbc     x2, x10, x2
        mul     x10, x21, x25
        umulh   x11, x21, x25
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
        ldp     x5, x7, [sp, #448]
        ldp     x8, x9, [x0, #384]
        mul     x10, x5, x9
        umulh   x5, x5, x9
        mul     x9, x7, x8
        umulh   x7, x7, x8
        adds    x8, x10, x9
        adc     x5, x5, x7
        ldp     x7, x9, [sp, #464]
        ldp     x10, x11, [x0, #400]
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
        ldp     x9, x11, [sp, #480]
        ldp     x12, x13, [x0, #416]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        adds    x10, x10, x14
        adc     x7, x7, x9
        mul     x9, x11, x12
        umulh   x11, x11, x12
        adds    x9, x10, x9
        adc     x7, x7, x11
        ldp     x10, x11, [sp, #496]
        ldp     x12, x13, [x0, #432]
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
        ldp     x5, x8, [sp, #448]
        ldp     x10, x11, [x0, #400]
        ldp     x12, x13, [x0, #384]
        ldp     x14, x15, [sp, #464]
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
        mul     x21, x13, x14
        umulh   x13, x13, x14
        adds    x8, x8, x21
        adc     x5, x5, x13
        mul     x13, x15, x17
        umulh   x14, x15, x17
        adds    x8, x8, x13
        adc     x5, x5, x14
        mul     x13, x12, x16
        umulh   x12, x12, x16
        adds    x8, x8, x13
        adc     x5, x5, x12
        ldp     x12, x13, [sp, #480]
        ldp     x14, x15, [x0, #432]
        ldp     x16, x17, [x0, #416]
        ldp     x21, x22, [sp, #496]
        mul     x23, x12, x14
        umulh   x12, x12, x14
        adds    x10, x10, x23
        adc     x11, x11, x12
        mul     x12, x13, x17
        umulh   x13, x13, x17
        adds    x10, x10, x12
        adc     x11, x11, x13
        mul     x12, x21, x16
        umulh   x13, x21, x16
        adds    x10, x10, x12
        adc     x11, x11, x13
        mul     x12, x22, x15
        umulh   x13, x22, x15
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
        ldp     x5, x10, [sp, #448]
        ldp     x12, x13, [x0, #400]
        ldp     x14, x15, [sp, #464]
        ldp     x16, x17, [x0, #384]
        mul     x21, x5, x13
        umulh   x5, x5, x13
        mul     x13, x10, x12
        umulh   x10, x10, x12
        adds    x12, x21, x13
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
        ldp     x21, x22, [sp, #32]
        mul     x23, x12, x15
        umulh   x12, x12, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x23, x15
        adc     x12, x12, x13
        mul     x13, x16, x22
        umulh   x15, x16, x22
        adds    x13, x14, x13
        adc     x12, x12, x15
        mul     x14, x17, x21
        umulh   x15, x17, x21
        adds    x13, x13, x14
        adc     x12, x12, x15
        subs    x13, x13, x10
        sbc     x12, x12, x5
        ldp     x14, x15, [sp, #480]
        ldp     x16, x17, [x0, #432]
        ldp     x21, x22, [sp, #496]
        ldp     x23, x24, [x0, #416]
        mul     x25, x14, x17
        umulh   x14, x14, x17
        adds    x10, x10, x25
        adc     x5, x5, x14
        mul     x14, x15, x16
        umulh   x15, x15, x16
        adds    x10, x10, x14
        adc     x5, x5, x15
        mul     x14, x21, x24
        umulh   x15, x21, x24
        adds    x10, x10, x14
        adc     x5, x5, x15
        mul     x14, x22, x23
        umulh   x15, x22, x23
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
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lcurve448_x448_alt_double)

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

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lcurve448_x448_alt_bignum_inv_p448)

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

Lcurve448_x448_alt_bignum_inv_p448:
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
        b       Lcurve448_x448_alt_inv_midloop

Lcurve448_x448_alt_inv_loop:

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

Lcurve448_x448_alt_inv_midloop:

        mov     x1, d
        ldr     x2, [f]
        ldr     x3, [g]
        divstep59()
        mov     d, x1

// Next iteration

        subs    i, i, #1
        bne     Lcurve448_x448_alt_inv_loop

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

S2N_BN_SIZE_DIRECTIVE(Lcurve448_x448_alt_bignum_inv_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
