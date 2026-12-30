// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// The x448 function for curve448
// Inputs scalar[7], point[7]; output res[7]
//
// extern void curve448_x448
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

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(curve448_x448)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(curve448_x448)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(curve448_x448)

        .text
        .balign 4

// Stack layout (offsets from sp in the main code). The ladder state is
// in radix 2^28 (16 limbs as 32-bit words, only weakly normalized: each
// limb may exceed 2^28 slightly) in a block pointed to by x0 throughout:
//
//   sp + 0     temporaries of the main loop and the doubling (1472 bytes)
//   sp + 1472  (= x0) xn, zn, xm, zm, then x1 (the input point) as the 16
//              doublewords x1_i * 2^32 (128 bytes)
//   sp + 1856  copy of the scalar (7 words); x1 points to it in the loop
//   sp + 1912  saved output pointer
//   sp + 1920  7-word zn, then its inverse
//
// The local subroutine for the inverse uses 304 bytes below sp.

#define NSPACE 1984

S2N_BN_SYMBOL(curve448_x448):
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

        str     x0, [sp, #1912]
        ldp     x3, x4, [x1]
        ldp     x5, x6, [x1, #16]
        ldp     x7, x8, [x1, #32]
        ldr     x9, [x1, #48]
        add     x10, sp, #1856
        stp     x3, x4, [x10]
        stp     x5, x6, [x10, #16]
        stp     x7, x8, [x10, #32]
        str     x9, [x10, #48]

// Convert the point x coordinate to radix 2^28 without reducing it
// modulo p_448 (all values are only weakly reduced); set (xm,zm) = (x,1)
// and (xn,zn) = (x,1), keep x * 2^32 limbwise for the main loop, then
// double (xn,zn) in place to handle bit 447.

        add     x0, sp, #1472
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
        and     x11, x10, #0xfffffff
        lsr     x10, x10, #28
        add     x12, x11, x10, lsl #32
        lsl     x11, x11, #32
        lsl     x10, x10, #32
        and     x13, x3, #0xfffffff
        lsr     x3, x3, #28
        add     x14, x13, x3, lsl #32
        lsl     x13, x13, #32
        lsl     x3, x3, #32
        and     x15, x4, #0xfffffff
        lsr     x4, x4, #28
        add     x16, x15, x4, lsl #32
        lsl     x15, x15, #32
        lsl     x4, x4, #32
        and     x17, x5, #0xfffffff
        lsr     x5, x5, #28
        add     x21, x17, x5, lsl #32
        lsl     x17, x17, #32
        lsl     x5, x5, #32
        and     x22, x6, #0xfffffff
        lsr     x6, x6, #28
        add     x23, x22, x6, lsl #32
        lsl     x22, x22, #32
        lsl     x6, x6, #32
        and     x24, x7, #0xfffffff
        lsr     x7, x7, #28
        add     x25, x24, x7, lsl #32
        lsl     x24, x24, #32
        lsl     x7, x7, #32
        and     x26, x8, #0xfffffff
        lsr     x8, x8, #28
        add     x27, x26, x8, lsl #32
        lsl     x26, x26, #32
        lsl     x8, x8, #32
        and     x28, x9, #0xfffffff
        lsr     x9, x9, #28
        add     x29, x28, x9, lsl #32
        lsl     x28, x28, #32
        lsl     x9, x9, #32
        stp     x12, x14, [x0]
        stp     x16, x21, [x0, #16]
        stp     x23, x25, [x0, #32]
        stp     x27, x29, [x0, #48]
        stp     x12, x14, [x0, #128]
        stp     x16, x21, [x0, #144]
        stp     x23, x25, [x0, #160]
        stp     x27, x29, [x0, #176]
        stp     x11, x10, [x0, #256]
        stp     x13, x3, [x0, #272]
        stp     x15, x4, [x0, #288]
        stp     x17, x5, [x0, #304]
        stp     x22, x6, [x0, #320]
        stp     x24, x7, [x0, #336]
        stp     x26, x8, [x0, #352]
        stp     x28, x9, [x0, #368]
        mov     x3, #1
        stp     x3, xzr, [x0, #64]
        stp     xzr, xzr, [x0, #80]
        stp     xzr, xzr, [x0, #96]
        stp     xzr, xzr, [x0, #112]
        stp     x3, xzr, [x0, #192]
        stp     xzr, xzr, [x0, #208]
        stp     xzr, xzr, [x0, #224]
        stp     xzr, xzr, [x0, #240]
        CFI_BL(Lcurve448_x448_double)

// The main loop over unmodified bits from i = 446, ..., i = 2 (inclusive),
// with i in x19 and the previous bit ("swap") in x20, starting as bit 447 = 1.
// Each step is a Montgomery ladder step for bit i in the "flipped" form of
// the x86 code: with cond = (bit i != swap),
//
//   sm = xm + zm, dm = xm - zm, sn = xn + zn, dn = xn - zn
//   s = if cond then sm else sn, d = if cond then dm else dn
//   dmsn = dm * sn, dnsm = sm * dn                    (NEON, one pair)
//   g2 = (dmsn - dnsm)^2, xm' = (dmsn + dnsm)^2       (NEON, one pair)
//   aa = s^2, bb = d^2, p = aa - bb, e = 39082 * p + bb  (scalar)
//   zn' = p * e, zm' = x1 * g2                        (NEON, one pair)
//   xn' = aa * bb                                     (scalar)
//
// All field elements are in radix 2^28. The NEON code works on pairs of
// them (one element in each 64-bit lane), the scalar code multiplies with
// umull / umaddl (32 x 32 -> 64 bits), and the two instruction streams are
// interleaved.

        mov     x19, #446
        mov     x20, #1
        add     x1, sp, #1856

Lcurve448_x448_scalarloop:

        ldp     q0, q1, [x0, #0]
        ldp     q2, q3, [x0, #32]
        ldp     q4, q5, [x0, #64]
        ldp     q6, q7, [x0, #96]
        ldp     q8, q9, [x0, #128]
        ldp     q10, q11, [x0, #160]
        ldp     q12, q13, [x0, #192]
        ldp     q14, q15, [x0, #224]
        movi    v16.2d, #0xffffffffffffffff
        ushr    v17.4s, v16.4s, #4
        shl     v17.4s, v17.4s, #1
        ushr    v16.4s, v16.4s, #5
        shl     v16.4s, v16.4s, #2
        ext     v16.16b, v16.16b, v17.16b, #12
        add     v18.4s, v0.4s, v4.4s
        add     v19.4s, v8.4s, v12.4s
        add     v0.4s, v0.4s, v17.4s
        sub     v0.4s, v0.4s, v4.4s
        add     v4.4s, v8.4s, v17.4s
        sub     v4.4s, v4.4s, v12.4s
        add     v8.4s, v1.4s, v5.4s
        add     v12.4s, v9.4s, v13.4s
        add     v1.4s, v1.4s, v17.4s
        sub     v1.4s, v1.4s, v5.4s
        add     v5.4s, v9.4s, v17.4s
        sub     v5.4s, v5.4s, v13.4s
        add     v9.4s, v2.4s, v6.4s
        add     v13.4s, v10.4s, v14.4s
        add     v2.4s, v2.4s, v16.4s
        sub     v2.4s, v2.4s, v6.4s
        add     v6.4s, v10.4s, v16.4s
        sub     v6.4s, v6.4s, v14.4s
        add     v10.4s, v3.4s, v7.4s
        add     v14.4s, v11.4s, v15.4s
        add     v3.4s, v3.4s, v17.4s
        sub     v3.4s, v3.4s, v7.4s
        add     v7.4s, v11.4s, v17.4s
        sub     v7.4s, v7.4s, v15.4s
        zip1    v11.4s, v18.4s, v19.4s
        zip2    v15.4s, v18.4s, v19.4s
        zip1    v16.4s, v8.4s, v12.4s
        zip2    v8.4s, v8.4s, v12.4s
        zip1    v12.4s, v9.4s, v13.4s
        zip2    v9.4s, v9.4s, v13.4s
        zip1    v13.4s, v10.4s, v14.4s
        zip2    v10.4s, v10.4s, v14.4s
        zip1    v14.4s, v4.4s, v0.4s
        zip2    v0.4s, v4.4s, v0.4s
        zip1    v4.4s, v5.4s, v1.4s
        zip2    v1.4s, v5.4s, v1.4s
        zip1    v5.4s, v6.4s, v2.4s
        zip2    v2.4s, v6.4s, v2.4s
        lsr     x2, x19, #6
        zip1    v6.4s, v7.4s, v3.4s
        ldr     x2, [x1, x2, lsl #3]
        zip2    v3.4s, v7.4s, v3.4s
        lsr     x2, x2, x19
        and     x2, x2, #0x1
        movi    v7.2d, #0xffffffffffffffff
        cmp     x2, x20
        mov     x20, x2
        ushr    v7.4s, v7.4s, #4
        mov     x2, #0x1ffffffe1ffffffe
        ushr    v17.4s, v14.4s, #28
        sub     x3, x2, #2
        add     x4, sp, #320
        ushr    v18.4s, v0.4s, #28
        add     x5, sp, #384
        ushr    v19.4s, v4.4s, #28
        ldp     x6, x7, [x0, #0]
        ldp     x8, x9, [x0, #64]
        ushr    v20.4s, v1.4s, #28
        ldp     x10, x11, [x0, #128]
        ldp     x12, x13, [x0, #192]
        ushr    v21.4s, v5.4s, #28
        csel    x6, x10, x6, ne
        ushr    v22.4s, v2.4s, #28
        csel    x8, x12, x8, ne
        add     x10, x6, x8
        ushr    v23.4s, v6.4s, #28
        add     x6, x6, x2
        sub     x6, x6, x8
        ushr    v24.4s, v3.4s, #28
        and     w8, w6, #0xfffffff
        and     v14.16b, v14.16b, v7.16b
        lsr     w12, w6, #28
        ubfx    x14, x6, #32, #28
        and     v0.16b, v0.16b, v7.16b
        lsr     x6, x6, #60
        add     x12, x14, x12
        and     v4.16b, v4.16b, v7.16b
        csel    x7, x11, x7, ne
        and     v1.16b, v1.16b, v7.16b
        csel    x9, x13, x9, ne
        add     x11, x7, x9
        and     v5.16b, v5.16b, v7.16b
        add     x7, x7, x2
        sub     x7, x7, x9
        and     v2.16b, v2.16b, v7.16b
        and     w9, w7, #0xfffffff
        and     v6.16b, v6.16b, v7.16b
        lsr     w13, w7, #28
        ubfx    x14, x7, #32, #28
        and     v3.16b, v3.16b, v7.16b
        lsr     x7, x7, #60
        ext     v7.16b, v24.16b, v17.16b, #8
        add     x13, x14, x13
        add     x6, x9, x6
        add     v7.4s, v14.4s, v7.4s
        stp     w6, w13, [x5, #8]
        stp     x10, x11, [x4, #0]
        ext     v14.16b, v17.16b, v18.16b, #8
        ldp     x6, x9, [x0, #16]
        add     v0.4s, v0.4s, v14.4s
        ldp     x10, x11, [x0, #80]
        ldp     x13, x14, [x0, #144]
        ext     v14.16b, v18.16b, v19.16b, #8
        ldp     x15, x16, [x0, #208]
        csel    x6, x13, x6, ne
        add     v4.4s, v4.4s, v14.4s
        csel    x10, x15, x10, ne
        ext     v14.16b, v19.16b, v20.16b, #8
        add     x13, x6, x10
        add     x6, x6, x2
        add     v1.4s, v1.4s, v14.4s
        sub     x6, x6, x10
        and     w10, w6, #0xfffffff
        add     v14.4s, v20.4s, v24.4s
        lsr     w15, w6, #28
        ext     v14.16b, v14.16b, v21.16b, #8
        ubfx    x17, x6, #32, #28
        lsr     x6, x6, #60
        add     v5.4s, v5.4s, v14.4s
        add     x15, x17, x15
        add     x7, x10, x7
        ext     v14.16b, v21.16b, v22.16b, #8
        stp     w7, w15, [x5, #16]
        add     v2.4s, v2.4s, v14.4s
        csel    x7, x14, x9, ne
        csel    x9, x16, x11, ne
        ext     v14.16b, v22.16b, v23.16b, #8
        add     x10, x7, x9
        add     v6.4s, v6.4s, v14.4s
        add     x7, x7, x2
        sub     x7, x7, x9
        ext     v14.16b, v23.16b, v24.16b, #8
        and     w9, w7, #0xfffffff
        lsr     w11, w7, #28
        add     v3.4s, v3.4s, v14.4s
        ubfx    x14, x7, #32, #28
        add     x15, sp, #960
        lsr     x7, x7, #60
        add     x11, x14, x11
        add     v14.4s, v7.4s, v5.4s
        add     x6, x9, x6
        stp     w6, w11, [x5, #24]
        add     v17.4s, v0.4s, v2.4s
        stp     x13, x10, [x4, #16]
        add     v18.4s, v4.4s, v6.4s
        ldp     x6, x9, [x0, #32]
        ldp     x10, x11, [x0, #96]
        add     v19.4s, v1.4s, v3.4s
        ldp     x13, x14, [x0, #160]
        ldp     x16, x17, [x0, #224]
        add     v20.4s, v14.4s, v5.4s
        csel    x6, x13, x6, ne
        add     v21.4s, v17.4s, v2.4s
        csel    x10, x16, x10, ne
        add     x13, x6, x10
        add     v22.4s, v18.4s, v6.4s
        add     x3, x6, x3
        sub     x3, x3, x10
        add     v23.4s, v19.4s, v3.4s
        and     w6, w3, #0xfffffff
        stp     q7, q0, [x15, #-112]
        lsr     w10, w3, #28
        ubfx    x16, x3, #32, #28
        stp     q4, q1, [x15, #-80]
        lsr     x3, x3, #60
        add     x10, x16, x10
        stp     q5, q2, [x15, #-48]
        add     x6, x6, x7
        stp     q6, q3, [x15, #-16]
        csel    x7, x14, x9, ne
        csel    x9, x17, x11, ne
        stp     q14, q17, [x15, #32]
        add     x11, x7, x9
        stp     q18, q19, [x15, #64]
        add     x7, x7, x2
        sub     x7, x7, x9
        stp     q20, q21, [x15, #112]
        and     w9, w7, #0xfffffff
        lsr     w14, w7, #28
        stp     q22, q23, [x15, #144]
        ubfx    x16, x7, #32, #28
        ldur    q0, [x15, #-112]
        lsr     x7, x7, #60
        add     x14, x16, x14
        umull   v1.2d, v11.2s, v0.2s
        add     x3, x9, x3
        stp     w3, w14, [x5, #40]
        umull2  v2.2d, v11.4s, v0.4s
        stp     x13, x11, [x4, #32]
        umlal   v2.2d, v15.2s, v0.2s
        ldp     x3, x9, [x0, #48]
        ldp     x11, x13, [x0, #112]
        umull2  v3.2d, v15.4s, v0.4s
        ldp     x14, x16, [x0, #176]
        ldp     x17, x21, [x0, #240]
        umlal   v3.2d, v16.2s, v0.2s
        csel    x3, x14, x3, ne
        umull2  v4.2d, v16.4s, v0.4s
        csel    x11, x17, x11, ne
        add     x14, x3, x11
        umlal   v4.2d, v8.2s, v0.2s
        add     x3, x3, x2
        sub     x3, x3, x11
        ldur    q0, [x15, #-48]
        and     w11, w3, #0xfffffff
        umull   v5.2d, v12.2s, v0.2s
        lsr     w17, w3, #28
        ubfx    x22, x3, #32, #28
        umlal2  v1.2d, v8.4s, v0.4s
        lsr     x3, x3, #60
        umull2  v6.2d, v12.4s, v0.4s
        add     x17, x22, x17
        add     x7, x11, x7
        umlal   v6.2d, v9.2s, v0.2s
        stp     w7, w17, [x5, #48]
        csel    x7, x16, x9, ne
        umull2  v7.2d, v9.4s, v0.4s
        csel    x9, x21, x13, ne
        umlal   v7.2d, v13.2s, v0.2s
        add     x11, x7, x9
        add     x2, x7, x2
        umull2  v14.2d, v13.4s, v0.4s
        sub     x2, x2, x9
        and     w7, w2, #0xfffffff
        umlal   v14.2d, v10.2s, v0.2s
        lsr     w9, w2, #28
        ldr     q0, [x15, #0]
        ubfx    x13, x2, #32, #28
        lsr     x2, x2, #60
        umlal2  v1.2d, v11.4s, v0.4s
        add     x9, x13, x9
        add     x3, x7, x3
        umlal   v1.2d, v15.2s, v0.2s
        stp     w3, w9, [x5, #56]
        umlal2  v2.2d, v15.4s, v0.4s
        stp     x14, x11, [x4, #48]
        add     x3, x8, x2
        umlal   v2.2d, v16.2s, v0.2s
        add     x2, x6, x2
        stp     w3, w12, [x5, #0]
        umlal2  v3.2d, v16.4s, v0.4s
        stp     w2, w10, [x5, #32]
        umlal   v3.2d, v8.2s, v0.2s
        add     x2, sp, #320
        ldp     x3, x4, [x2, #0]
        umlal   v14.2d, v12.2s, v0.2s
        ldp     x5, x6, [x2, #32]
        add     x7, x3, x3
        umlal2  v4.2d, v8.4s, v0.4s
        add     x8, x4, x4
        ldr     q0, [x15, #80]
        stp     x7, x8, [sp, #0]
        add     x7, x5, x5
        umlal2  v5.2d, v12.4s, v0.4s
        add     x8, x6, x6
        umlal   v5.2d, v9.2s, v0.2s
        stp     x7, x8, [sp, #32]
        add     x3, x3, x5
        umlal2  v6.2d, v9.4s, v0.4s
        add     x4, x4, x6
        stp     x3, x4, [sp, #64]
        umlal   v6.2d, v13.2s, v0.2s
        add     x3, x3, x3
        umlal2  v7.2d, v13.4s, v0.4s
        add     x4, x4, x4
        stp     x3, x4, [sp, #96]
        umlal   v7.2d, v10.2s, v0.2s
        ldp     x3, x4, [x2, #16]
        ldp     x5, x6, [x2, #48]
        umlal2  v14.2d, v10.4s, v0.4s
        add     x7, x3, x3
        ldur    q0, [x15, #-16]
        add     x8, x4, x4
        stp     x7, x8, [sp, #16]
        umlal2  v1.2d, v15.4s, v0.4s
        add     x7, x5, x5
        add     x8, x6, x6
        umlal   v1.2d, v16.2s, v0.2s
        stp     x7, x8, [sp, #48]
        umlal2  v2.2d, v16.4s, v0.4s
        add     x3, x3, x5
        add     x4, x4, x6
        umlal   v2.2d, v8.2s, v0.2s
        stp     x3, x4, [sp, #80]
        add     x3, x3, x3
        umlal   v7.2d, v12.2s, v0.2s
        add     x4, x4, x4
        umlal2  v3.2d, v8.4s, v0.4s
        stp     x3, x4, [sp, #112]
        add     x3, sp, #448
        umlal2  v14.2d, v12.4s, v0.4s
        ldr     w4, [x2, #32]
        umlal   v14.2d, v9.2s, v0.2s
        umull   x4, w4, w4
        ldr     w5, [sp, #20]
        ldr     q0, [x15, #64]
        ldp     w6, w7, [sp, #24]
        ldr     w8, [x2, #4]
        umlal2  v5.2d, v9.4s, v0.4s
        ldp     w9, w10, [x2, #8]
        umlal   v5.2d, v13.2s, v0.2s
        ldr     w11, [x2, #16]
        umsubl  x4, w8, w7, x4
        umlal2  v6.2d, v13.4s, v0.4s
        umsubl  x4, w9, w6, x4
        umsubl  x4, w10, w5, x4
        umlal   v6.2d, v10.2s, v0.2s
        umsubl  x4, w11, w11, x4
        umlal2  v7.2d, v10.4s, v0.4s
        ldr     w5, [sp, #52]
        ldp     w6, w7, [sp, #56]
        ldur    q0, [x15, #-32]
        ldr     w8, [x2, #36]
        ldp     w9, w10, [x2, #40]
        umlal2  v1.2d, v16.4s, v0.4s
        ldr     w11, [x2, #48]
        umlal   v1.2d, v8.2s, v0.2s
        umull   x7, w8, w7
        umaddl  x6, w9, w6, x7
        umlal   v6.2d, v12.2s, v0.2s
        umaddl  x5, w10, w5, x6
        umaddl  x5, w11, w11, x5
        umlal2  v2.2d, v8.4s, v0.4s
        ldr     w6, [sp, #64]
        umlal2  v7.2d, v12.4s, v0.4s
        umaddl  x5, w6, w6, x5
        ldr     w6, [sp, #116]
        umlal   v7.2d, v9.2s, v0.2s
        ldp     w7, w8, [sp, #120]
        ldr     w9, [sp, #68]
        umlal2  v14.2d, v9.4s, v0.4s
        ldp     w10, w11, [sp, #72]
        umlal   v14.2d, v13.2s, v0.2s
        ldr     w12, [sp, #80]
        umull   x8, w9, w8
        ldr     q0, [x15, #48]
        umaddl  x7, w10, w7, x8
        umlal2  v5.2d, v13.4s, v0.4s
        umaddl  x6, w11, w6, x7
        umaddl  x6, w12, w12, x6
        umlal   v5.2d, v10.2s, v0.2s
        ldr     w7, [x2, #0]
        umull   x7, w7, w7
        umlal2  v6.2d, v10.4s, v0.4s
        add     x4, x4, x7
        ldr     q0, [x15, #32]
        sub     x5, x5, x7
        add     x4, x4, x6
        umlal2  v5.2d, v10.4s, v0.4s
        add     x5, x5, x6
        and     x6, x4, #0xfffffff
        ldur    q0, [x15, #-96]
        lsr     x4, x4, #28
        umlal   v2.2d, v11.2s, v0.2s
        and     x7, x5, #0xfffffff
        lsr     x5, x5, #28
        umlal2  v3.2d, v11.4s, v0.4s
        ldr     w8, [sp, #36]
        ldr     w9, [x2, #32]
        umlal   v3.2d, v15.2s, v0.2s
        umull   x8, w9, w8
        umlal2  v4.2d, v15.4s, v0.4s
        ldr     w9, [sp, #20]
        ldp     w10, w11, [sp, #24]
        umlal   v4.2d, v16.2s, v0.2s
        ldp     w12, w13, [x2, #8]
        ldr     w14, [x2, #16]
        ldur    q0, [x15, #-80]
        umsubl  x8, w12, w11, x8
        umlal   v3.2d, v11.2s, v0.2s
        umsubl  x8, w13, w10, x8
        umsubl  x8, w14, w9, x8
        umlal2  v4.2d, v11.4s, v0.4s
        ldr     w9, [sp, #52]
        umlal   v4.2d, v15.2s, v0.2s
        ldp     w10, w11, [sp, #56]
        ldp     w12, w13, [x2, #40]
        ldur    q0, [x15, #-64]
        ldr     w14, [x2, #48]
        umull   x11, w12, w11
        umlal   v4.2d, v11.2s, v0.2s
        umaddl  x10, w13, w10, x11
        add     v0.2d, v5.2d, v1.2d
        umaddl  x9, w14, w9, x10
        ldr     w10, [sp, #100]
        add     v5.2d, v6.2d, v2.2d
        ldr     w11, [sp, #64]
        umaddl  x9, w11, w10, x9
        add     v6.2d, v7.2d, v3.2d
        ldr     w10, [sp, #116]
        add     v7.2d, v14.2d, v4.2d
        ldp     w11, w12, [sp, #120]
        ldp     w13, w14, [sp, #72]
        ldr     q14, [x15, #32]
        ldr     w16, [sp, #80]
        umull   x12, w13, w12
        add     v17.4s, v11.4s, v12.4s
        umaddl  x11, w14, w11, x12
        add     v18.4s, v15.4s, v9.4s
        umaddl  x10, w16, w10, x11
        ldr     w11, [sp, #4]
        add     v19.4s, v16.4s, v13.4s
        ldr     w12, [x2, #0]
        umull   x11, w12, w11
        add     v20.4s, v8.4s, v10.4s
        add     x8, x8, x11
        umull   v21.2d, v17.2s, v14.2s
        sub     x9, x9, x11
        add     x8, x8, x10
        umull2  v22.2d, v17.4s, v14.4s
        add     x9, x9, x10
        umlal   v22.2d, v18.2s, v14.2s
        add     x4, x8, x4
        and     x8, x4, #0xfffffff
        umull2  v23.2d, v18.4s, v14.4s
        lsr     x4, x4, #28
        add     x5, x9, x5
        umlal   v23.2d, v19.2s, v14.2s
        and     x9, x5, #0xfffffff
        umull2  v24.2d, v19.4s, v14.4s
        lsr     x5, x5, #28
        ldr     w10, [sp, #40]
        umlal   v24.2d, v20.2s, v14.2s
        ldp     w11, w12, [x2, #32]
        umull   x10, w11, w10
        ldr     q14, [x15, #160]
        umaddl  x10, w12, w12, x10
        umlal2  v21.2d, v17.4s, v14.4s
        ldp     w11, w12, [sp, #24]
        ldr     w13, [x2, #12]
        umlal   v21.2d, v18.2s, v14.2s
        ldp     w14, w16, [x2, #16]
        umsubl  x10, w13, w12, x10
        umlal2  v22.2d, v18.4s, v14.4s
        umsubl  x10, w14, w11, x10
        umlal   v22.2d, v19.2s, v14.2s
        umsubl  x10, w16, w16, x10
        ldp     w11, w12, [sp, #56]
        umlal2  v23.2d, v19.4s, v14.4s
        ldr     w13, [x2, #44]
        ldp     w14, w16, [x2, #48]
        umlal   v23.2d, v20.2s, v14.2s
        umull   x12, w13, w12
        umlal2  v24.2d, v20.4s, v14.4s
        umaddl  x11, w14, w11, x12
        umaddl  x11, w16, w16, x11
        ldr     q14, [x15, #144]
        ldr     w12, [sp, #104]
        ldp     w13, w14, [sp, #64]
        umlal2  v21.2d, v18.4s, v14.4s
        umaddl  x11, w13, w12, x11
        umlal   v21.2d, v19.2s, v14.2s
        umaddl  x11, w14, w14, x11
        ldp     w12, w13, [sp, #120]
        umlal2  v22.2d, v19.4s, v14.4s
        ldr     w14, [sp, #76]
        umlal   v22.2d, v20.2s, v14.2s
        ldp     w16, w17, [sp, #80]
        umull   x13, w14, w13
        umlal2  v23.2d, v20.4s, v14.4s
        umaddl  x12, w16, w12, x13
        umaddl  x12, w17, w17, x12
        ldr     q14, [x15, #128]
        ldr     w13, [sp, #8]
        umlal2  v21.2d, v19.4s, v14.4s
        ldp     w14, w16, [x2, #0]
        umull   x13, w14, w13
        umlal   v21.2d, v20.2s, v14.2s
        umaddl  x13, w16, w16, x13
        add     x10, x10, x13
        umlal2  v22.2d, v20.4s, v14.4s
        sub     x11, x11, x13
        ldr     q14, [x15, #112]
        add     x10, x10, x12
        add     x11, x11, x12
        umlal2  v21.2d, v20.4s, v14.4s
        add     x4, x10, x4
        and     x10, x4, #0xfffffff
        ldr     q14, [x15, #48]
        lsr     x4, x4, #28
        umlal   v22.2d, v17.2s, v14.2s
        add     x5, x11, x5
        and     x11, x5, #0xfffffff
        umlal2  v23.2d, v17.4s, v14.4s
        lsr     x5, x5, #28
        ldp     w12, w13, [sp, #40]
        umlal   v23.2d, v18.2s, v14.2s
        ldp     w14, w16, [x2, #32]
        umlal2  v24.2d, v18.4s, v14.4s
        umull   x13, w14, w13
        umaddl  x12, w16, w12, x13
        umlal   v24.2d, v19.2s, v14.2s
        ldp     w13, w14, [sp, #24]
        ldr     q14, [x15, #64]
        ldp     w16, w17, [x2, #16]
        umsubl  x12, w16, w14, x12
        umlal   v23.2d, v17.2s, v14.2s
        umsubl  x12, w17, w13, x12
        ldp     w13, w14, [sp, #56]
        umlal2  v24.2d, v17.4s, v14.4s
        ldp     w16, w17, [x2, #48]
        umlal   v24.2d, v18.2s, v14.2s
        umull   x14, w16, w14
        umaddl  x13, w17, w13, x14
        ldr     q14, [x15, #80]
        ldp     w14, w16, [sp, #104]
        ldp     w17, w21, [sp, #64]
        umlal   v24.2d, v17.2s, v14.2s
        umaddl  x13, w17, w16, x13
        sub     v1.2d, v21.2d, v1.2d
        umaddl  x13, w21, w14, x13
        ldp     w14, w16, [sp, #120]
        sub     v2.2d, v22.2d, v2.2d
        ldp     w17, w21, [sp, #80]
        umull   x16, w17, w16
        sub     v3.2d, v23.2d, v3.2d
        umaddl  x14, w21, w14, x16
        sub     v4.2d, v24.2d, v4.2d
        ldp     w16, w17, [sp, #8]
        ldp     w21, w22, [x2, #0]
        ldur    q14, [x15, #-104]
        umull   x17, w21, w17
        umaddl  x16, w22, w16, x17
        umull   v21.2d, v11.2s, v14.2s
        add     x12, x12, x16
        umull2  v22.2d, v11.4s, v14.4s
        sub     x13, x13, x16
        add     x12, x12, x14
        umlal   v22.2d, v15.2s, v14.2s
        add     x13, x13, x14
        add     x4, x12, x4
        umull2  v23.2d, v15.4s, v14.4s
        and     x12, x4, #0xfffffff
        umlal   v23.2d, v16.2s, v14.2s
        lsr     x4, x4, #28
        stp     w10, w12, [x3, #8]
        umull2  v24.2d, v16.4s, v14.4s
        add     x5, x13, x5
        umlal   v24.2d, v8.2s, v14.2s
        and     x10, x5, #0xfffffff
        lsr     x5, x5, #28
        ldur    q14, [x15, #-40]
        stp     w11, w10, [x3, #40]
        ldr     w10, [sp, #44]
        umull   v25.2d, v12.2s, v14.2s
        ldr     w11, [sp, #48]
        umlal2  v21.2d, v8.4s, v14.4s
        ldp     w12, w13, [x2, #32]
        ldr     w14, [x2, #40]
        umull2  v26.2d, v12.4s, v14.4s
        umull   x11, w12, w11
        umaddl  x10, w13, w10, x11
        umlal   v26.2d, v9.2s, v14.2s
        umaddl  x10, w14, w14, x10
        umull2  v27.2d, v9.4s, v14.4s
        ldr     w11, [sp, #28]
        ldr     w12, [x2, #20]
        umlal   v27.2d, v13.2s, v14.2s
        ldr     w13, [x2, #24]
        umsubl  x10, w12, w11, x10
        umull2  v28.2d, v13.4s, v14.4s
        umsubl  x10, w13, w13, x10
        umlal   v28.2d, v10.2s, v14.2s
        ldr     w11, [sp, #60]
        ldr     w12, [x2, #52]
        ldur    q14, [x15, #-120]
        ldr     w13, [x2, #56]
        umull   x11, w12, w11
        umlal2  v21.2d, v11.4s, v14.4s
        umaddl  x11, w13, w13, x11
        umlal2  v22.2d, v15.4s, v14.4s
        ldr     w12, [sp, #108]
        ldr     w13, [sp, #112]
        umlal2  v23.2d, v16.4s, v14.4s
        ldp     w14, w16, [sp, #64]
        umlal2  v24.2d, v8.4s, v14.4s
        ldr     w17, [sp, #72]
        umaddl  x11, w14, w13, x11
        ldur    q14, [x15, #-56]
        umaddl  x11, w16, w12, x11
        umaddl  x11, w17, w17, x11
        umlal2  v25.2d, v12.4s, v14.4s
        ldr     w12, [sp, #124]
        umlal2  v26.2d, v9.4s, v14.4s
        ldr     w13, [sp, #84]
        ldr     w14, [sp, #88]
        umlal2  v27.2d, v13.4s, v14.4s
        umull   x12, w13, w12
        umaddl  x12, w14, w14, x12
        umlal   v24.2d, v11.2s, v14.2s
        ldr     w13, [sp, #12]
        umlal2  v28.2d, v10.4s, v14.4s
        ldr     w14, [sp, #16]
        ldp     w16, w17, [x2, #0]
        ldur    q14, [x15, #8]
        ldr     w21, [x2, #8]
        umull   x14, w16, w14
        umlal   v21.2d, v15.2s, v14.2s
        umaddl  x13, w17, w13, x14
        umlal   v22.2d, v16.2s, v14.2s
        umaddl  x13, w21, w21, x13
        add     x10, x10, x13
        umlal   v23.2d, v8.2s, v14.2s
        sub     x11, x11, x13
        add     x10, x10, x12
        umlal   v28.2d, v12.2s, v14.2s
        add     x11, x11, x12
        ldur    q14, [x15, #88]
        add     x4, x10, x4
        and     x10, x4, #0xfffffff
        umlal   v25.2d, v9.2s, v14.2s
        lsr     x4, x4, #28
        add     x5, x11, x5
        umlal   v26.2d, v13.2s, v14.2s
        and     x11, x5, #0xfffffff
        umlal   v27.2d, v10.2s, v14.2s
        lsr     x5, x5, #28
        ldr     w12, [sp, #44]
        ldur    q14, [x15, #-8]
        ldp     w13, w14, [sp, #48]
        umlal2  v21.2d, v15.4s, v14.4s
        ldp     w16, w17, [x2, #32]
        ldr     w21, [x2, #40]
        umlal   v21.2d, v16.2s, v14.2s
        umull   x14, w16, w14
        umaddl  x13, w17, w13, x14
        umlal2  v22.2d, v16.4s, v14.4s
        umaddl  x12, w21, w12, x13
        umlal   v22.2d, v8.2s, v14.2s
        ldr     w13, [sp, #28]
        ldr     w14, [x2, #24]
        umlal   v27.2d, v12.2s, v14.2s
        umsubl  x12, w14, w13, x12
        ldr     w13, [sp, #60]
        umlal2  v23.2d, v8.4s, v14.4s
        ldr     w14, [x2, #56]
        umlal2  v28.2d, v12.4s, v14.4s
        umull   x13, w14, w13
        ldr     w14, [sp, #108]
        umlal   v28.2d, v9.2s, v14.2s
        ldp     w16, w17, [sp, #112]
        ldp     w21, w22, [sp, #64]
        ldur    q14, [x15, #72]
        ldr     w23, [sp, #72]
        umlal2  v25.2d, v9.4s, v14.4s
        umaddl  x13, w21, w17, x13
        umaddl  x13, w22, w16, x13
        umlal   v25.2d, v13.2s, v14.2s
        umaddl  x13, w23, w14, x13
        ldr     w14, [sp, #124]
        umlal2  v26.2d, v13.4s, v14.4s
        ldr     w16, [sp, #88]
        umlal   v26.2d, v10.2s, v14.2s
        umull   x14, w16, w14
        ldr     w16, [sp, #12]
        umlal2  v27.2d, v10.4s, v14.4s
        ldp     w17, w21, [sp, #16]
        ldur    q14, [x15, #-24]
        ldp     w22, w23, [x2, #0]
        ldr     w24, [x2, #8]
        umlal2  v21.2d, v16.4s, v14.4s
        umull   x21, w22, w21
        umaddl  x17, w23, w17, x21
        umlal   v21.2d, v8.2s, v14.2s
        umaddl  x16, w24, w16, x17
        umlal   v26.2d, v12.2s, v14.2s
        add     x12, x12, x16
        sub     x13, x13, x16
        umlal2  v22.2d, v8.4s, v14.4s
        add     x12, x12, x14
        add     x13, x13, x14
        umlal2  v27.2d, v12.4s, v14.4s
        add     x4, x12, x4
        umlal   v27.2d, v9.2s, v14.2s
        and     x12, x4, #0xfffffff
        lsr     x4, x4, #28
        umlal2  v28.2d, v9.4s, v14.4s
        stp     w10, w12, [x3, #16]
        add     x5, x13, x5
        umlal   v28.2d, v13.2s, v14.2s
        and     x10, x5, #0xfffffff
        ldur    q8, [x15, #56]
        lsr     x5, x5, #28
        stp     w11, w10, [x3, #48]
        umlal2  v25.2d, v13.4s, v8.4s
        ldp     w10, w11, [sp, #48]
        ldr     w12, [sp, #56]
        umlal   v25.2d, v10.2s, v8.2s
        ldp     w13, w14, [x2, #32]
        umlal2  v26.2d, v10.4s, v8.4s
        ldp     w16, w17, [x2, #40]
        umull   x12, w13, w12
        ldur    q8, [x15, #40]
        umaddl  x11, w14, w11, x12
        umlal2  v25.2d, v10.4s, v8.4s
        umaddl  x10, w16, w10, x11
        umaddl  x10, w17, w17, x10
        ldur    q8, [x15, #-88]
        ldr     w11, [x2, #28]
        umsubl  x10, w11, w11, x10
        umlal   v22.2d, v11.2s, v8.2s
        ldr     w11, [x2, #60]
        umlal2  v23.2d, v11.4s, v8.4s
        umull   x11, w11, w11
        ldp     w12, w13, [sp, #112]
        umlal   v23.2d, v15.2s, v8.2s
        ldr     w14, [sp, #120]
        ldp     w16, w17, [sp, #64]
        umlal2  v24.2d, v15.4s, v8.4s
        ldp     w21, w22, [sp, #72]
        umlal   v24.2d, v16.2s, v8.2s
        umaddl  x11, w16, w14, x11
        umaddl  x11, w17, w13, x11
        ldur    q8, [x15, #-72]
        umaddl  x11, w21, w12, x11
        umaddl  x11, w22, w22, x11
        umlal   v23.2d, v11.2s, v8.2s
        ldr     w12, [sp, #92]
        umlal2  v24.2d, v11.4s, v8.4s
        umull   x12, w12, w12
        ldp     w13, w14, [sp, #16]
        umlal   v24.2d, v15.2s, v8.2s
        ldr     w16, [sp, #24]
        ldp     w17, w21, [x2, #0]
        add     v8.2d, v25.2d, v21.2d
        ldp     w22, w23, [x2, #8]
        add     v9.2d, v26.2d, v22.2d
        umull   x16, w17, w16
        umaddl  x14, w21, w14, x16
        add     v10.2d, v27.2d, v23.2d
        umaddl  x13, w22, w13, x14
        umaddl  x13, w23, w23, x13
        add     v11.2d, v28.2d, v24.2d
        add     x10, x10, x13
        ldur    q12, [x15, #40]
        sub     x11, x11, x13
        add     x10, x10, x12
        umull   v13.2d, v17.2s, v12.2s
        add     x11, x11, x12
        umull2  v14.2d, v17.4s, v12.4s
        add     x4, x10, x4
        and     x10, x4, #0xfffffff
        umlal   v14.2d, v18.2s, v12.2s
        lsr     x4, x4, #28
        add     x5, x11, x5
        umull2  v15.2d, v18.4s, v12.4s
        and     x11, x5, #0xfffffff
        umlal   v15.2d, v19.2s, v12.2s
        lsr     x5, x5, #28
        ldp     w12, w13, [sp, #48]
        umull2  v16.2d, v19.4s, v12.4s
        ldp     w14, w16, [sp, #56]
        ldp     w17, w21, [x2, #32]
        umlal   v16.2d, v20.2s, v12.2s
        ldp     w22, w23, [x2, #40]
        ldur    q12, [x15, #24]
        umull   x16, w17, w16
        umaddl  x14, w21, w14, x16
        umlal2  v13.2d, v17.4s, v12.4s
        umaddl  x13, w22, w13, x14
        umaddl  x12, w23, w12, x13
        umlal2  v14.2d, v18.4s, v12.4s
        ldp     w13, w14, [sp, #112]
        umlal2  v15.2d, v19.4s, v12.4s
        ldp     w16, w17, [sp, #120]
        ldp     w21, w22, [sp, #64]
        umlal2  v16.2d, v20.4s, v12.4s
        ldp     w23, w24, [sp, #72]
        umull   x17, w21, w17
        ldur    q12, [x15, #168]
        umaddl  x16, w22, w16, x17
        umlal   v13.2d, v18.2s, v12.2s
        umaddl  x14, w23, w14, x16
        umaddl  x13, w24, w13, x14
        umlal   v14.2d, v19.2s, v12.2s
        ldp     w14, w16, [sp, #16]
        umlal   v15.2d, v20.2s, v12.2s
        ldp     w17, w21, [sp, #24]
        ldp     w22, w23, [x2, #0]
        ldur    q12, [x15, #152]
        ldp     w2, w24, [x2, #8]
        umull   x21, w22, w21
        umlal2  v13.2d, v18.4s, v12.4s
        umaddl  x17, w23, w17, x21
        umlal   v13.2d, v19.2s, v12.2s
        umaddl  x2, w2, w16, x17
        umaddl  x2, w24, w14, x2
        umlal2  v14.2d, v19.4s, v12.4s
        add     x12, x12, x2
        sub     x2, x13, x2
        umlal   v14.2d, v20.2s, v12.2s
        add     x4, x12, x4
        umlal2  v15.2d, v20.4s, v12.4s
        and     x12, x4, #0xfffffff
        lsr     x4, x4, #28
        ldur    q12, [x15, #136]
        stp     w10, w12, [x3, #24]
        add     x2, x2, x5
        umlal2  v13.2d, v19.4s, v12.4s
        and     x5, x2, #0xfffffff
        umlal   v13.2d, v20.2s, v12.2s
        lsr     x2, x2, #28
        stp     w11, w5, [x3, #56]
        umlal2  v14.2d, v20.4s, v12.4s
        add     x4, x7, x4
        add     x4, x4, x2
        ldur    q12, [x15, #120]
        add     x2, x6, x2
        umlal2  v13.2d, v20.4s, v12.4s
        and     x5, x4, #0xfffffff
        lsr     x4, x4, #28
        ldur    q12, [x15, #56]
        add     x4, x9, x4
        and     x6, x2, #0xfffffff
        umlal   v14.2d, v17.2s, v12.2s
        lsr     x2, x2, #28
        umlal2  v15.2d, v17.4s, v12.4s
        add     x2, x8, x2
        stp     w6, w2, [x3, #0]
        umlal   v15.2d, v18.2s, v12.2s
        stp     w5, w4, [x3, #32]
        umlal2  v16.2d, v18.4s, v12.4s
        add     x2, sp, #384
        ldp     x3, x4, [x2, #0]
        umlal   v16.2d, v19.2s, v12.2s
        ldp     x5, x6, [x2, #32]
        add     x7, x3, x3
        ldur    q12, [x15, #72]
        add     x8, x4, x4
        umlal   v15.2d, v17.2s, v12.2s
        stp     x7, x8, [sp, #128]
        add     x7, x5, x5
        umlal2  v16.2d, v17.4s, v12.4s
        add     x8, x6, x6
        stp     x7, x8, [sp, #160]
        umlal   v16.2d, v18.2s, v12.2s
        add     x3, x3, x5
        ldur    q12, [x15, #88]
        add     x4, x4, x6
        stp     x3, x4, [sp, #192]
        umlal   v16.2d, v17.2s, v12.2s
        add     x3, x3, x3
        add     x4, x4, x4
        sub     v12.2d, v13.2d, v21.2d
        stp     x3, x4, [sp, #224]
        sub     v13.2d, v14.2d, v22.2d
        ldp     x3, x4, [x2, #16]
        ldp     x5, x6, [x2, #48]
        sub     v14.2d, v15.2d, v23.2d
        add     x7, x3, x3
        add     x8, x4, x4
        sub     v15.2d, v16.2d, v24.2d
        stp     x7, x8, [sp, #144]
        movi    v16.2d, #0xffffffff
        add     x7, x5, x5
        add     x8, x6, x6
        ushr    v16.2d, v16.2d, #4
        stp     x7, x8, [sp, #176]
        usra    v8.2d, v0.2d, #28
        add     x3, x3, x5
        add     x4, x4, x6
        and     v0.16b, v0.16b, v16.16b
        stp     x3, x4, [sp, #208]
        add     x3, x3, x3
        usra    v12.2d, v1.2d, #28
        add     x4, x4, x4
        and     v1.16b, v1.16b, v16.16b
        stp     x3, x4, [sp, #240]
        add     x3, sp, #512
        usra    v5.2d, v8.2d, #28
        ldr     w4, [x2, #32]
        umull   x4, w4, w4
        and     v8.16b, v8.16b, v16.16b
        ldr     w5, [sp, #148]
        usra    v2.2d, v12.2d, #28
        ldp     w6, w7, [sp, #152]
        ldr     w8, [x2, #4]
        and     v12.16b, v12.16b, v16.16b
        ldp     w9, w10, [x2, #8]
        ldr     w11, [x2, #16]
        usra    v9.2d, v5.2d, #28
        umsubl  x4, w8, w7, x4
        and     v5.16b, v5.16b, v16.16b
        umsubl  x4, w9, w6, x4
        umsubl  x4, w10, w5, x4
        usra    v13.2d, v2.2d, #28
        umsubl  x4, w11, w11, x4
        ldr     w5, [sp, #180]
        and     v2.16b, v2.16b, v16.16b
        ldp     w6, w7, [sp, #184]
        usra    v6.2d, v9.2d, #28
        ldr     w8, [x2, #36]
        ldp     w9, w10, [x2, #40]
        and     v9.16b, v9.16b, v16.16b
        ldr     w11, [x2, #48]
        usra    v3.2d, v13.2d, #28
        umull   x7, w8, w7
        umaddl  x6, w9, w6, x7
        and     v13.16b, v13.16b, v16.16b
        umaddl  x5, w10, w5, x6
        umaddl  x5, w11, w11, x5
        usra    v10.2d, v6.2d, #28
        ldr     w6, [sp, #192]
        and     v6.16b, v6.16b, v16.16b
        umaddl  x5, w6, w6, x5
        ldr     w6, [sp, #244]
        usra    v14.2d, v3.2d, #28
        ldp     w7, w8, [sp, #248]
        ldr     w9, [sp, #196]
        and     v3.16b, v3.16b, v16.16b
        ldp     w10, w11, [sp, #200]
        usra    v7.2d, v10.2d, #28
        ldr     w12, [sp, #208]
        umull   x8, w9, w8
        and     v10.16b, v10.16b, v16.16b
        umaddl  x7, w10, w7, x8
        umaddl  x6, w11, w6, x7
        usra    v4.2d, v14.2d, #28
        umaddl  x6, w12, w12, x6
        and     v14.16b, v14.16b, v16.16b
        ldr     w7, [x2, #0]
        umull   x7, w7, w7
        usra    v11.2d, v7.2d, #28
        add     x4, x4, x7
        sub     x5, x5, x7
        and     v7.16b, v7.16b, v16.16b
        add     x4, x4, x6
        usra    v15.2d, v4.2d, #28
        add     x5, x5, x6
        and     x6, x4, #0xfffffff
        and     v4.16b, v4.16b, v16.16b
        lsr     x4, x4, #28
        and     x7, x5, #0xfffffff
        usra    v1.2d, v11.2d, #28
        lsr     x5, x5, #28
        usra    v1.2d, v15.2d, #28
        ldr     w8, [sp, #164]
        ldr     w9, [x2, #32]
        usra    v0.2d, v15.2d, #28
        umull   x8, w9, w8
        and     v11.16b, v11.16b, v16.16b
        ldr     w9, [sp, #148]
        ldp     w10, w11, [sp, #152]
        and     v15.16b, v15.16b, v16.16b
        ldp     w12, w13, [x2, #8]
        ldr     w14, [x2, #16]
        usra    v8.2d, v0.2d, #28
        umsubl  x8, w12, w11, x8
        and     v0.16b, v0.16b, v16.16b
        umsubl  x8, w13, w10, x8
        umsubl  x8, w14, w9, x8
        usra    v12.2d, v1.2d, #28
        ldr     w9, [sp, #180]
        ldp     w10, w11, [sp, #184]
        and     v1.16b, v1.16b, v16.16b
        ldp     w12, w13, [x2, #40]
        movi    v16.2d, #0xffffffffffffffff
        ldr     w14, [x2, #48]
        umull   x11, w12, w11
        ushr    v17.4s, v16.4s, #4
        umaddl  x10, w13, w10, x11
        umaddl  x9, w14, w9, x10
        shl     v17.4s, v17.4s, #1
        ldr     w10, [sp, #228]
        ushr    v16.4s, v16.4s, #5
        ldr     w11, [sp, #192]
        umaddl  x9, w11, w10, x9
        shl     v16.4s, v16.4s, #2
        ldr     w10, [sp, #244]
        ldp     w11, w12, [sp, #248]
        zip1    v16.2d, v16.2d, v17.2d
        ldp     w13, w14, [sp, #200]
        uzp1    v0.4s, v0.4s, v8.4s
        ldr     w15, [sp, #208]
        umull   x12, w13, w12
        uzp1    v5.4s, v5.4s, v9.4s
        umaddl  x11, w14, w11, x12
        uzp1    v6.4s, v6.4s, v10.4s
        umaddl  x10, w15, w10, x11
        ldr     w11, [sp, #132]
        uzp1    v7.4s, v7.4s, v11.4s
        ldr     w12, [x2, #0]
        umull   x11, w12, w11
        uzp1    v1.4s, v1.4s, v12.4s
        add     x8, x8, x11
        uzp1    v2.4s, v2.4s, v13.4s
        sub     x9, x9, x11
        add     x8, x8, x10
        uzp1    v3.4s, v3.4s, v14.4s
        add     x9, x9, x10
        add     x4, x8, x4
        uzp1    v4.4s, v4.4s, v15.4s
        and     x8, x4, #0xfffffff
        rev64   v8.4s, v0.4s
        lsr     x4, x4, #28
        add     x5, x9, x5
        add     v9.4s, v0.4s, v17.4s
        and     x9, x5, #0xfffffff
        lsr     x5, x5, #28
        sub     v9.4s, v9.4s, v8.4s
        ldr     w10, [sp, #168]
        add     v0.4s, v0.4s, v8.4s
        ldp     w11, w12, [x2, #32]
        umull   x10, w11, w10
        trn1    v0.4s, v9.4s, v0.4s
        umaddl  x10, w12, w12, x10
        ldp     w11, w12, [sp, #152]
        rev64   v8.4s, v5.4s
        ldr     w13, [x2, #12]
        add     v9.4s, v5.4s, v17.4s
        ldp     w14, w15, [x2, #16]
        umsubl  x10, w13, w12, x10
        sub     v9.4s, v9.4s, v8.4s
        umsubl  x10, w14, w11, x10
        umsubl  x10, w15, w15, x10
        add     v5.4s, v5.4s, v8.4s
        ldp     w11, w12, [sp, #184]
        trn1    v5.4s, v9.4s, v5.4s
        ldr     w13, [x2, #44]
        ldp     w14, w15, [x2, #48]
        rev64   v8.4s, v6.4s
        umull   x12, w13, w12
        add     v9.4s, v6.4s, v17.4s
        umaddl  x11, w14, w11, x12
        umaddl  x11, w15, w15, x11
        sub     v9.4s, v9.4s, v8.4s
        ldr     w12, [sp, #232]
        ldp     w13, w14, [sp, #192]
        add     v6.4s, v6.4s, v8.4s
        umaddl  x11, w13, w12, x11
        trn1    v6.4s, v9.4s, v6.4s
        umaddl  x11, w14, w14, x11
        ldp     w12, w13, [sp, #248]
        rev64   v8.4s, v7.4s
        ldr     w14, [sp, #204]
        ldp     w15, w16, [sp, #208]
        add     v9.4s, v7.4s, v17.4s
        umull   x13, w14, w13
        sub     v9.4s, v9.4s, v8.4s
        umaddl  x12, w15, w12, x13
        umaddl  x12, w16, w16, x12
        add     v7.4s, v7.4s, v8.4s
        ldr     w13, [sp, #136]
        ldp     w14, w15, [x2, #0]
        trn1    v7.4s, v9.4s, v7.4s
        umull   x13, w14, w13
        rev64   v8.4s, v1.4s
        umaddl  x13, w15, w15, x13
        add     x10, x10, x13
        add     v9.4s, v1.4s, v16.4s
        sub     x11, x11, x13
        add     x10, x10, x12
        sub     v9.4s, v9.4s, v8.4s
        add     x11, x11, x12
        add     v1.4s, v1.4s, v8.4s
        add     x4, x10, x4
        and     x10, x4, #0xfffffff
        trn1    v1.4s, v9.4s, v1.4s
        lsr     x4, x4, #28
        rev64   v8.4s, v2.4s
        add     x5, x11, x5
        and     x11, x5, #0xfffffff
        add     v9.4s, v2.4s, v17.4s
        lsr     x5, x5, #28
        ldp     w12, w13, [sp, #168]
        sub     v9.4s, v9.4s, v8.4s
        ldp     w14, w15, [x2, #32]
        add     v2.4s, v2.4s, v8.4s
        umull   x13, w14, w13
        umaddl  x12, w15, w12, x13
        trn1    v2.4s, v9.4s, v2.4s
        ldp     w13, w14, [sp, #152]
        ldp     w15, w16, [x2, #16]
        rev64   v8.4s, v3.4s
        umsubl  x12, w15, w14, x12
        add     v9.4s, v3.4s, v17.4s
        umsubl  x12, w16, w13, x12
        ldp     w13, w14, [sp, #184]
        sub     v9.4s, v9.4s, v8.4s
        ldp     w15, w16, [x2, #48]
        umull   x14, w15, w14
        add     v3.4s, v3.4s, v8.4s
        umaddl  x13, w16, w13, x14
        trn1    v3.4s, v9.4s, v3.4s
        ldp     w14, w15, [sp, #232]
        ldp     w16, w17, [sp, #192]
        rev64   v8.4s, v4.4s
        umaddl  x13, w16, w15, x13
        umaddl  x13, w17, w14, x13
        add     v9.4s, v4.4s, v17.4s
        ldp     w14, w15, [sp, #248]
        sub     v9.4s, v9.4s, v8.4s
        ldp     w16, w17, [sp, #208]
        umull   x15, w16, w15
        add     v4.4s, v4.4s, v8.4s
        umaddl  x14, w17, w14, x15
        ldp     w15, w16, [sp, #136]
        trn1    v4.4s, v9.4s, v4.4s
        ldp     w17, w21, [x2, #0]
        movi    v8.2d, #0xffffffffffffffff
        umull   x16, w17, w16
        umaddl  x15, w21, w15, x16
        ushr    v8.4s, v8.4s, #4
        add     x12, x12, x15
        ushr    v9.4s, v0.4s, #28
        sub     x13, x13, x15
        add     x12, x12, x14
        ushr    v10.4s, v5.4s, #28
        add     x13, x13, x14
        add     x4, x12, x4
        ushr    v11.4s, v6.4s, #28
        and     x12, x4, #0xfffffff
        ushr    v12.4s, v7.4s, #28
        lsr     x4, x4, #28
        stp     w10, w12, [x3, #8]
        ushr    v13.4s, v1.4s, #28
        add     x5, x13, x5
        and     x10, x5, #0xfffffff
        ushr    v14.4s, v2.4s, #28
        lsr     x5, x5, #28
        ushr    v15.4s, v3.4s, #28
        stp     w11, w10, [x3, #40]
        ldr     w10, [sp, #172]
        ushr    v16.4s, v4.4s, #28
        ldr     w11, [sp, #176]
        ldp     w12, w13, [x2, #32]
        and     v0.16b, v0.16b, v8.16b
        ldr     w14, [x2, #40]
        and     v5.16b, v5.16b, v8.16b
        umull   x11, w12, w11
        umaddl  x10, w13, w10, x11
        and     v6.16b, v6.16b, v8.16b
        umaddl  x10, w14, w14, x10
        ldr     w11, [sp, #156]
        and     v7.16b, v7.16b, v8.16b
        ldr     w12, [x2, #20]
        and     v1.16b, v1.16b, v8.16b
        ldr     w13, [x2, #24]
        umsubl  x10, w12, w11, x10
        and     v2.16b, v2.16b, v8.16b
        umsubl  x10, w13, w13, x10
        and     v3.16b, v3.16b, v8.16b
        ldr     w11, [sp, #188]
        ldr     w12, [x2, #52]
        and     v4.16b, v4.16b, v8.16b
        ldr     w13, [x2, #56]
        umull   x11, w12, w11
        ext     v8.16b, v16.16b, v9.16b, #8
        umaddl  x11, w13, w13, x11
        add     v0.4s, v0.4s, v8.4s
        ldr     w12, [sp, #236]
        ldr     w13, [sp, #240]
        ext     v8.16b, v9.16b, v10.16b, #8
        ldp     w14, w15, [sp, #192]
        ldr     w16, [sp, #200]
        add     v5.4s, v5.4s, v8.4s
        umaddl  x11, w14, w13, x11
        ext     v8.16b, v10.16b, v11.16b, #8
        umaddl  x11, w15, w12, x11
        umaddl  x11, w16, w16, x11
        add     v6.4s, v6.4s, v8.4s
        ldr     w12, [sp, #252]
        ldr     w13, [sp, #212]
        ext     v8.16b, v11.16b, v12.16b, #8
        ldr     w14, [sp, #216]
        add     v7.4s, v7.4s, v8.4s
        umull   x12, w13, w12
        umaddl  x12, w14, w14, x12
        add     v8.4s, v12.4s, v16.4s
        ldr     w13, [sp, #140]
        ldr     w14, [sp, #144]
        ext     v8.16b, v8.16b, v13.16b, #8
        ldp     w15, w16, [x2, #0]
        add     v1.4s, v1.4s, v8.4s
        ldr     w17, [x2, #8]
        umull   x14, w15, w14
        ext     v8.16b, v13.16b, v14.16b, #8
        umaddl  x13, w16, w13, x14
        add     v2.4s, v2.4s, v8.4s
        umaddl  x13, w17, w17, x13
        add     x10, x10, x13
        ext     v8.16b, v14.16b, v15.16b, #8
        sub     x11, x11, x13
        add     x10, x10, x12
        add     v3.4s, v3.4s, v8.4s
        add     x11, x11, x12
        ext     v8.16b, v15.16b, v16.16b, #8
        add     x4, x10, x4
        and     x10, x4, #0xfffffff
        add     v4.4s, v4.4s, v8.4s
        lsr     x4, x4, #28
        add     x5, x11, x5
        add     v8.4s, v0.4s, v1.4s
        and     x11, x5, #0xfffffff
        add     v9.4s, v5.4s, v2.4s
        lsr     x5, x5, #28
        ldr     w12, [sp, #172]
        add     v10.4s, v6.4s, v3.4s
        ldp     w13, w14, [sp, #176]
        ldp     w15, w16, [x2, #32]
        add     v11.4s, v7.4s, v4.4s
        ldr     w17, [x2, #40]
        umull2  v12.2d, v8.4s, v11.4s
        umull   x14, w15, w14
        umaddl  x13, w16, w13, x14
        umull2  v13.2d, v8.4s, v11.4s
        umaddl  x12, w17, w12, x13
        ldr     w13, [sp, #156]
        umlal   v12.2d, v9.2s, v11.2s
        ldr     w14, [x2, #24]
        umlal   v13.2d, v9.2s, v11.2s
        umsubl  x12, w14, w13, x12
        ldr     w13, [sp, #188]
        umull2  v14.2d, v9.4s, v11.4s
        ldr     w14, [x2, #56]
        umull   x13, w14, w13
        umull2  v15.2d, v9.4s, v11.4s
        ldr     w14, [sp, #236]
        umlal   v14.2d, v10.2s, v11.2s
        ldp     w15, w16, [sp, #240]
        ldp     w17, w21, [sp, #192]
        umlal   v15.2d, v10.2s, v11.2s
        ldr     w22, [sp, #200]
        umull2  v16.2d, v10.4s, v11.4s
        umaddl  x13, w17, w16, x13
        umaddl  x13, w21, w15, x13
        umull2  v17.2d, v10.4s, v11.4s
        umaddl  x13, w22, w14, x13
        ldr     w14, [sp, #252]
        umull   v18.2d, v8.2s, v11.2s
        ldr     w15, [sp, #216]
        umlal2  v12.2d, v9.4s, v10.4s
        umull   x14, w15, w14
        ldr     w15, [sp, #140]
        umlal2  v13.2d, v9.4s, v10.4s
        ldp     w16, w17, [sp, #144]
        ldp     w21, w22, [x2, #0]
        umlal   v17.2d, v8.2s, v10.2s
        ldr     w23, [x2, #8]
        umlal2  v18.2d, v8.4s, v10.4s
        umull   x17, w21, w17
        umaddl  x16, w22, w16, x17
        umlal   v18.2d, v9.2s, v10.2s
        umaddl  x15, w23, w15, x16
        add     x12, x12, x15
        umlal2  v13.2d, v1.4s, v4.4s
        sub     x13, x13, x15
        umlal   v13.2d, v2.2s, v4.2s
        add     x12, x12, x14
        add     x13, x13, x14
        umlal2  v15.2d, v2.4s, v4.4s
        add     x4, x12, x4
        and     x12, x4, #0xfffffff
        umlal   v15.2d, v3.2s, v4.2s
        lsr     x4, x4, #28
        umlal2  v17.2d, v3.4s, v4.4s
        stp     w10, w12, [x3, #16]
        add     x5, x13, x5
        umull   v19.2d, v1.2s, v4.2s
        and     x10, x5, #0xfffffff
        umlal2  v13.2d, v2.4s, v3.4s
        lsr     x5, x5, #28
        stp     w11, w10, [x3, #48]
        umlal   v16.2d, v1.2s, v3.2s
        ldp     w10, w11, [sp, #176]
        ldr     w12, [sp, #184]
        umlal2  v19.2d, v1.4s, v3.4s
        ldp     w13, w14, [x2, #32]
        umlal   v19.2d, v2.2s, v3.2s
        ldp     w15, w16, [x2, #40]
        umull   x12, w13, w12
        umlal   v14.2d, v1.2s, v2.2s
        umaddl  x11, w14, w11, x12
        umaddl  x10, w15, w10, x11
        umlal2  v16.2d, v1.4s, v2.4s
        umaddl  x10, w16, w16, x10
        umlal   v15.2d, v8.2s, v9.2s
        ldr     w11, [x2, #28]
        umsubl  x10, w11, w11, x10
        umlal2  v17.2d, v8.4s, v9.4s
        ldr     w11, [x2, #60]
        umull   x11, w11, w11
        umlal   v19.2d, v0.2s, v7.2s
        ldp     w12, w13, [sp, #240]
        umlsl2  v12.2d, v0.4s, v7.4s
        ldr     w14, [sp, #248]
        ldp     w15, w16, [sp, #192]
        umlsl   v12.2d, v5.2s, v7.2s
        ldp     w17, w21, [sp, #200]
        umaddl  x11, w15, w14, x11
        umlsl2  v14.2d, v5.4s, v7.4s
        umaddl  x11, w16, w13, x11
        umlsl   v14.2d, v6.2s, v7.2s
        umaddl  x11, w17, w12, x11
        umaddl  x11, w21, w21, x11
        umlsl2  v16.2d, v6.4s, v7.4s
        ldr     w12, [sp, #220]
        umull   x12, w12, w12
        umlsl   v18.2d, v0.2s, v7.2s
        ldp     w13, w14, [sp, #144]
        umlal   v16.2d, v0.2s, v6.2s
        ldr     w15, [sp, #152]
        ldp     w16, w17, [x2, #0]
        umlal2  v19.2d, v0.4s, v6.4s
        ldp     w21, w22, [x2, #8]
        umlal   v19.2d, v5.2s, v6.2s
        umull   x15, w16, w15
        umaddl  x14, w17, w14, x15
        umlsl2  v12.2d, v5.4s, v6.4s
        umaddl  x13, w21, w13, x14
        umaddl  x13, w22, w22, x13
        umlsl   v17.2d, v0.2s, v6.2s
        add     x10, x10, x13
        umlsl2  v18.2d, v0.4s, v6.4s
        sub     x11, x11, x13
        add     x10, x10, x12
        umlsl   v18.2d, v5.2s, v6.2s
        add     x11, x11, x12
        add     x4, x10, x4
        umlal   v14.2d, v0.2s, v5.2s
        and     x10, x4, #0xfffffff
        umlal2  v16.2d, v0.4s, v5.4s
        lsr     x4, x4, #28
        add     x5, x11, x5
        umlsl   v15.2d, v0.2s, v5.2s
        and     x11, x5, #0xfffffff
        lsr     x5, x5, #28
        umlsl2  v17.2d, v0.4s, v5.4s
        ldp     w12, w13, [sp, #176]
        add     v12.2d, v12.2d, v12.2d
        ldp     w14, w15, [sp, #184]
        ldp     w16, w17, [x2, #32]
        add     v13.2d, v13.2d, v13.2d
        ldp     w21, w22, [x2, #40]
        umull   x15, w16, w15
        add     v14.2d, v14.2d, v14.2d
        umaddl  x14, w17, w14, x15
        add     v15.2d, v15.2d, v15.2d
        umaddl  x13, w21, w13, x14
        umaddl  x12, w22, w12, x13
        add     v16.2d, v16.2d, v16.2d
        ldp     w13, w14, [sp, #240]
        add     v17.2d, v17.2d, v17.2d
        ldp     w15, w16, [sp, #248]
        ldp     w17, w21, [sp, #192]
        add     v18.2d, v18.2d, v18.2d
        ldp     w22, w23, [sp, #200]
        umull   x16, w17, w16
        add     v19.2d, v19.2d, v19.2d
        umaddl  x15, w21, w15, x16
        umlal   v12.2d, v0.2s, v0.2s
        umaddl  x14, w22, w14, x15
        umaddl  x13, w23, w13, x14
        umlal   v12.2d, v10.2s, v10.2s
        ldp     w14, w15, [sp, #144]
        ldp     w16, w17, [sp, #152]
        umlal   v13.2d, v10.2s, v10.2s
        ldp     w21, w22, [x2, #0]
        umlal   v12.2d, v1.2s, v1.2s
        ldp     w2, w23, [x2, #8]
        umull   x17, w21, w17
        umlal   v13.2d, v3.2s, v3.2s
        umaddl  x16, w22, w16, x17
        umaddl  x2, w2, w15, x16
        umlal   v13.2d, v8.2s, v8.2s
        umaddl  x2, w23, w14, x2
        umlal2  v14.2d, v0.4s, v0.4s
        add     x12, x12, x2
        sub     x2, x13, x2
        umlal2  v14.2d, v10.4s, v10.4s
        add     x4, x12, x4
        and     x12, x4, #0xfffffff
        umlal2  v15.2d, v10.4s, v10.4s
        lsr     x4, x4, #28
        umlal2  v14.2d, v1.4s, v1.4s
        stp     w10, w12, [x3, #24]
        add     x2, x2, x5
        umlal2  v15.2d, v3.4s, v3.4s
        and     x5, x2, #0xfffffff
        lsr     x2, x2, #28
        umlal2  v15.2d, v8.4s, v8.4s
        stp     w11, w5, [x3, #56]
        umlal   v16.2d, v5.2s, v5.2s
        add     x4, x7, x4
        add     x4, x4, x2
        umlal   v16.2d, v11.2s, v11.2s
        add     x2, x6, x2
        umlal   v17.2d, v11.2s, v11.2s
        and     x5, x4, #0xfffffff
        lsr     x4, x4, #28
        umlal   v16.2d, v2.2s, v2.2s
        add     x4, x9, x4
        and     x6, x2, #0xfffffff
        umlal   v17.2d, v4.2s, v4.2s
        lsr     x2, x2, #28
        umlal   v17.2d, v9.2s, v9.2s
        add     x2, x8, x2
        stp     w6, w2, [x3, #0]
        umlal2  v19.2d, v5.4s, v5.4s
        stp     w5, w4, [x3, #32]
        add     x2, sp, #448
        umlal2  v19.2d, v11.4s, v11.4s
        add     x3, sp, #512
        umlal2  v18.2d, v11.4s, v11.4s
        add     x4, sp, #1168
        add     x5, sp, #704
        umlal2  v19.2d, v2.4s, v2.4s
        add     x6, x0, #256
        add     x7, sp, #1312
        umlal2  v18.2d, v4.4s, v4.4s
        add     x8, sp, #1392
        umlal2  v18.2d, v9.4s, v9.4s
        mov     w9, #0x98aa
        mov     w10, #0x1ffffffe
        umlsl   v13.2d, v0.2s, v0.2s
        mov     w11, #0x1ffffffc
        ldp     w12, w13, [x2, #0]
        umlsl   v12.2d, v6.2s, v6.2s
        ldp     w14, w15, [x3, #0]
        umlsl2  v15.2d, v0.4s, v0.4s
        ldp     x16, x17, [x6, #0]
        add     w12, w12, w10
        umlsl2  v14.2d, v6.4s, v6.4s
        sub     w12, w12, w14
        umlsl   v17.2d, v5.2s, v5.2s
        orr     x16, x12, x16
        umaddl  x12, w12, w9, x14
        umlsl   v16.2d, v7.2s, v7.2s
        and     x14, x12, #0xfffffff
        lsr     x12, x12, #28
        umlsl2  v18.2d, v5.4s, v5.4s
        add     w13, w13, w10
        umlsl2  v19.2d, v7.4s, v7.4s
        sub     w13, w13, w15
        orr     x17, x13, x17
        ext     v20.16b, v11.16b, v11.16b, #8
        umaddl  x13, w13, w9, x15
        add     x12, x13, x12
        umull   v21.2d, v9.2s, v20.2s
        and     x13, x12, #0xfffffff
        umull   v22.2d, v9.2s, v20.2s
        lsr     x12, x12, #28
        stp     x16, x17, [x4, #0]
        umull   v23.2d, v10.2s, v20.2s
        ldp     w15, w16, [x2, #8]
        ldp     w17, w21, [x3, #8]
        umull   v24.2d, v10.2s, v20.2s
        ldp     x22, x23, [x6, #16]
        umull   v25.2d, v11.2s, v20.2s
        add     w15, w15, w10
        sub     w15, w15, w17
        umull   v26.2d, v11.2s, v20.2s
        orr     x22, x15, x22
        umaddl  x15, w15, w9, x17
        umull   v20.2d, v8.2s, v20.2s
        add     x12, x15, x12
        ext     v11.16b, v10.16b, v11.16b, #8
        and     x15, x12, #0xfffffff
        lsr     x12, x12, #28
        umlal2  v21.2d, v9.4s, v11.4s
        add     w16, w16, w10
        umlal2  v22.2d, v9.4s, v11.4s
        sub     w16, w16, w21
        orr     x17, x16, x23
        umlal   v21.2d, v10.2s, v11.2s
        umaddl  x16, w16, w9, x21
        add     x12, x16, x12
        umlal   v22.2d, v10.2s, v11.2s
        and     x16, x12, #0xfffffff
        umlal2  v23.2d, v10.4s, v11.4s
        lsr     x12, x12, #28
        stp     x15, x16, [x5, #16]
        umlal2  v24.2d, v10.4s, v11.4s
        stp     x22, x17, [x4, #16]
        ldp     w15, w16, [x2, #16]
        umlal   v26.2d, v8.2s, v11.2s
        ldp     w17, w21, [x3, #16]
        umlal2  v20.2d, v8.4s, v11.4s
        ldp     x22, x23, [x6, #32]
        add     w15, w15, w10
        umlal   v20.2d, v9.2s, v11.2s
        sub     w15, w15, w17
        orr     x22, x15, x22
        ext     v11.16b, v1.16b, v2.16b, #8
        umaddl  x15, w15, w9, x17
        umlal   v21.2d, v1.2s, v11.2s
        add     x12, x15, x12
        and     x15, x12, #0xfffffff
        umlal2  v23.2d, v1.4s, v11.4s
        lsr     x12, x12, #28
        add     w16, w16, w10
        ext     v11.16b, v4.16b, v4.16b, #8
        sub     w16, w16, w21
        umlal   v22.2d, v2.2s, v11.2s
        orr     x17, x16, x23
        umaddl  x16, w16, w9, x21
        umlal   v24.2d, v3.2s, v11.2s
        add     x12, x16, x12
        and     x16, x12, #0xfffffff
        umlal   v26.2d, v4.2s, v11.2s
        lsr     x12, x12, #28
        umull   v11.2d, v1.2s, v11.2s
        stp     x15, x16, [x5, #32]
        stp     x22, x17, [x4, #32]
        ext     v4.16b, v3.16b, v4.16b, #8
        ldp     w15, w16, [x2, #24]
        umlal2  v22.2d, v2.4s, v4.4s
        ldp     w17, w21, [x3, #24]
        ldp     x22, x23, [x6, #48]
        umlal   v22.2d, v3.2s, v4.2s
        add     w15, w15, w10
        sub     w15, w15, w17
        umlal2  v24.2d, v3.4s, v4.4s
        orr     x22, x15, x22
        umlal   v25.2d, v1.2s, v4.2s
        umaddl  x15, w15, w9, x17
        add     x12, x15, x12
        umlal2  v11.2d, v1.4s, v4.4s
        and     x15, x12, #0xfffffff
        lsr     x12, x12, #28
        umlal   v11.2d, v2.2s, v4.2s
        add     w16, w16, w10
        ext     v4.16b, v8.16b, v9.16b, #8
        sub     w16, w16, w21
        orr     x17, x16, x23
        umlal   v22.2d, v8.2s, v4.2s
        umaddl  x16, w16, w9, x21
        add     x12, x16, x12
        umlal2  v24.2d, v8.4s, v4.4s
        and     x16, x12, #0xfffffff
        ext     v3.16b, v2.16b, v3.16b, #8
        lsr     x12, x12, #28
        stp     x15, x16, [x5, #48]
        umlal   v23.2d, v1.2s, v3.2s
        stp     x22, x17, [x4, #48]
        ldp     w15, w16, [x2, #32]
        umlal2  v25.2d, v1.4s, v3.4s
        ldp     w17, w21, [x3, #32]
        umlal   v25.2d, v2.2s, v3.2s
        ldp     x22, x23, [x6, #64]
        add     w11, w15, w11
        umlal2  v11.2d, v2.4s, v3.4s
        sub     w11, w11, w17
        ext     v2.16b, v9.16b, v10.16b, #8
        orr     x15, x11, x22
        umaddl  x11, w11, w9, x17
        umlal   v24.2d, v8.2s, v2.2s
        and     x17, x11, #0xfffffff
        lsr     x11, x11, #28
        umlal2  v26.2d, v8.4s, v2.4s
        add     w16, w16, w10
        umlal   v26.2d, v9.2s, v2.2s
        sub     w16, w16, w21
        orr     x22, x16, x23
        umlal2  v20.2d, v9.4s, v2.4s
        umaddl  x16, w16, w9, x21
        add     x11, x16, x11
        ext     v2.16b, v0.16b, v5.16b, #8
        and     x16, x11, #0xfffffff
        umlal   v21.2d, v0.2s, v2.2s
        lsr     x11, x11, #28
        stp     x15, x22, [x4, #64]
        umlal2  v23.2d, v0.4s, v2.4s
        ldp     x21, x23, [x4, #0]
        add     x21, x21, x15
        umlsl   v22.2d, v0.2s, v2.2s
        add     x23, x23, x22
        umlsl2  v24.2d, v0.4s, v2.4s
        stp     x21, x23, [x7, #0]
        add     x15, x21, x15
        ext     v1.16b, v7.16b, v1.16b, #8
        add     x21, x23, x22
        stp     x15, x21, [x8, #0]
        umlal   v11.2d, v0.2s, v1.2s
        ldp     w15, w21, [x2, #40]
        umlsl   v21.2d, v5.2s, v1.2s
        ldp     w22, w23, [x3, #40]
        ldp     x24, x25, [x6, #80]
        umlsl   v23.2d, v6.2s, v1.2s
        add     w15, w15, w10
        sub     w15, w15, w22
        umlsl   v25.2d, v7.2s, v1.2s
        orr     x24, x15, x24
        umlsl   v20.2d, v0.2s, v1.2s
        umaddl  x15, w15, w9, x22
        add     x11, x15, x11
        ext     v1.16b, v6.16b, v7.16b, #8
        and     x15, x11, #0xfffffff
        umlal   v25.2d, v0.2s, v1.2s
        lsr     x11, x11, #28
        add     w21, w21, w10
        umlal2  v11.2d, v0.4s, v1.4s
        sub     w21, w21, w23
        orr     x22, x21, x25
        umlal   v11.2d, v5.2s, v1.2s
        umaddl  x21, w21, w9, x23
        umlsl2  v21.2d, v5.4s, v1.4s
        add     x11, x21, x11
        and     x21, x11, #0xfffffff
        umlsl   v21.2d, v6.2s, v1.2s
        lsr     x11, x11, #28
        stp     x15, x21, [x5, #80]
        umlsl2  v23.2d, v6.4s, v1.4s
        stp     x24, x22, [x4, #80]
        umlsl   v26.2d, v0.2s, v1.2s
        ldp     x15, x21, [x4, #16]
        add     x15, x15, x24
        umlsl2  v20.2d, v0.4s, v1.4s
        add     x21, x21, x22
        stp     x15, x21, [x7, #16]
        umlsl   v20.2d, v5.2s, v1.2s
        add     x15, x15, x24
        ext     v1.16b, v5.16b, v6.16b, #8
        add     x21, x21, x22
        stp     x15, x21, [x8, #16]
        umlal   v23.2d, v0.2s, v1.2s
        ldp     w15, w21, [x2, #48]
        ldp     w22, w23, [x3, #48]
        umlal2  v25.2d, v0.4s, v1.4s
        ldp     x24, x25, [x6, #96]
        umlal   v25.2d, v5.2s, v1.2s
        add     w15, w15, w10
        sub     w15, w15, w22
        umlal2  v11.2d, v5.4s, v1.4s
        orr     x24, x15, x24
        umlsl   v24.2d, v0.2s, v1.2s
        umaddl  x15, w15, w9, x22
        add     x11, x15, x11
        umlsl2  v26.2d, v0.4s, v1.4s
        and     x15, x11, #0xfffffff
        lsr     x11, x11, #28
        umlsl   v26.2d, v5.2s, v1.2s
        add     w21, w21, w10
        umlsl2  v20.2d, v5.4s, v1.4s
        sub     w21, w21, w23
        orr     x22, x21, x25
        add     v0.2d, v21.2d, v21.2d
        umaddl  x21, w21, w9, x23
        add     x11, x21, x11
        add     v1.2d, v22.2d, v22.2d
        and     x21, x11, #0xfffffff
        add     v2.2d, v23.2d, v23.2d
        lsr     x11, x11, #28
        stp     x15, x21, [x5, #96]
        add     v3.2d, v24.2d, v24.2d
        stp     x24, x22, [x4, #96]
        ldp     x15, x21, [x4, #32]
        add     v4.2d, v25.2d, v25.2d
        add     x15, x15, x24
        add     v5.2d, v26.2d, v26.2d
        add     x21, x21, x22
        stp     x15, x21, [x7, #32]
        add     v6.2d, v20.2d, v20.2d
        add     x15, x15, x24
        add     x21, x21, x22
        add     v7.2d, v11.2d, v11.2d
        stp     x15, x21, [x8, #32]
        movi    v8.2d, #0xffffffff
        ldp     w2, w15, [x2, #56]
        ldp     w3, w21, [x3, #56]
        ushr    v8.2d, v8.2d, #4
        ldp     x6, x22, [x6, #112]
        add     w2, w2, w10
        usra    v0.2d, v12.2d, #28
        sub     w2, w2, w3
        and     v9.16b, v12.16b, v8.16b
        orr     x6, x2, x6
        umaddl  x2, w2, w9, x3
        usra    v1.2d, v13.2d, #28
        add     x2, x2, x11
        and     v10.16b, v13.16b, v8.16b
        and     x3, x2, #0xfffffff
        lsr     x2, x2, #28
        usra    v14.2d, v0.2d, #28
        add     w10, w15, w10
        sub     w10, w10, w21
        and     v0.16b, v0.16b, v8.16b
        orr     x11, x10, x22
        usra    v15.2d, v1.2d, #28
        umaddl  x9, w10, w9, x21
        add     x2, x9, x2
        and     v1.16b, v1.16b, v8.16b
        and     x9, x2, #0xfffffff
        lsr     x2, x2, #28
        usra    v2.2d, v14.2d, #28
        stp     x3, x9, [x5, #112]
        and     v11.16b, v14.16b, v8.16b
        stp     x6, x11, [x4, #112]
        ldp     x3, x4, [x4, #48]
        usra    v3.2d, v15.2d, #28
        add     x3, x3, x6
        add     x4, x4, x11
        and     v12.16b, v15.16b, v8.16b
        stp     x3, x4, [x7, #48]
        usra    v16.2d, v2.2d, #28
        add     x3, x3, x6
        add     x4, x4, x11
        and     v2.16b, v2.16b, v8.16b
        stp     x3, x4, [x8, #48]
        add     x3, x17, x12
        usra    v17.2d, v3.2d, #28
        add     x3, x3, x2
        and     v3.16b, v3.16b, v8.16b
        add     x2, x14, x2
        and     x4, x3, #0xfffffff
        usra    v4.2d, v16.2d, #28
        lsr     x3, x3, #28
        and     v13.16b, v16.16b, v8.16b
        add     x3, x16, x3
        and     x6, x2, #0xfffffff
        usra    v5.2d, v17.2d, #28
        lsr     x2, x2, #28
        add     x2, x13, x2
        and     v14.16b, v17.16b, v8.16b
        stp     x6, x2, [x5, #0]
        usra    v19.2d, v4.2d, #28
        stp     x4, x3, [x5, #64]
        add     x2, sp, #448
        and     v4.16b, v4.16b, v8.16b
        add     x3, sp, #512
        add     x4, sp, #256
        usra    v18.2d, v5.2d, #28
        ldp     x5, x6, [x2, #0]
        and     v5.16b, v5.16b, v8.16b
        ldp     x7, x8, [x2, #32]
        add     x5, x5, x7
        usra    v7.2d, v19.2d, #28
        add     x6, x6, x8
        stp     x5, x6, [x4, #0]
        and     v15.16b, v19.16b, v8.16b
        ldp     x5, x6, [x2, #16]
        usra    v6.2d, v18.2d, #28
        ldp     x7, x8, [x2, #48]
        add     x5, x5, x7
        and     v16.16b, v18.16b, v8.16b
        add     x6, x6, x8
        stp     x5, x6, [x4, #16]
        usra    v10.2d, v7.2d, #28
        ldp     x5, x6, [x3, #0]
        usra    v10.2d, v6.2d, #28
        ldp     x7, x8, [x3, #32]
        add     x5, x5, x7
        usra    v9.2d, v6.2d, #28
        add     x6, x6, x8
        and     v7.16b, v7.16b, v8.16b
        stp     x5, x6, [x4, #32]
        ldp     x5, x6, [x3, #16]
        and     v6.16b, v6.16b, v8.16b
        ldp     x7, x8, [x3, #48]
        add     x5, x5, x7
        usra    v0.2d, v9.2d, #28
        add     x6, x6, x8
        and     v9.16b, v9.16b, v8.16b
        stp     x5, x6, [x4, #48]
        ldp     w5, w6, [x2, #0]
        usra    v1.2d, v10.2d, #28
        ldp     w7, w8, [x2, #8]
        ldp     w9, w10, [x2, #16]
        and     v8.16b, v10.16b, v8.16b
        ldp     w11, w12, [x2, #24]
        uzp1    v0.4s, v9.4s, v0.4s
        ldp     w13, w14, [x3, #0]
        umull   x5, w5, w13
        uzp1    v2.4s, v11.4s, v2.4s
        umnegl  x12, w12, w14
        ldp     w13, w14, [x3, #8]
        uzp1    v4.4s, v13.4s, v4.4s
        umsubl  x11, w11, w13, x12
        uzp1    v7.4s, v15.4s, v7.4s
        umsubl  x10, w10, w14, x11
        ldp     w11, w12, [x3, #16]
        uzp1    v1.4s, v8.4s, v1.4s
        umsubl  x9, w9, w11, x10
        umsubl  x8, w8, w12, x9
        uzp1    v3.4s, v12.4s, v3.4s
        ldp     w9, w10, [x3, #24]
        uzp1    v5.4s, v14.4s, v5.4s
        umsubl  x7, w7, w9, x8
        umsubl  x6, w6, w10, x7
        uzp1    v6.4s, v16.4s, v6.4s
        ldp     w7, w8, [x2, #32]
        ldp     w9, w10, [x2, #40]
        uzp2    v8.4s, v0.4s, v2.4s
        ldp     w11, w12, [x2, #48]
        uzp2    v9.4s, v4.4s, v7.4s
        ldp     w13, w14, [x2, #56]
        ldp     w15, w16, [x3, #32]
        uzp2    v10.4s, v1.4s, v3.4s
        umaddl  x6, w7, w15, x6
        uzp2    v11.4s, v5.4s, v6.4s
        umull   x7, w14, w16
        ldp     w14, w15, [x3, #40]
        stp     q8, q9, [x0, #128]
        umaddl  x7, w13, w14, x7
        umaddl  x7, w12, w15, x7
        stp     q10, q11, [x0, #160]
        ldp     w12, w13, [x3, #48]
        ldp     q8, q9, [sp, #704]
        umaddl  x7, w11, w12, x7
        umaddl  x7, w10, w13, x7
        ldp     q10, q11, [sp, #736]
        ldp     w10, w11, [x3, #56]
        umaddl  x7, w9, w10, x7
        ldp     q12, q13, [sp, #768]
        umaddl  x7, w8, w11, x7
        ldp     q14, q15, [sp, #800]
        ldp     w8, w9, [x4, #0]
        ldp     w10, w11, [x4, #8]
        trn1    v0.4s, v8.4s, v0.4s
        ldp     w12, w13, [x4, #16]
        ldp     w14, w15, [x4, #24]
        trn1    v2.4s, v9.4s, v2.4s
        ldp     w16, w17, [x4, #32]
        trn1    v4.4s, v10.4s, v4.4s
        umaddl  x7, w8, w16, x7
        umull   x8, w15, w17
        trn1    v7.4s, v11.4s, v7.4s
        ldp     w15, w16, [x4, #40]
        umaddl  x8, w14, w15, x8
        trn1    v1.4s, v12.4s, v1.4s
        umaddl  x8, w13, w16, x8
        trn1    v3.4s, v13.4s, v3.4s
        ldp     w13, w14, [x4, #48]
        umaddl  x8, w12, w13, x8
        trn1    v5.4s, v14.4s, v5.4s
        umaddl  x8, w11, w14, x8
        trn1    v6.4s, v15.4s, v6.4s
        ldp     w11, w12, [x4, #56]
        umaddl  x8, w10, w11, x8
        add     x10, sp, #1280
        umaddl  x8, w9, w12, x8
        add     x6, x6, x5
        ldur    q8, [x10, #-112]
        sub     x5, x7, x5
        umull   v9.2d, v0.2s, v8.2s
        add     x6, x6, x8
        add     x5, x5, x8
        umull2  v10.2d, v0.4s, v8.4s
        and     x7, x6, #0xfffffff
        lsr     x6, x6, #28
        umlal   v10.2d, v2.2s, v8.2s
        and     x8, x5, #0xfffffff
        umull2  v11.2d, v2.4s, v8.4s
        lsr     x5, x5, #28
        ldp     w9, w11, [x2, #0]
        umlal   v11.2d, v4.2s, v8.2s
        ldp     w12, w13, [x2, #8]
        ldp     w14, w15, [x2, #16]
        umull2  v12.2d, v4.4s, v8.4s
        ldp     w16, w17, [x2, #24]
        umlal   v12.2d, v7.2s, v8.2s
        ldp     w21, w22, [x3, #0]
        umull   x11, w11, w21
        ldur    q8, [x10, #-48]
        umaddl  x9, w9, w22, x11
        ldp     w11, w21, [x3, #8]
        umull   v13.2d, v1.2s, v8.2s
        umnegl  x11, w17, w11
        umlal2  v9.2d, v7.4s, v8.4s
        umsubl  x11, w16, w21, x11
        ldp     w16, w17, [x3, #16]
        umull2  v14.2d, v1.4s, v8.4s
        umsubl  x11, w15, w16, x11
        umsubl  x11, w14, w17, x11
        umlal   v14.2d, v3.2s, v8.2s
        ldp     w14, w15, [x3, #24]
        umull2  v15.2d, v3.4s, v8.4s
        umsubl  x11, w13, w14, x11
        umsubl  x11, w12, w15, x11
        umlal   v15.2d, v5.2s, v8.2s
        ldp     w12, w13, [x2, #32]
        umull2  v16.2d, v5.4s, v8.4s
        ldp     w14, w15, [x2, #40]
        ldp     w16, w17, [x2, #48]
        umlal   v16.2d, v6.2s, v8.2s
        ldp     w21, w22, [x2, #56]
        ldp     w23, w24, [x3, #32]
        ldr     q8, [x10, #0]
        umaddl  x11, w13, w23, x11
        umlal2  v9.2d, v0.4s, v8.4s
        umaddl  x11, w12, w24, x11
        ldp     w12, w13, [x3, #40]
        umlal   v9.2d, v2.2s, v8.2s
        umull   x12, w22, w12
        umaddl  x12, w21, w13, x12
        umlal2  v10.2d, v2.4s, v8.4s
        ldp     w13, w21, [x3, #48]
        umlal   v10.2d, v4.2s, v8.2s
        umaddl  x12, w17, w13, x12
        umaddl  x12, w16, w21, x12
        umlal2  v11.2d, v4.4s, v8.4s
        ldp     w13, w16, [x3, #56]
        umaddl  x12, w15, w13, x12
        umlal   v11.2d, v7.2s, v8.2s
        umaddl  x12, w14, w16, x12
        umlal   v16.2d, v1.2s, v8.2s
        ldp     w13, w14, [x4, #0]
        ldp     w15, w16, [x4, #8]
        umlal2  v12.2d, v7.4s, v8.4s
        ldp     w17, w21, [x4, #16]
        ldp     w22, w23, [x4, #24]
        ldr     q8, [x10, #80]
        ldp     w24, w25, [x4, #32]
        umlal2  v13.2d, v1.4s, v8.4s
        umaddl  x12, w14, w24, x12
        umaddl  x12, w13, w25, x12
        umlal   v13.2d, v3.2s, v8.2s
        ldp     w13, w14, [x4, #40]
        umlal2  v14.2d, v3.4s, v8.4s
        umull   x13, w23, w13
        umaddl  x13, w22, w14, x13
        umlal   v14.2d, v5.2s, v8.2s
        ldp     w14, w22, [x4, #48]
        umaddl  x13, w21, w14, x13
        umlal2  v15.2d, v5.4s, v8.4s
        umaddl  x13, w17, w22, x13
        umlal   v15.2d, v6.2s, v8.2s
        ldp     w14, w17, [x4, #56]
        umaddl  x13, w16, w14, x13
        umlal2  v16.2d, v6.4s, v8.4s
        umaddl  x13, w15, w17, x13
        add     x11, x11, x9
        ldur    q8, [x10, #-16]
        sub     x9, x12, x9
        umlal2  v9.2d, v2.4s, v8.4s
        add     x11, x11, x13
        add     x9, x9, x13
        umlal   v9.2d, v4.2s, v8.2s
        add     x6, x11, x6
        and     x11, x6, #0xfffffff
        umlal2  v10.2d, v4.4s, v8.4s
        lsr     x6, x6, #28
        umlal   v10.2d, v7.2s, v8.2s
        add     x5, x9, x5
        and     x9, x5, #0xfffffff
        umlal   v15.2d, v1.2s, v8.2s
        lsr     x5, x5, #28
        ldp     w12, w13, [x2, #0]
        umlal2  v11.2d, v7.4s, v8.4s
        ldp     w14, w15, [x2, #8]
        umlal2  v16.2d, v1.4s, v8.4s
        ldp     w16, w17, [x2, #16]
        ldp     w21, w22, [x2, #24]
        umlal   v16.2d, v3.2s, v8.2s
        ldp     w23, w24, [x3, #0]
        ldr     q8, [x10, #64]
        umull   x14, w14, w23
        umaddl  x13, w13, w24, x14
        umlal2  v13.2d, v3.4s, v8.4s
        ldp     w14, w23, [x3, #8]
        umaddl  x12, w12, w14, x13
        umlal   v13.2d, v5.2s, v8.2s
        umnegl  x13, w22, w23
        umlal2  v14.2d, v5.4s, v8.4s
        ldp     w14, w22, [x3, #16]
        umsubl  x13, w21, w14, x13
        umlal   v14.2d, v6.2s, v8.2s
        umsubl  x13, w17, w22, x13
        ldp     w14, w17, [x3, #24]
        umlal2  v15.2d, v6.4s, v8.4s
        umsubl  x13, w16, w14, x13
        ldur    q8, [x10, #-32]
        umsubl  x13, w15, w17, x13
        ldp     w14, w15, [x2, #32]
        umlal2  v9.2d, v4.4s, v8.4s
        ldp     w16, w17, [x2, #40]
        ldp     w21, w22, [x2, #48]
        umlal   v9.2d, v7.2s, v8.2s
        ldp     w23, w24, [x2, #56]
        umlal   v14.2d, v1.2s, v8.2s
        ldp     w25, w26, [x3, #32]
        umaddl  x13, w16, w25, x13
        umlal2  v10.2d, v7.4s, v8.4s
        umaddl  x13, w15, w26, x13
        ldp     w15, w16, [x3, #40]
        umlal2  v15.2d, v1.4s, v8.4s
        umaddl  x13, w14, w15, x13
        umlal   v15.2d, v3.2s, v8.2s
        umull   x14, w24, w16
        ldp     w15, w16, [x3, #48]
        umlal2  v16.2d, v3.4s, v8.4s
        umaddl  x14, w23, w15, x14
        umaddl  x14, w22, w16, x14
        umlal   v16.2d, v5.2s, v8.2s
        ldp     w15, w16, [x3, #56]
        ldr     q8, [x10, #48]
        umaddl  x14, w21, w15, x14
        umaddl  x14, w17, w16, x14
        umlal2  v13.2d, v5.4s, v8.4s
        ldp     w15, w16, [x4, #0]
        umlal   v13.2d, v6.2s, v8.2s
        ldp     w17, w21, [x4, #8]
        ldp     w22, w23, [x4, #16]
        umlal2  v14.2d, v6.4s, v8.4s
        ldp     w24, w25, [x4, #24]
        ldp     w26, w27, [x4, #32]
        ldr     q8, [x10, #32]
        umaddl  x14, w17, w26, x14
        umlal2  v13.2d, v6.4s, v8.4s
        umaddl  x14, w16, w27, x14
        ldp     w16, w17, [x4, #40]
        ldur    q8, [x10, #-96]
        umaddl  x14, w15, w16, x14
        umull   x15, w25, w17
        umlal   v10.2d, v0.2s, v8.2s
        ldp     w16, w17, [x4, #48]
        umlal2  v11.2d, v0.4s, v8.4s
        umaddl  x15, w24, w16, x15
        umaddl  x15, w23, w17, x15
        umlal   v11.2d, v2.2s, v8.2s
        ldp     w16, w17, [x4, #56]
        umaddl  x15, w22, w16, x15
        umlal2  v12.2d, v2.4s, v8.4s
        umaddl  x15, w21, w17, x15
        umlal   v12.2d, v4.2s, v8.2s
        add     x13, x13, x12
        sub     x12, x14, x12
        ldur    q8, [x10, #-80]
        add     x13, x13, x15
        add     x12, x12, x15
        umlal   v11.2d, v0.2s, v8.2s
        add     x6, x13, x6
        umlal2  v12.2d, v0.4s, v8.4s
        and     x13, x6, #0xfffffff
        lsr     x6, x6, #28
        umlal   v12.2d, v2.2s, v8.2s
        add     x5, x12, x5
        ldur    q8, [x10, #-64]
        and     x12, x5, #0xfffffff
        lsr     x5, x5, #28
        umlal   v12.2d, v0.2s, v8.2s
        ldp     w14, w15, [x2, #0]
        ldp     w16, w17, [x2, #8]
        add     v8.2d, v13.2d, v9.2d
        ldp     w21, w22, [x2, #16]
        add     v13.2d, v14.2d, v10.2d
        ldp     w23, w24, [x2, #24]
        ldp     w25, w26, [x3, #0]
        add     v14.2d, v15.2d, v11.2d
        umull   x17, w17, w25
        umaddl  x16, w16, w26, x17
        add     v15.2d, v16.2d, v12.2d
        ldp     w17, w25, [x3, #8]
        ldr     q16, [x10, #32]
        umaddl  x15, w15, w17, x16
        umaddl  x14, w14, w25, x15
        add     v17.4s, v0.4s, v1.4s
        ldp     w15, w16, [x3, #16]
        umnegl  x15, w24, w15
        add     v18.4s, v2.4s, v3.4s
        umsubl  x15, w23, w16, x15
        add     v19.4s, v4.4s, v5.4s
        ldp     w16, w17, [x3, #24]
        umsubl  x15, w22, w16, x15
        add     v20.4s, v7.4s, v6.4s
        umsubl  x15, w21, w17, x15
        ldp     w16, w17, [x2, #32]
        umull   v21.2d, v17.2s, v16.2s
        ldp     w21, w22, [x2, #40]
        umull2  v22.2d, v17.4s, v16.4s
        ldp     w23, w24, [x2, #48]
        ldp     w25, w26, [x2, #56]
        umlal   v22.2d, v18.2s, v16.2s
        ldp     w27, w28, [x3, #32]
        umaddl  x15, w22, w27, x15
        umull2  v23.2d, v18.4s, v16.4s
        umaddl  x15, w21, w28, x15
        umlal   v23.2d, v19.2s, v16.2s
        ldp     w21, w22, [x3, #40]
        umaddl  x15, w17, w21, x15
        umull2  v24.2d, v19.4s, v16.4s
        umaddl  x15, w16, w22, x15
        umlal   v24.2d, v20.2s, v16.2s
        ldp     w16, w17, [x3, #48]
        umull   x16, w26, w16
        ldr     q16, [x10, #160]
        umaddl  x16, w25, w17, x16
        ldp     w17, w21, [x3, #56]
        umlal2  v21.2d, v17.4s, v16.4s
        umaddl  x16, w24, w17, x16
        umlal   v21.2d, v18.2s, v16.2s
        umaddl  x16, w23, w21, x16
        ldp     w17, w21, [x4, #0]
        umlal2  v22.2d, v18.4s, v16.4s
        ldp     w22, w23, [x4, #8]
        ldp     w24, w25, [x4, #16]
        umlal   v22.2d, v19.2s, v16.2s
        ldp     w26, w27, [x4, #24]
        umlal2  v23.2d, v19.4s, v16.4s
        ldp     w28, w29, [x4, #32]
        umaddl  x16, w23, w28, x16
        umlal   v23.2d, v20.2s, v16.2s
        umaddl  x16, w22, w29, x16
        ldp     w22, w23, [x4, #40]
        umlal2  v24.2d, v20.4s, v16.4s
        umaddl  x16, w21, w22, x16
        ldr     q16, [x10, #144]
        umaddl  x16, w17, w23, x16
        ldp     w17, w21, [x4, #48]
        umlal2  v21.2d, v18.4s, v16.4s
        umull   x17, w27, w17
        umaddl  x17, w26, w21, x17
        umlal   v21.2d, v19.2s, v16.2s
        ldp     w21, w22, [x4, #56]
        umlal2  v22.2d, v19.4s, v16.4s
        umaddl  x17, w25, w21, x17
        umaddl  x17, w24, w22, x17
        umlal   v22.2d, v20.2s, v16.2s
        add     x15, x15, x14
        umlal2  v23.2d, v20.4s, v16.4s
        sub     x14, x16, x14
        add     x15, x15, x17
        ldr     q16, [x10, #128]
        add     x14, x14, x17
        add     x6, x15, x6
        umlal2  v21.2d, v19.4s, v16.4s
        and     x15, x6, #0xfffffff
        umlal   v21.2d, v20.2s, v16.2s
        lsr     x6, x6, #28
        stp     w13, w15, [x0, #8]
        umlal2  v22.2d, v20.4s, v16.4s
        add     x5, x14, x5
        and     x13, x5, #0xfffffff
        ldr     q16, [x10, #112]
        lsr     x5, x5, #28
        umlal2  v21.2d, v20.4s, v16.4s
        stp     w12, w13, [x0, #40]
        ldp     w12, w13, [x2, #0]
        ldr     q16, [x10, #48]
        ldp     w14, w15, [x2, #8]
        ldp     w16, w17, [x2, #16]
        umlal   v22.2d, v17.2s, v16.2s
        ldp     w21, w22, [x2, #24]
        umlal2  v23.2d, v17.4s, v16.4s
        ldp     w23, w24, [x3, #0]
        umull   x16, w16, w23
        umlal   v23.2d, v18.2s, v16.2s
        umaddl  x15, w15, w24, x16
        ldp     w16, w23, [x3, #8]
        umlal2  v24.2d, v18.4s, v16.4s
        umaddl  x14, w14, w16, x15
        umlal   v24.2d, v19.2s, v16.2s
        umaddl  x13, w13, w23, x14
        ldp     w14, w15, [x3, #16]
        ldr     q16, [x10, #64]
        umaddl  x12, w12, w14, x13
        umnegl  x13, w22, w15
        umlal   v23.2d, v17.2s, v16.2s
        ldp     w14, w15, [x3, #24]
        umlal2  v24.2d, v17.4s, v16.4s
        umsubl  x13, w21, w14, x13
        umsubl  x13, w17, w15, x13
        umlal   v24.2d, v18.2s, v16.2s
        ldp     w14, w15, [x2, #32]
        ldr     q16, [x10, #80]
        ldp     w16, w17, [x2, #40]
        ldp     w21, w22, [x2, #48]
        umlal   v24.2d, v17.2s, v16.2s
        ldp     w23, w24, [x2, #56]
        ldp     w25, w26, [x3, #32]
        sub     v9.2d, v21.2d, v9.2d
        umaddl  x13, w21, w25, x13
        sub     v10.2d, v22.2d, v10.2d
        umaddl  x13, w17, w26, x13
        ldp     w17, w21, [x3, #40]
        sub     v11.2d, v23.2d, v11.2d
        umaddl  x13, w16, w17, x13
        umaddl  x13, w15, w21, x13
        sub     v12.2d, v24.2d, v12.2d
        ldp     w15, w16, [x3, #48]
        ldur    q16, [x10, #-104]
        umaddl  x13, w14, w15, x13
        umull   x14, w24, w16
        umull   v21.2d, v0.2s, v16.2s
        ldp     w15, w16, [x3, #56]
        umaddl  x14, w23, w15, x14
        umull2  v22.2d, v0.4s, v16.4s
        umaddl  x14, w22, w16, x14
        umlal   v22.2d, v2.2s, v16.2s
        ldp     w15, w16, [x4, #0]
        ldp     w17, w21, [x4, #8]
        umull2  v23.2d, v2.4s, v16.4s
        ldp     w22, w23, [x4, #16]
        ldp     w24, w25, [x4, #24]
        umlal   v23.2d, v4.2s, v16.2s
        ldp     w26, w27, [x4, #32]
        umull2  v24.2d, v4.4s, v16.4s
        umaddl  x14, w22, w26, x14
        umaddl  x14, w21, w27, x14
        umlal   v24.2d, v7.2s, v16.2s
        ldp     w21, w22, [x4, #40]
        ldur    q16, [x10, #-40]
        umaddl  x14, w17, w21, x14
        umaddl  x14, w16, w22, x14
        umull   v25.2d, v1.2s, v16.2s
        ldp     w16, w17, [x4, #48]
        umaddl  x14, w15, w16, x14
        umlal2  v21.2d, v7.4s, v16.4s
        umull   x15, w25, w17
        umull2  v26.2d, v1.4s, v16.4s
        ldp     w16, w17, [x4, #56]
        umaddl  x15, w24, w16, x15
        umlal   v26.2d, v3.2s, v16.2s
        umaddl  x15, w23, w17, x15
        add     x13, x13, x12
        umull2  v27.2d, v3.4s, v16.4s
        sub     x12, x14, x12
        umlal   v27.2d, v5.2s, v16.2s
        add     x13, x13, x15
        add     x12, x12, x15
        umull2  v28.2d, v5.4s, v16.4s
        add     x6, x13, x6
        and     x13, x6, #0xfffffff
        umlal   v28.2d, v6.2s, v16.2s
        lsr     x6, x6, #28
        ldur    q16, [x10, #-120]
        add     x5, x12, x5
        and     x12, x5, #0xfffffff
        umlal2  v21.2d, v0.4s, v16.4s
        lsr     x5, x5, #28
        ldp     w14, w15, [x2, #0]
        umlal2  v22.2d, v2.4s, v16.4s
        ldp     w16, w17, [x2, #8]
        umlal2  v23.2d, v4.4s, v16.4s
        ldp     w21, w22, [x2, #16]
        ldp     w23, w24, [x2, #24]
        umlal2  v24.2d, v7.4s, v16.4s
        ldp     w25, w26, [x3, #0]
        ldur    q16, [x10, #-56]
        umull   x22, w22, w25
        umaddl  x21, w21, w26, x22
        umlal2  v25.2d, v1.4s, v16.4s
        ldp     w22, w25, [x3, #8]
        umaddl  x17, w17, w22, x21
        umlal2  v26.2d, v3.4s, v16.4s
        umaddl  x16, w16, w25, x17
        umlal2  v27.2d, v5.4s, v16.4s
        ldp     w17, w21, [x3, #16]
        umaddl  x15, w15, w17, x16
        umlal   v24.2d, v0.2s, v16.2s
        umaddl  x14, w14, w21, x15
        ldp     w15, w16, [x3, #24]
        umlal2  v28.2d, v6.4s, v16.4s
        umnegl  x15, w24, w15
        ldur    q16, [x10, #8]
        umsubl  x15, w23, w16, x15
        ldp     w16, w17, [x2, #32]
        umlal   v21.2d, v2.2s, v16.2s
        ldp     w21, w22, [x2, #40]
        ldp     w23, w24, [x2, #48]
        umlal   v22.2d, v4.2s, v16.2s
        ldp     w25, w26, [x2, #56]
        umlal   v23.2d, v7.2s, v16.2s
        ldp     w27, w28, [x3, #32]
        umaddl  x15, w24, w27, x15
        umlal   v28.2d, v1.2s, v16.2s
        umaddl  x15, w23, w28, x15
        ldp     w23, w24, [x3, #40]
        ldur    q16, [x10, #88]
        umaddl  x15, w22, w23, x15
        umlal   v25.2d, v3.2s, v16.2s
        umaddl  x15, w21, w24, x15
        ldp     w21, w22, [x3, #48]
        umlal   v26.2d, v5.2s, v16.2s
        umaddl  x15, w17, w21, x15
        umaddl  x15, w16, w22, x15
        umlal   v27.2d, v6.2s, v16.2s
        ldp     w16, w17, [x3, #56]
        ldur    q16, [x10, #-8]
        umull   x16, w26, w16
        umaddl  x16, w25, w17, x16
        umlal2  v21.2d, v2.4s, v16.4s
        ldp     w17, w21, [x4, #0]
        umlal   v21.2d, v4.2s, v16.2s
        ldp     w22, w23, [x4, #8]
        ldp     w24, w25, [x4, #16]
        umlal2  v22.2d, v4.4s, v16.4s
        ldp     w26, w27, [x4, #24]
        ldp     w28, w29, [x4, #32]
        umlal   v22.2d, v7.2s, v16.2s
        umaddl  x16, w25, w28, x16
        umlal   v27.2d, v1.2s, v16.2s
        umaddl  x16, w24, w29, x16
        ldp     w24, w25, [x4, #40]
        umlal2  v23.2d, v7.4s, v16.4s
        umaddl  x16, w23, w24, x16
        umaddl  x16, w22, w25, x16
        umlal2  v28.2d, v1.4s, v16.4s
        ldp     w22, w23, [x4, #48]
        umlal   v28.2d, v3.2s, v16.2s
        umaddl  x16, w21, w22, x16
        umaddl  x16, w17, w23, x16
        ldur    q16, [x10, #72]
        ldp     w17, w21, [x4, #56]
        umull   x17, w27, w17
        umlal2  v25.2d, v3.4s, v16.4s
        umaddl  x17, w26, w21, x17
        umlal   v25.2d, v5.2s, v16.2s
        add     x15, x15, x14
        sub     x14, x16, x14
        umlal2  v26.2d, v5.4s, v16.4s
        add     x15, x15, x17
        add     x14, x14, x17
        umlal   v26.2d, v6.2s, v16.2s
        add     x6, x15, x6
        umlal2  v27.2d, v6.4s, v16.4s
        and     x15, x6, #0xfffffff
        lsr     x6, x6, #28
        ldur    q16, [x10, #-24]
        stp     w13, w15, [x0, #16]
        umlal2  v21.2d, v4.4s, v16.4s
        add     x5, x14, x5
        and     x13, x5, #0xfffffff
        umlal   v21.2d, v7.2s, v16.2s
        lsr     x5, x5, #28
        stp     w12, w13, [x0, #48]
        umlal   v26.2d, v1.2s, v16.2s
        ldp     w12, w13, [x2, #0]
        umlal2  v22.2d, v7.4s, v16.4s
        ldp     w14, w15, [x2, #8]
        ldp     w16, w17, [x2, #16]
        umlal2  v27.2d, v1.4s, v16.4s
        ldp     w21, w22, [x2, #24]
        ldp     w23, w24, [x3, #0]
        umlal   v27.2d, v3.2s, v16.2s
        umull   x21, w21, w23
        umlal2  v28.2d, v3.4s, v16.4s
        umaddl  x17, w17, w24, x21
        ldp     w21, w23, [x3, #8]
        umlal   v28.2d, v5.2s, v16.2s
        umaddl  x16, w16, w21, x17
        umaddl  x15, w15, w23, x16
        ldur    q1, [x10, #56]
        ldp     w16, w17, [x3, #16]
        umlal2  v25.2d, v5.4s, v1.4s
        umaddl  x14, w14, w16, x15
        umaddl  x13, w13, w17, x14
        umlal   v25.2d, v6.2s, v1.2s
        ldp     w14, w15, [x3, #24]
        umaddl  x12, w12, w14, x13
        umlal2  v26.2d, v6.4s, v1.4s
        umnegl  x13, w22, w15
        ldur    q1, [x10, #40]
        ldp     w14, w15, [x2, #32]
        ldp     w16, w17, [x2, #40]
        umlal2  v25.2d, v6.4s, v1.4s
        ldp     w21, w22, [x2, #48]
        ldp     w23, w24, [x2, #56]
        ldur    q1, [x10, #-88]
        ldp     w25, w26, [x3, #32]
        umlal   v22.2d, v0.2s, v1.2s
        umaddl  x13, w23, w25, x13
        umaddl  x13, w22, w26, x13
        umlal2  v23.2d, v0.4s, v1.4s
        ldp     w22, w23, [x3, #40]
        umlal   v23.2d, v2.2s, v1.2s
        umaddl  x13, w21, w22, x13
        umaddl  x13, w17, w23, x13
        umlal2  v24.2d, v2.4s, v1.4s
        ldp     w17, w21, [x3, #48]
        umaddl  x13, w16, w17, x13
        umlal   v24.2d, v4.2s, v1.2s
        umaddl  x13, w15, w21, x13
        ldur    q1, [x10, #-72]
        ldp     w15, w16, [x3, #56]
        umaddl  x13, w14, w15, x13
        umlal   v23.2d, v0.2s, v1.2s
        umull   x14, w24, w16
        ldp     w15, w16, [x4, #0]
        umlal2  v24.2d, v0.4s, v1.4s
        ldp     w17, w21, [x4, #8]
        umlal   v24.2d, v2.2s, v1.2s
        ldp     w22, w23, [x4, #16]
        ldp     w24, w25, [x4, #24]
        add     v0.2d, v25.2d, v21.2d
        ldp     w26, w27, [x4, #32]
        umaddl  x14, w24, w26, x14
        add     v1.2d, v26.2d, v22.2d
        umaddl  x14, w23, w27, x14
        add     v2.2d, v27.2d, v23.2d
        ldp     w23, w24, [x4, #40]
        umaddl  x14, w22, w23, x14
        add     v3.2d, v28.2d, v24.2d
        umaddl  x14, w21, w24, x14
        ldp     w21, w22, [x4, #48]
        ldur    q4, [x10, #40]
        umaddl  x14, w17, w21, x14
        umull   v5.2d, v17.2s, v4.2s
        umaddl  x14, w16, w22, x14
        ldp     w16, w17, [x4, #56]
        umull2  v6.2d, v17.4s, v4.4s
        umaddl  x14, w15, w16, x14
        umlal   v6.2d, v18.2s, v4.2s
        umull   x15, w25, w17
        add     x13, x13, x12
        umull2  v7.2d, v18.4s, v4.4s
        sub     x12, x14, x12
        add     x13, x13, x15
        umlal   v7.2d, v19.2s, v4.2s
        add     x12, x12, x15
        umull2  v16.2d, v19.4s, v4.4s
        add     x6, x13, x6
        and     x13, x6, #0xfffffff
        umlal   v16.2d, v20.2s, v4.2s
        lsr     x6, x6, #28
        add     x5, x12, x5
        ldur    q4, [x10, #24]
        and     x12, x5, #0xfffffff
        umlal2  v5.2d, v17.4s, v4.4s
        lsr     x5, x5, #28
        ldp     w14, w15, [x2, #0]
        umlal2  v6.2d, v18.4s, v4.4s
        ldp     w16, w17, [x2, #8]
        ldp     w21, w22, [x2, #16]
        umlal2  v7.2d, v19.4s, v4.4s
        ldp     w23, w24, [x2, #24]
        umlal2  v16.2d, v20.4s, v4.4s
        ldp     w25, w26, [x3, #0]
        umull   x24, w24, w25
        ldur    q4, [x10, #168]
        umaddl  x23, w23, w26, x24
        ldp     w24, w25, [x3, #8]
        umlal   v5.2d, v18.2s, v4.2s
        umaddl  x22, w22, w24, x23
        umlal   v6.2d, v19.2s, v4.2s
        umaddl  x21, w21, w25, x22
        ldp     w22, w23, [x3, #16]
        umlal   v7.2d, v20.2s, v4.2s
        umaddl  x17, w17, w22, x21
        umaddl  x16, w16, w23, x17
        ldur    q4, [x10, #152]
        ldp     w17, w21, [x3, #24]
        umlal2  v5.2d, v18.4s, v4.4s
        umaddl  x15, w15, w17, x16
        umaddl  x14, w14, w21, x15
        umlal   v5.2d, v19.2s, v4.2s
        ldp     w15, w16, [x2, #32]
        umlal2  v6.2d, v19.4s, v4.4s
        ldp     w17, w21, [x2, #40]
        ldp     w22, w23, [x2, #48]
        umlal   v6.2d, v20.2s, v4.2s
        ldp     w2, w24, [x2, #56]
        ldp     w25, w26, [x3, #32]
        umlal2  v7.2d, v20.4s, v4.4s
        umull   x24, w24, w25
        ldur    q4, [x10, #136]
        umaddl  x2, w2, w26, x24
        ldp     w24, w25, [x3, #40]
        umlal2  v5.2d, v19.4s, v4.4s
        umaddl  x2, w23, w24, x2
        umaddl  x2, w22, w25, x2
        umlal   v5.2d, v20.2s, v4.2s
        ldp     w22, w23, [x3, #48]
        umlal2  v6.2d, v20.4s, v4.4s
        umaddl  x2, w21, w22, x2
        umaddl  x2, w17, w23, x2
        ldur    q4, [x10, #120]
        ldp     w3, w17, [x3, #56]
        umaddl  x2, w16, w3, x2
        umlal2  v5.2d, v20.4s, v4.4s
        umaddl  x2, w15, w17, x2
        ldur    q4, [x10, #56]
        ldp     w3, w15, [x4, #0]
        ldp     w16, w17, [x4, #8]
        umlal   v6.2d, v17.2s, v4.2s
        ldp     w21, w22, [x4, #16]
        ldp     w23, w24, [x4, #24]
        umlal2  v7.2d, v17.4s, v4.4s
        ldp     w25, w26, [x4, #32]
        umlal   v7.2d, v18.2s, v4.2s
        umull   x24, w24, w25
        umaddl  x23, w23, w26, x24
        umlal2  v16.2d, v18.4s, v4.4s
        ldp     w24, w25, [x4, #40]
        umlal   v16.2d, v19.2s, v4.2s
        umaddl  x22, w22, w24, x23
        umaddl  x21, w21, w25, x22
        ldur    q4, [x10, #72]
        ldp     w22, w23, [x4, #48]
        umaddl  x17, w17, w22, x21
        umlal   v7.2d, v17.2s, v4.2s
        umaddl  x16, w16, w23, x17
        umlal2  v16.2d, v17.4s, v4.4s
        ldp     w4, w17, [x4, #56]
        umaddl  x4, w15, w4, x16
        umlal   v16.2d, v18.2s, v4.2s
        umaddl  x3, w3, w17, x4
        add     x2, x2, x14
        ldur    q4, [x10, #88]
        sub     x3, x3, x14
        umlal   v16.2d, v17.2s, v4.2s
        add     x2, x2, x6
        and     x4, x2, #0xfffffff
        sub     v4.2d, v5.2d, v21.2d
        lsr     x2, x2, #28
        stp     w13, w4, [x0, #24]
        sub     v5.2d, v6.2d, v22.2d
        add     x3, x3, x5
        sub     v6.2d, v7.2d, v23.2d
        and     x4, x3, #0xfffffff
        lsr     x3, x3, #28
        sub     v7.2d, v16.2d, v24.2d
        stp     w12, w4, [x0, #56]
        add     x2, x8, x2
        movi    v16.2d, #0xffffffff
        add     x2, x2, x3
        ushr    v16.2d, v16.2d, #4
        add     x3, x7, x3
        and     x4, x2, #0xfffffff
        usra    v0.2d, v8.2d, #28
        lsr     x2, x2, #28
        and     v8.16b, v8.16b, v16.16b
        add     x2, x9, x2
        and     x5, x3, #0xfffffff
        usra    v4.2d, v9.2d, #28
        lsr     x3, x3, #28
        add     x3, x11, x3
        and     v9.16b, v9.16b, v16.16b
        stp     w5, w3, [x0, #0]
        usra    v13.2d, v0.2d, #28
        stp     w4, w2, [x0, #32]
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
        stp     q8, q9, [x0, #64]
        stp     q10, q11, [x0, #96]
        uzp2    v0.4s, v0.4s, v1.4s
        uzp2    v1.4s, v2.4s, v3.4s
        uzp2    v2.4s, v4.4s, v5.4s
        uzp2    v3.4s, v6.4s, v7.4s
        stp     q0, q1, [x0, #192]
        stp     q2, q3, [x0, #224]

        sub     x19, x19, #1
        cmp     x19, #2
        bcs     Lcurve448_x448_scalarloop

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
        CFI_BL(Lcurve448_x448_double)
        CFI_BL(Lcurve448_x448_double)

// Convert xn and zn to radix 2^56 in place, zn to a 7-word (not
// necessarily reduced) value, and invert it

        ldp     x2, x3, [x0]
        ldp     x4, x5, [x0, #16]
        ldp     x6, x7, [x0, #32]
        ldp     x8, x9, [x0, #48]
        and     x10, x2, #0xffffffff
        lsr     x2, x2, #32
        add     x2, x10, x2, lsl #28
        and     x10, x3, #0xffffffff
        lsr     x3, x3, #32
        add     x3, x10, x3, lsl #28
        and     x10, x4, #0xffffffff
        lsr     x4, x4, #32
        add     x4, x10, x4, lsl #28
        and     x10, x5, #0xffffffff
        lsr     x5, x5, #32
        add     x5, x10, x5, lsl #28
        and     x10, x6, #0xffffffff
        lsr     x6, x6, #32
        add     x6, x10, x6, lsl #28
        and     x10, x7, #0xffffffff
        lsr     x7, x7, #32
        add     x7, x10, x7, lsl #28
        and     x10, x8, #0xffffffff
        lsr     x8, x8, #32
        add     x8, x10, x8, lsl #28
        and     x10, x9, #0xffffffff
        lsr     x9, x9, #32
        add     x9, x10, x9, lsl #28
        stp     x2, x3, [x0]
        stp     x4, x5, [x0, #16]
        stp     x6, x7, [x0, #32]
        stp     x8, x9, [x0, #48]
        ldp     x2, x3, [x0, #64]
        ldp     x4, x5, [x0, #80]
        ldp     x6, x7, [x0, #96]
        ldp     x8, x9, [x0, #112]
        and     x10, x2, #0xffffffff
        lsr     x2, x2, #32
        add     x2, x10, x2, lsl #28
        and     x10, x3, #0xffffffff
        lsr     x3, x3, #32
        add     x3, x10, x3, lsl #28
        and     x10, x4, #0xffffffff
        lsr     x4, x4, #32
        add     x4, x10, x4, lsl #28
        and     x10, x5, #0xffffffff
        lsr     x5, x5, #32
        add     x5, x10, x5, lsl #28
        and     x10, x6, #0xffffffff
        lsr     x6, x6, #32
        add     x6, x10, x6, lsl #28
        and     x10, x7, #0xffffffff
        lsr     x7, x7, #32
        add     x7, x10, x7, lsl #28
        and     x10, x8, #0xffffffff
        lsr     x8, x8, #32
        add     x8, x10, x8, lsl #28
        and     x10, x9, #0xffffffff
        lsr     x9, x9, #32
        add     x9, x10, x9, lsl #28
        stp     x2, x3, [x0, #64]
        stp     x4, x5, [x0, #80]
        stp     x6, x7, [x0, #96]
        stp     x8, x9, [x0, #112]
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
        add     x9, sp, #1920
        stp     x2, x3, [x9]
        stp     x4, x5, [x9, #16]
        stp     x6, x7, [x9, #32]
        str     x8, [x9, #48]
        add     x0, sp, #1920
        add     x1, sp, #1920
        CFI_BL(Lcurve448_x448_bignum_inv_p448)

// The result is xn * (1/zn), fully reduced. In the degenerate case
// zn = 0 (mod p_448) the inverse gives 0, the correct result for the
// point at infinity.

        add     x0, sp, #1472
        add     x2, sp, #1920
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
        ldr     x9, [sp, #1912]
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

S2N_BN_SIZE_DIRECTIVE(curve448_x448)

// Local subroutine: in-place doubling (xn,zn) := 2 * (xn,zn) of the
// radix-2^28 values at x0 and x0 + 64, using the caller's temporaries
// at sp + 0 ... sp + 767:
//
//   s = xn + zn, d = xn - zn, aa = s^2, bb = d^2, p = aa - bb,
//   e = 39082 * p + bb, xn' = aa * bb, zn' = p * e

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lcurve448_x448_double)

Lcurve448_x448_double:
        CFI_START
        mov     x2, #0x1ffffffe1ffffffe
        sub     x3, x2, #2
        add     x4, sp, #320
        add     x5, sp, #384
        ldp     x6, x7, [x0, #0]
        ldp     x8, x9, [x0, #64]
        add     x10, x6, x8
        add     x6, x6, x2
        sub     x6, x6, x8
        and     w8, w6, #0xfffffff
        lsr     w11, w6, #28
        ubfx    x12, x6, #32, #28
        lsr     x6, x6, #60
        add     x11, x12, x11
        add     x12, x7, x9
        add     x7, x7, x2
        sub     x7, x7, x9
        and     w9, w7, #0xfffffff
        lsr     w13, w7, #28
        ubfx    x14, x7, #32, #28
        lsr     x7, x7, #60
        add     x13, x14, x13
        add     x6, x9, x6
        stp     w6, w13, [x5, #8]
        stp     x10, x12, [x4, #0]
        ldp     x6, x9, [x0, #16]
        ldp     x10, x12, [x0, #80]
        add     x13, x6, x10
        add     x6, x6, x2
        sub     x6, x6, x10
        and     w10, w6, #0xfffffff
        lsr     w14, w6, #28
        ubfx    x15, x6, #32, #28
        lsr     x6, x6, #60
        add     x14, x15, x14
        add     x7, x10, x7
        stp     w7, w14, [x5, #16]
        add     x7, x9, x12
        add     x9, x9, x2
        sub     x9, x9, x12
        and     w10, w9, #0xfffffff
        lsr     w12, w9, #28
        ubfx    x14, x9, #32, #28
        lsr     x9, x9, #60
        add     x12, x14, x12
        add     x6, x10, x6
        stp     w6, w12, [x5, #24]
        stp     x13, x7, [x4, #16]
        ldp     x6, x7, [x0, #32]
        ldp     x10, x12, [x0, #96]
        add     x13, x6, x10
        add     x3, x6, x3
        sub     x3, x3, x10
        and     w6, w3, #0xfffffff
        lsr     w10, w3, #28
        ubfx    x14, x3, #32, #28
        lsr     x3, x3, #60
        add     x10, x14, x10
        add     x6, x6, x9
        add     x9, x7, x12
        add     x7, x7, x2
        sub     x7, x7, x12
        and     w12, w7, #0xfffffff
        lsr     w14, w7, #28
        ubfx    x15, x7, #32, #28
        lsr     x7, x7, #60
        add     x14, x15, x14
        add     x3, x12, x3
        stp     w3, w14, [x5, #40]
        stp     x13, x9, [x4, #32]
        ldp     x3, x9, [x0, #48]
        ldp     x12, x13, [x0, #112]
        add     x14, x3, x12
        add     x3, x3, x2
        sub     x3, x3, x12
        and     w12, w3, #0xfffffff
        lsr     w15, w3, #28
        ubfx    x16, x3, #32, #28
        lsr     x3, x3, #60
        add     x15, x16, x15
        add     x7, x12, x7
        stp     w7, w15, [x5, #48]
        add     x7, x9, x13
        add     x2, x9, x2
        sub     x2, x2, x13
        and     w9, w2, #0xfffffff
        lsr     w12, w2, #28
        ubfx    x13, x2, #32, #28
        lsr     x2, x2, #60
        add     x12, x13, x12
        add     x3, x9, x3
        stp     w3, w12, [x5, #56]
        stp     x14, x7, [x4, #48]
        add     x3, x8, x2
        add     x2, x6, x2
        stp     w3, w11, [x5, #0]
        stp     w2, w10, [x5, #32]
        add     x2, sp, #320
        ldp     x3, x4, [x2, #0]
        ldp     x5, x6, [x2, #32]
        add     x7, x3, x3
        add     x8, x4, x4
        stp     x7, x8, [sp, #0]
        add     x7, x5, x5
        add     x8, x6, x6
        stp     x7, x8, [sp, #32]
        add     x3, x3, x5
        add     x4, x4, x6
        stp     x3, x4, [sp, #64]
        add     x3, x3, x3
        add     x4, x4, x4
        stp     x3, x4, [sp, #96]
        ldp     x3, x4, [x2, #16]
        ldp     x5, x6, [x2, #48]
        add     x7, x3, x3
        add     x8, x4, x4
        stp     x7, x8, [sp, #16]
        add     x7, x5, x5
        add     x8, x6, x6
        stp     x7, x8, [sp, #48]
        add     x3, x3, x5
        add     x4, x4, x6
        stp     x3, x4, [sp, #80]
        add     x3, x3, x3
        add     x4, x4, x4
        stp     x3, x4, [sp, #112]
        add     x3, sp, #448
        ldr     w4, [x2, #32]
        umull   x4, w4, w4
        ldr     w5, [sp, #20]
        ldp     w6, w7, [sp, #24]
        ldr     w8, [x2, #4]
        ldp     w9, w10, [x2, #8]
        ldr     w11, [x2, #16]
        umsubl  x4, w8, w7, x4
        umsubl  x4, w9, w6, x4
        umsubl  x4, w10, w5, x4
        umsubl  x4, w11, w11, x4
        ldr     w5, [sp, #52]
        ldp     w6, w7, [sp, #56]
        ldr     w8, [x2, #36]
        ldp     w9, w10, [x2, #40]
        ldr     w11, [x2, #48]
        umull   x7, w8, w7
        umaddl  x6, w9, w6, x7
        umaddl  x5, w10, w5, x6
        umaddl  x5, w11, w11, x5
        ldr     w6, [sp, #64]
        umaddl  x5, w6, w6, x5
        ldr     w6, [sp, #116]
        ldp     w7, w8, [sp, #120]
        ldr     w9, [sp, #68]
        ldp     w10, w11, [sp, #72]
        ldr     w12, [sp, #80]
        umull   x8, w9, w8
        umaddl  x7, w10, w7, x8
        umaddl  x6, w11, w6, x7
        umaddl  x6, w12, w12, x6
        ldr     w7, [x2, #0]
        umull   x7, w7, w7
        add     x4, x4, x7
        sub     x5, x5, x7
        add     x4, x4, x6
        add     x5, x5, x6
        and     x6, x4, #0xfffffff
        lsr     x4, x4, #28
        and     x7, x5, #0xfffffff
        lsr     x5, x5, #28
        ldr     w8, [sp, #36]
        ldr     w9, [x2, #32]
        umull   x8, w9, w8
        ldr     w9, [sp, #20]
        ldp     w10, w11, [sp, #24]
        ldp     w12, w13, [x2, #8]
        ldr     w14, [x2, #16]
        umsubl  x8, w12, w11, x8
        umsubl  x8, w13, w10, x8
        umsubl  x8, w14, w9, x8
        ldr     w9, [sp, #52]
        ldp     w10, w11, [sp, #56]
        ldp     w12, w13, [x2, #40]
        ldr     w14, [x2, #48]
        umull   x11, w12, w11
        umaddl  x10, w13, w10, x11
        umaddl  x9, w14, w9, x10
        ldr     w10, [sp, #100]
        ldr     w11, [sp, #64]
        umaddl  x9, w11, w10, x9
        ldr     w10, [sp, #116]
        ldp     w11, w12, [sp, #120]
        ldp     w13, w14, [sp, #72]
        ldr     w15, [sp, #80]
        umull   x12, w13, w12
        umaddl  x11, w14, w11, x12
        umaddl  x10, w15, w10, x11
        ldr     w11, [sp, #4]
        ldr     w12, [x2, #0]
        umull   x11, w12, w11
        add     x8, x8, x11
        sub     x9, x9, x11
        add     x8, x8, x10
        add     x9, x9, x10
        add     x4, x8, x4
        and     x8, x4, #0xfffffff
        lsr     x4, x4, #28
        add     x5, x9, x5
        and     x9, x5, #0xfffffff
        lsr     x5, x5, #28
        ldr     w10, [sp, #40]
        ldp     w11, w12, [x2, #32]
        umull   x10, w11, w10
        umaddl  x10, w12, w12, x10
        ldp     w11, w12, [sp, #24]
        ldr     w13, [x2, #12]
        ldp     w14, w15, [x2, #16]
        umsubl  x10, w13, w12, x10
        umsubl  x10, w14, w11, x10
        umsubl  x10, w15, w15, x10
        ldp     w11, w12, [sp, #56]
        ldr     w13, [x2, #44]
        ldp     w14, w15, [x2, #48]
        umull   x12, w13, w12
        umaddl  x11, w14, w11, x12
        umaddl  x11, w15, w15, x11
        ldr     w12, [sp, #104]
        ldp     w13, w14, [sp, #64]
        umaddl  x11, w13, w12, x11
        umaddl  x11, w14, w14, x11
        ldp     w12, w13, [sp, #120]
        ldr     w14, [sp, #76]
        ldp     w15, w16, [sp, #80]
        umull   x13, w14, w13
        umaddl  x12, w15, w12, x13
        umaddl  x12, w16, w16, x12
        ldr     w13, [sp, #8]
        ldp     w14, w15, [x2, #0]
        umull   x13, w14, w13
        umaddl  x13, w15, w15, x13
        add     x10, x10, x13
        sub     x11, x11, x13
        add     x10, x10, x12
        add     x11, x11, x12
        add     x4, x10, x4
        and     x10, x4, #0xfffffff
        lsr     x4, x4, #28
        add     x5, x11, x5
        and     x11, x5, #0xfffffff
        lsr     x5, x5, #28
        ldp     w12, w13, [sp, #40]
        ldp     w14, w15, [x2, #32]
        umull   x13, w14, w13
        umaddl  x12, w15, w12, x13
        ldp     w13, w14, [sp, #24]
        ldp     w15, w16, [x2, #16]
        umsubl  x12, w15, w14, x12
        umsubl  x12, w16, w13, x12
        ldp     w13, w14, [sp, #56]
        ldp     w15, w16, [x2, #48]
        umull   x14, w15, w14
        umaddl  x13, w16, w13, x14
        ldp     w14, w15, [sp, #104]
        ldp     w16, w17, [sp, #64]
        umaddl  x13, w16, w15, x13
        umaddl  x13, w17, w14, x13
        ldp     w14, w15, [sp, #120]
        ldp     w16, w17, [sp, #80]
        umull   x15, w16, w15
        umaddl  x14, w17, w14, x15
        ldp     w15, w16, [sp, #8]
        ldp     w17, w21, [x2, #0]
        umull   x16, w17, w16
        umaddl  x15, w21, w15, x16
        add     x12, x12, x15
        sub     x13, x13, x15
        add     x12, x12, x14
        add     x13, x13, x14
        add     x4, x12, x4
        and     x12, x4, #0xfffffff
        lsr     x4, x4, #28
        stp     w10, w12, [x3, #8]
        add     x5, x13, x5
        and     x10, x5, #0xfffffff
        lsr     x5, x5, #28
        stp     w11, w10, [x3, #40]
        ldr     w10, [sp, #44]
        ldr     w11, [sp, #48]
        ldp     w12, w13, [x2, #32]
        ldr     w14, [x2, #40]
        umull   x11, w12, w11
        umaddl  x10, w13, w10, x11
        umaddl  x10, w14, w14, x10
        ldr     w11, [sp, #28]
        ldr     w12, [x2, #20]
        ldr     w13, [x2, #24]
        umsubl  x10, w12, w11, x10
        umsubl  x10, w13, w13, x10
        ldr     w11, [sp, #60]
        ldr     w12, [x2, #52]
        ldr     w13, [x2, #56]
        umull   x11, w12, w11
        umaddl  x11, w13, w13, x11
        ldr     w12, [sp, #108]
        ldr     w13, [sp, #112]
        ldp     w14, w15, [sp, #64]
        ldr     w16, [sp, #72]
        umaddl  x11, w14, w13, x11
        umaddl  x11, w15, w12, x11
        umaddl  x11, w16, w16, x11
        ldr     w12, [sp, #124]
        ldr     w13, [sp, #84]
        ldr     w14, [sp, #88]
        umull   x12, w13, w12
        umaddl  x12, w14, w14, x12
        ldr     w13, [sp, #12]
        ldr     w14, [sp, #16]
        ldp     w15, w16, [x2, #0]
        ldr     w17, [x2, #8]
        umull   x14, w15, w14
        umaddl  x13, w16, w13, x14
        umaddl  x13, w17, w17, x13
        add     x10, x10, x13
        sub     x11, x11, x13
        add     x10, x10, x12
        add     x11, x11, x12
        add     x4, x10, x4
        and     x10, x4, #0xfffffff
        lsr     x4, x4, #28
        add     x5, x11, x5
        and     x11, x5, #0xfffffff
        lsr     x5, x5, #28
        ldr     w12, [sp, #44]
        ldp     w13, w14, [sp, #48]
        ldp     w15, w16, [x2, #32]
        ldr     w17, [x2, #40]
        umull   x14, w15, w14
        umaddl  x13, w16, w13, x14
        umaddl  x12, w17, w12, x13
        ldr     w13, [sp, #28]
        ldr     w14, [x2, #24]
        umsubl  x12, w14, w13, x12
        ldr     w13, [sp, #60]
        ldr     w14, [x2, #56]
        umull   x13, w14, w13
        ldr     w14, [sp, #108]
        ldp     w15, w16, [sp, #112]
        ldp     w17, w21, [sp, #64]
        ldr     w22, [sp, #72]
        umaddl  x13, w17, w16, x13
        umaddl  x13, w21, w15, x13
        umaddl  x13, w22, w14, x13
        ldr     w14, [sp, #124]
        ldr     w15, [sp, #88]
        umull   x14, w15, w14
        ldr     w15, [sp, #12]
        ldp     w16, w17, [sp, #16]
        ldp     w21, w22, [x2, #0]
        ldr     w23, [x2, #8]
        umull   x17, w21, w17
        umaddl  x16, w22, w16, x17
        umaddl  x15, w23, w15, x16
        add     x12, x12, x15
        sub     x13, x13, x15
        add     x12, x12, x14
        add     x13, x13, x14
        add     x4, x12, x4
        and     x12, x4, #0xfffffff
        lsr     x4, x4, #28
        stp     w10, w12, [x3, #16]
        add     x5, x13, x5
        and     x10, x5, #0xfffffff
        lsr     x5, x5, #28
        stp     w11, w10, [x3, #48]
        ldp     w10, w11, [sp, #48]
        ldr     w12, [sp, #56]
        ldp     w13, w14, [x2, #32]
        ldp     w15, w16, [x2, #40]
        umull   x12, w13, w12
        umaddl  x11, w14, w11, x12
        umaddl  x10, w15, w10, x11
        umaddl  x10, w16, w16, x10
        ldr     w11, [x2, #28]
        umsubl  x10, w11, w11, x10
        ldr     w11, [x2, #60]
        umull   x11, w11, w11
        ldp     w12, w13, [sp, #112]
        ldr     w14, [sp, #120]
        ldp     w15, w16, [sp, #64]
        ldp     w17, w21, [sp, #72]
        umaddl  x11, w15, w14, x11
        umaddl  x11, w16, w13, x11
        umaddl  x11, w17, w12, x11
        umaddl  x11, w21, w21, x11
        ldr     w12, [sp, #92]
        umull   x12, w12, w12
        ldp     w13, w14, [sp, #16]
        ldr     w15, [sp, #24]
        ldp     w16, w17, [x2, #0]
        ldp     w21, w22, [x2, #8]
        umull   x15, w16, w15
        umaddl  x14, w17, w14, x15
        umaddl  x13, w21, w13, x14
        umaddl  x13, w22, w22, x13
        add     x10, x10, x13
        sub     x11, x11, x13
        add     x10, x10, x12
        add     x11, x11, x12
        add     x4, x10, x4
        and     x10, x4, #0xfffffff
        lsr     x4, x4, #28
        add     x5, x11, x5
        and     x11, x5, #0xfffffff
        lsr     x5, x5, #28
        ldp     w12, w13, [sp, #48]
        ldp     w14, w15, [sp, #56]
        ldp     w16, w17, [x2, #32]
        ldp     w21, w22, [x2, #40]
        umull   x15, w16, w15
        umaddl  x14, w17, w14, x15
        umaddl  x13, w21, w13, x14
        umaddl  x12, w22, w12, x13
        ldp     w13, w14, [sp, #112]
        ldp     w15, w16, [sp, #120]
        ldp     w17, w21, [sp, #64]
        ldp     w22, w23, [sp, #72]
        umull   x16, w17, w16
        umaddl  x15, w21, w15, x16
        umaddl  x14, w22, w14, x15
        umaddl  x13, w23, w13, x14
        ldp     w14, w15, [sp, #16]
        ldp     w16, w17, [sp, #24]
        ldp     w21, w22, [x2, #0]
        ldp     w2, w23, [x2, #8]
        umull   x17, w21, w17
        umaddl  x16, w22, w16, x17
        umaddl  x2, w2, w15, x16
        umaddl  x2, w23, w14, x2
        add     x12, x12, x2
        sub     x2, x13, x2
        add     x4, x12, x4
        and     x12, x4, #0xfffffff
        lsr     x4, x4, #28
        stp     w10, w12, [x3, #24]
        add     x2, x2, x5
        and     x5, x2, #0xfffffff
        lsr     x2, x2, #28
        stp     w11, w5, [x3, #56]
        add     x4, x7, x4
        add     x4, x4, x2
        add     x2, x6, x2
        and     x5, x4, #0xfffffff
        lsr     x4, x4, #28
        add     x4, x9, x4
        and     x6, x2, #0xfffffff
        lsr     x2, x2, #28
        add     x2, x8, x2
        stp     w6, w2, [x3, #0]
        stp     w5, w4, [x3, #32]
        add     x2, sp, #384
        ldp     x3, x4, [x2, #0]
        ldp     x5, x6, [x2, #32]
        add     x7, x3, x3
        add     x8, x4, x4
        stp     x7, x8, [sp, #128]
        add     x7, x5, x5
        add     x8, x6, x6
        stp     x7, x8, [sp, #160]
        add     x3, x3, x5
        add     x4, x4, x6
        stp     x3, x4, [sp, #192]
        add     x3, x3, x3
        add     x4, x4, x4
        stp     x3, x4, [sp, #224]
        ldp     x3, x4, [x2, #16]
        ldp     x5, x6, [x2, #48]
        add     x7, x3, x3
        add     x8, x4, x4
        stp     x7, x8, [sp, #144]
        add     x7, x5, x5
        add     x8, x6, x6
        stp     x7, x8, [sp, #176]
        add     x3, x3, x5
        add     x4, x4, x6
        stp     x3, x4, [sp, #208]
        add     x3, x3, x3
        add     x4, x4, x4
        stp     x3, x4, [sp, #240]
        add     x3, sp, #512
        ldr     w4, [x2, #32]
        umull   x4, w4, w4
        ldr     w5, [sp, #148]
        ldp     w6, w7, [sp, #152]
        ldr     w8, [x2, #4]
        ldp     w9, w10, [x2, #8]
        ldr     w11, [x2, #16]
        umsubl  x4, w8, w7, x4
        umsubl  x4, w9, w6, x4
        umsubl  x4, w10, w5, x4
        umsubl  x4, w11, w11, x4
        ldr     w5, [sp, #180]
        ldp     w6, w7, [sp, #184]
        ldr     w8, [x2, #36]
        ldp     w9, w10, [x2, #40]
        ldr     w11, [x2, #48]
        umull   x7, w8, w7
        umaddl  x6, w9, w6, x7
        umaddl  x5, w10, w5, x6
        umaddl  x5, w11, w11, x5
        ldr     w6, [sp, #192]
        umaddl  x5, w6, w6, x5
        ldr     w6, [sp, #244]
        ldp     w7, w8, [sp, #248]
        ldr     w9, [sp, #196]
        ldp     w10, w11, [sp, #200]
        ldr     w12, [sp, #208]
        umull   x8, w9, w8
        umaddl  x7, w10, w7, x8
        umaddl  x6, w11, w6, x7
        umaddl  x6, w12, w12, x6
        ldr     w7, [x2, #0]
        umull   x7, w7, w7
        add     x4, x4, x7
        sub     x5, x5, x7
        add     x4, x4, x6
        add     x5, x5, x6
        and     x6, x4, #0xfffffff
        lsr     x4, x4, #28
        and     x7, x5, #0xfffffff
        lsr     x5, x5, #28
        ldr     w8, [sp, #164]
        ldr     w9, [x2, #32]
        umull   x8, w9, w8
        ldr     w9, [sp, #148]
        ldp     w10, w11, [sp, #152]
        ldp     w12, w13, [x2, #8]
        ldr     w14, [x2, #16]
        umsubl  x8, w12, w11, x8
        umsubl  x8, w13, w10, x8
        umsubl  x8, w14, w9, x8
        ldr     w9, [sp, #180]
        ldp     w10, w11, [sp, #184]
        ldp     w12, w13, [x2, #40]
        ldr     w14, [x2, #48]
        umull   x11, w12, w11
        umaddl  x10, w13, w10, x11
        umaddl  x9, w14, w9, x10
        ldr     w10, [sp, #228]
        ldr     w11, [sp, #192]
        umaddl  x9, w11, w10, x9
        ldr     w10, [sp, #244]
        ldp     w11, w12, [sp, #248]
        ldp     w13, w14, [sp, #200]
        ldr     w15, [sp, #208]
        umull   x12, w13, w12
        umaddl  x11, w14, w11, x12
        umaddl  x10, w15, w10, x11
        ldr     w11, [sp, #132]
        ldr     w12, [x2, #0]
        umull   x11, w12, w11
        add     x8, x8, x11
        sub     x9, x9, x11
        add     x8, x8, x10
        add     x9, x9, x10
        add     x4, x8, x4
        and     x8, x4, #0xfffffff
        lsr     x4, x4, #28
        add     x5, x9, x5
        and     x9, x5, #0xfffffff
        lsr     x5, x5, #28
        ldr     w10, [sp, #168]
        ldp     w11, w12, [x2, #32]
        umull   x10, w11, w10
        umaddl  x10, w12, w12, x10
        ldp     w11, w12, [sp, #152]
        ldr     w13, [x2, #12]
        ldp     w14, w15, [x2, #16]
        umsubl  x10, w13, w12, x10
        umsubl  x10, w14, w11, x10
        umsubl  x10, w15, w15, x10
        ldp     w11, w12, [sp, #184]
        ldr     w13, [x2, #44]
        ldp     w14, w15, [x2, #48]
        umull   x12, w13, w12
        umaddl  x11, w14, w11, x12
        umaddl  x11, w15, w15, x11
        ldr     w12, [sp, #232]
        ldp     w13, w14, [sp, #192]
        umaddl  x11, w13, w12, x11
        umaddl  x11, w14, w14, x11
        ldp     w12, w13, [sp, #248]
        ldr     w14, [sp, #204]
        ldp     w15, w16, [sp, #208]
        umull   x13, w14, w13
        umaddl  x12, w15, w12, x13
        umaddl  x12, w16, w16, x12
        ldr     w13, [sp, #136]
        ldp     w14, w15, [x2, #0]
        umull   x13, w14, w13
        umaddl  x13, w15, w15, x13
        add     x10, x10, x13
        sub     x11, x11, x13
        add     x10, x10, x12
        add     x11, x11, x12
        add     x4, x10, x4
        and     x10, x4, #0xfffffff
        lsr     x4, x4, #28
        add     x5, x11, x5
        and     x11, x5, #0xfffffff
        lsr     x5, x5, #28
        ldp     w12, w13, [sp, #168]
        ldp     w14, w15, [x2, #32]
        umull   x13, w14, w13
        umaddl  x12, w15, w12, x13
        ldp     w13, w14, [sp, #152]
        ldp     w15, w16, [x2, #16]
        umsubl  x12, w15, w14, x12
        umsubl  x12, w16, w13, x12
        ldp     w13, w14, [sp, #184]
        ldp     w15, w16, [x2, #48]
        umull   x14, w15, w14
        umaddl  x13, w16, w13, x14
        ldp     w14, w15, [sp, #232]
        ldp     w16, w17, [sp, #192]
        umaddl  x13, w16, w15, x13
        umaddl  x13, w17, w14, x13
        ldp     w14, w15, [sp, #248]
        ldp     w16, w17, [sp, #208]
        umull   x15, w16, w15
        umaddl  x14, w17, w14, x15
        ldp     w15, w16, [sp, #136]
        ldp     w17, w21, [x2, #0]
        umull   x16, w17, w16
        umaddl  x15, w21, w15, x16
        add     x12, x12, x15
        sub     x13, x13, x15
        add     x12, x12, x14
        add     x13, x13, x14
        add     x4, x12, x4
        and     x12, x4, #0xfffffff
        lsr     x4, x4, #28
        stp     w10, w12, [x3, #8]
        add     x5, x13, x5
        and     x10, x5, #0xfffffff
        lsr     x5, x5, #28
        stp     w11, w10, [x3, #40]
        ldr     w10, [sp, #172]
        ldr     w11, [sp, #176]
        ldp     w12, w13, [x2, #32]
        ldr     w14, [x2, #40]
        umull   x11, w12, w11
        umaddl  x10, w13, w10, x11
        umaddl  x10, w14, w14, x10
        ldr     w11, [sp, #156]
        ldr     w12, [x2, #20]
        ldr     w13, [x2, #24]
        umsubl  x10, w12, w11, x10
        umsubl  x10, w13, w13, x10
        ldr     w11, [sp, #188]
        ldr     w12, [x2, #52]
        ldr     w13, [x2, #56]
        umull   x11, w12, w11
        umaddl  x11, w13, w13, x11
        ldr     w12, [sp, #236]
        ldr     w13, [sp, #240]
        ldp     w14, w15, [sp, #192]
        ldr     w16, [sp, #200]
        umaddl  x11, w14, w13, x11
        umaddl  x11, w15, w12, x11
        umaddl  x11, w16, w16, x11
        ldr     w12, [sp, #252]
        ldr     w13, [sp, #212]
        ldr     w14, [sp, #216]
        umull   x12, w13, w12
        umaddl  x12, w14, w14, x12
        ldr     w13, [sp, #140]
        ldr     w14, [sp, #144]
        ldp     w15, w16, [x2, #0]
        ldr     w17, [x2, #8]
        umull   x14, w15, w14
        umaddl  x13, w16, w13, x14
        umaddl  x13, w17, w17, x13
        add     x10, x10, x13
        sub     x11, x11, x13
        add     x10, x10, x12
        add     x11, x11, x12
        add     x4, x10, x4
        and     x10, x4, #0xfffffff
        lsr     x4, x4, #28
        add     x5, x11, x5
        and     x11, x5, #0xfffffff
        lsr     x5, x5, #28
        ldr     w12, [sp, #172]
        ldp     w13, w14, [sp, #176]
        ldp     w15, w16, [x2, #32]
        ldr     w17, [x2, #40]
        umull   x14, w15, w14
        umaddl  x13, w16, w13, x14
        umaddl  x12, w17, w12, x13
        ldr     w13, [sp, #156]
        ldr     w14, [x2, #24]
        umsubl  x12, w14, w13, x12
        ldr     w13, [sp, #188]
        ldr     w14, [x2, #56]
        umull   x13, w14, w13
        ldr     w14, [sp, #236]
        ldp     w15, w16, [sp, #240]
        ldp     w17, w21, [sp, #192]
        ldr     w22, [sp, #200]
        umaddl  x13, w17, w16, x13
        umaddl  x13, w21, w15, x13
        umaddl  x13, w22, w14, x13
        ldr     w14, [sp, #252]
        ldr     w15, [sp, #216]
        umull   x14, w15, w14
        ldr     w15, [sp, #140]
        ldp     w16, w17, [sp, #144]
        ldp     w21, w22, [x2, #0]
        ldr     w23, [x2, #8]
        umull   x17, w21, w17
        umaddl  x16, w22, w16, x17
        umaddl  x15, w23, w15, x16
        add     x12, x12, x15
        sub     x13, x13, x15
        add     x12, x12, x14
        add     x13, x13, x14
        add     x4, x12, x4
        and     x12, x4, #0xfffffff
        lsr     x4, x4, #28
        stp     w10, w12, [x3, #16]
        add     x5, x13, x5
        and     x10, x5, #0xfffffff
        lsr     x5, x5, #28
        stp     w11, w10, [x3, #48]
        ldp     w10, w11, [sp, #176]
        ldr     w12, [sp, #184]
        ldp     w13, w14, [x2, #32]
        ldp     w15, w16, [x2, #40]
        umull   x12, w13, w12
        umaddl  x11, w14, w11, x12
        umaddl  x10, w15, w10, x11
        umaddl  x10, w16, w16, x10
        ldr     w11, [x2, #28]
        umsubl  x10, w11, w11, x10
        ldr     w11, [x2, #60]
        umull   x11, w11, w11
        ldp     w12, w13, [sp, #240]
        ldr     w14, [sp, #248]
        ldp     w15, w16, [sp, #192]
        ldp     w17, w21, [sp, #200]
        umaddl  x11, w15, w14, x11
        umaddl  x11, w16, w13, x11
        umaddl  x11, w17, w12, x11
        umaddl  x11, w21, w21, x11
        ldr     w12, [sp, #220]
        umull   x12, w12, w12
        ldp     w13, w14, [sp, #144]
        ldr     w15, [sp, #152]
        ldp     w16, w17, [x2, #0]
        ldp     w21, w22, [x2, #8]
        umull   x15, w16, w15
        umaddl  x14, w17, w14, x15
        umaddl  x13, w21, w13, x14
        umaddl  x13, w22, w22, x13
        add     x10, x10, x13
        sub     x11, x11, x13
        add     x10, x10, x12
        add     x11, x11, x12
        add     x4, x10, x4
        and     x10, x4, #0xfffffff
        lsr     x4, x4, #28
        add     x5, x11, x5
        and     x11, x5, #0xfffffff
        lsr     x5, x5, #28
        ldp     w12, w13, [sp, #176]
        ldp     w14, w15, [sp, #184]
        ldp     w16, w17, [x2, #32]
        ldp     w21, w22, [x2, #40]
        umull   x15, w16, w15
        umaddl  x14, w17, w14, x15
        umaddl  x13, w21, w13, x14
        umaddl  x12, w22, w12, x13
        ldp     w13, w14, [sp, #240]
        ldp     w15, w16, [sp, #248]
        ldp     w17, w21, [sp, #192]
        ldp     w22, w23, [sp, #200]
        umull   x16, w17, w16
        umaddl  x15, w21, w15, x16
        umaddl  x14, w22, w14, x15
        umaddl  x13, w23, w13, x14
        ldp     w14, w15, [sp, #144]
        ldp     w16, w17, [sp, #152]
        ldp     w21, w22, [x2, #0]
        ldp     w2, w23, [x2, #8]
        umull   x17, w21, w17
        umaddl  x16, w22, w16, x17
        umaddl  x2, w2, w15, x16
        umaddl  x2, w23, w14, x2
        add     x12, x12, x2
        sub     x2, x13, x2
        add     x4, x12, x4
        and     x12, x4, #0xfffffff
        lsr     x4, x4, #28
        stp     w10, w12, [x3, #24]
        add     x2, x2, x5
        and     x5, x2, #0xfffffff
        lsr     x2, x2, #28
        stp     w11, w5, [x3, #56]
        add     x4, x7, x4
        add     x4, x4, x2
        add     x2, x6, x2
        and     x5, x4, #0xfffffff
        lsr     x4, x4, #28
        add     x4, x9, x4
        and     x6, x2, #0xfffffff
        lsr     x2, x2, #28
        add     x2, x8, x2
        stp     w6, w2, [x3, #0]
        stp     w5, w4, [x3, #32]
        add     x2, sp, #448
        add     x3, sp, #512
        add     x4, sp, #576
        mov     w5, #0x98aa
        mov     w6, #0x1ffffffe
        mov     w7, #0x1ffffffc
        add     x8, sp, #704
        ldp     w9, w10, [x2, #0]
        ldp     w11, w12, [x3, #0]
        add     w9, w9, w6
        sub     w9, w9, w11
        umaddl  x11, w9, w5, x11
        and     x13, x11, #0xfffffff
        lsr     x11, x11, #28
        add     w10, w10, w6
        sub     w10, w10, w12
        umaddl  x12, w10, w5, x12
        add     x11, x12, x11
        and     x12, x11, #0xfffffff
        lsr     x11, x11, #28
        stp     w9, w10, [x4, #0]
        ldp     w9, w10, [x2, #8]
        ldp     w14, w15, [x3, #8]
        add     w9, w9, w6
        sub     w9, w9, w14
        umaddl  x14, w9, w5, x14
        add     x11, x14, x11
        and     x14, x11, #0xfffffff
        lsr     x11, x11, #28
        add     w10, w10, w6
        sub     w10, w10, w15
        umaddl  x15, w10, w5, x15
        add     x11, x15, x11
        and     x15, x11, #0xfffffff
        lsr     x11, x11, #28
        stp     w14, w15, [x8, #8]
        stp     w9, w10, [x4, #8]
        ldp     w9, w10, [x2, #16]
        ldp     w14, w15, [x3, #16]
        add     w9, w9, w6
        sub     w9, w9, w14
        umaddl  x14, w9, w5, x14
        add     x11, x14, x11
        and     x14, x11, #0xfffffff
        lsr     x11, x11, #28
        add     w10, w10, w6
        sub     w10, w10, w15
        umaddl  x15, w10, w5, x15
        add     x11, x15, x11
        and     x15, x11, #0xfffffff
        lsr     x11, x11, #28
        stp     w14, w15, [x8, #16]
        stp     w9, w10, [x4, #16]
        ldp     w9, w10, [x2, #24]
        ldp     w14, w15, [x3, #24]
        add     w9, w9, w6
        sub     w9, w9, w14
        umaddl  x14, w9, w5, x14
        add     x11, x14, x11
        and     x14, x11, #0xfffffff
        lsr     x11, x11, #28
        add     w10, w10, w6
        sub     w10, w10, w15
        umaddl  x15, w10, w5, x15
        add     x11, x15, x11
        and     x15, x11, #0xfffffff
        lsr     x11, x11, #28
        stp     w14, w15, [x8, #24]
        stp     w9, w10, [x4, #24]
        ldp     w9, w10, [x2, #32]
        ldp     w14, w15, [x3, #32]
        add     w7, w9, w7
        sub     w7, w7, w14
        umaddl  x9, w7, w5, x14
        and     x14, x9, #0xfffffff
        lsr     x9, x9, #28
        add     w10, w10, w6
        sub     w10, w10, w15
        umaddl  x15, w10, w5, x15
        add     x9, x15, x9
        and     x15, x9, #0xfffffff
        lsr     x9, x9, #28
        stp     w7, w10, [x4, #32]
        ldp     w7, w10, [x2, #40]
        ldp     w16, w17, [x3, #40]
        add     w7, w7, w6
        sub     w7, w7, w16
        umaddl  x16, w7, w5, x16
        add     x9, x16, x9
        and     x16, x9, #0xfffffff
        lsr     x9, x9, #28
        add     w10, w10, w6
        sub     w10, w10, w17
        umaddl  x17, w10, w5, x17
        add     x9, x17, x9
        and     x17, x9, #0xfffffff
        lsr     x9, x9, #28
        stp     w16, w17, [x8, #40]
        stp     w7, w10, [x4, #40]
        ldp     w7, w10, [x2, #48]
        ldp     w16, w17, [x3, #48]
        add     w7, w7, w6
        sub     w7, w7, w16
        umaddl  x16, w7, w5, x16
        add     x9, x16, x9
        and     x16, x9, #0xfffffff
        lsr     x9, x9, #28
        add     w10, w10, w6
        sub     w10, w10, w17
        umaddl  x17, w10, w5, x17
        add     x9, x17, x9
        and     x17, x9, #0xfffffff
        lsr     x9, x9, #28
        stp     w16, w17, [x8, #48]
        stp     w7, w10, [x4, #48]
        ldp     w2, w7, [x2, #56]
        ldp     w3, w10, [x3, #56]
        add     w2, w2, w6
        sub     w2, w2, w3
        umaddl  x3, w2, w5, x3
        add     x3, x3, x9
        and     x9, x3, #0xfffffff
        lsr     x3, x3, #28
        add     w6, w7, w6
        sub     w6, w6, w10
        umaddl  x5, w6, w5, x10
        add     x3, x5, x3
        and     x5, x3, #0xfffffff
        lsr     x3, x3, #28
        stp     w9, w5, [x8, #56]
        stp     w2, w6, [x4, #56]
        add     x2, x14, x11
        add     x2, x2, x3
        add     x3, x13, x3
        and     x4, x2, #0xfffffff
        lsr     x2, x2, #28
        add     x2, x15, x2
        and     x5, x3, #0xfffffff
        lsr     x3, x3, #28
        add     x3, x12, x3
        stp     w5, w3, [x8, #0]
        stp     w4, w2, [x8, #32]
        add     x2, sp, #448
        add     x3, sp, #512
        add     x4, sp, #256
        ldp     x5, x6, [x2, #0]
        ldp     x7, x8, [x2, #32]
        add     x5, x5, x7
        add     x6, x6, x8
        stp     x5, x6, [x4, #0]
        ldp     x5, x6, [x2, #16]
        ldp     x7, x8, [x2, #48]
        add     x5, x5, x7
        add     x6, x6, x8
        stp     x5, x6, [x4, #16]
        ldp     x5, x6, [x3, #0]
        ldp     x7, x8, [x3, #32]
        add     x5, x5, x7
        add     x6, x6, x8
        stp     x5, x6, [x4, #32]
        ldp     x5, x6, [x3, #16]
        ldp     x7, x8, [x3, #48]
        add     x5, x5, x7
        add     x6, x6, x8
        stp     x5, x6, [x4, #48]
        ldp     w5, w6, [x2, #0]
        ldp     w7, w8, [x2, #8]
        ldp     w9, w10, [x2, #16]
        ldp     w11, w12, [x2, #24]
        ldp     w13, w14, [x3, #0]
        umull   x5, w5, w13
        umnegl  x12, w12, w14
        ldp     w13, w14, [x3, #8]
        umsubl  x11, w11, w13, x12
        umsubl  x10, w10, w14, x11
        ldp     w11, w12, [x3, #16]
        umsubl  x9, w9, w11, x10
        umsubl  x8, w8, w12, x9
        ldp     w9, w10, [x3, #24]
        umsubl  x7, w7, w9, x8
        umsubl  x6, w6, w10, x7
        ldp     w7, w8, [x2, #32]
        ldp     w9, w10, [x2, #40]
        ldp     w11, w12, [x2, #48]
        ldp     w13, w14, [x2, #56]
        ldp     w15, w16, [x3, #32]
        umaddl  x6, w7, w15, x6
        umull   x7, w14, w16
        ldp     w14, w15, [x3, #40]
        umaddl  x7, w13, w14, x7
        umaddl  x7, w12, w15, x7
        ldp     w12, w13, [x3, #48]
        umaddl  x7, w11, w12, x7
        umaddl  x7, w10, w13, x7
        ldp     w10, w11, [x3, #56]
        umaddl  x7, w9, w10, x7
        umaddl  x7, w8, w11, x7
        ldp     w8, w9, [x4, #0]
        ldp     w10, w11, [x4, #8]
        ldp     w12, w13, [x4, #16]
        ldp     w14, w15, [x4, #24]
        ldp     w16, w17, [x4, #32]
        umaddl  x7, w8, w16, x7
        umull   x8, w15, w17
        ldp     w15, w16, [x4, #40]
        umaddl  x8, w14, w15, x8
        umaddl  x8, w13, w16, x8
        ldp     w13, w14, [x4, #48]
        umaddl  x8, w12, w13, x8
        umaddl  x8, w11, w14, x8
        ldp     w11, w12, [x4, #56]
        umaddl  x8, w10, w11, x8
        umaddl  x8, w9, w12, x8
        add     x6, x6, x5
        sub     x5, x7, x5
        add     x6, x6, x8
        add     x5, x5, x8
        and     x7, x6, #0xfffffff
        lsr     x6, x6, #28
        and     x8, x5, #0xfffffff
        lsr     x5, x5, #28
        ldp     w9, w10, [x2, #0]
        ldp     w11, w12, [x2, #8]
        ldp     w13, w14, [x2, #16]
        ldp     w15, w16, [x2, #24]
        ldp     w17, w21, [x3, #0]
        umull   x10, w10, w17
        umaddl  x9, w9, w21, x10
        ldp     w10, w17, [x3, #8]
        umnegl  x10, w16, w10
        umsubl  x10, w15, w17, x10
        ldp     w15, w16, [x3, #16]
        umsubl  x10, w14, w15, x10
        umsubl  x10, w13, w16, x10
        ldp     w13, w14, [x3, #24]
        umsubl  x10, w12, w13, x10
        umsubl  x10, w11, w14, x10
        ldp     w11, w12, [x2, #32]
        ldp     w13, w14, [x2, #40]
        ldp     w15, w16, [x2, #48]
        ldp     w17, w21, [x2, #56]
        ldp     w22, w23, [x3, #32]
        umaddl  x10, w12, w22, x10
        umaddl  x10, w11, w23, x10
        ldp     w11, w12, [x3, #40]
        umull   x11, w21, w11
        umaddl  x11, w17, w12, x11
        ldp     w12, w17, [x3, #48]
        umaddl  x11, w16, w12, x11
        umaddl  x11, w15, w17, x11
        ldp     w12, w15, [x3, #56]
        umaddl  x11, w14, w12, x11
        umaddl  x11, w13, w15, x11
        ldp     w12, w13, [x4, #0]
        ldp     w14, w15, [x4, #8]
        ldp     w16, w17, [x4, #16]
        ldp     w21, w22, [x4, #24]
        ldp     w23, w24, [x4, #32]
        umaddl  x11, w13, w23, x11
        umaddl  x11, w12, w24, x11
        ldp     w12, w13, [x4, #40]
        umull   x12, w22, w12
        umaddl  x12, w21, w13, x12
        ldp     w13, w21, [x4, #48]
        umaddl  x12, w17, w13, x12
        umaddl  x12, w16, w21, x12
        ldp     w13, w16, [x4, #56]
        umaddl  x12, w15, w13, x12
        umaddl  x12, w14, w16, x12
        add     x10, x10, x9
        sub     x9, x11, x9
        add     x10, x10, x12
        add     x9, x9, x12
        add     x6, x10, x6
        and     x10, x6, #0xfffffff
        lsr     x6, x6, #28
        add     x5, x9, x5
        and     x9, x5, #0xfffffff
        lsr     x5, x5, #28
        ldp     w11, w12, [x2, #0]
        ldp     w13, w14, [x2, #8]
        ldp     w15, w16, [x2, #16]
        ldp     w17, w21, [x2, #24]
        ldp     w22, w23, [x3, #0]
        umull   x13, w13, w22
        umaddl  x12, w12, w23, x13
        ldp     w13, w22, [x3, #8]
        umaddl  x11, w11, w13, x12
        umnegl  x12, w21, w22
        ldp     w13, w21, [x3, #16]
        umsubl  x12, w17, w13, x12
        umsubl  x12, w16, w21, x12
        ldp     w13, w16, [x3, #24]
        umsubl  x12, w15, w13, x12
        umsubl  x12, w14, w16, x12
        ldp     w13, w14, [x2, #32]
        ldp     w15, w16, [x2, #40]
        ldp     w17, w21, [x2, #48]
        ldp     w22, w23, [x2, #56]
        ldp     w24, w25, [x3, #32]
        umaddl  x12, w15, w24, x12
        umaddl  x12, w14, w25, x12
        ldp     w14, w15, [x3, #40]
        umaddl  x12, w13, w14, x12
        umull   x13, w23, w15
        ldp     w14, w15, [x3, #48]
        umaddl  x13, w22, w14, x13
        umaddl  x13, w21, w15, x13
        ldp     w14, w15, [x3, #56]
        umaddl  x13, w17, w14, x13
        umaddl  x13, w16, w15, x13
        ldp     w14, w15, [x4, #0]
        ldp     w16, w17, [x4, #8]
        ldp     w21, w22, [x4, #16]
        ldp     w23, w24, [x4, #24]
        ldp     w25, w26, [x4, #32]
        umaddl  x13, w16, w25, x13
        umaddl  x13, w15, w26, x13
        ldp     w15, w16, [x4, #40]
        umaddl  x13, w14, w15, x13
        umull   x14, w24, w16
        ldp     w15, w16, [x4, #48]
        umaddl  x14, w23, w15, x14
        umaddl  x14, w22, w16, x14
        ldp     w15, w16, [x4, #56]
        umaddl  x14, w21, w15, x14
        umaddl  x14, w17, w16, x14
        add     x12, x12, x11
        sub     x11, x13, x11
        add     x12, x12, x14
        add     x11, x11, x14
        add     x6, x12, x6
        and     x12, x6, #0xfffffff
        lsr     x6, x6, #28
        add     x5, x11, x5
        and     x11, x5, #0xfffffff
        lsr     x5, x5, #28
        ldp     w13, w14, [x2, #0]
        ldp     w15, w16, [x2, #8]
        ldp     w17, w21, [x2, #16]
        ldp     w22, w23, [x2, #24]
        ldp     w24, w25, [x3, #0]
        umull   x16, w16, w24
        umaddl  x15, w15, w25, x16
        ldp     w16, w24, [x3, #8]
        umaddl  x14, w14, w16, x15
        umaddl  x13, w13, w24, x14
        ldp     w14, w15, [x3, #16]
        umnegl  x14, w23, w14
        umsubl  x14, w22, w15, x14
        ldp     w15, w16, [x3, #24]
        umsubl  x14, w21, w15, x14
        umsubl  x14, w17, w16, x14
        ldp     w15, w16, [x2, #32]
        ldp     w17, w21, [x2, #40]
        ldp     w22, w23, [x2, #48]
        ldp     w24, w25, [x2, #56]
        ldp     w26, w27, [x3, #32]
        umaddl  x14, w21, w26, x14
        umaddl  x14, w17, w27, x14
        ldp     w17, w21, [x3, #40]
        umaddl  x14, w16, w17, x14
        umaddl  x14, w15, w21, x14
        ldp     w15, w16, [x3, #48]
        umull   x15, w25, w15
        umaddl  x15, w24, w16, x15
        ldp     w16, w17, [x3, #56]
        umaddl  x15, w23, w16, x15
        umaddl  x15, w22, w17, x15
        ldp     w16, w17, [x4, #0]
        ldp     w21, w22, [x4, #8]
        ldp     w23, w24, [x4, #16]
        ldp     w25, w26, [x4, #24]
        ldp     w27, w28, [x4, #32]
        umaddl  x15, w22, w27, x15
        umaddl  x15, w21, w28, x15
        ldp     w21, w22, [x4, #40]
        umaddl  x15, w17, w21, x15
        umaddl  x15, w16, w22, x15
        ldp     w16, w17, [x4, #48]
        umull   x16, w26, w16
        umaddl  x16, w25, w17, x16
        ldp     w17, w21, [x4, #56]
        umaddl  x16, w24, w17, x16
        umaddl  x16, w23, w21, x16
        add     x14, x14, x13
        sub     x13, x15, x13
        add     x14, x14, x16
        add     x13, x13, x16
        add     x6, x14, x6
        and     x14, x6, #0xfffffff
        lsr     x6, x6, #28
        stp     w12, w14, [x0, #8]
        add     x5, x13, x5
        and     x12, x5, #0xfffffff
        lsr     x5, x5, #28
        stp     w11, w12, [x0, #40]
        ldp     w11, w12, [x2, #0]
        ldp     w13, w14, [x2, #8]
        ldp     w15, w16, [x2, #16]
        ldp     w17, w21, [x2, #24]
        ldp     w22, w23, [x3, #0]
        umull   x15, w15, w22
        umaddl  x14, w14, w23, x15
        ldp     w15, w22, [x3, #8]
        umaddl  x13, w13, w15, x14
        umaddl  x12, w12, w22, x13
        ldp     w13, w14, [x3, #16]
        umaddl  x11, w11, w13, x12
        umnegl  x12, w21, w14
        ldp     w13, w14, [x3, #24]
        umsubl  x12, w17, w13, x12
        umsubl  x12, w16, w14, x12
        ldp     w13, w14, [x2, #32]
        ldp     w15, w16, [x2, #40]
        ldp     w17, w21, [x2, #48]
        ldp     w22, w23, [x2, #56]
        ldp     w24, w25, [x3, #32]
        umaddl  x12, w17, w24, x12
        umaddl  x12, w16, w25, x12
        ldp     w16, w17, [x3, #40]
        umaddl  x12, w15, w16, x12
        umaddl  x12, w14, w17, x12
        ldp     w14, w15, [x3, #48]
        umaddl  x12, w13, w14, x12
        umull   x13, w23, w15
        ldp     w14, w15, [x3, #56]
        umaddl  x13, w22, w14, x13
        umaddl  x13, w21, w15, x13
        ldp     w14, w15, [x4, #0]
        ldp     w16, w17, [x4, #8]
        ldp     w21, w22, [x4, #16]
        ldp     w23, w24, [x4, #24]
        ldp     w25, w26, [x4, #32]
        umaddl  x13, w21, w25, x13
        umaddl  x13, w17, w26, x13
        ldp     w17, w21, [x4, #40]
        umaddl  x13, w16, w17, x13
        umaddl  x13, w15, w21, x13
        ldp     w15, w16, [x4, #48]
        umaddl  x13, w14, w15, x13
        umull   x14, w24, w16
        ldp     w15, w16, [x4, #56]
        umaddl  x14, w23, w15, x14
        umaddl  x14, w22, w16, x14
        add     x12, x12, x11
        sub     x11, x13, x11
        add     x12, x12, x14
        add     x11, x11, x14
        add     x6, x12, x6
        and     x12, x6, #0xfffffff
        lsr     x6, x6, #28
        add     x5, x11, x5
        and     x11, x5, #0xfffffff
        lsr     x5, x5, #28
        ldp     w13, w14, [x2, #0]
        ldp     w15, w16, [x2, #8]
        ldp     w17, w21, [x2, #16]
        ldp     w22, w23, [x2, #24]
        ldp     w24, w25, [x3, #0]
        umull   x21, w21, w24
        umaddl  x17, w17, w25, x21
        ldp     w21, w24, [x3, #8]
        umaddl  x16, w16, w21, x17
        umaddl  x15, w15, w24, x16
        ldp     w16, w17, [x3, #16]
        umaddl  x14, w14, w16, x15
        umaddl  x13, w13, w17, x14
        ldp     w14, w15, [x3, #24]
        umnegl  x14, w23, w14
        umsubl  x14, w22, w15, x14
        ldp     w15, w16, [x2, #32]
        ldp     w17, w21, [x2, #40]
        ldp     w22, w23, [x2, #48]
        ldp     w24, w25, [x2, #56]
        ldp     w26, w27, [x3, #32]
        umaddl  x14, w23, w26, x14
        umaddl  x14, w22, w27, x14
        ldp     w22, w23, [x3, #40]
        umaddl  x14, w21, w22, x14
        umaddl  x14, w17, w23, x14
        ldp     w17, w21, [x3, #48]
        umaddl  x14, w16, w17, x14
        umaddl  x14, w15, w21, x14
        ldp     w15, w16, [x3, #56]
        umull   x15, w25, w15
        umaddl  x15, w24, w16, x15
        ldp     w16, w17, [x4, #0]
        ldp     w21, w22, [x4, #8]
        ldp     w23, w24, [x4, #16]
        ldp     w25, w26, [x4, #24]
        ldp     w27, w28, [x4, #32]
        umaddl  x15, w24, w27, x15
        umaddl  x15, w23, w28, x15
        ldp     w23, w24, [x4, #40]
        umaddl  x15, w22, w23, x15
        umaddl  x15, w21, w24, x15
        ldp     w21, w22, [x4, #48]
        umaddl  x15, w17, w21, x15
        umaddl  x15, w16, w22, x15
        ldp     w16, w17, [x4, #56]
        umull   x16, w26, w16
        umaddl  x16, w25, w17, x16
        add     x14, x14, x13
        sub     x13, x15, x13
        add     x14, x14, x16
        add     x13, x13, x16
        add     x6, x14, x6
        and     x14, x6, #0xfffffff
        lsr     x6, x6, #28
        stp     w12, w14, [x0, #16]
        add     x5, x13, x5
        and     x12, x5, #0xfffffff
        lsr     x5, x5, #28
        stp     w11, w12, [x0, #48]
        ldp     w11, w12, [x2, #0]
        ldp     w13, w14, [x2, #8]
        ldp     w15, w16, [x2, #16]
        ldp     w17, w21, [x2, #24]
        ldp     w22, w23, [x3, #0]
        umull   x17, w17, w22
        umaddl  x16, w16, w23, x17
        ldp     w17, w22, [x3, #8]
        umaddl  x15, w15, w17, x16
        umaddl  x14, w14, w22, x15
        ldp     w15, w16, [x3, #16]
        umaddl  x13, w13, w15, x14
        umaddl  x12, w12, w16, x13
        ldp     w13, w14, [x3, #24]
        umaddl  x11, w11, w13, x12
        umnegl  x12, w21, w14
        ldp     w13, w14, [x2, #32]
        ldp     w15, w16, [x2, #40]
        ldp     w17, w21, [x2, #48]
        ldp     w22, w23, [x2, #56]
        ldp     w24, w25, [x3, #32]
        umaddl  x12, w22, w24, x12
        umaddl  x12, w21, w25, x12
        ldp     w21, w22, [x3, #40]
        umaddl  x12, w17, w21, x12
        umaddl  x12, w16, w22, x12
        ldp     w16, w17, [x3, #48]
        umaddl  x12, w15, w16, x12
        umaddl  x12, w14, w17, x12
        ldp     w14, w15, [x3, #56]
        umaddl  x12, w13, w14, x12
        umull   x13, w23, w15
        ldp     w14, w15, [x4, #0]
        ldp     w16, w17, [x4, #8]
        ldp     w21, w22, [x4, #16]
        ldp     w23, w24, [x4, #24]
        ldp     w25, w26, [x4, #32]
        umaddl  x13, w23, w25, x13
        umaddl  x13, w22, w26, x13
        ldp     w22, w23, [x4, #40]
        umaddl  x13, w21, w22, x13
        umaddl  x13, w17, w23, x13
        ldp     w17, w21, [x4, #48]
        umaddl  x13, w16, w17, x13
        umaddl  x13, w15, w21, x13
        ldp     w15, w16, [x4, #56]
        umaddl  x13, w14, w15, x13
        umull   x14, w24, w16
        add     x12, x12, x11
        sub     x11, x13, x11
        add     x12, x12, x14
        add     x11, x11, x14
        add     x6, x12, x6
        and     x12, x6, #0xfffffff
        lsr     x6, x6, #28
        add     x5, x11, x5
        and     x11, x5, #0xfffffff
        lsr     x5, x5, #28
        ldp     w13, w14, [x2, #0]
        ldp     w15, w16, [x2, #8]
        ldp     w17, w21, [x2, #16]
        ldp     w22, w23, [x2, #24]
        ldp     w24, w25, [x3, #0]
        umull   x23, w23, w24
        umaddl  x22, w22, w25, x23
        ldp     w23, w24, [x3, #8]
        umaddl  x21, w21, w23, x22
        umaddl  x17, w17, w24, x21
        ldp     w21, w22, [x3, #16]
        umaddl  x16, w16, w21, x17
        umaddl  x15, w15, w22, x16
        ldp     w16, w17, [x3, #24]
        umaddl  x14, w14, w16, x15
        umaddl  x13, w13, w17, x14
        ldp     w14, w15, [x2, #32]
        ldp     w16, w17, [x2, #40]
        ldp     w21, w22, [x2, #48]
        ldp     w2, w23, [x2, #56]
        ldp     w24, w25, [x3, #32]
        umull   x23, w23, w24
        umaddl  x2, w2, w25, x23
        ldp     w23, w24, [x3, #40]
        umaddl  x2, w22, w23, x2
        umaddl  x2, w21, w24, x2
        ldp     w21, w22, [x3, #48]
        umaddl  x2, w17, w21, x2
        umaddl  x2, w16, w22, x2
        ldp     w3, w16, [x3, #56]
        umaddl  x2, w15, w3, x2
        umaddl  x2, w14, w16, x2
        ldp     w3, w14, [x4, #0]
        ldp     w15, w16, [x4, #8]
        ldp     w17, w21, [x4, #16]
        ldp     w22, w23, [x4, #24]
        ldp     w24, w25, [x4, #32]
        umull   x23, w23, w24
        umaddl  x22, w22, w25, x23
        ldp     w23, w24, [x4, #40]
        umaddl  x21, w21, w23, x22
        umaddl  x17, w17, w24, x21
        ldp     w21, w22, [x4, #48]
        umaddl  x16, w16, w21, x17
        umaddl  x15, w15, w22, x16
        ldp     w4, w16, [x4, #56]
        umaddl  x4, w14, w4, x15
        umaddl  x3, w3, w16, x4
        add     x2, x2, x13
        sub     x3, x3, x13
        add     x2, x2, x6
        and     x4, x2, #0xfffffff
        lsr     x2, x2, #28
        stp     w12, w4, [x0, #24]
        add     x3, x3, x5
        and     x4, x3, #0xfffffff
        lsr     x3, x3, #28
        stp     w11, w4, [x0, #56]
        add     x2, x8, x2
        add     x2, x2, x3
        add     x3, x7, x3
        and     x4, x2, #0xfffffff
        lsr     x2, x2, #28
        add     x2, x9, x2
        and     x5, x3, #0xfffffff
        lsr     x3, x3, #28
        add     x3, x10, x3
        stp     w5, w3, [x0, #0]
        stp     w4, w2, [x0, #32]
        add     x2, sp, #576
        add     x3, sp, #704
        add     x4, sp, #256
        ldp     x5, x6, [x2, #0]
        ldp     x7, x8, [x2, #32]
        add     x5, x5, x7
        add     x6, x6, x8
        stp     x5, x6, [x4, #0]
        ldp     x5, x6, [x2, #16]
        ldp     x7, x8, [x2, #48]
        add     x5, x5, x7
        add     x6, x6, x8
        stp     x5, x6, [x4, #16]
        ldp     x5, x6, [x3, #0]
        ldp     x7, x8, [x3, #32]
        add     x5, x5, x7
        add     x6, x6, x8
        stp     x5, x6, [x4, #32]
        ldp     x5, x6, [x3, #16]
        ldp     x7, x8, [x3, #48]
        add     x5, x5, x7
        add     x6, x6, x8
        stp     x5, x6, [x4, #48]
        ldp     w5, w6, [x2, #0]
        ldp     w7, w8, [x2, #8]
        ldp     w9, w10, [x2, #16]
        ldp     w11, w12, [x2, #24]
        ldp     w13, w14, [x3, #0]
        umull   x5, w5, w13
        umnegl  x12, w12, w14
        ldp     w13, w14, [x3, #8]
        umsubl  x11, w11, w13, x12
        umsubl  x10, w10, w14, x11
        ldp     w11, w12, [x3, #16]
        umsubl  x9, w9, w11, x10
        umsubl  x8, w8, w12, x9
        ldp     w9, w10, [x3, #24]
        umsubl  x7, w7, w9, x8
        umsubl  x6, w6, w10, x7
        ldp     w7, w8, [x2, #32]
        ldp     w9, w10, [x2, #40]
        ldp     w11, w12, [x2, #48]
        ldp     w13, w14, [x2, #56]
        ldp     w15, w16, [x3, #32]
        umaddl  x6, w7, w15, x6
        umull   x7, w14, w16
        ldp     w14, w15, [x3, #40]
        umaddl  x7, w13, w14, x7
        umaddl  x7, w12, w15, x7
        ldp     w12, w13, [x3, #48]
        umaddl  x7, w11, w12, x7
        umaddl  x7, w10, w13, x7
        ldp     w10, w11, [x3, #56]
        umaddl  x7, w9, w10, x7
        umaddl  x7, w8, w11, x7
        ldp     w8, w9, [x4, #0]
        ldp     w10, w11, [x4, #8]
        ldp     w12, w13, [x4, #16]
        ldp     w14, w15, [x4, #24]
        ldp     w16, w17, [x4, #32]
        umaddl  x7, w8, w16, x7
        umull   x8, w15, w17
        ldp     w15, w16, [x4, #40]
        umaddl  x8, w14, w15, x8
        umaddl  x8, w13, w16, x8
        ldp     w13, w14, [x4, #48]
        umaddl  x8, w12, w13, x8
        umaddl  x8, w11, w14, x8
        ldp     w11, w12, [x4, #56]
        umaddl  x8, w10, w11, x8
        umaddl  x8, w9, w12, x8
        add     x6, x6, x5
        sub     x5, x7, x5
        add     x6, x6, x8
        add     x5, x5, x8
        and     x7, x6, #0xfffffff
        lsr     x6, x6, #28
        and     x8, x5, #0xfffffff
        lsr     x5, x5, #28
        ldp     w9, w10, [x2, #0]
        ldp     w11, w12, [x2, #8]
        ldp     w13, w14, [x2, #16]
        ldp     w15, w16, [x2, #24]
        ldp     w17, w21, [x3, #0]
        umull   x10, w10, w17
        umaddl  x9, w9, w21, x10
        ldp     w10, w17, [x3, #8]
        umnegl  x10, w16, w10
        umsubl  x10, w15, w17, x10
        ldp     w15, w16, [x3, #16]
        umsubl  x10, w14, w15, x10
        umsubl  x10, w13, w16, x10
        ldp     w13, w14, [x3, #24]
        umsubl  x10, w12, w13, x10
        umsubl  x10, w11, w14, x10
        ldp     w11, w12, [x2, #32]
        ldp     w13, w14, [x2, #40]
        ldp     w15, w16, [x2, #48]
        ldp     w17, w21, [x2, #56]
        ldp     w22, w23, [x3, #32]
        umaddl  x10, w12, w22, x10
        umaddl  x10, w11, w23, x10
        ldp     w11, w12, [x3, #40]
        umull   x11, w21, w11
        umaddl  x11, w17, w12, x11
        ldp     w12, w17, [x3, #48]
        umaddl  x11, w16, w12, x11
        umaddl  x11, w15, w17, x11
        ldp     w12, w15, [x3, #56]
        umaddl  x11, w14, w12, x11
        umaddl  x11, w13, w15, x11
        ldp     w12, w13, [x4, #0]
        ldp     w14, w15, [x4, #8]
        ldp     w16, w17, [x4, #16]
        ldp     w21, w22, [x4, #24]
        ldp     w23, w24, [x4, #32]
        umaddl  x11, w13, w23, x11
        umaddl  x11, w12, w24, x11
        ldp     w12, w13, [x4, #40]
        umull   x12, w22, w12
        umaddl  x12, w21, w13, x12
        ldp     w13, w21, [x4, #48]
        umaddl  x12, w17, w13, x12
        umaddl  x12, w16, w21, x12
        ldp     w13, w16, [x4, #56]
        umaddl  x12, w15, w13, x12
        umaddl  x12, w14, w16, x12
        add     x10, x10, x9
        sub     x9, x11, x9
        add     x10, x10, x12
        add     x9, x9, x12
        add     x6, x10, x6
        and     x10, x6, #0xfffffff
        lsr     x6, x6, #28
        add     x5, x9, x5
        and     x9, x5, #0xfffffff
        lsr     x5, x5, #28
        ldp     w11, w12, [x2, #0]
        ldp     w13, w14, [x2, #8]
        ldp     w15, w16, [x2, #16]
        ldp     w17, w21, [x2, #24]
        ldp     w22, w23, [x3, #0]
        umull   x13, w13, w22
        umaddl  x12, w12, w23, x13
        ldp     w13, w22, [x3, #8]
        umaddl  x11, w11, w13, x12
        umnegl  x12, w21, w22
        ldp     w13, w21, [x3, #16]
        umsubl  x12, w17, w13, x12
        umsubl  x12, w16, w21, x12
        ldp     w13, w16, [x3, #24]
        umsubl  x12, w15, w13, x12
        umsubl  x12, w14, w16, x12
        ldp     w13, w14, [x2, #32]
        ldp     w15, w16, [x2, #40]
        ldp     w17, w21, [x2, #48]
        ldp     w22, w23, [x2, #56]
        ldp     w24, w25, [x3, #32]
        umaddl  x12, w15, w24, x12
        umaddl  x12, w14, w25, x12
        ldp     w14, w15, [x3, #40]
        umaddl  x12, w13, w14, x12
        umull   x13, w23, w15
        ldp     w14, w15, [x3, #48]
        umaddl  x13, w22, w14, x13
        umaddl  x13, w21, w15, x13
        ldp     w14, w15, [x3, #56]
        umaddl  x13, w17, w14, x13
        umaddl  x13, w16, w15, x13
        ldp     w14, w15, [x4, #0]
        ldp     w16, w17, [x4, #8]
        ldp     w21, w22, [x4, #16]
        ldp     w23, w24, [x4, #24]
        ldp     w25, w26, [x4, #32]
        umaddl  x13, w16, w25, x13
        umaddl  x13, w15, w26, x13
        ldp     w15, w16, [x4, #40]
        umaddl  x13, w14, w15, x13
        umull   x14, w24, w16
        ldp     w15, w16, [x4, #48]
        umaddl  x14, w23, w15, x14
        umaddl  x14, w22, w16, x14
        ldp     w15, w16, [x4, #56]
        umaddl  x14, w21, w15, x14
        umaddl  x14, w17, w16, x14
        add     x12, x12, x11
        sub     x11, x13, x11
        add     x12, x12, x14
        add     x11, x11, x14
        add     x6, x12, x6
        and     x12, x6, #0xfffffff
        lsr     x6, x6, #28
        add     x5, x11, x5
        and     x11, x5, #0xfffffff
        lsr     x5, x5, #28
        ldp     w13, w14, [x2, #0]
        ldp     w15, w16, [x2, #8]
        ldp     w17, w21, [x2, #16]
        ldp     w22, w23, [x2, #24]
        ldp     w24, w25, [x3, #0]
        umull   x16, w16, w24
        umaddl  x15, w15, w25, x16
        ldp     w16, w24, [x3, #8]
        umaddl  x14, w14, w16, x15
        umaddl  x13, w13, w24, x14
        ldp     w14, w15, [x3, #16]
        umnegl  x14, w23, w14
        umsubl  x14, w22, w15, x14
        ldp     w15, w16, [x3, #24]
        umsubl  x14, w21, w15, x14
        umsubl  x14, w17, w16, x14
        ldp     w15, w16, [x2, #32]
        ldp     w17, w21, [x2, #40]
        ldp     w22, w23, [x2, #48]
        ldp     w24, w25, [x2, #56]
        ldp     w26, w27, [x3, #32]
        umaddl  x14, w21, w26, x14
        umaddl  x14, w17, w27, x14
        ldp     w17, w21, [x3, #40]
        umaddl  x14, w16, w17, x14
        umaddl  x14, w15, w21, x14
        ldp     w15, w16, [x3, #48]
        umull   x15, w25, w15
        umaddl  x15, w24, w16, x15
        ldp     w16, w17, [x3, #56]
        umaddl  x15, w23, w16, x15
        umaddl  x15, w22, w17, x15
        ldp     w16, w17, [x4, #0]
        ldp     w21, w22, [x4, #8]
        ldp     w23, w24, [x4, #16]
        ldp     w25, w26, [x4, #24]
        ldp     w27, w28, [x4, #32]
        umaddl  x15, w22, w27, x15
        umaddl  x15, w21, w28, x15
        ldp     w21, w22, [x4, #40]
        umaddl  x15, w17, w21, x15
        umaddl  x15, w16, w22, x15
        ldp     w16, w17, [x4, #48]
        umull   x16, w26, w16
        umaddl  x16, w25, w17, x16
        ldp     w17, w21, [x4, #56]
        umaddl  x16, w24, w17, x16
        umaddl  x16, w23, w21, x16
        add     x14, x14, x13
        sub     x13, x15, x13
        add     x14, x14, x16
        add     x13, x13, x16
        add     x6, x14, x6
        and     x14, x6, #0xfffffff
        lsr     x6, x6, #28
        stp     w12, w14, [x0, #72]
        add     x5, x13, x5
        and     x12, x5, #0xfffffff
        lsr     x5, x5, #28
        stp     w11, w12, [x0, #104]
        ldp     w11, w12, [x2, #0]
        ldp     w13, w14, [x2, #8]
        ldp     w15, w16, [x2, #16]
        ldp     w17, w21, [x2, #24]
        ldp     w22, w23, [x3, #0]
        umull   x15, w15, w22
        umaddl  x14, w14, w23, x15
        ldp     w15, w22, [x3, #8]
        umaddl  x13, w13, w15, x14
        umaddl  x12, w12, w22, x13
        ldp     w13, w14, [x3, #16]
        umaddl  x11, w11, w13, x12
        umnegl  x12, w21, w14
        ldp     w13, w14, [x3, #24]
        umsubl  x12, w17, w13, x12
        umsubl  x12, w16, w14, x12
        ldp     w13, w14, [x2, #32]
        ldp     w15, w16, [x2, #40]
        ldp     w17, w21, [x2, #48]
        ldp     w22, w23, [x2, #56]
        ldp     w24, w25, [x3, #32]
        umaddl  x12, w17, w24, x12
        umaddl  x12, w16, w25, x12
        ldp     w16, w17, [x3, #40]
        umaddl  x12, w15, w16, x12
        umaddl  x12, w14, w17, x12
        ldp     w14, w15, [x3, #48]
        umaddl  x12, w13, w14, x12
        umull   x13, w23, w15
        ldp     w14, w15, [x3, #56]
        umaddl  x13, w22, w14, x13
        umaddl  x13, w21, w15, x13
        ldp     w14, w15, [x4, #0]
        ldp     w16, w17, [x4, #8]
        ldp     w21, w22, [x4, #16]
        ldp     w23, w24, [x4, #24]
        ldp     w25, w26, [x4, #32]
        umaddl  x13, w21, w25, x13
        umaddl  x13, w17, w26, x13
        ldp     w17, w21, [x4, #40]
        umaddl  x13, w16, w17, x13
        umaddl  x13, w15, w21, x13
        ldp     w15, w16, [x4, #48]
        umaddl  x13, w14, w15, x13
        umull   x14, w24, w16
        ldp     w15, w16, [x4, #56]
        umaddl  x14, w23, w15, x14
        umaddl  x14, w22, w16, x14
        add     x12, x12, x11
        sub     x11, x13, x11
        add     x12, x12, x14
        add     x11, x11, x14
        add     x6, x12, x6
        and     x12, x6, #0xfffffff
        lsr     x6, x6, #28
        add     x5, x11, x5
        and     x11, x5, #0xfffffff
        lsr     x5, x5, #28
        ldp     w13, w14, [x2, #0]
        ldp     w15, w16, [x2, #8]
        ldp     w17, w21, [x2, #16]
        ldp     w22, w23, [x2, #24]
        ldp     w24, w25, [x3, #0]
        umull   x21, w21, w24
        umaddl  x17, w17, w25, x21
        ldp     w21, w24, [x3, #8]
        umaddl  x16, w16, w21, x17
        umaddl  x15, w15, w24, x16
        ldp     w16, w17, [x3, #16]
        umaddl  x14, w14, w16, x15
        umaddl  x13, w13, w17, x14
        ldp     w14, w15, [x3, #24]
        umnegl  x14, w23, w14
        umsubl  x14, w22, w15, x14
        ldp     w15, w16, [x2, #32]
        ldp     w17, w21, [x2, #40]
        ldp     w22, w23, [x2, #48]
        ldp     w24, w25, [x2, #56]
        ldp     w26, w27, [x3, #32]
        umaddl  x14, w23, w26, x14
        umaddl  x14, w22, w27, x14
        ldp     w22, w23, [x3, #40]
        umaddl  x14, w21, w22, x14
        umaddl  x14, w17, w23, x14
        ldp     w17, w21, [x3, #48]
        umaddl  x14, w16, w17, x14
        umaddl  x14, w15, w21, x14
        ldp     w15, w16, [x3, #56]
        umull   x15, w25, w15
        umaddl  x15, w24, w16, x15
        ldp     w16, w17, [x4, #0]
        ldp     w21, w22, [x4, #8]
        ldp     w23, w24, [x4, #16]
        ldp     w25, w26, [x4, #24]
        ldp     w27, w28, [x4, #32]
        umaddl  x15, w24, w27, x15
        umaddl  x15, w23, w28, x15
        ldp     w23, w24, [x4, #40]
        umaddl  x15, w22, w23, x15
        umaddl  x15, w21, w24, x15
        ldp     w21, w22, [x4, #48]
        umaddl  x15, w17, w21, x15
        umaddl  x15, w16, w22, x15
        ldp     w16, w17, [x4, #56]
        umull   x16, w26, w16
        umaddl  x16, w25, w17, x16
        add     x14, x14, x13
        sub     x13, x15, x13
        add     x14, x14, x16
        add     x13, x13, x16
        add     x6, x14, x6
        and     x14, x6, #0xfffffff
        lsr     x6, x6, #28
        stp     w12, w14, [x0, #80]
        add     x5, x13, x5
        and     x12, x5, #0xfffffff
        lsr     x5, x5, #28
        stp     w11, w12, [x0, #112]
        ldp     w11, w12, [x2, #0]
        ldp     w13, w14, [x2, #8]
        ldp     w15, w16, [x2, #16]
        ldp     w17, w21, [x2, #24]
        ldp     w22, w23, [x3, #0]
        umull   x17, w17, w22
        umaddl  x16, w16, w23, x17
        ldp     w17, w22, [x3, #8]
        umaddl  x15, w15, w17, x16
        umaddl  x14, w14, w22, x15
        ldp     w15, w16, [x3, #16]
        umaddl  x13, w13, w15, x14
        umaddl  x12, w12, w16, x13
        ldp     w13, w14, [x3, #24]
        umaddl  x11, w11, w13, x12
        umnegl  x12, w21, w14
        ldp     w13, w14, [x2, #32]
        ldp     w15, w16, [x2, #40]
        ldp     w17, w21, [x2, #48]
        ldp     w22, w23, [x2, #56]
        ldp     w24, w25, [x3, #32]
        umaddl  x12, w22, w24, x12
        umaddl  x12, w21, w25, x12
        ldp     w21, w22, [x3, #40]
        umaddl  x12, w17, w21, x12
        umaddl  x12, w16, w22, x12
        ldp     w16, w17, [x3, #48]
        umaddl  x12, w15, w16, x12
        umaddl  x12, w14, w17, x12
        ldp     w14, w15, [x3, #56]
        umaddl  x12, w13, w14, x12
        umull   x13, w23, w15
        ldp     w14, w15, [x4, #0]
        ldp     w16, w17, [x4, #8]
        ldp     w21, w22, [x4, #16]
        ldp     w23, w24, [x4, #24]
        ldp     w25, w26, [x4, #32]
        umaddl  x13, w23, w25, x13
        umaddl  x13, w22, w26, x13
        ldp     w22, w23, [x4, #40]
        umaddl  x13, w21, w22, x13
        umaddl  x13, w17, w23, x13
        ldp     w17, w21, [x4, #48]
        umaddl  x13, w16, w17, x13
        umaddl  x13, w15, w21, x13
        ldp     w15, w16, [x4, #56]
        umaddl  x13, w14, w15, x13
        umull   x14, w24, w16
        add     x12, x12, x11
        sub     x11, x13, x11
        add     x12, x12, x14
        add     x11, x11, x14
        add     x6, x12, x6
        and     x12, x6, #0xfffffff
        lsr     x6, x6, #28
        add     x5, x11, x5
        and     x11, x5, #0xfffffff
        lsr     x5, x5, #28
        ldp     w13, w14, [x2, #0]
        ldp     w15, w16, [x2, #8]
        ldp     w17, w21, [x2, #16]
        ldp     w22, w23, [x2, #24]
        ldp     w24, w25, [x3, #0]
        umull   x23, w23, w24
        umaddl  x22, w22, w25, x23
        ldp     w23, w24, [x3, #8]
        umaddl  x21, w21, w23, x22
        umaddl  x17, w17, w24, x21
        ldp     w21, w22, [x3, #16]
        umaddl  x16, w16, w21, x17
        umaddl  x15, w15, w22, x16
        ldp     w16, w17, [x3, #24]
        umaddl  x14, w14, w16, x15
        umaddl  x13, w13, w17, x14
        ldp     w14, w15, [x2, #32]
        ldp     w16, w17, [x2, #40]
        ldp     w21, w22, [x2, #48]
        ldp     w2, w23, [x2, #56]
        ldp     w24, w25, [x3, #32]
        umull   x23, w23, w24
        umaddl  x2, w2, w25, x23
        ldp     w23, w24, [x3, #40]
        umaddl  x2, w22, w23, x2
        umaddl  x2, w21, w24, x2
        ldp     w21, w22, [x3, #48]
        umaddl  x2, w17, w21, x2
        umaddl  x2, w16, w22, x2
        ldp     w3, w16, [x3, #56]
        umaddl  x2, w15, w3, x2
        umaddl  x2, w14, w16, x2
        ldp     w3, w14, [x4, #0]
        ldp     w15, w16, [x4, #8]
        ldp     w17, w21, [x4, #16]
        ldp     w22, w23, [x4, #24]
        ldp     w24, w25, [x4, #32]
        umull   x23, w23, w24
        umaddl  x22, w22, w25, x23
        ldp     w23, w24, [x4, #40]
        umaddl  x21, w21, w23, x22
        umaddl  x17, w17, w24, x21
        ldp     w21, w22, [x4, #48]
        umaddl  x16, w16, w21, x17
        umaddl  x15, w15, w22, x16
        ldp     w4, w16, [x4, #56]
        umaddl  x4, w14, w4, x15
        umaddl  x3, w3, w16, x4
        add     x2, x2, x13
        sub     x3, x3, x13
        add     x2, x2, x6
        and     x4, x2, #0xfffffff
        lsr     x2, x2, #28
        stp     w12, w4, [x0, #88]
        add     x3, x3, x5
        and     x4, x3, #0xfffffff
        lsr     x3, x3, #28
        stp     w11, w4, [x0, #120]
        add     x2, x8, x2
        add     x2, x2, x3
        add     x3, x7, x3
        and     x4, x2, #0xfffffff
        lsr     x2, x2, #28
        add     x2, x9, x2
        and     x5, x3, #0xfffffff
        lsr     x3, x3, #28
        add     x3, x10, x3
        stp     w5, w3, [x0, #64]
        stp     w4, w2, [x0, #96]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lcurve448_x448_double)

// Local copy of bignum_inv_p448, identical to arm/curve448/bignum_inv_p448.S

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lcurve448_x448_bignum_inv_p448)

Lcurve448_x448_bignum_inv_p448:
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
Lcurve448_x448_bignum_inv_p448_loop:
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
        bne     Lcurve448_x448_bignum_inv_p448_loop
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

S2N_BN_SIZE_DIRECTIVE(Lcurve448_x448_bignum_inv_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
