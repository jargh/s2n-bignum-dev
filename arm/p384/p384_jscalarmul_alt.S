// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Jacobian form scalar multiplication for P-384
// Input scalar[6], point[18]; output res[18]
//
// extern void p384_jscalarmul_alt
//   (uint64_t res[static 18],
//    const uint64_t scalar[static 6],
//    const uint64_t point[static 18]);
//
// Input and output points are assumed to be in Jacobian form, with each
// point argument a triple (x,y,z) representing the affine point (x/z^2,y/z^3)
// when z is nonzero or the point at infinity (group identity) if z = 0.
// The coordinates are in the usual (non-Montgomery) form; the Montgomery-
// domain analog is p384_montjscalarmul_alt.
//
// Given scalar = n and point = P, assumed to be on the NIST elliptic
// curve P-384, returns a representation of n * P. If the result is the
// point at infinity (either because the input point was or because the
// scalar was a multiple of n_384) then the output is guaranteed to
// represent the point at infinity, i.e. to have its z coordinate zero.
//
// Standard ARM ABI: X0 = res, X1 = scalar, X2 = point
// ----------------------------------------------------------------------------

// The method is a signed comb with five bases P_v = 2^(77 v) * P (v = 0..4)
// computed at run time:
//
//  - The scalar is reduced to k = n mod n_384, then k' = k / 2 mod n_384
//    and u = k' + C0 with C0 = (2^385 - 1 - n_384) / 2 - 2^77, so u < 2^385.
//    With e_i = 2 * u_i - 1 (in {-1,+1}) for the bits u_i of u, the odd
//    integer K = 2 * k' - n_384, which is congruent to k mod n_384, is
//    K = 2^78 + sum_{i<385} e_i * 2^i.
//
//  - With i = 77 * v + c (c = 0..76), column c contributes 2^c * T_c with
//    T_c = sum_v e_(77v+c) * P_v, so K * P = 2^77 * (2 * P) + sum_c 2^c * T_c,
//    which is computed as R := 2 * R + T_c for c = 76 down to 0, starting
//    from R = 2 * P.
//
//  - 308 doublings give 2 * P and P_1 .. P_4. A table of the 16 points
//    P_4 + sum_{v<4} s_v * P_v (s_v in {-1,+1}) is then built with
//    simultaneous additions over one common denominator, and T_c is the
//    entry with s_v = e_(77v+c) * e_(308+c), negated if e_(308+c) = -1.
//    All 77 entries are selected (in constant time) before the column
//    steps, two columns per pass over the table.
//
//  - Field elements are held in radix 2^48 as eight signed 64-bit limbs,
//    only partially reduced, and the field multiplications run in pairs on
//    NEON alongside others on the general-purpose registers. The doublings
//    use a representation of the point by four field elements in which a
//    doubling costs 9 multiplications; the column steps keep R with a
//    Jacobian-style scale and cost 17 multiplications each. The one-time
//    formulas (entry, the five exits from the doubling chain, the table and
//    the final conversion) call a local subroutine doing four
//    multiplications from and to memory through pointers.
//
//  - The result is converted back to fully reduced (x,y,z). It has z = 0
//    exactly when K * P is the point at infinity, i.e. when the input has
//    z = 0 or k = 0.
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p384_jscalarmul_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p384_jscalarmul_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p384_jscalarmul_alt)

        .text
        .balign 4

S2N_BN_SYMBOL(p384_jscalarmul_alt):
        CFI_START

// Save registers and make room on the stack for temporaries

        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x22)
        CFI_PUSH2(x23,x24)
        CFI_PUSH2(x25,x26)
        CFI_PUSH2(x27,x28)
        CFI_PUSH2(x29,x30)
        CFI_PUSH2(d8,d9)
        CFI_PUSH2(d10,d11)
        CFI_PUSH2(d12,d13)
        CFI_PUSH2(d14,d15)
        CFI_DEC_SP(12288)
        CFI_DEC_SP(2176)

        add x9, sp, #3, lsl #12
        add x9, x9, #1984
        str x0, [x9]
        str x2, [x9, #8]
        add x2, sp, #3, lsl #12
        add x2, x2, #2000
        ldp x3, x4, [x1]
        ldp x5, x6, [x1, #16]
        ldp x7, x8, [x1, #32]
        movz x15, #0x2973, lsl #0
        movk x15, #0xccc5, lsl #16
        movk x15, #0x196a, lsl #32
        movk x15, #0xecec, lsl #48
        subs x9, x3, x15
        movz x15, #0xa77a, lsl #0
        movk x15, #0x48b0, lsl #16
        movk x15, #0xdb2, lsl #32
        movk x15, #0x581a, lsl #48
        sbcs x10, x4, x15
        movz x15, #0x2ddf, lsl #0
        movk x15, #0xf437, lsl #16
        movk x15, #0x4d81, lsl #32
        movk x15, #0xc763, lsl #48
        sbcs x11, x5, x15
        mov x15, #-1
        sbcs x12, x6, x15
        mov x15, #-1
        sbcs x13, x7, x15
        mov x15, #-1
        sbcs x14, x8, x15
        csel x3, x9, x3, cs
        csel x4, x10, x4, cs
        csel x5, x11, x5, cs
        csel x6, x12, x6, cs
        csel x7, x13, x7, cs
        csel x8, x14, x8, cs
        and x16, x3, #1
        neg x16, x16
        movz x15, #0x2973, lsl #0
        movk x15, #0xccc5, lsl #16
        movk x15, #0x196a, lsl #32
        movk x15, #0xecec, lsl #48
        and x15, x15, x16
        adds x9, x3, x15
        movz x15, #0xa77a, lsl #0
        movk x15, #0x48b0, lsl #16
        movk x15, #0xdb2, lsl #32
        movk x15, #0x581a, lsl #48
        and x15, x15, x16
        adcs x10, x4, x15
        movz x15, #0x2ddf, lsl #0
        movk x15, #0xf437, lsl #16
        movk x15, #0x4d81, lsl #32
        movk x15, #0xc763, lsl #48
        and x15, x15, x16
        adcs x11, x5, x15
        mov x15, #-1
        and x15, x15, x16
        adcs x12, x6, x15
        mov x15, #-1
        and x15, x15, x16
        adcs x13, x7, x15
        mov x15, #-1
        and x15, x15, x16
        adcs x14, x8, x15
        adc x17, xzr, xzr
        extr x3, x10, x9, #1
        extr x4, x11, x10, #1
        extr x5, x12, x11, #1
        extr x6, x13, x12, #1
        extr x7, x14, x13, #1
        extr x8, x17, x14, #1
        movz x15, #0x6b46, lsl #0
        movk x15, #0x999d, lsl #16
        movk x15, #0xf34a, lsl #32
        movk x15, #0x8989, lsl #48
        adds x3, x3, x15
        movz x15, #0x8c42, lsl #0
        movk x15, #0xdba7, lsl #16
        movk x15, #0xf926, lsl #32
        movk x15, #0x53f2, lsl #48
        adcs x4, x4, x15
        movz x15, #0x6910, lsl #0
        movk x15, #0x5e4, lsl #16
        movk x15, #0x593f, lsl #32
        movk x15, #0x1c4e, lsl #48
        adcs x5, x5, x15
        adcs x6, x6, xzr
        adcs x7, x7, xzr
        movz x15, #0x8000, lsl #48
        adcs x8, x8, x15
        adc x17, xzr, xzr
        extr x9, x4, x3, #13
        ubfiz x10, x3, #51, #13
        extr x11, x5, x4, #26
        ubfx x16, x4, #13, #13
        lsl x12, x16, #51
        extr x13, x6, x5, #39
        ubfx x16, x5, #26, #13
        lsl x14, x16, #51
        stp x9, x10, [x2]
        stp x11, x12, [x2, #16]
        stp x13, x14, [x2, #32]
        extr x9, x7, x6, #52
        ubfx x16, x6, #39, #13
        lsl x10, x16, #51
        extr x11, x17, x8, #1
        extr x16, x8, x7, #52
        ubfiz x12, x16, #51, #13
        stp x9, x10, [x2, #48]
        stp x11, x12, [x2, #64]
        add x9, sp, #3, lsl #12
        add x9, x9, #1984
        ldr x1, [x9, #8]
        add x0, sp, #2304
        add x2, x1, #0
        ldp x3, x4, [x2]
        ldp x5, x6, [x2, #16]
        ldp x7, x8, [x2, #32]
        and x9, x3, #0xffffffffffff
        extr x10, x4, x3, #48
        and x10, x10, #0xffffffffffff
        stp x9, x10, [x0]
        extr x9, x5, x4, #32
        and x9, x9, #0xffffffffffff
        lsr x10, x5, #16
        stp x9, x10, [x0, #16]
        and x9, x6, #0xffffffffffff
        extr x10, x7, x6, #48
        and x10, x10, #0xffffffffffff
        stp x9, x10, [x0, #32]
        extr x9, x8, x7, #32
        and x9, x9, #0xffffffffffff
        lsr x10, x8, #16
        stp x9, x10, [x0, #48]
        add x0, sp, #2368
        add x2, x1, #48
        ldp x3, x4, [x2]
        ldp x5, x6, [x2, #16]
        ldp x7, x8, [x2, #32]
        and x9, x3, #0xffffffffffff
        extr x10, x4, x3, #48
        and x10, x10, #0xffffffffffff
        stp x9, x10, [x0]
        extr x9, x5, x4, #32
        and x9, x9, #0xffffffffffff
        lsr x10, x5, #16
        stp x9, x10, [x0, #16]
        and x9, x6, #0xffffffffffff
        extr x10, x7, x6, #48
        and x10, x10, #0xffffffffffff
        stp x9, x10, [x0, #32]
        extr x9, x8, x7, #32
        and x9, x9, #0xffffffffffff
        lsr x10, x8, #16
        stp x9, x10, [x0, #48]
        add x0, sp, #2432
        add x2, x1, #96
        ldp x3, x4, [x2]
        ldp x5, x6, [x2, #16]
        ldp x7, x8, [x2, #32]
        and x9, x3, #0xffffffffffff
        extr x10, x4, x3, #48
        and x10, x10, #0xffffffffffff
        stp x9, x10, [x0]
        extr x9, x5, x4, #32
        and x9, x9, #0xffffffffffff
        lsr x10, x5, #16
        stp x9, x10, [x0, #16]
        and x9, x6, #0xffffffffffff
        extr x10, x7, x6, #48
        and x10, x10, #0xffffffffffff
        stp x9, x10, [x0, #32]
        extr x9, x8, x7, #32
        and x9, x9, #0xffffffffffff
        lsr x10, x8, #16
        stp x9, x10, [x0, #48]
        add x27, sp, #2304
        add x28, sp, #3, lsl #12
        add x28, x28, #128
        ldp q0, q1, [x27, #64]
        ldp q2, q3, [x27, #96]
        add v4.2d, v0.2d, v0.2d
        add v5.2d, v1.2d, v1.2d
        add v6.2d, v2.2d, v2.2d
        add v7.2d, v3.2d, v3.2d
        movi v8.2d, #0
        movi v9.2d, #0x0000ffffffffffff
        sshr v10.2d, v4.2d, #48
        sshr v11.2d, v5.2d, #48
        sshr v12.2d, v6.2d, #48
        sshr v13.2d, v7.2d, #48
        and v14.16b, v4.16b, v9.16b
        and v15.16b, v5.16b, v9.16b
        and v16.16b, v6.16b, v9.16b
        and v17.16b, v7.16b, v9.16b
        ext v18.16b, v13.16b, v10.16b, #8
        ext v19.16b, v10.16b, v11.16b, #8
        ext v20.16b, v11.16b, v12.16b, #8
        ext v21.16b, v12.16b, v13.16b, #8
        shl v22.2d, v13.2d, #32
        add v23.2d, v13.2d, v22.2d
        ext v24.16b, v22.16b, v8.16b, #8
        ext v25.16b, v23.16b, v8.16b, #8
        add v26.2d, v14.2d, v18.2d
        add v27.2d, v15.2d, v19.2d
        add v28.2d, v16.2d, v20.2d
        add v29.2d, v17.2d, v21.2d
        sub v30.2d, v26.2d, v24.2d
        add v31.2d, v27.2d, v25.2d
        stp q30, q31, [x27, #192]
        stp q28, q29, [x27, #224]
        add x0, x27, #128
        add x1, x27, #128
        add x8, x27, #64
        mov x2, x27
        mov x3, x27
        add x9, x27, #256
        add x4, x27, #192
        add x5, x27, #192
        add x10, x27, #320
        add x6, x27, #128
        add x7, x27, #128
        add x11, x28, #768
        bl Lp384_jscalarmul_alt_k4
        add x0, x27, #64
        add x1, x27, #64
        add x8, x27, #128
        add x2, x27, #320
        mov x3, x27
        add x9, x27, #384
        add x4, x27, #320
        add x5, x27, #320
        add x10, x27, #448
        add x6, x27, #64
        add x7, x27, #64
        add x11, x28, #768
        bl Lp384_jscalarmul_alt_k4
        ldp q0, q1, [x27, #256]
        ldp q2, q3, [x27, #288]
        ldp q4, q5, [x27, #128]
        ldp q6, q7, [x27, #160]
        sub v8.2d, v0.2d, v4.2d
        sub v9.2d, v1.2d, v5.2d
        sub v10.2d, v2.2d, v6.2d
        sub v11.2d, v3.2d, v7.2d
        shl v12.2d, v8.2d, #1
        add v13.2d, v12.2d, v8.2d
        shl v14.2d, v9.2d, #1
        add v15.2d, v14.2d, v9.2d
        shl v16.2d, v10.2d, #1
        add v17.2d, v16.2d, v10.2d
        shl v18.2d, v11.2d, #1
        add v19.2d, v18.2d, v11.2d
        stp q13, q15, [x27, #0]
        stp q17, q19, [x27, #32]
        ldp q20, q21, [x27, #384]
        ldp q22, q23, [x27, #416]
        shl v24.2d, v20.2d, #1
        add v25.2d, v24.2d, v20.2d
        shl v26.2d, v21.2d, #1
        add v27.2d, v26.2d, v21.2d
        shl v28.2d, v22.2d, #1
        add v29.2d, v28.2d, v22.2d
        shl v30.2d, v23.2d, #1
        add v31.2d, v30.2d, v23.2d
        stp q25, q27, [x27, #320]
        stp q29, q31, [x27, #352]
        mov x0, x27
        mov x1, x27
        add x8, x27, #384
        add x2, x27, #64
        add x3, x27, #128
        add x9, x27, #256
        mov x4, x27
        mov x5, x27
        add x10, x28, #704
        mov x6, x27
        mov x7, x27
        add x11, x28, #768
        bl Lp384_jscalarmul_alt_k4
        ldp q0, q1, [x27, #320]
        ldp q2, q3, [x27, #352]
        ldp q4, q5, [x27, #384]
        ldp q6, q7, [x27, #416]
        sub v8.2d, v0.2d, v4.2d
        sub v9.2d, v1.2d, v5.2d
        sub v10.2d, v2.2d, v6.2d
        sub v11.2d, v3.2d, v7.2d
        stp q8, q9, [x27, #128]
        stp q10, q11, [x27, #160]
        mov x0, x27
        add x1, x27, #128
        add x8, x27, #384
        add x2, x27, #128
        add x3, x27, #128
        add x9, x27, #320
        mov x4, x27
        add x5, x27, #128
        add x10, x28, #704
        mov x6, x27
        add x7, x27, #128
        add x11, x28, #768
        bl Lp384_jscalarmul_alt_k4
        ldp q0, q1, [x27, #384]
        ldp q2, q3, [x27, #416]
        add v4.2d, v0.2d, v0.2d
        add v5.2d, v1.2d, v1.2d
        add v6.2d, v2.2d, v2.2d
        add v7.2d, v3.2d, v3.2d
        ldp q8, q9, [x27, #448]
        ldp q10, q11, [x27, #480]
        sub v12.2d, v4.2d, v8.2d
        sub v13.2d, v5.2d, v9.2d
        sub v14.2d, v6.2d, v10.2d
        sub v15.2d, v7.2d, v11.2d
        stp q12, q13, [x27, #0]
        stp q14, q15, [x27, #32]
        add x0, x27, #320
        add x1, x27, #128
        add x8, x27, #384
        add x2, x27, #192
        mov x3, x27
        add x9, x27, #512
        mov x4, x27
        mov x5, x27
        add x10, x27, #576
        add x6, x27, #448
        mov x7, x27
        add x11, x27, #640
        bl Lp384_jscalarmul_alt_k4
        ldp q0, q1, [x27, #512]
        ldp q2, q3, [x27, #544]
        shl v4.2d, v0.2d, #1
        add v5.2d, v4.2d, v0.2d
        shl v6.2d, v5.2d, #1
        shl v7.2d, v1.2d, #1
        add v8.2d, v7.2d, v1.2d
        shl v9.2d, v8.2d, #1
        shl v10.2d, v2.2d, #1
        add v11.2d, v10.2d, v2.2d
        shl v12.2d, v11.2d, #1
        shl v13.2d, v3.2d, #1
        add v14.2d, v13.2d, v3.2d
        shl v15.2d, v14.2d, #1
        movi v16.2d, #0
        movi v17.2d, #0x0000ffffffffffff
        sshr v18.2d, v6.2d, #48
        sshr v19.2d, v9.2d, #48
        sshr v20.2d, v12.2d, #48
        sshr v21.2d, v15.2d, #48
        and v22.16b, v6.16b, v17.16b
        and v23.16b, v9.16b, v17.16b
        and v24.16b, v12.16b, v17.16b
        and v25.16b, v15.16b, v17.16b
        ext v26.16b, v21.16b, v18.16b, #8
        ext v27.16b, v18.16b, v19.16b, #8
        ext v28.16b, v19.16b, v20.16b, #8
        ext v29.16b, v20.16b, v21.16b, #8
        shl v30.2d, v21.2d, #32
        add v31.2d, v21.2d, v30.2d
        ext v4.16b, v30.16b, v16.16b, #8
        ext v0.16b, v31.16b, v16.16b, #8
        add v5.2d, v22.2d, v26.2d
        add v7.2d, v23.2d, v27.2d
        add v1.2d, v24.2d, v28.2d
        add v8.2d, v25.2d, v29.2d
        sub v10.2d, v5.2d, v4.2d
        add v2.2d, v7.2d, v0.2d
        stp q10, q2, [x27, #448]
        stp q1, q8, [x27, #480]
        add x1, sp, #0
        add x2, sp, #2688
        add x3, sp, #2880
        ldp q0, q1, [x2, #0]
        ldp q2, q3, [x2, #32]
        ldp q4, q5, [x3, #0]
        ldp q6, q7, [x3, #32]
        zip1 v16.2d, v0.2d, v4.2d
        zip2 v17.2d, v0.2d, v4.2d
        zip1 v18.2d, v1.2d, v5.2d
        zip2 v19.2d, v1.2d, v5.2d
        zip1 v20.2d, v2.2d, v6.2d
        zip2 v21.2d, v2.2d, v6.2d
        zip1 v22.2d, v3.2d, v7.2d
        zip2 v23.2d, v3.2d, v7.2d
        stp q16, q17, [x1, #0]
        stp q18, q19, [x1, #32]
        stp q20, q21, [x1, #64]
        stp q22, q23, [x1, #96]
        add x2, sp, #2752
        add x3, sp, #2944
        ldp q0, q1, [x2, #0]
        ldp q2, q3, [x2, #32]
        ldp q4, q5, [x3, #0]
        ldp q6, q7, [x3, #32]
        zip1 v16.2d, v0.2d, v4.2d
        zip2 v17.2d, v0.2d, v4.2d
        zip1 v18.2d, v1.2d, v5.2d
        zip2 v19.2d, v1.2d, v5.2d
        zip1 v20.2d, v2.2d, v6.2d
        zip2 v21.2d, v2.2d, v6.2d
        zip1 v22.2d, v3.2d, v7.2d
        zip2 v23.2d, v3.2d, v7.2d
        stp q16, q17, [x1, #384]
        stp q18, q19, [x1, #416]
        stp q20, q21, [x1, #448]
        stp q22, q23, [x1, #480]
        add x28, sp, #0
        mov x27, #1
        bl Lp384_jscalarmul_alt_dbl
        add x1, sp, #0
        add x2, sp, #1536
        add x3, sp, #1600
        ldp q16, q17, [x1, #0]
        ldp q18, q19, [x1, #32]
        ldp q20, q21, [x1, #64]
        ldp q22, q23, [x1, #96]
        uzp1 v0.2d, v16.2d, v17.2d
        uzp2 v4.2d, v16.2d, v17.2d
        uzp1 v1.2d, v18.2d, v19.2d
        uzp2 v5.2d, v18.2d, v19.2d
        uzp1 v2.2d, v20.2d, v21.2d
        uzp2 v6.2d, v20.2d, v21.2d
        uzp1 v3.2d, v22.2d, v23.2d
        uzp2 v7.2d, v22.2d, v23.2d
        stp q0, q1, [x2, #0]
        stp q2, q3, [x2, #32]
        stp q4, q5, [x3, #0]
        stp q6, q7, [x3, #32]
        add x2, sp, #1664
        add x3, sp, #1728
        ldp q16, q17, [x1, #384]
        ldp q18, q19, [x1, #416]
        ldp q20, q21, [x1, #448]
        ldp q22, q23, [x1, #480]
        uzp1 v0.2d, v16.2d, v17.2d
        uzp2 v4.2d, v16.2d, v17.2d
        uzp1 v1.2d, v18.2d, v19.2d
        uzp2 v5.2d, v18.2d, v19.2d
        uzp1 v2.2d, v20.2d, v21.2d
        uzp2 v6.2d, v20.2d, v21.2d
        uzp1 v3.2d, v22.2d, v23.2d
        uzp2 v7.2d, v22.2d, v23.2d
        stp q0, q1, [x2, #0]
        stp q2, q3, [x2, #32]
        stp q4, q5, [x3, #0]
        stp q6, q7, [x3, #32]
        add x2, sp, #1792
        add x3, sp, #2368
        ldp q0, q1, [x3, #0]
        ldp q2, q3, [x3, #32]
        stp q0, q1, [x2, #0]
        stp q2, q3, [x2, #32]
        add x2, sp, #1856
        add x3, sp, #2560
        ldp q0, q1, [x3, #0]
        ldp q2, q3, [x3, #32]
        stp q0, q1, [x2, #0]
        stp q2, q3, [x2, #32]
        add x27, sp, #1536
        add x28, sp, #3, lsl #12
        add x28, x28, #128
        bl Lp384_jscalarmul_alt_exit
        add x1, sp, #1, lsl #12
        add x1, x1, #128
        add x2, sp, #1664
        ldp q0, q1, [x2, #0]
        ldp q2, q3, [x2, #32]
        stp q0, q1, [x1, #0]
        stp q2, q3, [x1, #32]
        add x1, sp, #1, lsl #12
        add x1, x1, #192
        add x2, sp, #2048
        ldp q0, q1, [x2, #0]
        ldp q2, q3, [x2, #32]
        stp q0, q1, [x1, #0]
        stp q2, q3, [x1, #32]
        add x1, sp, #1, lsl #12
        add x1, x1, #256
        add x2, sp, #2112
        ldp q0, q1, [x2, #0]
        ldp q2, q3, [x2, #32]
        stp q0, q1, [x1, #0]
        stp q2, q3, [x1, #32]
        add x28, sp, #0
        mov x27, #76
        bl Lp384_jscalarmul_alt_dbl
        add x1, sp, #0
        add x2, sp, #1536
        add x3, sp, #1600
        ldp q16, q17, [x1, #0]
        ldp q18, q19, [x1, #32]
        ldp q20, q21, [x1, #64]
        ldp q22, q23, [x1, #96]
        uzp1 v0.2d, v16.2d, v17.2d
        uzp2 v4.2d, v16.2d, v17.2d
        uzp1 v1.2d, v18.2d, v19.2d
        uzp2 v5.2d, v18.2d, v19.2d
        uzp1 v2.2d, v20.2d, v21.2d
        uzp2 v6.2d, v20.2d, v21.2d
        uzp1 v3.2d, v22.2d, v23.2d
        uzp2 v7.2d, v22.2d, v23.2d
        stp q0, q1, [x2, #0]
        stp q2, q3, [x2, #32]
        stp q4, q5, [x3, #0]
        stp q6, q7, [x3, #32]
        add x2, sp, #1664
        add x3, sp, #1728
        ldp q16, q17, [x1, #384]
        ldp q18, q19, [x1, #416]
        ldp q20, q21, [x1, #448]
        ldp q22, q23, [x1, #480]
        uzp1 v0.2d, v16.2d, v17.2d
        uzp2 v4.2d, v16.2d, v17.2d
        uzp1 v1.2d, v18.2d, v19.2d
        uzp2 v5.2d, v18.2d, v19.2d
        uzp1 v2.2d, v20.2d, v21.2d
        uzp2 v6.2d, v20.2d, v21.2d
        uzp1 v3.2d, v22.2d, v23.2d
        uzp2 v7.2d, v22.2d, v23.2d
        stp q0, q1, [x2, #0]
        stp q2, q3, [x2, #32]
        stp q4, q5, [x3, #0]
        stp q6, q7, [x3, #32]
        add x2, sp, #1792
        add x3, sp, #2368
        ldp q0, q1, [x3, #0]
        ldp q2, q3, [x3, #32]
        stp q0, q1, [x2, #0]
        stp q2, q3, [x2, #32]
        add x2, sp, #1856
        add x3, sp, #2560
        ldp q0, q1, [x3, #0]
        ldp q2, q3, [x3, #32]
        stp q0, q1, [x2, #0]
        stp q2, q3, [x2, #32]
        add x27, sp, #1536
        add x28, sp, #3, lsl #12
        add x28, x28, #128
        bl Lp384_jscalarmul_alt_exit
        add x1, sp, #1, lsl #12
        add x1, x1, #320
        add x2, sp, #1664
        ldp q0, q1, [x2, #0]
        ldp q2, q3, [x2, #32]
        stp q0, q1, [x1, #0]
        stp q2, q3, [x1, #32]
        add x1, sp, #1, lsl #12
        add x1, x1, #384
        add x2, sp, #2048
        ldp q0, q1, [x2, #0]
        ldp q2, q3, [x2, #32]
        stp q0, q1, [x1, #0]
        stp q2, q3, [x1, #32]
        add x1, sp, #1, lsl #12
        add x1, x1, #448
        add x2, sp, #2112
        ldp q0, q1, [x2, #0]
        ldp q2, q3, [x2, #32]
        stp q0, q1, [x1, #0]
        stp q2, q3, [x1, #32]
        add x28, sp, #0
        mov x27, #77
        bl Lp384_jscalarmul_alt_dbl
        add x1, sp, #0
        add x2, sp, #1536
        add x3, sp, #1600
        ldp q16, q17, [x1, #0]
        ldp q18, q19, [x1, #32]
        ldp q20, q21, [x1, #64]
        ldp q22, q23, [x1, #96]
        uzp1 v0.2d, v16.2d, v17.2d
        uzp2 v4.2d, v16.2d, v17.2d
        uzp1 v1.2d, v18.2d, v19.2d
        uzp2 v5.2d, v18.2d, v19.2d
        uzp1 v2.2d, v20.2d, v21.2d
        uzp2 v6.2d, v20.2d, v21.2d
        uzp1 v3.2d, v22.2d, v23.2d
        uzp2 v7.2d, v22.2d, v23.2d
        stp q0, q1, [x2, #0]
        stp q2, q3, [x2, #32]
        stp q4, q5, [x3, #0]
        stp q6, q7, [x3, #32]
        add x2, sp, #1664
        add x3, sp, #1728
        ldp q16, q17, [x1, #384]
        ldp q18, q19, [x1, #416]
        ldp q20, q21, [x1, #448]
        ldp q22, q23, [x1, #480]
        uzp1 v0.2d, v16.2d, v17.2d
        uzp2 v4.2d, v16.2d, v17.2d
        uzp1 v1.2d, v18.2d, v19.2d
        uzp2 v5.2d, v18.2d, v19.2d
        uzp1 v2.2d, v20.2d, v21.2d
        uzp2 v6.2d, v20.2d, v21.2d
        uzp1 v3.2d, v22.2d, v23.2d
        uzp2 v7.2d, v22.2d, v23.2d
        stp q0, q1, [x2, #0]
        stp q2, q3, [x2, #32]
        stp q4, q5, [x3, #0]
        stp q6, q7, [x3, #32]
        add x2, sp, #1792
        add x3, sp, #2368
        ldp q0, q1, [x3, #0]
        ldp q2, q3, [x3, #32]
        stp q0, q1, [x2, #0]
        stp q2, q3, [x2, #32]
        add x2, sp, #1856
        add x3, sp, #2560
        ldp q0, q1, [x3, #0]
        ldp q2, q3, [x3, #32]
        stp q0, q1, [x2, #0]
        stp q2, q3, [x2, #32]
        add x27, sp, #1536
        add x28, sp, #3, lsl #12
        add x28, x28, #128
        bl Lp384_jscalarmul_alt_exit
        add x1, sp, #1, lsl #12
        add x1, x1, #512
        add x2, sp, #1664
        ldp q0, q1, [x2, #0]
        ldp q2, q3, [x2, #32]
        stp q0, q1, [x1, #0]
        stp q2, q3, [x1, #32]
        add x1, sp, #1, lsl #12
        add x1, x1, #576
        add x2, sp, #2048
        ldp q0, q1, [x2, #0]
        ldp q2, q3, [x2, #32]
        stp q0, q1, [x1, #0]
        stp q2, q3, [x1, #32]
        add x1, sp, #1, lsl #12
        add x1, x1, #640
        add x2, sp, #2112
        ldp q0, q1, [x2, #0]
        ldp q2, q3, [x2, #32]
        stp q0, q1, [x1, #0]
        stp q2, q3, [x1, #32]
        add x28, sp, #0
        mov x27, #77
        bl Lp384_jscalarmul_alt_dbl
        add x1, sp, #0
        add x2, sp, #1536
        add x3, sp, #1600
        ldp q16, q17, [x1, #0]
        ldp q18, q19, [x1, #32]
        ldp q20, q21, [x1, #64]
        ldp q22, q23, [x1, #96]
        uzp1 v0.2d, v16.2d, v17.2d
        uzp2 v4.2d, v16.2d, v17.2d
        uzp1 v1.2d, v18.2d, v19.2d
        uzp2 v5.2d, v18.2d, v19.2d
        uzp1 v2.2d, v20.2d, v21.2d
        uzp2 v6.2d, v20.2d, v21.2d
        uzp1 v3.2d, v22.2d, v23.2d
        uzp2 v7.2d, v22.2d, v23.2d
        stp q0, q1, [x2, #0]
        stp q2, q3, [x2, #32]
        stp q4, q5, [x3, #0]
        stp q6, q7, [x3, #32]
        add x2, sp, #1664
        add x3, sp, #1728
        ldp q16, q17, [x1, #384]
        ldp q18, q19, [x1, #416]
        ldp q20, q21, [x1, #448]
        ldp q22, q23, [x1, #480]
        uzp1 v0.2d, v16.2d, v17.2d
        uzp2 v4.2d, v16.2d, v17.2d
        uzp1 v1.2d, v18.2d, v19.2d
        uzp2 v5.2d, v18.2d, v19.2d
        uzp1 v2.2d, v20.2d, v21.2d
        uzp2 v6.2d, v20.2d, v21.2d
        uzp1 v3.2d, v22.2d, v23.2d
        uzp2 v7.2d, v22.2d, v23.2d
        stp q0, q1, [x2, #0]
        stp q2, q3, [x2, #32]
        stp q4, q5, [x3, #0]
        stp q6, q7, [x3, #32]
        add x2, sp, #1792
        add x3, sp, #2368
        ldp q0, q1, [x3, #0]
        ldp q2, q3, [x3, #32]
        stp q0, q1, [x2, #0]
        stp q2, q3, [x2, #32]
        add x2, sp, #1856
        add x3, sp, #2560
        ldp q0, q1, [x3, #0]
        ldp q2, q3, [x3, #32]
        stp q0, q1, [x2, #0]
        stp q2, q3, [x2, #32]
        add x27, sp, #1536
        add x28, sp, #3, lsl #12
        add x28, x28, #128
        bl Lp384_jscalarmul_alt_exit
        add x1, sp, #1, lsl #12
        add x1, x1, #704
        add x2, sp, #1664
        ldp q0, q1, [x2, #0]
        ldp q2, q3, [x2, #32]
        stp q0, q1, [x1, #0]
        stp q2, q3, [x1, #32]
        add x1, sp, #1, lsl #12
        add x1, x1, #768
        add x2, sp, #2048
        ldp q0, q1, [x2, #0]
        ldp q2, q3, [x2, #32]
        stp q0, q1, [x1, #0]
        stp q2, q3, [x1, #32]
        add x1, sp, #1, lsl #12
        add x1, x1, #832
        add x2, sp, #2112
        ldp q0, q1, [x2, #0]
        ldp q2, q3, [x2, #32]
        stp q0, q1, [x1, #0]
        stp q2, q3, [x1, #32]
        add x28, sp, #0
        mov x27, #77
        bl Lp384_jscalarmul_alt_dbl
        add x1, sp, #0
        add x2, sp, #1536
        add x3, sp, #1600
        ldp q16, q17, [x1, #0]
        ldp q18, q19, [x1, #32]
        ldp q20, q21, [x1, #64]
        ldp q22, q23, [x1, #96]
        uzp1 v0.2d, v16.2d, v17.2d
        uzp2 v4.2d, v16.2d, v17.2d
        uzp1 v1.2d, v18.2d, v19.2d
        uzp2 v5.2d, v18.2d, v19.2d
        uzp1 v2.2d, v20.2d, v21.2d
        uzp2 v6.2d, v20.2d, v21.2d
        uzp1 v3.2d, v22.2d, v23.2d
        uzp2 v7.2d, v22.2d, v23.2d
        stp q0, q1, [x2, #0]
        stp q2, q3, [x2, #32]
        stp q4, q5, [x3, #0]
        stp q6, q7, [x3, #32]
        add x2, sp, #1664
        add x3, sp, #1728
        ldp q16, q17, [x1, #384]
        ldp q18, q19, [x1, #416]
        ldp q20, q21, [x1, #448]
        ldp q22, q23, [x1, #480]
        uzp1 v0.2d, v16.2d, v17.2d
        uzp2 v4.2d, v16.2d, v17.2d
        uzp1 v1.2d, v18.2d, v19.2d
        uzp2 v5.2d, v18.2d, v19.2d
        uzp1 v2.2d, v20.2d, v21.2d
        uzp2 v6.2d, v20.2d, v21.2d
        uzp1 v3.2d, v22.2d, v23.2d
        uzp2 v7.2d, v22.2d, v23.2d
        stp q0, q1, [x2, #0]
        stp q2, q3, [x2, #32]
        stp q4, q5, [x3, #0]
        stp q6, q7, [x3, #32]
        add x2, sp, #1792
        add x3, sp, #2368
        ldp q0, q1, [x3, #0]
        ldp q2, q3, [x3, #32]
        stp q0, q1, [x2, #0]
        stp q2, q3, [x2, #32]
        add x2, sp, #1856
        add x3, sp, #2560
        ldp q0, q1, [x3, #0]
        ldp q2, q3, [x3, #32]
        stp q0, q1, [x2, #0]
        stp q2, q3, [x2, #32]
        add x27, sp, #1536
        add x28, sp, #3, lsl #12
        add x28, x28, #128
        bl Lp384_jscalarmul_alt_exit
        add x1, sp, #1, lsl #12
        add x1, x1, #896
        add x2, sp, #1664
        ldp q0, q1, [x2, #0]
        ldp q2, q3, [x2, #32]
        stp q0, q1, [x1, #0]
        stp q2, q3, [x1, #32]
        add x1, sp, #1, lsl #12
        add x1, x1, #960
        add x2, sp, #2048
        ldp q0, q1, [x2, #0]
        ldp q2, q3, [x2, #32]
        stp q0, q1, [x1, #0]
        stp q2, q3, [x1, #32]
        add x1, sp, #1, lsl #12
        add x1, x1, #1024
        add x2, sp, #2112
        ldp q0, q1, [x2, #0]
        ldp q2, q3, [x2, #32]
        stp q0, q1, [x1, #0]
        stp q2, q3, [x1, #32]
        add x9, sp, #3, lsl #12
        add x9, x9, #1984
        ldr x1, [x9, #8]
        add x0, sp, #1, lsl #12
        add x0, x0, #1088
        ldp x3, x4, [x1]
        ldp x5, x6, [x1, #16]
        ldp x7, x8, [x1, #32]
        and x9, x3, #0xffffffffffff
        extr x10, x4, x3, #48
        and x10, x10, #0xffffffffffff
        stp x9, x10, [x0]
        extr x9, x5, x4, #32
        and x9, x9, #0xffffffffffff
        lsr x10, x5, #16
        stp x9, x10, [x0, #16]
        and x9, x6, #0xffffffffffff
        extr x10, x7, x6, #48
        and x10, x10, #0xffffffffffff
        stp x9, x10, [x0, #32]
        extr x9, x8, x7, #32
        and x9, x9, #0xffffffffffff
        lsr x10, x8, #16
        stp x9, x10, [x0, #48]
        add x1, sp, #1, lsl #12
        add x1, x1, #1152
        add x2, sp, #2496
        ldp q0, q1, [x2, #0]
        ldp q2, q3, [x2, #32]
        stp q0, q1, [x1, #0]
        stp q2, q3, [x1, #32]
        add x27, sp, #2, lsl #12
        add x27, x27, #64
        add x28, sp, #3, lsl #12
        add x28, x28, #128
        sub x0, x27, #3904
        sub x1, x27, #3712
        sub x8, x27, #2944
        sub x2, x27, #3328
        sub x3, x27, #3136
        sub x9, x27, #2880
        sub x4, x27, #3904
        sub x5, x27, #3712
        add x10, x28, #704
        sub x6, x27, #3904
        sub x7, x27, #3712
        add x11, x28, #768
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #2944
        sub x1, x27, #3520
        sub x8, x27, #2816
        sub x2, x27, #3520
        sub x3, x27, #2880
        sub x9, x27, #2752
        sub x4, x27, #2944
        sub x5, x27, #2880
        sub x10, x27, #2688
        sub x6, x27, #2944
        sub x7, x27, #3520
        add x11, x28, #768
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #2816
        sub x1, x27, #3328
        sub x8, x27, #2880
        sub x2, x27, #3904
        sub x3, x27, #2752
        sub x9, x27, #3520
        sub x4, x27, #2816
        sub x5, x27, #3136
        sub x10, x27, #2944
        sub x6, x27, #2688
        sub x7, x27, #2688
        sub x11, x27, #2624
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #2880
        sub x1, x27, #3136
        sub x8, x27, #3904
        sub x2, x27, #3520
        sub x3, x27, #3520
        sub x9, x27, #3328
        sub x4, x27, #2944
        sub x5, x27, #2944
        sub x10, x27, #2816
        sub x6, x27, #2624
        sub x7, x27, #2688
        sub x11, x27, #2560
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #3904
        sub x1, x27, #3904
        sub x8, x27, #2688
        sub x2, x27, #3840
        sub x3, x27, #3328
        sub x9, x27, #3136
        sub x4, x27, #3648
        sub x5, x27, #2624
        sub x10, x27, #2496
        sub x6, x27, #2816
        sub x7, x27, #2944
        sub x11, x27, #2432
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #3456
        sub x1, x27, #2816
        sub x8, x27, #2944
        sub x2, x27, #3072
        sub x3, x27, #2688
        sub x9, x27, #2624
        sub x4, x27, #3584
        sub x5, x27, #2560
        sub x10, x27, #3648
        sub x6, x27, #3392
        sub x7, x27, #2432
        sub x11, x27, #3840
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #2000
        ldp q0, q1, [x0, #-496]
        ldp q2, q3, [x0, #-464]
        ldp q4, q5, [x0, #-944]
        ldp q6, q7, [x0, #-912]
        sub v8.2d, v0.2d, v4.2d
        sub v9.2d, v1.2d, v5.2d
        sub v10.2d, v2.2d, v6.2d
        sub v11.2d, v3.2d, v7.2d
        stp q8, q9, [x0, #-432]
        stp q10, q11, [x0, #-400]
        add v12.2d, v4.2d, v0.2d
        add v13.2d, v5.2d, v1.2d
        add v14.2d, v6.2d, v2.2d
        add v15.2d, v7.2d, v3.2d
        sub x1, x27, #4000
        stp q12, q13, [x1, #608]
        stp q14, q15, [x1, #640]
        ldp q16, q17, [x1, #352]
        ldp q18, q19, [x1, #384]
        ldp q20, q21, [x1, #160]
        ldp q22, q23, [x1, #192]
        sub v24.2d, v16.2d, v20.2d
        sub v25.2d, v17.2d, v21.2d
        sub v26.2d, v18.2d, v22.2d
        sub v27.2d, v19.2d, v23.2d
        stp q24, q25, [x0, #-560]
        stp q26, q27, [x0, #-528]
        add v28.2d, v20.2d, v16.2d
        add v29.2d, v21.2d, v17.2d
        add v30.2d, v22.2d, v18.2d
        add v31.2d, v23.2d, v19.2d
        stp q28, q29, [x1, #416]
        stp q30, q31, [x1, #448]
        ldp q8, q9, [x0, #-624]
        ldp q10, q11, [x0, #-592]
        ldp q4, q0, [x1, #864]
        ldp q5, q1, [x1, #896]
        sub v6.2d, v8.2d, v4.2d
        sub v2.2d, v9.2d, v0.2d
        sub v7.2d, v10.2d, v5.2d
        sub v3.2d, v11.2d, v1.2d
        stp q6, q2, [x1, #928]
        stp q7, q3, [x1, #960]
        add v12.2d, v4.2d, v8.2d
        add v13.2d, v0.2d, v9.2d
        add v14.2d, v5.2d, v10.2d
        add v15.2d, v1.2d, v11.2d
        stp q12, q13, [x0, #-816]
        stp q14, q15, [x0, #-784]
        sub x0, x27, #2880
        sub x1, x27, #2880
        sub x8, x27, #3136
        sub x2, x27, #2432
        sub x3, x27, #3072
        sub x9, x27, #2624
        sub x4, x27, #3328
        sub x5, x27, #3520
        sub x10, x27, #3840
        sub x6, x27, #2688
        sub x7, x27, #3904
        sub x11, x27, #3648
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #3136
        sub x1, x27, #2880
        sub x8, x27, #2688
        sub x2, x27, #3264
        sub x3, x27, #3136
        sub x9, x27, #3520
        sub x4, x27, #2624
        sub x5, x27, #2624
        sub x10, x27, #3328
        sub x6, x27, #2560
        sub x7, x27, #3072
        sub x11, x27, #2944
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #4000
        ldp q0, q1, [x0, #672]
        ldp q2, q3, [x0, #704]
        shl v4.2d, v0.2d, #2
        shl v5.2d, v1.2d, #2
        shl v6.2d, v2.2d, #2
        shl v7.2d, v3.2d, #2
        movi v8.2d, #0
        movi v9.2d, #0x0000ffffffffffff
        sshr v10.2d, v4.2d, #48
        sshr v11.2d, v5.2d, #48
        sshr v12.2d, v6.2d, #48
        sshr v13.2d, v7.2d, #48
        and v14.16b, v4.16b, v9.16b
        and v15.16b, v5.16b, v9.16b
        and v16.16b, v6.16b, v9.16b
        and v17.16b, v7.16b, v9.16b
        ext v18.16b, v13.16b, v10.16b, #8
        ext v19.16b, v10.16b, v11.16b, #8
        ext v20.16b, v11.16b, v12.16b, #8
        ext v21.16b, v12.16b, v13.16b, #8
        shl v22.2d, v13.2d, #32
        add v23.2d, v13.2d, v22.2d
        ext v24.16b, v22.16b, v8.16b, #8
        ext v25.16b, v23.16b, v8.16b, #8
        add v26.2d, v14.2d, v18.2d
        add v27.2d, v15.2d, v19.2d
        add v28.2d, v16.2d, v20.2d
        add v29.2d, v17.2d, v21.2d
        sub v30.2d, v26.2d, v24.2d
        add v31.2d, v27.2d, v25.2d
        stp q30, q31, [x0, #736]
        stp q28, q29, [x0, #768]
        sub x0, x27, #3584
        sub x1, x27, #3072
        sub x8, x27, #3328
        sub x2, x27, #3776
        sub x3, x27, #3840
        sub x9, x27, #2880
        sub x4, x27, #3200
        sub x5, x27, #2688
        sub x10, x27, #3136
        sub x6, x27, #3008
        sub x7, x27, #3648
        sub x11, x27, #2496
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #2000
        ldp q0, q1, [x0, #-496]
        ldp q2, q3, [x0, #-464]
        ldp q4, q5, [x0, #-880]
        ldp q6, q7, [x0, #-848]
        sub v8.2d, v0.2d, v4.2d
        sub v9.2d, v1.2d, v5.2d
        sub v10.2d, v2.2d, v6.2d
        sub v11.2d, v3.2d, v7.2d
        sub x1, x27, #4000
        stp q8, q9, [x1, #352]
        stp q10, q11, [x1, #384]
        add v12.2d, v4.2d, v0.2d
        add v13.2d, v5.2d, v1.2d
        add v14.2d, v6.2d, v2.2d
        add v15.2d, v7.2d, v3.2d
        stp q12, q13, [x0, #-1008]
        stp q14, q15, [x0, #-976]
        sub x0, x27, #3264
        sub x1, x27, #2624
        sub x8, x27, #2880
        sub x2, x27, #3264
        sub x3, x27, #3392
        sub x9, x27, #2496
        sub x4, x27, #2944
        sub x5, x27, #2944
        sub x10, x27, #2688
        sub x6, x27, #3328
        sub x7, x27, #3328
        sub x11, x27, #3200
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #2000
        ldp q0, q1, [x0, #-688]
        ldp q2, q3, [x0, #-656]
        ldp q4, q5, [x0, #-496]
        ldp q6, q7, [x0, #-464]
        sub v8.2d, v0.2d, v4.2d
        sub v9.2d, v1.2d, v5.2d
        sub v10.2d, v2.2d, v6.2d
        sub v11.2d, v3.2d, v7.2d
        sub x1, x27, #4000
        stp q8, q9, [x1, #608]
        stp q10, q11, [x1, #640]
        add v12.2d, v8.2d, v8.2d
        add v13.2d, v9.2d, v9.2d
        add v14.2d, v10.2d, v10.2d
        add v15.2d, v11.2d, v11.2d
        sub v16.2d, v12.2d, v4.2d
        sub v17.2d, v13.2d, v5.2d
        sub v18.2d, v14.2d, v6.2d
        sub v19.2d, v15.2d, v7.2d
        stp q16, q17, [x1, #160]
        stp q18, q19, [x1, #192]
        ldp q20, q21, [x1, #800]
        ldp q22, q23, [x1, #832]
        sub v24.2d, v20.2d, v4.2d
        sub v25.2d, v21.2d, v5.2d
        sub v26.2d, v22.2d, v6.2d
        sub v27.2d, v23.2d, v7.2d
        stp q24, q25, [x1, #224]
        stp q26, q27, [x1, #256]
        add v28.2d, v24.2d, v24.2d
        add v29.2d, v25.2d, v25.2d
        add v30.2d, v26.2d, v26.2d
        add v31.2d, v27.2d, v27.2d
        sub v0.2d, v28.2d, v4.2d
        sub v1.2d, v29.2d, v5.2d
        sub v2.2d, v30.2d, v6.2d
        sub v3.2d, v31.2d, v7.2d
        stp q0, q1, [x1, #928]
        stp q2, q3, [x1, #960]
        ldp q8, q9, [x0, #-880]
        ldp q10, q11, [x0, #-848]
        add v12.2d, v8.2d, v8.2d
        add v13.2d, v9.2d, v9.2d
        add v14.2d, v10.2d, v10.2d
        add v15.2d, v11.2d, v11.2d
        stp q12, q13, [x1, #544]
        stp q14, q15, [x1, #576]
        add v16.2d, v8.2d, v8.2d
        add v17.2d, v9.2d, v9.2d
        add v18.2d, v10.2d, v10.2d
        add v19.2d, v11.2d, v11.2d
        stp q16, q17, [x0, #-368]
        stp q18, q19, [x0, #-336]
        sub x0, x27, #3520
        sub x1, x27, #3264
        sub x8, x27, #3200
        sub x2, x27, #2944
        sub x3, x27, #3840
        sub x9, x27, #2496
        sub x4, x27, #2880
        sub x5, x27, #3584
        sub x10, x27, #2688
        sub x6, x27, #3648
        sub x7, x27, #2432
        sub x11, x27, #2304
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #2000
        ldp q0, q1, [x0, #-496]
        ldp q2, q3, [x0, #-464]
        ldp q4, q5, [x0, #-688]
        ldp q6, q7, [x0, #-656]
        add v8.2d, v0.2d, v4.2d
        add v9.2d, v1.2d, v5.2d
        add v10.2d, v2.2d, v6.2d
        add v11.2d, v3.2d, v7.2d
        sub x1, x27, #4000
        stp q8, q9, [x1, #416]
        stp q10, q11, [x1, #448]
        ldp q12, q13, [x1, #608]
        ldp q14, q15, [x1, #640]
        ldp q16, q17, [x1, #800]
        ldp q18, q19, [x1, #832]
        sub v20.2d, v12.2d, v16.2d
        sub v21.2d, v13.2d, v17.2d
        sub v22.2d, v14.2d, v18.2d
        sub v23.2d, v15.2d, v19.2d
        stp q20, q21, [x1, #160]
        stp q22, q23, [x1, #192]
        add v24.2d, v16.2d, v12.2d
        add v25.2d, v17.2d, v13.2d
        add v26.2d, v18.2d, v14.2d
        add v27.2d, v19.2d, v15.2d
        stp q24, q25, [x0, #-944]
        stp q26, q27, [x0, #-912]
        ldp q28, q29, [x1, #224]
        ldp q30, q31, [x1, #256]
        sub v0.2d, v28.2d, v16.2d
        sub v4.2d, v29.2d, v17.2d
        sub v1.2d, v30.2d, v18.2d
        sub v5.2d, v31.2d, v19.2d
        stp q0, q4, [x1, #480]
        stp q1, q5, [x1, #512]
        add v2.2d, v16.2d, v28.2d
        add v6.2d, v17.2d, v29.2d
        add v3.2d, v18.2d, v30.2d
        add v7.2d, v19.2d, v31.2d
        stp q2, q6, [x0, #-240]
        stp q3, q7, [x0, #-208]
        sub x0, x27, #3008
        sub x1, x27, #2432
        sub x8, x27, #3776
        sub x2, x27, #3136
        sub x3, x27, #3456
        sub x9, x27, #3200
        sub x4, x27, #3840
        sub x5, x27, #3520
        sub x10, x27, #3392
        sub x6, x27, #3328
        sub x7, x27, #3072
        sub x11, x27, #2688
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #4000
        ldp q0, q1, [x0, #416]
        ldp q2, q3, [x0, #448]
        ldp q4, q5, [x0, #800]
        ldp q6, q7, [x0, #832]
        sub v8.2d, v0.2d, v4.2d
        sub v9.2d, v1.2d, v5.2d
        sub v10.2d, v2.2d, v6.2d
        sub v11.2d, v3.2d, v7.2d
        stp q8, q9, [x0, #928]
        stp q10, q11, [x0, #960]
        add v12.2d, v4.2d, v0.2d
        add v13.2d, v5.2d, v1.2d
        add v14.2d, v6.2d, v2.2d
        add v15.2d, v7.2d, v3.2d
        stp q12, q13, [x0, #672]
        stp q14, q15, [x0, #704]
        sub x0, x27, #2880
        sub x1, x27, #2560
        sub x8, x27, #3584
        sub x2, x27, #3264
        sub x3, x27, #2816
        sub x9, x27, #3456
        sub x4, x27, #2304
        sub x5, x27, #2304
        sub x10, x27, #3136
        sub x6, x27, #3776
        sub x7, x27, #3776
        sub x11, x27, #2432
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #2000
        ldp q0, q1, [x0, #-688]
        ldp q2, q3, [x0, #-656]
        sub x1, x27, #4000
        ldp q4, q5, [x1, #416]
        ldp q6, q7, [x1, #448]
        add v8.2d, v0.2d, v4.2d
        add v9.2d, v1.2d, v5.2d
        add v10.2d, v2.2d, v6.2d
        add v11.2d, v3.2d, v7.2d
        ldp q12, q13, [x1, #864]
        ldp q14, q15, [x1, #896]
        ldp q16, q17, [x1, #544]
        ldp q18, q19, [x1, #576]
        sub v20.2d, v12.2d, v16.2d
        sub v21.2d, v13.2d, v17.2d
        sub v22.2d, v14.2d, v18.2d
        sub v23.2d, v15.2d, v19.2d
        stp q20, q21, [x0, #-816]
        stp q22, q23, [x0, #-784]
        add v24.2d, v20.2d, v20.2d
        add v25.2d, v21.2d, v21.2d
        add v26.2d, v22.2d, v22.2d
        add v27.2d, v23.2d, v23.2d
        sub v28.2d, v24.2d, v16.2d
        sub v29.2d, v25.2d, v17.2d
        sub v30.2d, v26.2d, v18.2d
        sub v31.2d, v27.2d, v19.2d
        stp q28, q29, [x0, #-560]
        stp q30, q31, [x0, #-528]
        ldp q0, q4, [x0, #-432]
        ldp q1, q5, [x0, #-400]
        sub v2.2d, v0.2d, v16.2d
        sub v6.2d, v4.2d, v17.2d
        sub v3.2d, v1.2d, v18.2d
        sub v7.2d, v5.2d, v19.2d
        stp q2, q6, [x0, #-496]
        stp q3, q7, [x0, #-464]
        add v12.2d, v2.2d, v2.2d
        add v13.2d, v6.2d, v6.2d
        add v14.2d, v3.2d, v3.2d
        add v15.2d, v7.2d, v7.2d
        sub v20.2d, v12.2d, v16.2d
        sub v21.2d, v13.2d, v17.2d
        sub v22.2d, v14.2d, v18.2d
        sub v23.2d, v15.2d, v19.2d
        stp q20, q21, [x0, #-176]
        stp q22, q23, [x0, #-144]
        ldp q24, q25, [x1, #800]
        ldp q26, q27, [x1, #832]
        sub v28.2d, v8.2d, v24.2d
        sub v29.2d, v9.2d, v25.2d
        sub v30.2d, v10.2d, v26.2d
        sub v31.2d, v11.2d, v27.2d
        stp q28, q29, [x0, #-112]
        stp q30, q31, [x0, #-80]
        add v0.2d, v24.2d, v8.2d
        add v4.2d, v25.2d, v9.2d
        add v1.2d, v26.2d, v10.2d
        add v5.2d, v27.2d, v11.2d
        stp q0, q4, [x0, #-48]
        stp q1, q5, [x0, #-16]
        sub x0, x27, #3392
        sub x1, x27, #3392
        sub x8, x27, #3200
        sub x2, x27, #3072
        sub x3, x27, #3520
        sub x9, x27, #2432
        sub x4, x27, #3328
        sub x5, x27, #3520
        sub x10, x27, #3456
        sub x6, x27, #2048
        sub x7, x27, #3840
        sub x11, x27, #3136
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #4000
        ldp q0, q1, [x0, #800]
        ldp q2, q3, [x0, #832]
        shl v4.2d, v0.2d, #2
        shl v5.2d, v1.2d, #2
        shl v6.2d, v2.2d, #2
        shl v7.2d, v3.2d, #2
        movi v8.2d, #0
        movi v9.2d, #0x0000ffffffffffff
        sshr v10.2d, v4.2d, #48
        sshr v11.2d, v5.2d, #48
        sshr v12.2d, v6.2d, #48
        sshr v13.2d, v7.2d, #48
        and v14.16b, v4.16b, v9.16b
        and v15.16b, v5.16b, v9.16b
        and v16.16b, v6.16b, v9.16b
        and v17.16b, v7.16b, v9.16b
        ext v18.16b, v13.16b, v10.16b, #8
        ext v19.16b, v10.16b, v11.16b, #8
        ext v20.16b, v11.16b, v12.16b, #8
        ext v21.16b, v12.16b, v13.16b, #8
        shl v22.2d, v13.2d, #32
        add v23.2d, v13.2d, v22.2d
        ext v24.16b, v22.16b, v8.16b, #8
        ext v25.16b, v23.16b, v8.16b, #8
        add v26.2d, v14.2d, v18.2d
        add v27.2d, v15.2d, v19.2d
        add v28.2d, v16.2d, v20.2d
        add v29.2d, v17.2d, v21.2d
        sub v30.2d, v26.2d, v24.2d
        add v31.2d, v27.2d, v25.2d
        stp q30, q31, [x0, #480]
        stp q28, q29, [x0, #512]
        sub x0, x27, #3520
        sub x1, x27, #2944
        sub x8, x27, #3200
        sub x2, x27, #2432
        sub x3, x27, #2432
        sub x9, x27, #3584
        sub x4, x27, #2816
        sub x5, x27, #3520
        sub x10, x27, #2688
        sub x6, x27, #2496
        sub x7, x27, #3520
        sub x11, x27, #1984
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #4000
        ldp q0, q1, [x0, #416]
        ldp q2, q3, [x0, #448]
        ldp q4, q5, [x0, #800]
        ldp q6, q7, [x0, #832]
        sub v8.2d, v0.2d, v4.2d
        sub v9.2d, v1.2d, v5.2d
        sub v10.2d, v2.2d, v6.2d
        sub v11.2d, v3.2d, v7.2d
        add v12.2d, v8.2d, v8.2d
        add v13.2d, v9.2d, v9.2d
        add v14.2d, v10.2d, v10.2d
        add v15.2d, v11.2d, v11.2d
        sub v16.2d, v12.2d, v4.2d
        sub v17.2d, v13.2d, v5.2d
        sub v18.2d, v14.2d, v6.2d
        sub v19.2d, v15.2d, v7.2d
        sub x1, x27, #2000
        stp q16, q17, [x1, #-496]
        stp q18, q19, [x1, #-464]
        ldp q20, q21, [x1, #-688]
        ldp q22, q23, [x1, #-656]
        sub v24.2d, v20.2d, v8.2d
        sub v25.2d, v21.2d, v9.2d
        sub v26.2d, v22.2d, v10.2d
        sub v27.2d, v23.2d, v11.2d
        stp q24, q25, [x1, #-816]
        stp q26, q27, [x1, #-784]
        add v28.2d, v8.2d, v20.2d
        add v29.2d, v9.2d, v21.2d
        add v30.2d, v10.2d, v22.2d
        add v31.2d, v11.2d, v23.2d
        stp q28, q29, [x1, #-944]
        stp q30, q31, [x1, #-912]
        ldp q0, q1, [x1, #16]
        ldp q2, q3, [x1, #48]
        sub v12.2d, v0.2d, v8.2d
        sub v4.2d, v1.2d, v9.2d
        sub v13.2d, v2.2d, v10.2d
        sub v5.2d, v3.2d, v11.2d
        stp q12, q4, [x1, #80]
        stp q13, q5, [x1, #112]
        add v14.2d, v8.2d, v0.2d
        add v6.2d, v9.2d, v1.2d
        add v15.2d, v10.2d, v2.2d
        add v7.2d, v11.2d, v3.2d
        stp q14, q6, [x1, #144]
        stp q15, q7, [x1, #176]
        sub x0, x27, #3456
        sub x1, x27, #3456
        sub x8, x27, #3584
        sub x2, x27, #3520
        sub x3, x27, #2240
        sub x9, x27, #1792
        sub x4, x27, #2112
        sub x5, x27, #3840
        sub x10, x27, #1728
        sub x6, x27, #3136
        sub x7, x27, #3136
        sub x11, x27, #1664
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #4000
        ldp q0, q1, [x0, #416]
        ldp q2, q3, [x0, #448]
        ldp q4, q5, [x0, #800]
        ldp q6, q7, [x0, #832]
        sub v8.2d, v0.2d, v4.2d
        sub v9.2d, v1.2d, v5.2d
        sub v10.2d, v2.2d, v6.2d
        sub v11.2d, v3.2d, v7.2d
        add v12.2d, v8.2d, v8.2d
        add v13.2d, v9.2d, v9.2d
        add v14.2d, v10.2d, v10.2d
        add v15.2d, v11.2d, v11.2d
        sub v16.2d, v12.2d, v4.2d
        sub v17.2d, v13.2d, v5.2d
        sub v18.2d, v14.2d, v6.2d
        sub v19.2d, v15.2d, v7.2d
        stp q16, q17, [x0, #160]
        stp q18, q19, [x0, #192]
        sub x1, x27, #2000
        ldp q20, q21, [x1, #336]
        ldp q22, q23, [x1, #368]
        ldp q24, q25, [x1, #208]
        ldp q26, q27, [x1, #240]
        sub v28.2d, v20.2d, v24.2d
        sub v29.2d, v21.2d, v25.2d
        sub v30.2d, v22.2d, v26.2d
        sub v31.2d, v23.2d, v27.2d
        add v0.2d, v28.2d, v28.2d
        add v1.2d, v29.2d, v29.2d
        add v2.2d, v30.2d, v30.2d
        add v3.2d, v31.2d, v31.2d
        sub v12.2d, v0.2d, v24.2d
        sub v4.2d, v1.2d, v25.2d
        sub v13.2d, v2.2d, v26.2d
        sub v5.2d, v3.2d, v27.2d
        stp q12, q4, [x1, #-240]
        stp q13, q5, [x1, #-208]
        ldp q14, q6, [x1, #-688]
        ldp q15, q7, [x1, #-656]
        sub v16.2d, v14.2d, v8.2d
        sub v17.2d, v6.2d, v9.2d
        sub v18.2d, v15.2d, v10.2d
        sub v19.2d, v7.2d, v11.2d
        stp q16, q17, [x1, #400]
        stp q18, q19, [x1, #432]
        add v20.2d, v8.2d, v14.2d
        add v21.2d, v9.2d, v6.2d
        add v22.2d, v10.2d, v15.2d
        add v23.2d, v11.2d, v7.2d
        stp q20, q21, [x1, #464]
        stp q22, q23, [x1, #496]
        ldp q0, q24, [x1, #16]
        ldp q1, q25, [x1, #48]
        sub v2.2d, v0.2d, v8.2d
        sub v26.2d, v24.2d, v9.2d
        sub v3.2d, v1.2d, v10.2d
        sub v27.2d, v25.2d, v11.2d
        stp q2, q26, [x1, #528]
        stp q3, q27, [x1, #560]
        add v12.2d, v8.2d, v0.2d
        add v4.2d, v9.2d, v24.2d
        add v13.2d, v10.2d, v1.2d
        add v5.2d, v11.2d, v25.2d
        stp q12, q4, [x1, #592]
        stp q13, q5, [x1, #624]
        sub v16.2d, v14.2d, v28.2d
        sub v17.2d, v6.2d, v29.2d
        sub v18.2d, v15.2d, v30.2d
        sub v19.2d, v7.2d, v31.2d
        stp q16, q17, [x1, #656]
        stp q18, q19, [x1, #688]
        add v20.2d, v28.2d, v14.2d
        add v21.2d, v29.2d, v6.2d
        add v22.2d, v30.2d, v15.2d
        add v23.2d, v31.2d, v7.2d
        stp q20, q21, [x1, #720]
        stp q22, q23, [x1, #752]
        sub v2.2d, v0.2d, v28.2d
        sub v26.2d, v24.2d, v29.2d
        sub v3.2d, v1.2d, v30.2d
        sub v27.2d, v25.2d, v31.2d
        stp q2, q26, [x1, #784]
        stp q3, q27, [x1, #816]
        add v8.2d, v28.2d, v0.2d
        add v9.2d, v29.2d, v24.2d
        add v10.2d, v30.2d, v1.2d
        add v11.2d, v31.2d, v25.2d
        stp q8, q9, [x1, #848]
        stp q10, q11, [x1, #880]
        sub x0, x27, #2816
        sub x1, x27, #1920
        sub x8, x27, #1664
        sub x2, x27, #1728
        sub x3, x27, #1728
        sub x9, x27, #3200
        sub x4, x27, #1344
        sub x5, x27, #1216
        sub x10, x27, #3584
        sub x6, x27, #3712
        sub x7, x27, #2752
        sub x11, x27, #1088
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #4000
        ldp q0, q1, [x0, #800]
        ldp q2, q3, [x0, #832]
        sub x1, x27, #2000
        ldp q4, q5, [x1, #208]
        ldp q6, q7, [x1, #240]
        sub v8.2d, v0.2d, v4.2d
        sub v9.2d, v1.2d, v5.2d
        sub v10.2d, v2.2d, v6.2d
        sub v11.2d, v3.2d, v7.2d
        add v12.2d, v8.2d, v8.2d
        add v13.2d, v9.2d, v9.2d
        add v14.2d, v10.2d, v10.2d
        add v15.2d, v11.2d, v11.2d
        sub v16.2d, v12.2d, v4.2d
        sub v17.2d, v13.2d, v5.2d
        sub v18.2d, v14.2d, v6.2d
        sub v19.2d, v15.2d, v7.2d
        stp q16, q17, [x1, #-752]
        stp q18, q19, [x1, #-720]
        ldp q20, q21, [x1, #-688]
        ldp q22, q23, [x1, #-656]
        sub v24.2d, v20.2d, v8.2d
        sub v25.2d, v21.2d, v9.2d
        sub v26.2d, v22.2d, v10.2d
        sub v27.2d, v23.2d, v11.2d
        stp q24, q25, [x0, #288]
        stp q26, q27, [x0, #320]
        add v28.2d, v8.2d, v20.2d
        add v29.2d, v9.2d, v21.2d
        add v30.2d, v10.2d, v22.2d
        add v31.2d, v11.2d, v23.2d
        stp q28, q29, [x27, #-1024]
        stp q30, q31, [x27, #-992]
        ldp q0, q1, [x1, #16]
        ldp q2, q3, [x1, #48]
        sub v12.2d, v0.2d, v8.2d
        sub v4.2d, v1.2d, v9.2d
        sub v13.2d, v2.2d, v10.2d
        sub v5.2d, v3.2d, v11.2d
        stp q12, q4, [x27, #-960]
        stp q13, q5, [x27, #-928]
        add v14.2d, v8.2d, v0.2d
        add v6.2d, v9.2d, v1.2d
        add v15.2d, v10.2d, v2.2d
        add v7.2d, v11.2d, v3.2d
        stp q14, q6, [x27, #-896]
        stp q15, q7, [x27, #-864]
        sub x0, x27, #1664
        sub x1, x27, #1600
        sub x8, x27, #1984
        sub x2, x27, #960
        sub x3, x27, #3584
        sub x9, x27, #2688
        sub x4, x27, #1088
        sub x5, x27, #1088
        sub x10, x27, #1792
        sub x6, x27, #2304
        sub x7, x27, #2560
        sub x11, x27, #3200
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #1984
        sub x1, x27, #1472
        sub x8, x27, #2560
        sub x2, x27, #3712
        sub x3, x27, #2688
        sub x9, x27, #2304
        sub x4, x27, #1792
        sub x5, x27, #1088
        sub x10, x27, #832
        sub x6, x27, #2880
        sub x7, x27, #3008
        sub x11, x27, #768
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #4000
        ldp q0, q1, [x0, #800]
        ldp q2, q3, [x0, #832]
        ldp q4, q5, [x27, #-768]
        ldp q6, q7, [x27, #-736]
        add v8.2d, v0.2d, v4.2d
        add v9.2d, v1.2d, v5.2d
        add v10.2d, v2.2d, v6.2d
        add v11.2d, v3.2d, v7.2d
        sub x1, x27, #2000
        stp q8, q9, [x1, #-1008]
        stp q10, q11, [x1, #-976]
        sub x0, x27, #2560
        sub x1, x27, #3712
        sub x8, x27, #768
        sub x2, x27, #1472
        sub x3, x27, #2304
        sub x9, x27, #3200
        sub x4, x27, #3776
        sub x5, x27, #2176
        sub x10, x27, #1088
        sub x6, x27, #2880
        sub x7, x27, #3648
        sub x11, x27, #704
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #2000
        ldp q0, q1, [x0, #912]
        ldp q2, q3, [x0, #944]
        ldp q4, q5, [x27, #-704]
        ldp q6, q7, [x27, #-672]
        add v8.2d, v0.2d, v4.2d
        add v9.2d, v1.2d, v5.2d
        add v10.2d, v2.2d, v6.2d
        add v11.2d, v3.2d, v7.2d
        sub x1, x27, #4000
        stp q8, q9, [x1, #352]
        stp q10, q11, [x1, #384]
        sub x0, x27, #768
        sub x1, x27, #960
        sub x8, x27, #704
        sub x2, x27, #3520
        sub x3, x27, #3392
        sub x9, x27, #1088
        sub x4, x27, #1600
        sub x5, x27, #3200
        sub x10, x27, #2880
        sub x6, x27, #4032
        sub x7, x27, #1792
        sub x11, x27, #2176
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #2000
        ldp q0, q1, [x0, #912]
        ldp q2, q3, [x0, #944]
        add v4.2d, v0.2d, v0.2d
        add v5.2d, v1.2d, v1.2d
        add v6.2d, v2.2d, v2.2d
        add v7.2d, v3.2d, v3.2d
        stp q4, q5, [x0, #208]
        stp q6, q7, [x0, #240]
        add v8.2d, v0.2d, v0.2d
        add v9.2d, v1.2d, v1.2d
        add v10.2d, v2.2d, v2.2d
        add v11.2d, v3.2d, v3.2d
        sub x1, x27, #4000
        stp q8, q9, [x1, #-32]
        stp q10, q11, [x1, #0]
        add v12.2d, v0.2d, v0.2d
        add v13.2d, v1.2d, v1.2d
        add v14.2d, v2.2d, v2.2d
        add v15.2d, v3.2d, v3.2d
        stp q12, q13, [x0, #400]
        stp q14, q15, [x0, #432]
        sub x0, x27, #704
        sub x1, x27, #1344
        sub x8, x27, #960
        sub x2, x27, #3968
        sub x3, x27, #832
        sub x9, x27, #3776
        sub x4, x27, #2432
        sub x5, x27, #2496
        sub x10, x27, #1472
        sub x6, x27, #1088
        sub x7, x27, #3328
        sub x11, x27, #3712
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #2000
        ldp q0, q1, [x0, #528]
        ldp q2, q3, [x0, #560]
        sub x1, x27, #4000
        ldp q4, q5, [x1, #288]
        ldp q6, q7, [x1, #320]
        add v8.2d, v0.2d, v4.2d
        add v9.2d, v1.2d, v5.2d
        add v10.2d, v2.2d, v6.2d
        add v11.2d, v3.2d, v7.2d
        stp q8, q9, [x1, #672]
        stp q10, q11, [x1, #704]
        sub x0, x27, #3456
        sub x1, x27, #3840
        sub x8, x27, #3712
        sub x2, x27, #1088
        sub x3, x27, #3072
        sub x9, x27, #1472
        sub x4, x27, #1728
        sub x5, x27, #2752
        sub x10, x27, #2496
        sub x6, x27, #1088
        sub x7, x27, #2048
        sub x11, x27, #2432
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #4000
        ldp q0, q1, [x0, #288]
        ldp q2, q3, [x0, #320]
        sub x1, x27, #2000
        ldp q4, q5, [x1, #528]
        ldp q6, q7, [x1, #560]
        add v8.2d, v0.2d, v4.2d
        add v9.2d, v1.2d, v5.2d
        add v10.2d, v2.2d, v6.2d
        add v11.2d, v3.2d, v7.2d
        stp q8, q9, [x1, #-48]
        stp q10, q11, [x1, #-16]
        ldp q12, q13, [x1, #-496]
        ldp q14, q15, [x1, #-464]
        ldp q16, q17, [x1, #-432]
        ldp q18, q19, [x1, #-400]
        add v20.2d, v12.2d, v16.2d
        add v21.2d, v13.2d, v17.2d
        add v22.2d, v14.2d, v18.2d
        add v23.2d, v15.2d, v19.2d
        stp q20, q21, [x1, #-752]
        stp q22, q23, [x1, #-720]
        sub x0, x27, #3136
        sub x1, x27, #2240
        sub x8, x27, #2432
        sub x2, x27, #1088
        sub x3, x27, #2112
        sub x9, x27, #2496
        sub x4, x27, #3008
        sub x5, x27, #1792
        sub x10, x27, #1472
        sub x6, x27, #3648
        sub x7, x27, #4032
        sub x11, x27, #3712
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #2000
        ldp q0, q1, [x0, #-432]
        ldp q2, q3, [x0, #-400]
        ldp q4, q5, [x0, #-496]
        ldp q6, q7, [x0, #-464]
        add v8.2d, v0.2d, v4.2d
        add v9.2d, v1.2d, v5.2d
        add v10.2d, v2.2d, v6.2d
        add v11.2d, v3.2d, v7.2d
        ldp q12, q13, [x0, #528]
        ldp q14, q15, [x0, #560]
        sub x1, x27, #4000
        ldp q16, q17, [x1, #672]
        ldp q18, q19, [x1, #704]
        sub v20.2d, v12.2d, v16.2d
        sub v21.2d, v13.2d, v17.2d
        sub v22.2d, v14.2d, v18.2d
        sub v23.2d, v15.2d, v19.2d
        stp q20, q21, [x1, #-32]
        stp q22, q23, [x1, #0]
        add v24.2d, v16.2d, v12.2d
        add v25.2d, v17.2d, v13.2d
        add v26.2d, v18.2d, v14.2d
        add v27.2d, v19.2d, v15.2d
        stp q24, q25, [x1, #352]
        stp q26, q27, [x1, #384]
        ldp q28, q29, [x1, #288]
        ldp q30, q31, [x1, #320]
        sub v0.2d, v28.2d, v16.2d
        sub v4.2d, v29.2d, v17.2d
        sub v1.2d, v30.2d, v18.2d
        sub v5.2d, v31.2d, v19.2d
        stp q0, q4, [x0, #208]
        stp q1, q5, [x0, #240]
        add v2.2d, v16.2d, v28.2d
        add v6.2d, v17.2d, v29.2d
        add v3.2d, v18.2d, v30.2d
        add v7.2d, v19.2d, v31.2d
        stp q2, q6, [x0, #-1008]
        stp q3, q7, [x0, #-976]
        ldp q20, q21, [x0, #-48]
        ldp q22, q23, [x0, #-16]
        sub v24.2d, v12.2d, v20.2d
        sub v25.2d, v13.2d, v21.2d
        sub v26.2d, v14.2d, v22.2d
        sub v27.2d, v15.2d, v23.2d
        stp q24, q25, [x0, #-112]
        stp q26, q27, [x0, #-80]
        add v0.2d, v20.2d, v12.2d
        add v4.2d, v21.2d, v13.2d
        add v1.2d, v22.2d, v14.2d
        add v5.2d, v23.2d, v15.2d
        stp q0, q4, [x0, #912]
        stp q1, q5, [x0, #944]
        sub v16.2d, v28.2d, v20.2d
        sub v17.2d, v29.2d, v21.2d
        sub v18.2d, v30.2d, v22.2d
        sub v19.2d, v31.2d, v23.2d
        stp q16, q17, [x0, #-240]
        stp q18, q19, [x0, #-208]
        add v2.2d, v20.2d, v28.2d
        add v6.2d, v21.2d, v29.2d
        add v3.2d, v22.2d, v30.2d
        add v7.2d, v23.2d, v31.2d
        stp q2, q6, [x1, #864]
        stp q3, q7, [x1, #896]
        ldp q24, q25, [x0, #-752]
        ldp q26, q27, [x0, #-720]
        sub v0.2d, v12.2d, v24.2d
        sub v4.2d, v13.2d, v25.2d
        sub v1.2d, v14.2d, v26.2d
        sub v5.2d, v15.2d, v27.2d
        stp q0, q4, [x0, #272]
        stp q1, q5, [x0, #304]
        add v16.2d, v24.2d, v12.2d
        add v17.2d, v25.2d, v13.2d
        add v18.2d, v26.2d, v14.2d
        add v19.2d, v27.2d, v15.2d
        stp q16, q17, [x1, #928]
        stp q18, q19, [x1, #960]
        sub v20.2d, v28.2d, v24.2d
        sub v21.2d, v29.2d, v25.2d
        sub v22.2d, v30.2d, v26.2d
        sub v23.2d, v31.2d, v27.2d
        stp q20, q21, [x1, #160]
        stp q22, q23, [x1, #192]
        add v2.2d, v24.2d, v28.2d
        add v6.2d, v25.2d, v29.2d
        add v3.2d, v26.2d, v30.2d
        add v7.2d, v27.2d, v31.2d
        stp q2, q6, [x1, #544]
        stp q3, q7, [x1, #576]
        sub v0.2d, v12.2d, v8.2d
        sub v4.2d, v13.2d, v9.2d
        sub v1.2d, v14.2d, v10.2d
        sub v5.2d, v15.2d, v11.2d
        stp q0, q4, [x27, #-832]
        stp q1, q5, [x27, #-800]
        add v16.2d, v8.2d, v12.2d
        add v17.2d, v9.2d, v13.2d
        add v18.2d, v10.2d, v14.2d
        add v19.2d, v11.2d, v15.2d
        stp q16, q17, [x1, #32]
        stp q18, q19, [x1, #64]
        sub v20.2d, v28.2d, v8.2d
        sub v21.2d, v29.2d, v9.2d
        sub v22.2d, v30.2d, v10.2d
        sub v23.2d, v31.2d, v11.2d
        stp q20, q21, [x0, #656]
        stp q22, q23, [x0, #688]
        add v24.2d, v8.2d, v28.2d
        add v25.2d, v9.2d, v29.2d
        add v26.2d, v10.2d, v30.2d
        add v27.2d, v11.2d, v31.2d
        stp q24, q25, [x27, #-640]
        stp q26, q27, [x27, #-608]
        sub x0, x27, #1920
        sub x1, x27, #2880
        sub x8, x27, #2752
        sub x2, x27, #2816
        sub x3, x27, #2880
        sub x9, x27, #2048
        sub x4, x27, #1664
        sub x5, x27, #3200
        sub x10, x27, #3712
        sub x6, x27, #1984
        sub x7, x27, #2304
        sub x11, x27, #3328
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #2560
        sub x1, x27, #2688
        sub x8, x27, #2304
        sub x2, x27, #768
        sub x3, x27, #3584
        sub x9, x27, #1984
        sub x4, x27, #704
        sub x5, x27, #1216
        sub x10, x27, #3200
        sub x6, x27, #960
        sub x7, x27, #1216
        sub x11, x27, #1664
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #2176
        sub x1, x27, #3264
        sub x8, x27, #1216
        sub x2, x27, #3776
        sub x3, x27, #2368
        sub x9, x27, #704
        sub x4, x27, #1664
        sub x5, x27, #1664
        sub x10, x27, #3584
        sub x6, x27, #4032
        sub x7, x27, #2752
        sub x11, x27, #768
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #4000
        ldp q0, q1, [x0, #416]
        ldp q2, q3, [x0, #448]
        shl v4.2d, v0.2d, #2
        shl v5.2d, v1.2d, #2
        shl v6.2d, v2.2d, #2
        shl v7.2d, v3.2d, #2
        movi v8.2d, #0
        movi v9.2d, #0x0000ffffffffffff
        sshr v10.2d, v4.2d, #48
        sshr v11.2d, v5.2d, #48
        sshr v12.2d, v6.2d, #48
        sshr v13.2d, v7.2d, #48
        and v14.16b, v4.16b, v9.16b
        and v15.16b, v5.16b, v9.16b
        and v16.16b, v6.16b, v9.16b
        and v17.16b, v7.16b, v9.16b
        ext v18.16b, v13.16b, v10.16b, #8
        ext v19.16b, v10.16b, v11.16b, #8
        ext v20.16b, v11.16b, v12.16b, #8
        ext v21.16b, v12.16b, v13.16b, #8
        shl v22.2d, v13.2d, #32
        add v23.2d, v13.2d, v22.2d
        ext v24.16b, v22.16b, v8.16b, #8
        ext v25.16b, v23.16b, v8.16b, #8
        add v26.2d, v14.2d, v18.2d
        add v27.2d, v15.2d, v19.2d
        add v28.2d, v16.2d, v20.2d
        add v29.2d, v17.2d, v21.2d
        sub v30.2d, v26.2d, v24.2d
        add v31.2d, v27.2d, v25.2d
        sub x1, x27, #2000
        stp q30, q31, [x1, #-368]
        stp q28, q29, [x1, #-336]
        sub x0, x27, #3648
        sub x1, x27, #2752
        sub x8, x27, #3584
        sub x2, x27, #1792
        sub x3, x27, #2048
        sub x9, x27, #3776
        sub x4, x27, #3008
        sub x5, x27, #2048
        sub x10, x27, #3264
        sub x6, x27, #2112
        sub x7, x27, #3712
        sub x11, x27, #2176
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #1088
        sub x1, x27, #3712
        sub x8, x27, #2048
        sub x2, x27, #2240
        sub x3, x27, #3328
        sub x9, x27, #2752
        sub x4, x27, #3136
        sub x5, x27, #3328
        sub x10, x27, #2688
        sub x6, x27, #1728
        sub x7, x27, #2304
        sub x11, x27, #2560
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #3072
        sub x1, x27, #2304
        sub x8, x27, #3328
        sub x2, x27, #3840
        sub x3, x27, #1984
        sub x9, x27, #3712
        sub x4, x27, #3456
        sub x5, x27, #1984
        sub x10, x27, #2816
        sub x6, x27, #832
        sub x7, x27, #3200
        sub x11, x27, #2880
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #3968
        sub x1, x27, #3200
        sub x8, x27, #1984
        sub x2, x27, #1344
        sub x3, x27, #960
        sub x9, x27, #2304
        sub x4, x27, #640
        sub x5, x27, #960
        sub x10, x27, #1920
        sub x6, x27, #2624
        sub x7, x27, #3392
        sub x11, x27, #1472
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #1216
        sub x1, x27, #3520
        sub x8, x27, #3392
        sub x2, x27, #704
        sub x3, x27, #1600
        sub x9, x27, #2624
        sub x4, x27, #2368
        sub x5, x27, #1664
        sub x10, x27, #960
        sub x6, x27, #2368
        sub x7, x27, #2944
        sub x11, x27, #3200
        bl Lp384_jscalarmul_alt_k4
        ldp q0, q1, [x27, #-960]
        ldp q2, q3, [x27, #-928]
        add v4.2d, v0.2d, v0.2d
        add v5.2d, v1.2d, v1.2d
        add v6.2d, v2.2d, v2.2d
        add v7.2d, v3.2d, v3.2d
        sub x0, x27, #2000
        stp q4, q5, [x0, #-944]
        stp q6, q7, [x0, #-912]
        sub x0, x27, #768
        sub x1, x27, #768
        sub x8, x27, #1600
        sub x2, x27, #3584
        sub x3, x27, #3584
        sub x9, x27, #704
        sub x4, x27, #2368
        sub x5, x27, #1856
        sub x10, x27, #3520
        sub x6, x27, #3776
        sub x7, x27, #3776
        sub x11, x27, #1216
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #2000
        ldp q0, q1, [x0, #400]
        ldp q2, q3, [x0, #432]
        sub x1, x27, #4000
        ldp q4, q5, [x1, #800]
        ldp q6, q7, [x1, #832]
        sub v8.2d, v0.2d, v4.2d
        sub v9.2d, v1.2d, v5.2d
        sub v10.2d, v2.2d, v6.2d
        sub v11.2d, v3.2d, v7.2d
        movi v12.2d, #0
        movi v13.2d, #0x0000ffffffffffff
        sshr v14.2d, v8.2d, #48
        sshr v15.2d, v9.2d, #48
        sshr v16.2d, v10.2d, #48
        sshr v17.2d, v11.2d, #48
        and v18.16b, v8.16b, v13.16b
        and v19.16b, v9.16b, v13.16b
        and v20.16b, v10.16b, v13.16b
        and v21.16b, v11.16b, v13.16b
        ext v22.16b, v17.16b, v14.16b, #8
        ext v23.16b, v14.16b, v15.16b, #8
        ext v24.16b, v15.16b, v16.16b, #8
        ext v25.16b, v16.16b, v17.16b, #8
        shl v26.2d, v17.2d, #32
        add v27.2d, v17.2d, v26.2d
        ext v28.16b, v26.16b, v12.16b, #8
        ext v29.16b, v27.16b, v12.16b, #8
        add v30.2d, v18.2d, v22.2d
        add v31.2d, v19.2d, v23.2d
        add v0.2d, v20.2d, v24.2d
        add v1.2d, v21.2d, v25.2d
        sub v2.2d, v30.2d, v28.2d
        add v3.2d, v31.2d, v29.2d
        add x2, x27, #4000
        stp q2, q3, [x2, #-608]
        stp q0, q1, [x2, #-576]
        add v8.2d, v2.2d, v2.2d
        add v9.2d, v3.2d, v3.2d
        add v10.2d, v0.2d, v0.2d
        add v11.2d, v1.2d, v1.2d
        sub v14.2d, v8.2d, v4.2d
        sub v15.2d, v9.2d, v5.2d
        sub v16.2d, v10.2d, v6.2d
        sub v17.2d, v11.2d, v7.2d
        stp q14, q15, [x0, #144]
        stp q16, q17, [x0, #176]
        ldp q26, q27, [x27, #-704]
        ldp q18, q22, [x27, #-672]
        sub v19.2d, v26.2d, v4.2d
        sub v23.2d, v27.2d, v5.2d
        sub v20.2d, v18.2d, v6.2d
        sub v24.2d, v22.2d, v7.2d
        sshr v21.2d, v19.2d, #48
        sshr v25.2d, v23.2d, #48
        sshr v30.2d, v20.2d, #48
        sshr v28.2d, v24.2d, #48
        and v31.16b, v19.16b, v13.16b
        and v29.16b, v23.16b, v13.16b
        and v2.16b, v20.16b, v13.16b
        and v3.16b, v24.16b, v13.16b
        ext v0.16b, v28.16b, v21.16b, #8
        ext v1.16b, v21.16b, v25.16b, #8
        ext v8.16b, v25.16b, v30.16b, #8
        ext v9.16b, v30.16b, v28.16b, #8
        shl v10.2d, v28.2d, #32
        add v11.2d, v28.2d, v10.2d
        ext v14.16b, v10.16b, v12.16b, #8
        ext v15.16b, v11.16b, v12.16b, #8
        add v16.2d, v31.2d, v0.2d
        add v17.2d, v29.2d, v1.2d
        add v26.2d, v2.2d, v8.2d
        add v27.2d, v3.2d, v9.2d
        sub v18.2d, v16.2d, v14.2d
        add v22.2d, v17.2d, v15.2d
        stp q18, q22, [x2, #-224]
        stp q26, q27, [x2, #-192]
        add v19.2d, v18.2d, v18.2d
        add v23.2d, v22.2d, v22.2d
        add v20.2d, v26.2d, v26.2d
        add v24.2d, v27.2d, v27.2d
        sub v21.2d, v19.2d, v4.2d
        sub v25.2d, v23.2d, v5.2d
        sub v30.2d, v20.2d, v6.2d
        sub v28.2d, v24.2d, v7.2d
        stp q21, q25, [x0, #-496]
        stp q30, q28, [x0, #-464]
        ldp q10, q11, [x0, #784]
        ldp q31, q0, [x0, #816]
        ldp q29, q1, [x1, #480]
        ldp q2, q8, [x1, #512]
        sub v3.2d, v10.2d, v29.2d
        sub v9.2d, v11.2d, v1.2d
        sub v16.2d, v31.2d, v2.2d
        sub v14.2d, v0.2d, v8.2d
        sshr v17.2d, v3.2d, #48
        sshr v15.2d, v9.2d, #48
        sshr v18.2d, v16.2d, #48
        sshr v22.2d, v14.2d, #48
        and v26.16b, v3.16b, v13.16b
        and v27.16b, v9.16b, v13.16b
        and v19.16b, v16.16b, v13.16b
        and v4.16b, v14.16b, v13.16b
        ext v23.16b, v22.16b, v17.16b, #8
        ext v5.16b, v17.16b, v15.16b, #8
        ext v20.16b, v15.16b, v18.16b, #8
        ext v6.16b, v18.16b, v22.16b, #8
        shl v24.2d, v22.2d, #32
        add v7.2d, v22.2d, v24.2d
        ext v21.16b, v24.16b, v12.16b, #8
        ext v25.16b, v7.16b, v12.16b, #8
        add v30.2d, v26.2d, v23.2d
        add v28.2d, v27.2d, v5.2d
        add v10.2d, v19.2d, v20.2d
        add v11.2d, v4.2d, v6.2d
        sub v31.2d, v30.2d, v21.2d
        add v0.2d, v28.2d, v25.2d
        stp q31, q0, [x2, #-352]
        stp q10, q11, [x2, #-320]
        add v3.2d, v31.2d, v31.2d
        add v9.2d, v0.2d, v0.2d
        add v16.2d, v10.2d, v10.2d
        add v14.2d, v11.2d, v11.2d
        sub v13.2d, v3.2d, v29.2d
        sub v17.2d, v9.2d, v1.2d
        sub v15.2d, v16.2d, v2.2d
        sub v18.2d, v14.2d, v8.2d
        stp q13, q17, [x0, #-432]
        stp q15, q18, [x0, #-400]
        sub x0, x27, #3264
        sub x1, x27, #3264
        sub x8, x27, #1216
        sub x2, x27, #2368
        sub x3, x27, #1536
        sub x9, x27, #704
        sub x4, x27, #2176
        sub x5, x27, #2176
        sub x10, x27, #3200
        sub x6, x27, #2048
        sub x7, x27, #2048
        sub x11, x27, #1600
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #2000
        ldp q0, q1, [x0, #784]
        ldp q2, q3, [x0, #816]
        sub x1, x27, #4000
        ldp q4, q5, [x1, #480]
        ldp q6, q7, [x1, #512]
        sub v8.2d, v0.2d, v4.2d
        sub v9.2d, v1.2d, v5.2d
        sub v10.2d, v2.2d, v6.2d
        sub v11.2d, v3.2d, v7.2d
        movi v12.2d, #0
        movi v13.2d, #0x0000ffffffffffff
        sshr v14.2d, v8.2d, #48
        sshr v15.2d, v9.2d, #48
        sshr v16.2d, v10.2d, #48
        sshr v17.2d, v11.2d, #48
        and v18.16b, v8.16b, v13.16b
        and v19.16b, v9.16b, v13.16b
        and v20.16b, v10.16b, v13.16b
        and v21.16b, v11.16b, v13.16b
        ext v22.16b, v17.16b, v14.16b, #8
        ext v23.16b, v14.16b, v15.16b, #8
        ext v24.16b, v15.16b, v16.16b, #8
        ext v25.16b, v16.16b, v17.16b, #8
        shl v26.2d, v17.2d, #32
        add v27.2d, v17.2d, v26.2d
        ext v28.16b, v26.16b, v12.16b, #8
        ext v29.16b, v27.16b, v12.16b, #8
        add v30.2d, v18.2d, v22.2d
        add v31.2d, v19.2d, v23.2d
        add v0.2d, v20.2d, v24.2d
        add v1.2d, v21.2d, v25.2d
        sub v2.2d, v30.2d, v28.2d
        add v3.2d, v31.2d, v29.2d
        add x2, x27, #4000
        stp q2, q3, [x2, #-480]
        stp q0, q1, [x2, #-448]
        add v8.2d, v2.2d, v2.2d
        add v9.2d, v3.2d, v3.2d
        add v10.2d, v0.2d, v0.2d
        add v11.2d, v1.2d, v1.2d
        sub v14.2d, v8.2d, v4.2d
        sub v15.2d, v9.2d, v5.2d
        sub v16.2d, v10.2d, v6.2d
        sub v17.2d, v11.2d, v7.2d
        stp q14, q15, [x0, #464]
        stp q16, q17, [x0, #496]
        ldp q26, q27, [x1, #800]
        ldp q18, q22, [x1, #832]
        ldp q19, q23, [x27, #-704]
        ldp q20, q24, [x27, #-672]
        sub v21.2d, v26.2d, v19.2d
        sub v25.2d, v27.2d, v23.2d
        sub v30.2d, v18.2d, v20.2d
        sub v28.2d, v22.2d, v24.2d
        sshr v31.2d, v21.2d, #48
        sshr v29.2d, v25.2d, #48
        sshr v2.2d, v30.2d, #48
        sshr v3.2d, v28.2d, #48
        and v0.16b, v21.16b, v13.16b
        and v1.16b, v25.16b, v13.16b
        and v8.16b, v30.16b, v13.16b
        and v4.16b, v28.16b, v13.16b
        ext v9.16b, v3.16b, v31.16b, #8
        ext v5.16b, v31.16b, v29.16b, #8
        ext v10.16b, v29.16b, v2.16b, #8
        ext v6.16b, v2.16b, v3.16b, #8
        shl v11.2d, v3.2d, #32
        add v7.2d, v3.2d, v11.2d
        ext v14.16b, v11.16b, v12.16b, #8
        ext v15.16b, v7.16b, v12.16b, #8
        add v16.2d, v0.2d, v9.2d
        add v17.2d, v1.2d, v5.2d
        add v26.2d, v8.2d, v10.2d
        add v27.2d, v4.2d, v6.2d
        sub v18.2d, v16.2d, v14.2d
        add v22.2d, v17.2d, v15.2d
        add x3, x27, #2000
        stp q18, q22, [x3, #240]
        stp q26, q27, [x3, #272]
        add v21.2d, v18.2d, v18.2d
        add v25.2d, v22.2d, v22.2d
        add v30.2d, v26.2d, v26.2d
        add v28.2d, v27.2d, v27.2d
        sub v31.2d, v21.2d, v19.2d
        sub v29.2d, v25.2d, v23.2d
        sub v2.2d, v30.2d, v20.2d
        sub v3.2d, v28.2d, v24.2d
        stp q31, q29, [x27, #-576]
        stp q2, q3, [x27, #-544]
        ldp q11, q7, [x0, #400]
        ldp q0, q9, [x0, #432]
        sub v1.2d, v11.2d, v19.2d
        sub v5.2d, v7.2d, v23.2d
        sub v8.2d, v0.2d, v20.2d
        sub v10.2d, v9.2d, v24.2d
        sshr v4.2d, v1.2d, #48
        sshr v6.2d, v5.2d, #48
        sshr v16.2d, v8.2d, #48
        sshr v14.2d, v10.2d, #48
        and v17.16b, v1.16b, v13.16b
        and v15.16b, v5.16b, v13.16b
        and v18.16b, v8.16b, v13.16b
        and v22.16b, v10.16b, v13.16b
        ext v26.16b, v14.16b, v4.16b, #8
        ext v27.16b, v4.16b, v6.16b, #8
        ext v21.16b, v6.16b, v16.16b, #8
        ext v25.16b, v16.16b, v14.16b, #8
        shl v30.2d, v14.2d, #32
        add v28.2d, v14.2d, v30.2d
        ext v31.16b, v30.16b, v12.16b, #8
        ext v29.16b, v28.16b, v12.16b, #8
        add v2.2d, v17.2d, v26.2d
        add v3.2d, v15.2d, v27.2d
        add v11.2d, v18.2d, v21.2d
        add v7.2d, v22.2d, v25.2d
        sub v0.2d, v2.2d, v31.2d
        add v9.2d, v3.2d, v29.2d
        stp q0, q9, [x3, #-144]
        stp q11, q7, [x3, #-112]
        add v1.2d, v0.2d, v0.2d
        add v5.2d, v9.2d, v9.2d
        add v8.2d, v11.2d, v11.2d
        add v10.2d, v7.2d, v7.2d
        sub v13.2d, v1.2d, v19.2d
        sub v4.2d, v5.2d, v23.2d
        sub v6.2d, v8.2d, v20.2d
        sub v16.2d, v10.2d, v24.2d
        stp q13, q4, [x27, #-512]
        stp q6, q16, [x27, #-480]
        sub x0, x27, #2368
        sub x1, x27, #1408
        sub x8, x27, #1600
        sub x2, x27, #2752
        sub x3, x27, #2752
        sub x9, x27, #704
        sub x4, x27, #2688
        sub x5, x27, #2688
        sub x10, x27, #3200
        sub x6, x27, #2368
        sub x7, x27, #1024
        sub x11, x27, #3520
        bl Lp384_jscalarmul_alt_k4
        ldp q0, q1, [x27, #-704]
        ldp q2, q3, [x27, #-672]
        sub x0, x27, #2000
        ldp q4, q5, [x0, #400]
        ldp q6, q7, [x0, #432]
        sub v8.2d, v0.2d, v4.2d
        sub v9.2d, v1.2d, v5.2d
        sub v10.2d, v2.2d, v6.2d
        sub v11.2d, v3.2d, v7.2d
        movi v12.2d, #0
        movi v13.2d, #0x0000ffffffffffff
        sshr v14.2d, v8.2d, #48
        sshr v15.2d, v9.2d, #48
        sshr v16.2d, v10.2d, #48
        sshr v17.2d, v11.2d, #48
        and v18.16b, v8.16b, v13.16b
        and v19.16b, v9.16b, v13.16b
        and v20.16b, v10.16b, v13.16b
        and v21.16b, v11.16b, v13.16b
        ext v22.16b, v17.16b, v14.16b, #8
        ext v23.16b, v14.16b, v15.16b, #8
        ext v24.16b, v15.16b, v16.16b, #8
        ext v25.16b, v16.16b, v17.16b, #8
        shl v26.2d, v17.2d, #32
        add v27.2d, v17.2d, v26.2d
        ext v28.16b, v26.16b, v12.16b, #8
        ext v29.16b, v27.16b, v12.16b, #8
        add v30.2d, v18.2d, v22.2d
        add v31.2d, v19.2d, v23.2d
        add v0.2d, v20.2d, v24.2d
        add v1.2d, v21.2d, v25.2d
        sub v2.2d, v30.2d, v28.2d
        add v3.2d, v31.2d, v29.2d
        add x1, x27, #2000
        stp q2, q3, [x1, #-16]
        stp q0, q1, [x1, #16]
        add v8.2d, v2.2d, v2.2d
        add v9.2d, v3.2d, v3.2d
        add v10.2d, v0.2d, v0.2d
        add v11.2d, v1.2d, v1.2d
        sub v14.2d, v8.2d, v4.2d
        sub v15.2d, v9.2d, v5.2d
        sub v16.2d, v10.2d, v6.2d
        sub v17.2d, v11.2d, v7.2d
        stp q14, q15, [x27, #-1024]
        stp q16, q17, [x27, #-992]
        sub x2, x27, #4000
        ldp q26, q27, [x2, #800]
        ldp q18, q22, [x2, #832]
        sub v19.2d, v26.2d, v4.2d
        sub v23.2d, v27.2d, v5.2d
        sub v20.2d, v18.2d, v6.2d
        sub v24.2d, v22.2d, v7.2d
        sshr v21.2d, v19.2d, #48
        sshr v25.2d, v23.2d, #48
        sshr v30.2d, v20.2d, #48
        sshr v28.2d, v24.2d, #48
        and v31.16b, v19.16b, v13.16b
        and v29.16b, v23.16b, v13.16b
        and v2.16b, v20.16b, v13.16b
        and v3.16b, v24.16b, v13.16b
        ext v0.16b, v28.16b, v21.16b, #8
        ext v1.16b, v21.16b, v25.16b, #8
        ext v8.16b, v25.16b, v30.16b, #8
        ext v9.16b, v30.16b, v28.16b, #8
        shl v10.2d, v28.2d, #32
        add v11.2d, v28.2d, v10.2d
        ext v14.16b, v10.16b, v12.16b, #8
        ext v15.16b, v11.16b, v12.16b, #8
        add v16.2d, v31.2d, v0.2d
        add v17.2d, v29.2d, v1.2d
        add v26.2d, v2.2d, v8.2d
        add v27.2d, v3.2d, v9.2d
        sub v18.2d, v16.2d, v14.2d
        add v22.2d, v17.2d, v15.2d
        stp q18, q22, [x1, #112]
        stp q26, q27, [x1, #144]
        add v19.2d, v18.2d, v18.2d
        add v23.2d, v22.2d, v22.2d
        add v20.2d, v26.2d, v26.2d
        add v24.2d, v27.2d, v27.2d
        sub v13.2d, v19.2d, v4.2d
        sub v21.2d, v23.2d, v5.2d
        sub v25.2d, v20.2d, v6.2d
        sub v30.2d, v24.2d, v7.2d
        stp q13, q21, [x0, #592]
        stp q25, q30, [x0, #624]
        sub x0, x27, #2560
        sub x1, x27, #2560
        sub x8, x27, #3200
        sub x2, x27, #3328
        sub x3, x27, #3328
        sub x9, x27, #1600
        sub x4, x27, #2368
        sub x5, x27, #896
        sub x10, x27, #704
        sub x6, x27, #3712
        sub x7, x27, #3712
        sub x11, x27, #1216
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #4000
        ldp q0, q1, [x0, #800]
        ldp q2, q3, [x0, #832]
        ldp q4, q5, [x0, #480]
        ldp q6, q7, [x0, #512]
        sub v8.2d, v0.2d, v4.2d
        sub v9.2d, v1.2d, v5.2d
        sub v10.2d, v2.2d, v6.2d
        sub v11.2d, v3.2d, v7.2d
        movi v12.2d, #0
        movi v13.2d, #0x0000ffffffffffff
        sshr v14.2d, v8.2d, #48
        sshr v15.2d, v9.2d, #48
        sshr v16.2d, v10.2d, #48
        sshr v17.2d, v11.2d, #48
        and v18.16b, v8.16b, v13.16b
        and v19.16b, v9.16b, v13.16b
        and v20.16b, v10.16b, v13.16b
        and v21.16b, v11.16b, v13.16b
        ext v22.16b, v17.16b, v14.16b, #8
        ext v23.16b, v14.16b, v15.16b, #8
        ext v24.16b, v15.16b, v16.16b, #8
        ext v25.16b, v16.16b, v17.16b, #8
        shl v26.2d, v17.2d, #32
        add v27.2d, v17.2d, v26.2d
        ext v28.16b, v26.16b, v12.16b, #8
        ext v29.16b, v27.16b, v12.16b, #8
        add v30.2d, v18.2d, v22.2d
        add v31.2d, v19.2d, v23.2d
        add v0.2d, v20.2d, v24.2d
        add v1.2d, v21.2d, v25.2d
        sub v2.2d, v30.2d, v28.2d
        add v3.2d, v31.2d, v29.2d
        add x1, x27, #2000
        stp q2, q3, [x1, #368]
        stp q0, q1, [x1, #400]
        add v8.2d, v2.2d, v2.2d
        add v9.2d, v3.2d, v3.2d
        add v10.2d, v0.2d, v0.2d
        add v11.2d, v1.2d, v1.2d
        sub v14.2d, v8.2d, v4.2d
        sub v15.2d, v9.2d, v5.2d
        sub v16.2d, v10.2d, v6.2d
        sub v17.2d, v11.2d, v7.2d
        stp q14, q15, [x27, #-896]
        stp q16, q17, [x27, #-864]
        sub x2, x27, #2000
        ldp q26, q27, [x2, #400]
        ldp q18, q22, [x2, #432]
        sub v19.2d, v26.2d, v4.2d
        sub v23.2d, v27.2d, v5.2d
        sub v20.2d, v18.2d, v6.2d
        sub v24.2d, v22.2d, v7.2d
        sshr v21.2d, v19.2d, #48
        sshr v25.2d, v23.2d, #48
        sshr v30.2d, v20.2d, #48
        sshr v28.2d, v24.2d, #48
        and v31.16b, v19.16b, v13.16b
        and v29.16b, v23.16b, v13.16b
        and v2.16b, v20.16b, v13.16b
        and v3.16b, v24.16b, v13.16b
        ext v0.16b, v28.16b, v21.16b, #8
        ext v1.16b, v21.16b, v25.16b, #8
        ext v8.16b, v25.16b, v30.16b, #8
        ext v9.16b, v30.16b, v28.16b, #8
        shl v10.2d, v28.2d, #32
        add v11.2d, v28.2d, v10.2d
        ext v14.16b, v10.16b, v12.16b, #8
        ext v15.16b, v11.16b, v12.16b, #8
        add v16.2d, v31.2d, v0.2d
        add v17.2d, v29.2d, v1.2d
        add v26.2d, v2.2d, v8.2d
        add v27.2d, v3.2d, v9.2d
        sub v18.2d, v16.2d, v14.2d
        add v22.2d, v17.2d, v15.2d
        stp q18, q22, [x1, #752]
        stp q26, q27, [x1, #784]
        add v19.2d, v18.2d, v18.2d
        add v23.2d, v22.2d, v22.2d
        add v20.2d, v26.2d, v26.2d
        add v24.2d, v27.2d, v27.2d
        sub v21.2d, v19.2d, v4.2d
        sub v25.2d, v23.2d, v5.2d
        sub v30.2d, v20.2d, v6.2d
        sub v28.2d, v24.2d, v7.2d
        stp q21, q25, [x27, #-448]
        stp q30, q28, [x27, #-416]
        ldp q10, q11, [x2, #784]
        ldp q31, q0, [x2, #816]
        ldp q29, q1, [x27, #-704]
        ldp q2, q8, [x27, #-672]
        sub v3.2d, v10.2d, v29.2d
        sub v9.2d, v11.2d, v1.2d
        sub v16.2d, v31.2d, v2.2d
        sub v14.2d, v0.2d, v8.2d
        sshr v17.2d, v3.2d, #48
        sshr v15.2d, v9.2d, #48
        sshr v18.2d, v16.2d, #48
        sshr v22.2d, v14.2d, #48
        and v26.16b, v3.16b, v13.16b
        and v27.16b, v9.16b, v13.16b
        and v19.16b, v16.16b, v13.16b
        and v4.16b, v14.16b, v13.16b
        ext v23.16b, v22.16b, v17.16b, #8
        ext v5.16b, v17.16b, v15.16b, #8
        ext v20.16b, v15.16b, v18.16b, #8
        ext v6.16b, v18.16b, v22.16b, #8
        shl v24.2d, v22.2d, #32
        add v7.2d, v22.2d, v24.2d
        ext v21.16b, v24.16b, v12.16b, #8
        ext v25.16b, v7.16b, v12.16b, #8
        add v30.2d, v26.2d, v23.2d
        add v28.2d, v27.2d, v5.2d
        add v10.2d, v19.2d, v20.2d
        add v11.2d, v4.2d, v6.2d
        sub v31.2d, v30.2d, v21.2d
        add v0.2d, v28.2d, v25.2d
        stp q31, q0, [x1, #624]
        stp q10, q11, [x1, #656]
        add v3.2d, v31.2d, v31.2d
        add v9.2d, v0.2d, v0.2d
        add v16.2d, v10.2d, v10.2d
        add v14.2d, v11.2d, v11.2d
        sub v13.2d, v3.2d, v29.2d
        sub v17.2d, v9.2d, v1.2d
        sub v15.2d, v16.2d, v2.2d
        sub v18.2d, v14.2d, v8.2d
        stp q13, q17, [x27, #-384]
        stp q15, q18, [x27, #-352]
        sub x0, x27, #2816
        sub x1, x27, #2816
        sub x8, x27, #1216
        sub x2, x27, #2368
        sub x3, x27, #1280
        sub x9, x27, #1600
        sub x4, x27, #2880
        sub x5, x27, #2880
        sub x10, x27, #3520
        sub x6, x27, #1984
        sub x7, x27, #1984
        sub x11, x27, #3200
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #2000
        ldp q0, q1, [x0, #784]
        ldp q2, q3, [x0, #816]
        ldp q4, q5, [x27, #-704]
        ldp q6, q7, [x27, #-672]
        sub v8.2d, v0.2d, v4.2d
        sub v9.2d, v1.2d, v5.2d
        sub v10.2d, v2.2d, v6.2d
        sub v11.2d, v3.2d, v7.2d
        movi v12.2d, #0
        movi v13.2d, #0x0000ffffffffffff
        sshr v14.2d, v8.2d, #48
        sshr v15.2d, v9.2d, #48
        sshr v16.2d, v10.2d, #48
        sshr v17.2d, v11.2d, #48
        and v18.16b, v8.16b, v13.16b
        and v19.16b, v9.16b, v13.16b
        and v20.16b, v10.16b, v13.16b
        and v21.16b, v11.16b, v13.16b
        ext v22.16b, v17.16b, v14.16b, #8
        ext v23.16b, v14.16b, v15.16b, #8
        ext v24.16b, v15.16b, v16.16b, #8
        ext v25.16b, v16.16b, v17.16b, #8
        shl v26.2d, v17.2d, #32
        add v27.2d, v17.2d, v26.2d
        ext v28.16b, v26.16b, v12.16b, #8
        ext v29.16b, v27.16b, v12.16b, #8
        add v30.2d, v18.2d, v22.2d
        add v31.2d, v19.2d, v23.2d
        add v0.2d, v20.2d, v24.2d
        add v1.2d, v21.2d, v25.2d
        sub v2.2d, v30.2d, v28.2d
        add v3.2d, v31.2d, v29.2d
        add x1, x27, #2000
        stp q2, q3, [x1, #496]
        stp q0, q1, [x1, #528]
        add v8.2d, v2.2d, v2.2d
        add v9.2d, v3.2d, v3.2d
        add v10.2d, v0.2d, v0.2d
        add v11.2d, v1.2d, v1.2d
        sub v14.2d, v8.2d, v4.2d
        sub v15.2d, v9.2d, v5.2d
        sub v16.2d, v10.2d, v6.2d
        sub v17.2d, v11.2d, v7.2d
        stp q14, q15, [x0, #720]
        stp q16, q17, [x0, #752]
        sub x2, x27, #4000
        ldp q26, q27, [x2, #480]
        ldp q18, q22, [x2, #512]
        ldp q19, q23, [x0, #400]
        ldp q20, q24, [x0, #432]
        sub v21.2d, v26.2d, v19.2d
        sub v25.2d, v27.2d, v23.2d
        sub v30.2d, v18.2d, v20.2d
        sub v28.2d, v22.2d, v24.2d
        sshr v31.2d, v21.2d, #48
        sshr v29.2d, v25.2d, #48
        sshr v2.2d, v30.2d, #48
        sshr v3.2d, v28.2d, #48
        and v0.16b, v21.16b, v13.16b
        and v1.16b, v25.16b, v13.16b
        and v8.16b, v30.16b, v13.16b
        and v4.16b, v28.16b, v13.16b
        ext v9.16b, v3.16b, v31.16b, #8
        ext v5.16b, v31.16b, v29.16b, #8
        ext v10.16b, v29.16b, v2.16b, #8
        ext v6.16b, v2.16b, v3.16b, #8
        shl v11.2d, v3.2d, #32
        add v7.2d, v3.2d, v11.2d
        ext v14.16b, v11.16b, v12.16b, #8
        ext v15.16b, v7.16b, v12.16b, #8
        add v16.2d, v0.2d, v9.2d
        add v17.2d, v1.2d, v5.2d
        add v26.2d, v8.2d, v10.2d
        add v27.2d, v4.2d, v6.2d
        sub v18.2d, v16.2d, v14.2d
        add v22.2d, v17.2d, v15.2d
        add x3, x27, #4000
        stp q18, q22, [x3, #-736]
        stp q26, q27, [x3, #-704]
        add v21.2d, v18.2d, v18.2d
        add v25.2d, v22.2d, v22.2d
        add v30.2d, v26.2d, v26.2d
        add v28.2d, v27.2d, v27.2d
        sub v31.2d, v21.2d, v19.2d
        sub v29.2d, v25.2d, v23.2d
        sub v2.2d, v30.2d, v20.2d
        sub v3.2d, v28.2d, v24.2d
        stp q31, q29, [x27, #-320]
        stp q2, q3, [x27, #-288]
        ldp q11, q7, [x2, #800]
        ldp q0, q9, [x2, #832]
        sub v1.2d, v11.2d, v19.2d
        sub v5.2d, v7.2d, v23.2d
        sub v8.2d, v0.2d, v20.2d
        sub v10.2d, v9.2d, v24.2d
        sshr v4.2d, v1.2d, #48
        sshr v6.2d, v5.2d, #48
        sshr v16.2d, v8.2d, #48
        sshr v14.2d, v10.2d, #48
        and v17.16b, v1.16b, v13.16b
        and v15.16b, v5.16b, v13.16b
        and v18.16b, v8.16b, v13.16b
        and v22.16b, v10.16b, v13.16b
        ext v26.16b, v14.16b, v4.16b, #8
        ext v27.16b, v4.16b, v6.16b, #8
        ext v21.16b, v6.16b, v16.16b, #8
        ext v25.16b, v16.16b, v14.16b, #8
        shl v30.2d, v14.2d, #32
        add v28.2d, v14.2d, v30.2d
        ext v31.16b, v30.16b, v12.16b, #8
        ext v29.16b, v28.16b, v12.16b, #8
        add v2.2d, v17.2d, v26.2d
        add v3.2d, v15.2d, v27.2d
        add v11.2d, v18.2d, v21.2d
        add v7.2d, v22.2d, v25.2d
        sub v0.2d, v2.2d, v31.2d
        add v9.2d, v3.2d, v29.2d
        stp q0, q9, [x1, #880]
        stp q11, q7, [x1, #912]
        add v1.2d, v0.2d, v0.2d
        add v5.2d, v9.2d, v9.2d
        add v8.2d, v11.2d, v11.2d
        add v10.2d, v7.2d, v7.2d
        sub v13.2d, v1.2d, v19.2d
        sub v4.2d, v5.2d, v23.2d
        sub v6.2d, v8.2d, v20.2d
        sub v16.2d, v10.2d, v24.2d
        stp q13, q4, [x27, #-256]
        stp q6, q16, [x27, #-224]
        sub x0, x27, #2368
        sub x1, x27, #1152
        sub x8, x27, #3200
        sub x2, x27, #2304
        sub x3, x27, #2304
        sub x9, x27, #1600
        sub x4, x27, #1920
        sub x5, x27, #1920
        sub x10, x27, #3520
        sub x6, x27, #1472
        sub x7, x27, #1664
        sub x11, x27, #704
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #2000
        ldp q0, q1, [x0, #400]
        ldp q2, q3, [x0, #432]
        sub x1, x27, #4000
        ldp q4, q5, [x1, #800]
        ldp q6, q7, [x1, #832]
        sub v8.2d, v0.2d, v4.2d
        sub v9.2d, v1.2d, v5.2d
        sub v10.2d, v2.2d, v6.2d
        sub v11.2d, v3.2d, v7.2d
        movi v12.2d, #0
        movi v13.2d, #0x0000ffffffffffff
        sshr v14.2d, v8.2d, #48
        sshr v15.2d, v9.2d, #48
        sshr v16.2d, v10.2d, #48
        sshr v17.2d, v11.2d, #48
        and v18.16b, v8.16b, v13.16b
        and v19.16b, v9.16b, v13.16b
        and v20.16b, v10.16b, v13.16b
        and v21.16b, v11.16b, v13.16b
        ext v22.16b, v17.16b, v14.16b, #8
        ext v23.16b, v14.16b, v15.16b, #8
        ext v24.16b, v15.16b, v16.16b, #8
        ext v25.16b, v16.16b, v17.16b, #8
        shl v26.2d, v17.2d, #32
        add v27.2d, v17.2d, v26.2d
        ext v28.16b, v26.16b, v12.16b, #8
        ext v29.16b, v27.16b, v12.16b, #8
        add v30.2d, v18.2d, v22.2d
        add v31.2d, v19.2d, v23.2d
        add v0.2d, v20.2d, v24.2d
        add v1.2d, v21.2d, v25.2d
        sub v2.2d, v30.2d, v28.2d
        add v3.2d, v31.2d, v29.2d
        add x2, x27, #4000
        stp q2, q3, [x2, #-992]
        stp q0, q1, [x2, #-960]
        add v8.2d, v2.2d, v2.2d
        add v9.2d, v3.2d, v3.2d
        add v10.2d, v0.2d, v0.2d
        add v11.2d, v1.2d, v1.2d
        sub v14.2d, v8.2d, v4.2d
        sub v15.2d, v9.2d, v5.2d
        sub v16.2d, v10.2d, v6.2d
        sub v17.2d, v11.2d, v7.2d
        stp q14, q15, [x0, #336]
        stp q16, q17, [x0, #368]
        ldp q26, q27, [x1, #480]
        ldp q18, q22, [x1, #512]
        sub v19.2d, v26.2d, v4.2d
        sub v23.2d, v27.2d, v5.2d
        sub v20.2d, v18.2d, v6.2d
        sub v24.2d, v22.2d, v7.2d
        sshr v21.2d, v19.2d, #48
        sshr v25.2d, v23.2d, #48
        sshr v30.2d, v20.2d, #48
        sshr v28.2d, v24.2d, #48
        and v31.16b, v19.16b, v13.16b
        and v29.16b, v23.16b, v13.16b
        and v2.16b, v20.16b, v13.16b
        and v3.16b, v24.16b, v13.16b
        ext v0.16b, v28.16b, v21.16b, #8
        ext v1.16b, v21.16b, v25.16b, #8
        ext v8.16b, v25.16b, v30.16b, #8
        ext v9.16b, v30.16b, v28.16b, #8
        shl v10.2d, v28.2d, #32
        add v11.2d, v28.2d, v10.2d
        ext v14.16b, v10.16b, v12.16b, #8
        ext v15.16b, v11.16b, v12.16b, #8
        add v16.2d, v31.2d, v0.2d
        add v17.2d, v29.2d, v1.2d
        add v26.2d, v2.2d, v8.2d
        add v27.2d, v3.2d, v9.2d
        sub v18.2d, v16.2d, v14.2d
        add v22.2d, v17.2d, v15.2d
        stp q18, q22, [x2, #-864]
        stp q26, q27, [x2, #-832]
        add v19.2d, v18.2d, v18.2d
        add v23.2d, v22.2d, v22.2d
        add v20.2d, v26.2d, v26.2d
        add v24.2d, v27.2d, v27.2d
        sub v13.2d, v19.2d, v4.2d
        sub v21.2d, v23.2d, v5.2d
        sub v25.2d, v20.2d, v6.2d
        sub v30.2d, v24.2d, v7.2d
        stp q13, q21, [x0, #528]
        stp q25, q30, [x0, #560]
        sub x0, x27, #768
        sub x1, x27, #1856
        sub x8, x27, #3520
        sub x2, x27, #960
        sub x3, x27, #3648
        sub x9, x27, #3200
        sub x4, x27, #3584
        sub x5, x27, #2496
        sub x10, x27, #1600
        sub x6, x27, #960
        sub x7, x27, #4032
        sub x11, x27, #1152
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #4000
        ldp q0, q1, [x0, #480]
        ldp q2, q3, [x0, #512]
        ldp q4, q5, [x0, #800]
        ldp q6, q7, [x0, #832]
        add v8.2d, v0.2d, v4.2d
        add v9.2d, v1.2d, v5.2d
        add v10.2d, v2.2d, v6.2d
        add v11.2d, v3.2d, v7.2d
        movi v12.2d, #0
        movi v13.2d, #0x0000ffffffffffff
        sshr v14.2d, v8.2d, #48
        sshr v15.2d, v9.2d, #48
        sshr v16.2d, v10.2d, #48
        sshr v17.2d, v11.2d, #48
        and v18.16b, v8.16b, v13.16b
        and v19.16b, v9.16b, v13.16b
        and v20.16b, v10.16b, v13.16b
        and v21.16b, v11.16b, v13.16b
        ext v22.16b, v17.16b, v14.16b, #8
        ext v23.16b, v14.16b, v15.16b, #8
        ext v24.16b, v15.16b, v16.16b, #8
        ext v25.16b, v16.16b, v17.16b, #8
        shl v26.2d, v17.2d, #32
        add v27.2d, v17.2d, v26.2d
        ext v28.16b, v26.16b, v12.16b, #8
        ext v29.16b, v27.16b, v12.16b, #8
        add v30.2d, v18.2d, v22.2d
        add v31.2d, v19.2d, v23.2d
        add v0.2d, v20.2d, v24.2d
        add v4.2d, v21.2d, v25.2d
        sub v1.2d, v30.2d, v28.2d
        add v5.2d, v31.2d, v29.2d
        add x1, x27, #4000
        stp q1, q5, [x1, #-544]
        stp q0, q4, [x1, #-512]
        sub x2, x27, #2000
        ldp q2, q6, [x2, #400]
        ldp q3, q7, [x2, #432]
        ldp q8, q9, [x2, #848]
        ldp q10, q11, [x2, #880]
        add v14.2d, v2.2d, v8.2d
        add v15.2d, v6.2d, v9.2d
        add v16.2d, v3.2d, v10.2d
        add v17.2d, v7.2d, v11.2d
        sub v26.2d, v12.2d, v14.2d
        sub v27.2d, v12.2d, v15.2d
        sub v18.2d, v12.2d, v16.2d
        sub v22.2d, v12.2d, v17.2d
        sshr v19.2d, v26.2d, #48
        sshr v23.2d, v27.2d, #48
        sshr v20.2d, v18.2d, #48
        sshr v24.2d, v22.2d, #48
        and v21.16b, v26.16b, v13.16b
        and v25.16b, v27.16b, v13.16b
        and v30.16b, v18.16b, v13.16b
        and v28.16b, v22.16b, v13.16b
        ext v31.16b, v24.16b, v19.16b, #8
        ext v29.16b, v19.16b, v23.16b, #8
        ext v1.16b, v23.16b, v20.16b, #8
        ext v5.16b, v20.16b, v24.16b, #8
        shl v0.2d, v24.2d, #32
        add v4.2d, v24.2d, v0.2d
        ext v2.16b, v0.16b, v12.16b, #8
        ext v8.16b, v4.16b, v12.16b, #8
        add v6.2d, v21.2d, v31.2d
        add v9.2d, v25.2d, v29.2d
        add v3.2d, v30.2d, v1.2d
        add v10.2d, v28.2d, v5.2d
        sub v7.2d, v6.2d, v2.2d
        add v11.2d, v9.2d, v8.2d
        stp q7, q11, [x1, #-160]
        stp q3, q10, [x1, #-128]
        sub x0, x27, #3776
        sub x1, x27, #2432
        sub x8, x27, #1152
        sub x2, x27, #960
        sub x3, x27, #3008
        sub x9, x27, #1600
        sub x4, x27, #3264
        sub x5, x27, #1536
        sub x10, x27, #3200
        sub x6, x27, #960
        sub x7, x27, #1792
        sub x11, x27, #3520
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #2000
        ldp q0, q1, [x0, #848]
        ldp q2, q3, [x0, #880]
        ldp q4, q5, [x0, #400]
        ldp q6, q7, [x0, #432]
        add v8.2d, v0.2d, v4.2d
        add v9.2d, v1.2d, v5.2d
        add v10.2d, v2.2d, v6.2d
        add v11.2d, v3.2d, v7.2d
        movi v12.2d, #0
        movi v13.2d, #0x0000ffffffffffff
        sshr v14.2d, v8.2d, #48
        sshr v15.2d, v9.2d, #48
        sshr v16.2d, v10.2d, #48
        sshr v17.2d, v11.2d, #48
        and v18.16b, v8.16b, v13.16b
        and v19.16b, v9.16b, v13.16b
        and v20.16b, v10.16b, v13.16b
        and v21.16b, v11.16b, v13.16b
        ext v22.16b, v17.16b, v14.16b, #8
        ext v23.16b, v14.16b, v15.16b, #8
        ext v24.16b, v15.16b, v16.16b, #8
        ext v25.16b, v16.16b, v17.16b, #8
        shl v26.2d, v17.2d, #32
        add v27.2d, v17.2d, v26.2d
        ext v28.16b, v26.16b, v12.16b, #8
        ext v29.16b, v27.16b, v12.16b, #8
        add v30.2d, v18.2d, v22.2d
        add v31.2d, v19.2d, v23.2d
        add v0.2d, v20.2d, v24.2d
        add v4.2d, v21.2d, v25.2d
        sub v1.2d, v30.2d, v28.2d
        add v5.2d, v31.2d, v29.2d
        add x1, x27, #4000
        stp q1, q5, [x1, #-288]
        stp q0, q4, [x1, #-256]
        sub x2, x27, #4000
        ldp q2, q6, [x2, #800]
        ldp q3, q7, [x2, #832]
        ldp q8, q9, [x2, #480]
        ldp q10, q11, [x2, #512]
        add v14.2d, v2.2d, v8.2d
        add v15.2d, v6.2d, v9.2d
        add v16.2d, v3.2d, v10.2d
        add v17.2d, v7.2d, v11.2d
        sub v26.2d, v12.2d, v14.2d
        sub v27.2d, v12.2d, v15.2d
        sub v18.2d, v12.2d, v16.2d
        sub v22.2d, v12.2d, v17.2d
        sshr v19.2d, v26.2d, #48
        sshr v23.2d, v27.2d, #48
        sshr v20.2d, v18.2d, #48
        sshr v24.2d, v22.2d, #48
        and v21.16b, v26.16b, v13.16b
        and v25.16b, v27.16b, v13.16b
        and v30.16b, v18.16b, v13.16b
        and v28.16b, v22.16b, v13.16b
        ext v31.16b, v24.16b, v19.16b, #8
        ext v29.16b, v19.16b, v23.16b, #8
        ext v1.16b, v23.16b, v20.16b, #8
        ext v5.16b, v20.16b, v24.16b, #8
        shl v0.2d, v24.2d, #32
        add v4.2d, v24.2d, v0.2d
        ext v2.16b, v0.16b, v12.16b, #8
        ext v8.16b, v4.16b, v12.16b, #8
        add v6.2d, v21.2d, v31.2d
        add v9.2d, v25.2d, v29.2d
        add v3.2d, v30.2d, v1.2d
        add v10.2d, v28.2d, v5.2d
        sub v7.2d, v6.2d, v2.2d
        add v11.2d, v9.2d, v8.2d
        stp q7, q11, [x1, #-416]
        stp q3, q10, [x1, #-384]
        sub x0, x27, #2176
        sub x1, x27, #576
        sub x8, x27, #3520
        sub x2, x27, #960
        sub x3, x27, #1088
        sub x9, x27, #3200
        sub x4, x27, #2048
        sub x5, x27, #512
        sub x10, x27, #1600
        sub x6, x27, #960
        sub x7, x27, #2112
        sub x11, x27, #1152
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #4000
        ldp q0, q1, [x0, #480]
        ldp q2, q3, [x0, #512]
        ldp q4, q5, [x0, #800]
        ldp q6, q7, [x0, #832]
        add v8.2d, v0.2d, v4.2d
        add v9.2d, v1.2d, v5.2d
        add v10.2d, v2.2d, v6.2d
        add v11.2d, v3.2d, v7.2d
        sub x1, x27, #2000
        ldp q12, q13, [x1, #400]
        ldp q14, q15, [x1, #432]
        ldp q16, q17, [x1, #848]
        ldp q18, q19, [x1, #880]
        add v20.2d, v12.2d, v16.2d
        add v21.2d, v13.2d, v17.2d
        add v22.2d, v14.2d, v18.2d
        add v23.2d, v15.2d, v19.2d
        movi v24.2d, #0
        movi v25.2d, #0x0000ffffffffffff
        sshr v26.2d, v20.2d, #48
        sshr v27.2d, v21.2d, #48
        sshr v28.2d, v22.2d, #48
        sshr v29.2d, v23.2d, #48
        and v30.16b, v20.16b, v25.16b
        and v31.16b, v21.16b, v25.16b
        and v0.16b, v22.16b, v25.16b
        and v4.16b, v23.16b, v25.16b
        ext v1.16b, v29.16b, v26.16b, #8
        ext v5.16b, v26.16b, v27.16b, #8
        ext v2.16b, v27.16b, v28.16b, #8
        ext v6.16b, v28.16b, v29.16b, #8
        shl v3.2d, v29.2d, #32
        add v7.2d, v29.2d, v3.2d
        ext v12.16b, v3.16b, v24.16b, #8
        ext v16.16b, v7.16b, v24.16b, #8
        add v13.2d, v30.2d, v1.2d
        add v17.2d, v31.2d, v5.2d
        add v14.2d, v0.2d, v2.2d
        add v18.2d, v4.2d, v6.2d
        sub v15.2d, v13.2d, v12.2d
        add v19.2d, v17.2d, v16.2d
        add x2, x27, #2000
        stp q15, q19, [x2, #-80]
        stp q14, q18, [x2, #-48]
        sub v20.2d, v24.2d, v8.2d
        sub v21.2d, v24.2d, v9.2d
        sub v22.2d, v24.2d, v10.2d
        sub v23.2d, v24.2d, v11.2d
        sshr v26.2d, v20.2d, #48
        sshr v27.2d, v21.2d, #48
        sshr v28.2d, v22.2d, #48
        sshr v29.2d, v23.2d, #48
        and v3.16b, v20.16b, v25.16b
        and v7.16b, v21.16b, v25.16b
        and v30.16b, v22.16b, v25.16b
        and v1.16b, v23.16b, v25.16b
        ext v31.16b, v29.16b, v26.16b, #8
        ext v5.16b, v26.16b, v27.16b, #8
        ext v0.16b, v27.16b, v28.16b, #8
        ext v2.16b, v28.16b, v29.16b, #8
        shl v4.2d, v29.2d, #32
        add v6.2d, v29.2d, v4.2d
        ext v13.16b, v4.16b, v24.16b, #8
        ext v12.16b, v6.16b, v24.16b, #8
        add v17.2d, v3.2d, v31.2d
        add v16.2d, v7.2d, v5.2d
        add v15.2d, v30.2d, v0.2d
        add v19.2d, v1.2d, v2.2d
        sub v14.2d, v17.2d, v13.2d
        add v18.2d, v16.2d, v12.2d
        stp q14, q18, [x2, #304]
        stp q15, q19, [x2, #336]
        sub x0, x27, #2752
        sub x1, x27, #1024
        sub x8, x27, #1152
        sub x2, x27, #960
        sub x3, x27, #3136
        sub x9, x27, #1600
        sub x4, x27, #2688
        sub x5, x27, #1408
        sub x10, x27, #3200
        sub x6, x27, #960
        sub x7, x27, #2240
        sub x11, x27, #3520
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #2000
        ldp q0, q1, [x0, #848]
        ldp q2, q3, [x0, #880]
        ldp q4, q5, [x0, #400]
        ldp q6, q7, [x0, #432]
        add v8.2d, v0.2d, v4.2d
        add v9.2d, v1.2d, v5.2d
        add v10.2d, v2.2d, v6.2d
        add v11.2d, v3.2d, v7.2d
        sub x1, x27, #4000
        ldp q12, q13, [x1, #800]
        ldp q14, q15, [x1, #832]
        ldp q16, q17, [x1, #480]
        ldp q18, q19, [x1, #512]
        add v20.2d, v12.2d, v16.2d
        add v21.2d, v13.2d, v17.2d
        add v22.2d, v14.2d, v18.2d
        add v23.2d, v15.2d, v19.2d
        movi v24.2d, #0
        movi v25.2d, #0x0000ffffffffffff
        sshr v26.2d, v20.2d, #48
        sshr v27.2d, v21.2d, #48
        sshr v28.2d, v22.2d, #48
        sshr v29.2d, v23.2d, #48
        and v30.16b, v20.16b, v25.16b
        and v31.16b, v21.16b, v25.16b
        and v0.16b, v22.16b, v25.16b
        and v4.16b, v23.16b, v25.16b
        ext v1.16b, v29.16b, v26.16b, #8
        ext v5.16b, v26.16b, v27.16b, #8
        ext v2.16b, v27.16b, v28.16b, #8
        ext v6.16b, v28.16b, v29.16b, #8
        shl v3.2d, v29.2d, #32
        add v7.2d, v29.2d, v3.2d
        ext v12.16b, v3.16b, v24.16b, #8
        ext v16.16b, v7.16b, v24.16b, #8
        add v13.2d, v30.2d, v1.2d
        add v17.2d, v31.2d, v5.2d
        add v14.2d, v0.2d, v2.2d
        add v18.2d, v4.2d, v6.2d
        sub v15.2d, v13.2d, v12.2d
        add v19.2d, v17.2d, v16.2d
        add x2, x27, #2000
        stp q15, q19, [x2, #176]
        stp q14, q18, [x2, #208]
        sub v20.2d, v24.2d, v8.2d
        sub v21.2d, v24.2d, v9.2d
        sub v22.2d, v24.2d, v10.2d
        sub v23.2d, v24.2d, v11.2d
        sshr v26.2d, v20.2d, #48
        sshr v27.2d, v21.2d, #48
        sshr v28.2d, v22.2d, #48
        sshr v29.2d, v23.2d, #48
        and v3.16b, v20.16b, v25.16b
        and v7.16b, v21.16b, v25.16b
        and v30.16b, v22.16b, v25.16b
        and v1.16b, v23.16b, v25.16b
        ext v31.16b, v29.16b, v26.16b, #8
        ext v5.16b, v26.16b, v27.16b, #8
        ext v0.16b, v27.16b, v28.16b, #8
        ext v2.16b, v28.16b, v29.16b, #8
        shl v4.2d, v29.2d, #32
        add v6.2d, v29.2d, v4.2d
        ext v13.16b, v4.16b, v24.16b, #8
        ext v12.16b, v6.16b, v24.16b, #8
        add v17.2d, v3.2d, v31.2d
        add v16.2d, v7.2d, v5.2d
        add v15.2d, v30.2d, v0.2d
        add v19.2d, v1.2d, v2.2d
        sub v14.2d, v17.2d, v13.2d
        add v18.2d, v16.2d, v12.2d
        stp q14, q18, [x2, #48]
        stp q15, q19, [x2, #80]
        sub x0, x27, #2560
        sub x1, x27, #896
        sub x8, x27, #3520
        sub x2, x27, #960
        sub x3, x27, #3072
        sub x9, x27, #3200
        sub x4, x27, #3328
        sub x5, x27, #448
        sub x10, x27, #1600
        sub x6, x27, #960
        sub x7, x27, #1728
        sub x11, x27, #1152
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #4000
        ldp q0, q1, [x0, #480]
        ldp q2, q3, [x0, #512]
        ldp q4, q5, [x0, #800]
        ldp q6, q7, [x0, #832]
        add v8.2d, v0.2d, v4.2d
        add v9.2d, v1.2d, v5.2d
        add v10.2d, v2.2d, v6.2d
        add v11.2d, v3.2d, v7.2d
        movi v12.2d, #0
        movi v13.2d, #0x0000ffffffffffff
        sshr v14.2d, v8.2d, #48
        sshr v15.2d, v9.2d, #48
        sshr v16.2d, v10.2d, #48
        sshr v17.2d, v11.2d, #48
        and v18.16b, v8.16b, v13.16b
        and v19.16b, v9.16b, v13.16b
        and v20.16b, v10.16b, v13.16b
        and v21.16b, v11.16b, v13.16b
        ext v22.16b, v17.16b, v14.16b, #8
        ext v23.16b, v14.16b, v15.16b, #8
        ext v24.16b, v15.16b, v16.16b, #8
        ext v25.16b, v16.16b, v17.16b, #8
        shl v26.2d, v17.2d, #32
        add v27.2d, v17.2d, v26.2d
        ext v28.16b, v26.16b, v12.16b, #8
        ext v29.16b, v27.16b, v12.16b, #8
        add v30.2d, v18.2d, v22.2d
        add v31.2d, v19.2d, v23.2d
        add v0.2d, v20.2d, v24.2d
        add v4.2d, v21.2d, v25.2d
        sub v1.2d, v30.2d, v28.2d
        add v5.2d, v31.2d, v29.2d
        add x1, x27, #2000
        stp q1, q5, [x1, #432]
        stp q0, q4, [x1, #464]
        sub x2, x27, #2000
        ldp q2, q6, [x2, #400]
        ldp q3, q7, [x2, #432]
        ldp q8, q9, [x2, #848]
        ldp q10, q11, [x2, #880]
        add v14.2d, v2.2d, v8.2d
        add v15.2d, v6.2d, v9.2d
        add v16.2d, v3.2d, v10.2d
        add v17.2d, v7.2d, v11.2d
        sub v26.2d, v12.2d, v14.2d
        sub v27.2d, v12.2d, v15.2d
        sub v18.2d, v12.2d, v16.2d
        sub v22.2d, v12.2d, v17.2d
        sshr v19.2d, v26.2d, #48
        sshr v23.2d, v27.2d, #48
        sshr v20.2d, v18.2d, #48
        sshr v24.2d, v22.2d, #48
        and v21.16b, v26.16b, v13.16b
        and v25.16b, v27.16b, v13.16b
        and v30.16b, v18.16b, v13.16b
        and v28.16b, v22.16b, v13.16b
        ext v31.16b, v24.16b, v19.16b, #8
        ext v29.16b, v19.16b, v23.16b, #8
        ext v1.16b, v23.16b, v20.16b, #8
        ext v5.16b, v20.16b, v24.16b, #8
        shl v0.2d, v24.2d, #32
        add v4.2d, v24.2d, v0.2d
        ext v2.16b, v0.16b, v12.16b, #8
        ext v8.16b, v4.16b, v12.16b, #8
        add v6.2d, v21.2d, v31.2d
        add v9.2d, v25.2d, v29.2d
        add v3.2d, v30.2d, v1.2d
        add v10.2d, v28.2d, v5.2d
        sub v7.2d, v6.2d, v2.2d
        add v11.2d, v9.2d, v8.2d
        stp q7, q11, [x1, #816]
        stp q3, q10, [x1, #848]
        sub x0, x27, #3712
        sub x1, x27, #384
        sub x8, x27, #1152
        sub x2, x27, #960
        sub x3, x27, #3456
        sub x9, x27, #1600
        sub x4, x27, #2816
        sub x5, x27, #1280
        sub x10, x27, #3200
        sub x6, x27, #960
        sub x7, x27, #3840
        sub x11, x27, #3520
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #2000
        ldp q0, q1, [x0, #848]
        ldp q2, q3, [x0, #880]
        ldp q4, q5, [x0, #400]
        ldp q6, q7, [x0, #432]
        add v8.2d, v0.2d, v4.2d
        add v9.2d, v1.2d, v5.2d
        add v10.2d, v2.2d, v6.2d
        add v11.2d, v3.2d, v7.2d
        movi v12.2d, #0
        movi v13.2d, #0x0000ffffffffffff
        sshr v14.2d, v8.2d, #48
        sshr v15.2d, v9.2d, #48
        sshr v16.2d, v10.2d, #48
        sshr v17.2d, v11.2d, #48
        and v18.16b, v8.16b, v13.16b
        and v19.16b, v9.16b, v13.16b
        and v20.16b, v10.16b, v13.16b
        and v21.16b, v11.16b, v13.16b
        ext v22.16b, v17.16b, v14.16b, #8
        ext v23.16b, v14.16b, v15.16b, #8
        ext v24.16b, v15.16b, v16.16b, #8
        ext v25.16b, v16.16b, v17.16b, #8
        shl v26.2d, v17.2d, #32
        add v27.2d, v17.2d, v26.2d
        ext v28.16b, v26.16b, v12.16b, #8
        ext v29.16b, v27.16b, v12.16b, #8
        add v30.2d, v18.2d, v22.2d
        add v31.2d, v19.2d, v23.2d
        add v0.2d, v20.2d, v24.2d
        add v4.2d, v21.2d, v25.2d
        sub v1.2d, v30.2d, v28.2d
        add v5.2d, v31.2d, v29.2d
        add x1, x27, #2000
        stp q1, q5, [x1, #688]
        stp q0, q4, [x1, #720]
        sub x2, x27, #4000
        ldp q2, q6, [x2, #800]
        ldp q3, q7, [x2, #832]
        ldp q8, q9, [x2, #480]
        ldp q10, q11, [x2, #512]
        add v14.2d, v2.2d, v8.2d
        add v15.2d, v6.2d, v9.2d
        add v16.2d, v3.2d, v10.2d
        add v17.2d, v7.2d, v11.2d
        sub v26.2d, v12.2d, v14.2d
        sub v27.2d, v12.2d, v15.2d
        sub v18.2d, v12.2d, v16.2d
        sub v22.2d, v12.2d, v17.2d
        sshr v19.2d, v26.2d, #48
        sshr v23.2d, v27.2d, #48
        sshr v20.2d, v18.2d, #48
        sshr v24.2d, v22.2d, #48
        and v21.16b, v26.16b, v13.16b
        and v25.16b, v27.16b, v13.16b
        and v30.16b, v18.16b, v13.16b
        and v28.16b, v22.16b, v13.16b
        ext v31.16b, v24.16b, v19.16b, #8
        ext v29.16b, v19.16b, v23.16b, #8
        ext v1.16b, v23.16b, v20.16b, #8
        ext v5.16b, v20.16b, v24.16b, #8
        shl v0.2d, v24.2d, #32
        add v4.2d, v24.2d, v0.2d
        ext v2.16b, v0.16b, v12.16b, #8
        ext v8.16b, v4.16b, v12.16b, #8
        add v6.2d, v21.2d, v31.2d
        add v9.2d, v25.2d, v29.2d
        add v3.2d, v30.2d, v1.2d
        add v10.2d, v28.2d, v5.2d
        sub v7.2d, v6.2d, v2.2d
        add v11.2d, v9.2d, v8.2d
        stp q7, q11, [x1, #560]
        stp q3, q10, [x1, #592]
        sub x0, x27, #2880
        sub x1, x27, #320
        sub x8, x27, #3520
        sub x2, x27, #960
        sub x3, x27, #3968
        sub x9, x27, #3200
        sub x4, x27, #1984
        sub x5, x27, #256
        sub x10, x27, #1600
        sub x6, x27, #960
        sub x7, x27, #832
        sub x11, x27, #1152
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #4000
        ldp q0, q1, [x0, #480]
        ldp q2, q3, [x0, #512]
        ldp q4, q5, [x0, #800]
        ldp q6, q7, [x0, #832]
        add v8.2d, v0.2d, v4.2d
        add v9.2d, v1.2d, v5.2d
        add v10.2d, v2.2d, v6.2d
        add v11.2d, v3.2d, v7.2d
        sub x1, x27, #2000
        ldp q12, q13, [x1, #400]
        ldp q14, q15, [x1, #432]
        ldp q16, q17, [x1, #848]
        ldp q18, q19, [x1, #880]
        add v20.2d, v12.2d, v16.2d
        add v21.2d, v13.2d, v17.2d
        add v22.2d, v14.2d, v18.2d
        add v23.2d, v15.2d, v19.2d
        movi v24.2d, #0
        movi v25.2d, #0x0000ffffffffffff
        sshr v26.2d, v20.2d, #48
        sshr v27.2d, v21.2d, #48
        sshr v28.2d, v22.2d, #48
        sshr v29.2d, v23.2d, #48
        and v30.16b, v20.16b, v25.16b
        and v31.16b, v21.16b, v25.16b
        and v0.16b, v22.16b, v25.16b
        and v4.16b, v23.16b, v25.16b
        ext v1.16b, v29.16b, v26.16b, #8
        ext v5.16b, v26.16b, v27.16b, #8
        ext v2.16b, v27.16b, v28.16b, #8
        ext v6.16b, v28.16b, v29.16b, #8
        shl v3.2d, v29.2d, #32
        add v7.2d, v29.2d, v3.2d
        ext v12.16b, v3.16b, v24.16b, #8
        ext v16.16b, v7.16b, v24.16b, #8
        add v13.2d, v30.2d, v1.2d
        add v17.2d, v31.2d, v5.2d
        add v14.2d, v0.2d, v2.2d
        add v18.2d, v4.2d, v6.2d
        sub v15.2d, v13.2d, v12.2d
        add v19.2d, v17.2d, v16.2d
        add x2, x27, #2000
        stp q15, q19, [x2, #944]
        stp q14, q18, [x2, #976]
        sub v20.2d, v24.2d, v8.2d
        sub v21.2d, v24.2d, v9.2d
        sub v22.2d, v24.2d, v10.2d
        sub v23.2d, v24.2d, v11.2d
        sshr v26.2d, v20.2d, #48
        sshr v27.2d, v21.2d, #48
        sshr v28.2d, v22.2d, #48
        sshr v29.2d, v23.2d, #48
        and v3.16b, v20.16b, v25.16b
        and v7.16b, v21.16b, v25.16b
        and v30.16b, v22.16b, v25.16b
        and v1.16b, v23.16b, v25.16b
        ext v31.16b, v29.16b, v26.16b, #8
        ext v5.16b, v26.16b, v27.16b, #8
        ext v0.16b, v27.16b, v28.16b, #8
        ext v2.16b, v28.16b, v29.16b, #8
        shl v4.2d, v29.2d, #32
        add v6.2d, v29.2d, v4.2d
        ext v13.16b, v4.16b, v24.16b, #8
        ext v12.16b, v6.16b, v24.16b, #8
        add v17.2d, v3.2d, v31.2d
        add v16.2d, v7.2d, v5.2d
        add v15.2d, v30.2d, v0.2d
        add v19.2d, v1.2d, v2.2d
        sub v14.2d, v17.2d, v13.2d
        add v18.2d, v16.2d, v12.2d
        add x3, x27, #4000
        stp q14, q18, [x3, #-672]
        stp q15, q19, [x3, #-640]
        sub x0, x27, #2304
        sub x1, x27, #1664
        sub x8, x27, #1152
        sub x2, x27, #960
        sub x3, x27, #640
        sub x9, x27, #1600
        sub x4, x27, #1920
        sub x5, x27, #1472
        sub x10, x27, #3200
        sub x6, x27, #960
        sub x7, x27, #1344
        sub x11, x27, #3520
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #2000
        ldp q0, q1, [x0, #848]
        ldp q2, q3, [x0, #880]
        ldp q4, q5, [x0, #400]
        ldp q6, q7, [x0, #432]
        add v8.2d, v0.2d, v4.2d
        add v9.2d, v1.2d, v5.2d
        add v10.2d, v2.2d, v6.2d
        add v11.2d, v3.2d, v7.2d
        sub x1, x27, #4000
        ldp q12, q13, [x1, #800]
        ldp q14, q15, [x1, #832]
        ldp q16, q17, [x1, #480]
        ldp q18, q19, [x1, #512]
        add v20.2d, v12.2d, v16.2d
        add v21.2d, v13.2d, v17.2d
        add v22.2d, v14.2d, v18.2d
        add v23.2d, v15.2d, v19.2d
        movi v24.2d, #0
        movi v25.2d, #0x0000ffffffffffff
        sshr v26.2d, v20.2d, #48
        sshr v27.2d, v21.2d, #48
        sshr v28.2d, v22.2d, #48
        sshr v29.2d, v23.2d, #48
        and v30.16b, v20.16b, v25.16b
        and v31.16b, v21.16b, v25.16b
        and v0.16b, v22.16b, v25.16b
        and v4.16b, v23.16b, v25.16b
        ext v1.16b, v29.16b, v26.16b, #8
        ext v5.16b, v26.16b, v27.16b, #8
        ext v2.16b, v27.16b, v28.16b, #8
        ext v6.16b, v28.16b, v29.16b, #8
        shl v3.2d, v29.2d, #32
        add v7.2d, v29.2d, v3.2d
        ext v12.16b, v3.16b, v24.16b, #8
        ext v16.16b, v7.16b, v24.16b, #8
        add v13.2d, v30.2d, v1.2d
        add v17.2d, v31.2d, v5.2d
        add v14.2d, v0.2d, v2.2d
        add v18.2d, v4.2d, v6.2d
        sub v15.2d, v13.2d, v12.2d
        add v19.2d, v17.2d, v16.2d
        add x2, x27, #4000
        stp q15, q19, [x2, #-800]
        stp q14, q18, [x2, #-768]
        sub v20.2d, v24.2d, v8.2d
        sub v21.2d, v24.2d, v9.2d
        sub v22.2d, v24.2d, v10.2d
        sub v23.2d, v24.2d, v11.2d
        sshr v26.2d, v20.2d, #48
        sshr v27.2d, v21.2d, #48
        sshr v28.2d, v22.2d, #48
        sshr v29.2d, v23.2d, #48
        and v3.16b, v20.16b, v25.16b
        and v7.16b, v21.16b, v25.16b
        and v30.16b, v22.16b, v25.16b
        and v1.16b, v23.16b, v25.16b
        ext v31.16b, v29.16b, v26.16b, #8
        ext v5.16b, v26.16b, v27.16b, #8
        ext v0.16b, v27.16b, v28.16b, #8
        ext v2.16b, v28.16b, v29.16b, #8
        shl v4.2d, v29.2d, #32
        add v6.2d, v29.2d, v4.2d
        ext v13.16b, v4.16b, v24.16b, #8
        ext v12.16b, v6.16b, v24.16b, #8
        add v17.2d, v3.2d, v31.2d
        add v16.2d, v7.2d, v5.2d
        add v15.2d, v30.2d, v0.2d
        add v19.2d, v1.2d, v2.2d
        sub v14.2d, v17.2d, v13.2d
        add v18.2d, v16.2d, v12.2d
        stp q14, q18, [x2, #-928]
        stp q15, q19, [x2, #-896]
        sub x0, x27, #3392
        sub x1, x27, #2368
        add x8, x27, #3904
        sub x2, x27, #2624
        sub x3, x27, #2944
        add x9, x27, #3968
        sub x4, x27, #3904
        sub x5, x27, #704
        sub x10, x27, #3520
        sub x6, x27, #3392
        sub x7, x27, #2368
        add x11, x28, #768
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #4000
        ldp q0, q1, [x0, #480]
        ldp q2, q3, [x0, #512]
        shl v4.2d, v0.2d, #3
        shl v5.2d, v1.2d, #3
        shl v6.2d, v2.2d, #3
        shl v7.2d, v3.2d, #3
        movi v8.2d, #0
        movi v9.2d, #0x0000ffffffffffff
        sshr v10.2d, v4.2d, #48
        sshr v11.2d, v5.2d, #48
        sshr v12.2d, v6.2d, #48
        sshr v13.2d, v7.2d, #48
        and v14.16b, v4.16b, v9.16b
        and v15.16b, v5.16b, v9.16b
        and v16.16b, v6.16b, v9.16b
        and v17.16b, v7.16b, v9.16b
        ext v18.16b, v13.16b, v10.16b, #8
        ext v19.16b, v10.16b, v11.16b, #8
        ext v20.16b, v11.16b, v12.16b, #8
        ext v21.16b, v12.16b, v13.16b, #8
        shl v22.2d, v13.2d, #32
        add v23.2d, v13.2d, v22.2d
        ext v24.16b, v22.16b, v8.16b, #8
        ext v25.16b, v23.16b, v8.16b, #8
        add v26.2d, v14.2d, v18.2d
        add v27.2d, v15.2d, v19.2d
        add v28.2d, v16.2d, v20.2d
        add v29.2d, v17.2d, v21.2d
        sub v30.2d, v26.2d, v24.2d
        add v31.2d, v27.2d, v25.2d
        add x1, x27, #4000
        stp q30, q31, [x1, #32]
        stp q28, q29, [x1, #64]
        add x1, sp, #3, lsl #12
        add x1, x1, #2112
        add x2, sp, #3, lsl #12
        ldp q0, q1, [x2, #0]
        ldp q2, q3, [x2, #32]
        stp q0, q1, [x1, #0]
        stp q2, q3, [x1, #32]
        add x0, sp, #128
        add x1, sp, #2, lsl #12
        add x1, x1, #1920
        add x2, sp, #3, lsl #12
        add x2, x2, #2000
        ldp x4, x9, [x2, #0]
        ldp x5, x10, [x2, #16]
        ldp x6, x11, [x2, #32]
        ldp x7, x12, [x2, #48]
        ldp x8, x13, [x2, #64]
        add x14, x1, #1024
        movi v30.2d, #0
        stp q30, q30, [x0, #-64]
        stp q30, q30, [x0, #-32]
        mov x3, #39
        mov x15, #1
        dup v29.2d, x15
.balign 64
Lp384_jscalarmul_alt_lookup_loop:
        lsr x19, x8, #63
        eor x20, x19, x4, lsr #63
        eor x24, x19, x5, lsr #63
        bfi x20, x24, #1, #1
        eor x24, x19, x6, lsr #63
        bfi x20, x24, #2, #1
        eor x24, x19, x7, lsr #63
        bfi x20, x24, #3, #1
        sub x21, x19, #1
        extr x4, x4, x9, #63
        lsl x9, x9, #1
        extr x5, x5, x10, #63
        lsl x10, x10, #1
        extr x6, x6, x11, #63
        lsl x11, x11, #1
        extr x7, x7, x12, #63
        lsl x12, x12, #1
        extr x8, x8, x13, #63
        lsl x13, x13, #1
        lsr x19, x8, #63
        eor x22, x19, x4, lsr #63
        eor x24, x19, x5, lsr #63
        bfi x22, x24, #1, #1
        eor x24, x19, x6, lsr #63
        bfi x22, x24, #2, #1
        eor x24, x19, x7, lsr #63
        bfi x22, x24, #3, #1
        sub x23, x19, #1
        extr x4, x4, x9, #63
        lsl x9, x9, #1
        extr x5, x5, x10, #63
        lsl x10, x10, #1
        extr x6, x6, x11, #63
        lsl x11, x11, #1
        extr x7, x7, x12, #63
        lsl x12, x12, #1
        extr x8, x8, x13, #63
        lsl x13, x13, #1
        dup v27.2d, x20
        dup v28.2d, x22
        movi v26.2d, #0
        ldp q16, q17, [x1, #0]
        ldp q18, q19, [x1, #32]
        ldp q20, q21, [x1, #64]
        ldp q22, q23, [x1, #96]
        cmeq v24.2d, v26.2d, v27.2d
        cmeq v25.2d, v26.2d, v28.2d
        add v26.2d, v26.2d, v29.2d
        and v0.16b, v16.16b, v24.16b
        and v8.16b, v16.16b, v25.16b
        and v1.16b, v17.16b, v24.16b
        and v9.16b, v17.16b, v25.16b
        and v2.16b, v18.16b, v24.16b
        and v10.16b, v18.16b, v25.16b
        and v3.16b, v19.16b, v24.16b
        and v11.16b, v19.16b, v25.16b
        and v4.16b, v20.16b, v24.16b
        and v12.16b, v20.16b, v25.16b
        and v5.16b, v21.16b, v24.16b
        and v13.16b, v21.16b, v25.16b
        and v6.16b, v22.16b, v24.16b
        and v14.16b, v22.16b, v25.16b
        and v7.16b, v23.16b, v24.16b
        and v15.16b, v23.16b, v25.16b
        ldp q16, q17, [x1, #128]
        ldp q18, q19, [x1, #160]
        ldp q20, q21, [x1, #192]
        ldp q22, q23, [x1, #224]
        cmeq v24.2d, v26.2d, v27.2d
        cmeq v25.2d, v26.2d, v28.2d
        add v26.2d, v26.2d, v29.2d
        bit v0.16b, v16.16b, v24.16b
        bit v8.16b, v16.16b, v25.16b
        bit v1.16b, v17.16b, v24.16b
        bit v9.16b, v17.16b, v25.16b
        bit v2.16b, v18.16b, v24.16b
        bit v10.16b, v18.16b, v25.16b
        bit v3.16b, v19.16b, v24.16b
        bit v11.16b, v19.16b, v25.16b
        bit v4.16b, v20.16b, v24.16b
        bit v12.16b, v20.16b, v25.16b
        bit v5.16b, v21.16b, v24.16b
        bit v13.16b, v21.16b, v25.16b
        bit v6.16b, v22.16b, v24.16b
        bit v14.16b, v22.16b, v25.16b
        bit v7.16b, v23.16b, v24.16b
        bit v15.16b, v23.16b, v25.16b
        ldp q16, q17, [x1, #256]
        ldp q18, q19, [x1, #288]
        ldp q20, q21, [x1, #320]
        ldp q22, q23, [x1, #352]
        cmeq v24.2d, v26.2d, v27.2d
        cmeq v25.2d, v26.2d, v28.2d
        add v26.2d, v26.2d, v29.2d
        bit v0.16b, v16.16b, v24.16b
        bit v8.16b, v16.16b, v25.16b
        bit v1.16b, v17.16b, v24.16b
        bit v9.16b, v17.16b, v25.16b
        bit v2.16b, v18.16b, v24.16b
        bit v10.16b, v18.16b, v25.16b
        bit v3.16b, v19.16b, v24.16b
        bit v11.16b, v19.16b, v25.16b
        bit v4.16b, v20.16b, v24.16b
        bit v12.16b, v20.16b, v25.16b
        bit v5.16b, v21.16b, v24.16b
        bit v13.16b, v21.16b, v25.16b
        bit v6.16b, v22.16b, v24.16b
        bit v14.16b, v22.16b, v25.16b
        bit v7.16b, v23.16b, v24.16b
        bit v15.16b, v23.16b, v25.16b
        ldp q16, q17, [x1, #384]
        ldp q18, q19, [x1, #416]
        ldp q20, q21, [x1, #448]
        ldp q22, q23, [x1, #480]
        cmeq v24.2d, v26.2d, v27.2d
        cmeq v25.2d, v26.2d, v28.2d
        add v26.2d, v26.2d, v29.2d
        bit v0.16b, v16.16b, v24.16b
        bit v8.16b, v16.16b, v25.16b
        bit v1.16b, v17.16b, v24.16b
        bit v9.16b, v17.16b, v25.16b
        bit v2.16b, v18.16b, v24.16b
        bit v10.16b, v18.16b, v25.16b
        bit v3.16b, v19.16b, v24.16b
        bit v11.16b, v19.16b, v25.16b
        bit v4.16b, v20.16b, v24.16b
        bit v12.16b, v20.16b, v25.16b
        bit v5.16b, v21.16b, v24.16b
        bit v13.16b, v21.16b, v25.16b
        bit v6.16b, v22.16b, v24.16b
        bit v14.16b, v22.16b, v25.16b
        bit v7.16b, v23.16b, v24.16b
        bit v15.16b, v23.16b, v25.16b
        ldp q16, q17, [x1, #512]
        ldp q18, q19, [x1, #544]
        ldp q20, q21, [x1, #576]
        ldp q22, q23, [x1, #608]
        cmeq v24.2d, v26.2d, v27.2d
        cmeq v25.2d, v26.2d, v28.2d
        add v26.2d, v26.2d, v29.2d
        bit v0.16b, v16.16b, v24.16b
        bit v8.16b, v16.16b, v25.16b
        bit v1.16b, v17.16b, v24.16b
        bit v9.16b, v17.16b, v25.16b
        bit v2.16b, v18.16b, v24.16b
        bit v10.16b, v18.16b, v25.16b
        bit v3.16b, v19.16b, v24.16b
        bit v11.16b, v19.16b, v25.16b
        bit v4.16b, v20.16b, v24.16b
        bit v12.16b, v20.16b, v25.16b
        bit v5.16b, v21.16b, v24.16b
        bit v13.16b, v21.16b, v25.16b
        bit v6.16b, v22.16b, v24.16b
        bit v14.16b, v22.16b, v25.16b
        bit v7.16b, v23.16b, v24.16b
        bit v15.16b, v23.16b, v25.16b
        ldp q16, q17, [x1, #640]
        ldp q18, q19, [x1, #672]
        ldp q20, q21, [x1, #704]
        ldp q22, q23, [x1, #736]
        cmeq v24.2d, v26.2d, v27.2d
        cmeq v25.2d, v26.2d, v28.2d
        add v26.2d, v26.2d, v29.2d
        bit v0.16b, v16.16b, v24.16b
        bit v8.16b, v16.16b, v25.16b
        bit v1.16b, v17.16b, v24.16b
        bit v9.16b, v17.16b, v25.16b
        bit v2.16b, v18.16b, v24.16b
        bit v10.16b, v18.16b, v25.16b
        bit v3.16b, v19.16b, v24.16b
        bit v11.16b, v19.16b, v25.16b
        bit v4.16b, v20.16b, v24.16b
        bit v12.16b, v20.16b, v25.16b
        bit v5.16b, v21.16b, v24.16b
        bit v13.16b, v21.16b, v25.16b
        bit v6.16b, v22.16b, v24.16b
        bit v14.16b, v22.16b, v25.16b
        bit v7.16b, v23.16b, v24.16b
        bit v15.16b, v23.16b, v25.16b
        ldp q16, q17, [x1, #768]
        ldp q18, q19, [x1, #800]
        ldp q20, q21, [x1, #832]
        ldp q22, q23, [x1, #864]
        cmeq v24.2d, v26.2d, v27.2d
        cmeq v25.2d, v26.2d, v28.2d
        add v26.2d, v26.2d, v29.2d
        bit v0.16b, v16.16b, v24.16b
        bit v8.16b, v16.16b, v25.16b
        bit v1.16b, v17.16b, v24.16b
        bit v9.16b, v17.16b, v25.16b
        bit v2.16b, v18.16b, v24.16b
        bit v10.16b, v18.16b, v25.16b
        bit v3.16b, v19.16b, v24.16b
        bit v11.16b, v19.16b, v25.16b
        bit v4.16b, v20.16b, v24.16b
        bit v12.16b, v20.16b, v25.16b
        bit v5.16b, v21.16b, v24.16b
        bit v13.16b, v21.16b, v25.16b
        bit v6.16b, v22.16b, v24.16b
        bit v14.16b, v22.16b, v25.16b
        bit v7.16b, v23.16b, v24.16b
        bit v15.16b, v23.16b, v25.16b
        ldp q16, q17, [x1, #896]
        ldp q18, q19, [x1, #928]
        ldp q20, q21, [x1, #960]
        ldp q22, q23, [x1, #992]
        cmeq v24.2d, v26.2d, v27.2d
        cmeq v25.2d, v26.2d, v28.2d
        add v26.2d, v26.2d, v29.2d
        bit v0.16b, v16.16b, v24.16b
        bit v8.16b, v16.16b, v25.16b
        bit v1.16b, v17.16b, v24.16b
        bit v9.16b, v17.16b, v25.16b
        bit v2.16b, v18.16b, v24.16b
        bit v10.16b, v18.16b, v25.16b
        bit v3.16b, v19.16b, v24.16b
        bit v11.16b, v19.16b, v25.16b
        bit v4.16b, v20.16b, v24.16b
        bit v12.16b, v20.16b, v25.16b
        bit v5.16b, v21.16b, v24.16b
        bit v13.16b, v21.16b, v25.16b
        bit v6.16b, v22.16b, v24.16b
        bit v14.16b, v22.16b, v25.16b
        bit v7.16b, v23.16b, v24.16b
        bit v15.16b, v23.16b, v25.16b
        ldp q16, q17, [x14, #0]
        ldp q18, q19, [x14, #32]
        ldp q20, q21, [x14, #64]
        ldp q22, q23, [x14, #96]
        cmeq v24.2d, v26.2d, v27.2d
        cmeq v25.2d, v26.2d, v28.2d
        add v26.2d, v26.2d, v29.2d
        bit v0.16b, v16.16b, v24.16b
        bit v8.16b, v16.16b, v25.16b
        bit v1.16b, v17.16b, v24.16b
        bit v9.16b, v17.16b, v25.16b
        bit v2.16b, v18.16b, v24.16b
        bit v10.16b, v18.16b, v25.16b
        bit v3.16b, v19.16b, v24.16b
        bit v11.16b, v19.16b, v25.16b
        bit v4.16b, v20.16b, v24.16b
        bit v12.16b, v20.16b, v25.16b
        bit v5.16b, v21.16b, v24.16b
        bit v13.16b, v21.16b, v25.16b
        bit v6.16b, v22.16b, v24.16b
        bit v14.16b, v22.16b, v25.16b
        bit v7.16b, v23.16b, v24.16b
        bit v15.16b, v23.16b, v25.16b
        ldp q16, q17, [x14, #128]
        ldp q18, q19, [x14, #160]
        ldp q20, q21, [x14, #192]
        ldp q22, q23, [x14, #224]
        cmeq v24.2d, v26.2d, v27.2d
        cmeq v25.2d, v26.2d, v28.2d
        add v26.2d, v26.2d, v29.2d
        bit v0.16b, v16.16b, v24.16b
        bit v8.16b, v16.16b, v25.16b
        bit v1.16b, v17.16b, v24.16b
        bit v9.16b, v17.16b, v25.16b
        bit v2.16b, v18.16b, v24.16b
        bit v10.16b, v18.16b, v25.16b
        bit v3.16b, v19.16b, v24.16b
        bit v11.16b, v19.16b, v25.16b
        bit v4.16b, v20.16b, v24.16b
        bit v12.16b, v20.16b, v25.16b
        bit v5.16b, v21.16b, v24.16b
        bit v13.16b, v21.16b, v25.16b
        bit v6.16b, v22.16b, v24.16b
        bit v14.16b, v22.16b, v25.16b
        bit v7.16b, v23.16b, v24.16b
        bit v15.16b, v23.16b, v25.16b
        ldp q16, q17, [x14, #256]
        ldp q18, q19, [x14, #288]
        ldp q20, q21, [x14, #320]
        ldp q22, q23, [x14, #352]
        cmeq v24.2d, v26.2d, v27.2d
        cmeq v25.2d, v26.2d, v28.2d
        add v26.2d, v26.2d, v29.2d
        bit v0.16b, v16.16b, v24.16b
        bit v8.16b, v16.16b, v25.16b
        bit v1.16b, v17.16b, v24.16b
        bit v9.16b, v17.16b, v25.16b
        bit v2.16b, v18.16b, v24.16b
        bit v10.16b, v18.16b, v25.16b
        bit v3.16b, v19.16b, v24.16b
        bit v11.16b, v19.16b, v25.16b
        bit v4.16b, v20.16b, v24.16b
        bit v12.16b, v20.16b, v25.16b
        bit v5.16b, v21.16b, v24.16b
        bit v13.16b, v21.16b, v25.16b
        bit v6.16b, v22.16b, v24.16b
        bit v14.16b, v22.16b, v25.16b
        bit v7.16b, v23.16b, v24.16b
        bit v15.16b, v23.16b, v25.16b
        ldp q16, q17, [x14, #384]
        ldp q18, q19, [x14, #416]
        ldp q20, q21, [x14, #448]
        ldp q22, q23, [x14, #480]
        cmeq v24.2d, v26.2d, v27.2d
        cmeq v25.2d, v26.2d, v28.2d
        add v26.2d, v26.2d, v29.2d
        bit v0.16b, v16.16b, v24.16b
        bit v8.16b, v16.16b, v25.16b
        bit v1.16b, v17.16b, v24.16b
        bit v9.16b, v17.16b, v25.16b
        bit v2.16b, v18.16b, v24.16b
        bit v10.16b, v18.16b, v25.16b
        bit v3.16b, v19.16b, v24.16b
        bit v11.16b, v19.16b, v25.16b
        bit v4.16b, v20.16b, v24.16b
        bit v12.16b, v20.16b, v25.16b
        bit v5.16b, v21.16b, v24.16b
        bit v13.16b, v21.16b, v25.16b
        bit v6.16b, v22.16b, v24.16b
        bit v14.16b, v22.16b, v25.16b
        bit v7.16b, v23.16b, v24.16b
        bit v15.16b, v23.16b, v25.16b
        ldp q16, q17, [x14, #512]
        ldp q18, q19, [x14, #544]
        ldp q20, q21, [x14, #576]
        ldp q22, q23, [x14, #608]
        cmeq v24.2d, v26.2d, v27.2d
        cmeq v25.2d, v26.2d, v28.2d
        add v26.2d, v26.2d, v29.2d
        bit v0.16b, v16.16b, v24.16b
        bit v8.16b, v16.16b, v25.16b
        bit v1.16b, v17.16b, v24.16b
        bit v9.16b, v17.16b, v25.16b
        bit v2.16b, v18.16b, v24.16b
        bit v10.16b, v18.16b, v25.16b
        bit v3.16b, v19.16b, v24.16b
        bit v11.16b, v19.16b, v25.16b
        bit v4.16b, v20.16b, v24.16b
        bit v12.16b, v20.16b, v25.16b
        bit v5.16b, v21.16b, v24.16b
        bit v13.16b, v21.16b, v25.16b
        bit v6.16b, v22.16b, v24.16b
        bit v14.16b, v22.16b, v25.16b
        bit v7.16b, v23.16b, v24.16b
        bit v15.16b, v23.16b, v25.16b
        ldp q16, q17, [x14, #640]
        ldp q18, q19, [x14, #672]
        ldp q20, q21, [x14, #704]
        ldp q22, q23, [x14, #736]
        cmeq v24.2d, v26.2d, v27.2d
        cmeq v25.2d, v26.2d, v28.2d
        add v26.2d, v26.2d, v29.2d
        bit v0.16b, v16.16b, v24.16b
        bit v8.16b, v16.16b, v25.16b
        bit v1.16b, v17.16b, v24.16b
        bit v9.16b, v17.16b, v25.16b
        bit v2.16b, v18.16b, v24.16b
        bit v10.16b, v18.16b, v25.16b
        bit v3.16b, v19.16b, v24.16b
        bit v11.16b, v19.16b, v25.16b
        bit v4.16b, v20.16b, v24.16b
        bit v12.16b, v20.16b, v25.16b
        bit v5.16b, v21.16b, v24.16b
        bit v13.16b, v21.16b, v25.16b
        bit v6.16b, v22.16b, v24.16b
        bit v14.16b, v22.16b, v25.16b
        bit v7.16b, v23.16b, v24.16b
        bit v15.16b, v23.16b, v25.16b
        ldp q16, q17, [x14, #768]
        ldp q18, q19, [x14, #800]
        ldp q20, q21, [x14, #832]
        ldp q22, q23, [x14, #864]
        cmeq v24.2d, v26.2d, v27.2d
        cmeq v25.2d, v26.2d, v28.2d
        add v26.2d, v26.2d, v29.2d
        bit v0.16b, v16.16b, v24.16b
        bit v8.16b, v16.16b, v25.16b
        bit v1.16b, v17.16b, v24.16b
        bit v9.16b, v17.16b, v25.16b
        bit v2.16b, v18.16b, v24.16b
        bit v10.16b, v18.16b, v25.16b
        bit v3.16b, v19.16b, v24.16b
        bit v11.16b, v19.16b, v25.16b
        bit v4.16b, v20.16b, v24.16b
        bit v12.16b, v20.16b, v25.16b
        bit v5.16b, v21.16b, v24.16b
        bit v13.16b, v21.16b, v25.16b
        bit v6.16b, v22.16b, v24.16b
        bit v14.16b, v22.16b, v25.16b
        bit v7.16b, v23.16b, v24.16b
        bit v15.16b, v23.16b, v25.16b
        ldp q16, q17, [x14, #896]
        ldp q18, q19, [x14, #928]
        ldp q20, q21, [x14, #960]
        ldp q22, q23, [x14, #992]
        cmeq v24.2d, v26.2d, v27.2d
        cmeq v25.2d, v26.2d, v28.2d
        bit v0.16b, v16.16b, v24.16b
        bit v8.16b, v16.16b, v25.16b
        bit v1.16b, v17.16b, v24.16b
        bit v9.16b, v17.16b, v25.16b
        bit v2.16b, v18.16b, v24.16b
        bit v10.16b, v18.16b, v25.16b
        bit v3.16b, v19.16b, v24.16b
        bit v11.16b, v19.16b, v25.16b
        bit v4.16b, v20.16b, v24.16b
        bit v12.16b, v20.16b, v25.16b
        bit v5.16b, v21.16b, v24.16b
        bit v13.16b, v21.16b, v25.16b
        bit v6.16b, v22.16b, v24.16b
        bit v14.16b, v22.16b, v25.16b
        bit v7.16b, v23.16b, v24.16b
        bit v15.16b, v23.16b, v25.16b
        dup v24.2d, x21
        dup v25.2d, x23
        eor v4.16b, v4.16b, v24.16b
        sub v4.2d, v4.2d, v24.2d
        eor v12.16b, v12.16b, v25.16b
        sub v12.2d, v12.2d, v25.2d
        eor v5.16b, v5.16b, v24.16b
        sub v5.2d, v5.2d, v24.2d
        eor v13.16b, v13.16b, v25.16b
        sub v13.2d, v13.2d, v25.2d
        eor v6.16b, v6.16b, v24.16b
        sub v6.2d, v6.2d, v24.2d
        eor v14.16b, v14.16b, v25.16b
        sub v14.2d, v14.2d, v25.2d
        eor v7.16b, v7.16b, v24.16b
        sub v7.2d, v7.2d, v24.2d
        eor v15.16b, v15.16b, v25.16b
        sub v15.2d, v15.2d, v25.2d
        stp q0, q1, [x0, #0]
        stp q2, q3, [x0, #32]
        stp q4, q5, [x0, #64]
        stp q6, q7, [x0, #96]
        stp q8, q9, [x0, #128]
        stp q10, q11, [x0, #160]
        stp q12, q13, [x0, #192]
        stp q14, q15, [x0, #224]
        add x0, x0, #256
        subs x3, x3, #1
        b.ne Lp384_jscalarmul_alt_lookup_loop
        add x28, sp, #2, lsl #12
        add x28, x28, #1920
        add x27, sp, #128
        add x3, sp, #2, lsl #12
        add x3, x3, #3968
        movi v0.2d, #0
        stp q0, q0, [x28, #0]
        stp q0, q0, [x28, #32]
        stp q0, q0, [x28, #64]
        stp q0, q0, [x28, #96]
        stp q0, q0, [x28, #128]
        stp q0, q0, [x28, #160]
        stp q0, q0, [x28, #192]
        stp q0, q0, [x28, #224]
        stp q0, q0, [x28, #256]
        stp q0, q0, [x28, #288]
        stp q0, q0, [x28, #320]
        stp q0, q0, [x28, #352]
        stp q0, q0, [x28, #384]
        stp q0, q0, [x28, #416]
        ldp q0, q1, [x3, #0]
        ldp q2, q3, [x3, #32]
        stp q0, q1, [x28, #0]
        stp q2, q3, [x28, #32]
        ldp q0, q1, [x27, #0]
        ldp q2, q3, [x27, #32]
        stp q0, q1, [x28, #384]
        stp q2, q3, [x28, #416]
        ldp q0, q1, [x3, #64]
        ldp q2, q3, [x3, #96]
        stp q0, q1, [x28, #256]
        stp q2, q3, [x28, #288]
        ldp x4, x5, [x27, #0]
        ldp x6, x7, [x28, #0]
        sub x4, x4, x6
        sub x5, x5, x7
        stp x4, x5, [x28, #64]
        ldp x4, x5, [x27, #16]
        ldp x6, x7, [x28, #16]
        sub x4, x4, x6
        sub x5, x5, x7
        stp x4, x5, [x28, #80]
        ldp x4, x5, [x27, #32]
        ldp x6, x7, [x28, #32]
        sub x4, x4, x6
        sub x5, x5, x7
        stp x4, x5, [x28, #96]
        ldp x4, x5, [x27, #48]
        ldp x6, x7, [x28, #48]
        sub x4, x4, x6
        sub x5, x5, x7
        stp x4, x5, [x28, #112]
        mov x4, #1
        str x4, [x28, #128]
        str x4, [x28, #192]
        movz x3, #0x8000, lsl #16
        movz x4, #0x8000, lsl #32
        stp x3, x4, [x28, #320]
        movz x3, #0xffff, lsl #0
        movk x3, #0x7fff, lsl #16
        movk x3, #0xffff, lsl #32
        movz x4, #0xffff, lsl #0
        movk x4, #0xffff, lsl #16
        movk x4, #0xffff, lsl #32
        stp x3, x4, [x28, #336]
        movz x3, #0xffff, lsl #0
        movk x3, #0xffff, lsl #16
        movk x3, #0xffff, lsl #32
        movz x4, #0xffff, lsl #0
        movk x4, #0xffff, lsl #16
        movk x4, #0xffff, lsl #32
        stp x3, x4, [x28, #352]
        movz x3, #0xffff, lsl #0
        movk x3, #0xffff, lsl #16
        movk x3, #0xffff, lsl #32
        movz x4, #0xffff, lsl #0
        movk x4, #0xffff, lsl #16
        movk x4, #0x7fff, lsl #32
        stp x3, x4, [x28, #368]
        mov x26, #77
.balign 64
Lp384_jscalarmul_alt_step_loop:
        ldp q16, q17, [x27, #64]
        ldp q18, q19, [x27, #96]
        ldp q20, q21, [x27, #-64]
        ldp q22, q23, [x27, #-32]
        trn1 v24.2d, v16.2d, v20.2d
        trn2 v25.2d, v16.2d, v20.2d
        trn1 v26.2d, v17.2d, v21.2d
        trn2 v27.2d, v17.2d, v21.2d
        trn1 v28.2d, v18.2d, v22.2d
        trn2 v29.2d, v18.2d, v22.2d
        trn1 v30.2d, v19.2d, v23.2d
        trn2 v31.2d, v19.2d, v23.2d
        ldp q16, q20, [x28, #192]
        ldp q17, q21, [x28, #224]
        movi v18.2d, #0xffffffffffffffff
        ushr v22.4s, v18.4s, #8
        uzp1 v19.4s, v24.4s, v28.4s
        and v23.16b, v19.16b, v22.16b
        shrn v18.2s, v24.2d, #24
        shrn2 v18.4s, v28.2d, #24
        uzp1 v19.4s, v25.4s, v29.4s
        and v24.16b, v19.16b, v22.16b
        shrn v28.2s, v25.2d, #24
        shrn2 v28.4s, v29.2d, #24
        uzp1 v19.4s, v26.4s, v30.4s
        and v25.16b, v19.16b, v22.16b
        shrn v29.2s, v26.2d, #24
        shrn2 v29.4s, v30.2d, #24
        uzp1 v19.4s, v27.4s, v31.4s
        and v26.16b, v19.16b, v22.16b
        shrn v30.2s, v27.2d, #24
        shrn2 v30.4s, v31.2d, #24
        uzp1 v19.4s, v16.4s, v20.4s
        and v0.16b, v19.16b, v22.16b
        shrn v1.2s, v16.2d, #24
        shrn2 v1.4s, v20.2d, #24
        uzp1 v27.4s, v17.4s, v21.4s
        and v2.16b, v27.16b, v22.16b
        shrn v3.2s, v17.2d, #24
        shrn2 v3.4s, v21.2d, #24
        sub v4.4s, v2.4s, v0.4s
        sub v5.4s, v3.4s, v1.4s
        ext v31.16b, v23.16b, v23.16b, #8
        sub v19.4s, v23.4s, v31.4s
        ext v16.16b, v18.16b, v18.16b, #8
        sub v20.4s, v18.4s, v16.4s
        ext v27.16b, v24.16b, v24.16b, #8
        sub v22.4s, v24.4s, v27.4s
        ext v17.16b, v28.16b, v28.16b, #8
        sub v21.4s, v28.4s, v17.4s
        ext v31.16b, v25.16b, v25.16b, #8
        sub v16.4s, v25.4s, v31.4s
        ext v27.16b, v29.16b, v29.16b, #8
        sub v17.4s, v29.4s, v27.4s
        ext v31.16b, v26.16b, v26.16b, #8
        sub v27.4s, v26.4s, v31.4s
        ext v31.16b, v30.16b, v30.16b, #8
        sub v31.4s, v30.4s, v31.4s
        smull v6.2d, v23.2s, v0.s[0]
        smull v7.2d, v23.2s, v1.s[0]
        smlal v7.2d, v18.2s, v0.s[0]
        smull v8.2d, v23.2s, v0.s[1]
        smlal v8.2d, v18.2s, v1.s[0]
        smlal v8.2d, v24.2s, v0.s[0]
        smull v9.2d, v23.2s, v1.s[1]
        smlal v9.2d, v18.2s, v0.s[1]
        smlal v9.2d, v24.2s, v1.s[0]
        smlal v9.2d, v28.2s, v0.s[0]
        smull v10.2d, v23.2s, v0.s[2]
        smlal v10.2d, v18.2s, v1.s[1]
        smlal v10.2d, v24.2s, v0.s[1]
        smlal v10.2d, v28.2s, v1.s[0]
        smlal v10.2d, v25.2s, v0.s[0]
        ldp x0, x1, [x28, #256]
        ldp x2, x3, [x28, #272]
        smull v11.2d, v23.2s, v1.s[2]
        ldp x4, x5, [x28, #288]
        ldp x6, x7, [x28, #304]
        smlal v11.2d, v18.2s, v0.s[2]
        ldp x8, x9, [x28, #320]
        ldp x10, x11, [x28, #336]
        smlal v11.2d, v24.2s, v1.s[1]
        ldp x12, x13, [x28, #352]
        ldp x14, x15, [x28, #368]
        smlal v11.2d, v28.2s, v0.s[1]
        lsl x16, x0, #12
        smlal v11.2d, v25.2s, v1.s[0]
        lsl x17, x1, #12
        lsl x19, x2, #12
        smlal v11.2d, v29.2s, v0.s[0]
        lsl x20, x3, #12
        lsl x21, x4, #12
        smull v12.2d, v23.2s, v0.s[3]
        lsl x22, x5, #12
        lsl x23, x6, #12
        smlal v12.2d, v18.2s, v1.s[2]
        lsl x24, x7, #12
        smlal v12.2d, v24.2s, v0.s[2]
        mul x25, x0, x8
        smulh x29, x16, x8
        smlal v12.2d, v28.2s, v1.s[1]
        sub x30, x25, x29, lsl #52
        mul x25, x0, x9
        smlal v12.2d, v25.2s, v0.s[1]
        str x30, [x28, #1920]
        smulh x30, x16, x9
        smlal v12.2d, v29.2s, v1.s[0]
        str x24, [x28, #1928]
        mul x24, x1, x8
        add x25, x25, x24
        smlal v12.2d, v26.2s, v0.s[0]
        smulh x24, x17, x8
        add x30, x30, x24
        smull v13.2d, v23.2s, v1.s[3]
        sub x24, x25, x30, lsl #52
        add x25, x24, x29, lsl #4
        smlal v13.2d, v18.2s, v0.s[3]
        mul x24, x0, x10
        smlal v13.2d, v24.2s, v1.s[2]
        smulh x29, x16, x10
        str x25, [x28, #1936]
        mul x25, x1, x9
        smlal v13.2d, v28.2s, v0.s[2]
        add x24, x24, x25
        smulh x25, x17, x9
        smlal v13.2d, v25.2s, v1.s[1]
        add x29, x29, x25
        smlal v13.2d, v29.2s, v0.s[1]
        mul x25, x2, x8
        add x24, x24, x25
        smlal v13.2d, v26.2s, v1.s[0]
        smulh x25, x19, x8
        add x29, x29, x25
        smlal v13.2d, v30.2s, v0.s[0]
        sub x25, x24, x29, lsl #52
        smull v14.2d, v18.2s, v1.s[3]
        add x24, x25, x30, lsl #4
        mul x25, x0, x11
        smlal v14.2d, v24.2s, v0.s[3]
        smulh x30, x16, x11
        str x24, [x28, #1944]
        mul x24, x1, x10
        smlal v14.2d, v28.2s, v1.s[2]
        add x25, x25, x24
        smulh x24, x17, x10
        smlal v14.2d, v25.2s, v0.s[2]
        add x30, x30, x24
        smlal v14.2d, v29.2s, v1.s[1]
        mul x24, x2, x9
        add x25, x25, x24
        smlal v14.2d, v26.2s, v0.s[1]
        smulh x24, x19, x9
        add x30, x30, x24
        smlal v14.2d, v30.2s, v1.s[0]
        mul x24, x3, x8
        smlal2 v14.2d, v23.4s, v2.s[0]
        add x25, x25, x24
        smulh x24, x20, x8
        smull v15.2d, v24.2s, v1.s[3]
        add x30, x30, x24
        sub x24, x25, x30, lsl #52
        smlal v15.2d, v28.2s, v0.s[3]
        add x25, x24, x29, lsl #4
        mul x24, x0, x12
        smlal v15.2d, v25.2s, v1.s[2]
        smulh x29, x16, x12
        smlal v15.2d, v29.2s, v0.s[2]
        str x25, [x28, #1952]
        mul x25, x1, x11
        add x24, x24, x25
        smlal v15.2d, v26.2s, v1.s[1]
        smulh x25, x17, x11
        add x29, x29, x25
        smlal v15.2d, v30.2s, v0.s[1]
        mul x25, x2, x10
        smlal2 v15.2d, v23.4s, v3.s[0]
        add x24, x24, x25
        smulh x25, x19, x10
        smlal2 v15.2d, v18.4s, v2.s[0]
        add x29, x29, x25
        mul x25, x3, x9
        str q31, [x28, #2560]
        smull v31.2d, v28.2s, v1.s[3]
        add x24, x24, x25
        smulh x25, x20, x9
        smlal v31.2d, v25.2s, v0.s[3]
        add x29, x29, x25
        smlal v31.2d, v29.2s, v1.s[2]
        mul x25, x4, x8
        add x24, x24, x25
        smlal v31.2d, v26.2s, v0.s[2]
        smulh x25, x21, x8
        add x29, x29, x25
        smlal v31.2d, v30.2s, v1.s[1]
        sub x25, x24, x29, lsl #52
        smlal2 v31.2d, v23.4s, v2.s[1]
        add x24, x25, x30, lsl #4
        mul x25, x0, x13
        smlal2 v31.2d, v18.4s, v3.s[0]
        smulh x30, x16, x13
        str x24, [x28, #1960]
        mul x24, x1, x12
        smlal2 v31.2d, v24.4s, v2.s[0]
        add x25, x25, x24
        str q13, [x28, #2576]
        smull v13.2d, v25.2s, v1.s[3]
        smulh x24, x17, x12
        add x30, x30, x24
        smlal v13.2d, v29.2s, v0.s[3]
        mul x24, x2, x11
        add x25, x25, x24
        smlal v13.2d, v26.2s, v1.s[2]
        smulh x24, x19, x11
        add x30, x30, x24
        smlal v13.2d, v30.2s, v0.s[2]
        mul x24, x3, x10
        smlal2 v13.2d, v23.4s, v3.s[1]
        add x25, x25, x24
        smulh x24, x20, x10
        smlal2 v13.2d, v18.4s, v2.s[1]
        add x30, x30, x24
        mul x24, x4, x9
        smlal2 v13.2d, v24.4s, v3.s[0]
        add x25, x25, x24
        smlal2 v13.2d, v28.4s, v2.s[0]
        smulh x24, x21, x9
        add x30, x30, x24
        str q27, [x28, #2592]
        smull v27.2d, v29.2s, v1.s[3]
        mul x24, x5, x8
        add x25, x25, x24
        smlal v27.2d, v26.2s, v0.s[3]
        smulh x24, x22, x8
        add x30, x30, x24
        smlal v27.2d, v30.2s, v1.s[2]
        sub x24, x25, x30, lsl #52
        smlal2 v27.2d, v23.4s, v2.s[2]
        add x25, x24, x29, lsl #4
        mul x24, x0, x14
        smlal2 v27.2d, v18.4s, v3.s[1]
        smulh x29, x16, x14
        str x25, [x28, #1968]
        mul x25, x1, x13
        smlal2 v27.2d, v24.4s, v2.s[1]
        add x24, x24, x25
        smlal2 v27.2d, v28.4s, v3.s[0]
        smulh x25, x17, x13
        add x29, x29, x25
        smlal2 v27.2d, v25.4s, v2.s[0]
        mul x25, x2, x12
        add x24, x24, x25
        str q12, [x28, #2608]
        smull v12.2d, v26.2s, v1.s[3]
        smulh x25, x19, x12
        smlal v12.2d, v30.2s, v0.s[3]
        add x29, x29, x25
        mul x25, x3, x11
        smlal2 v12.2d, v23.4s, v3.s[2]
        add x24, x24, x25
        smulh x25, x20, x11
        smlal2 v12.2d, v18.4s, v2.s[2]
        add x29, x29, x25
        mul x25, x4, x10
        smlal2 v12.2d, v24.4s, v3.s[1]
        add x24, x24, x25
        smlal2 v12.2d, v28.4s, v2.s[1]
        smulh x25, x21, x10
        add x29, x29, x25
        smlal2 v12.2d, v25.4s, v3.s[0]
        mul x25, x5, x9
        add x24, x24, x25
        smlal2 v12.2d, v29.4s, v2.s[0]
        smulh x25, x22, x9
        smull v0.2d, v30.2s, v1.s[3]
        add x29, x29, x25
        mul x25, x6, x8
        smlal2 v0.2d, v23.4s, v2.s[3]
        add x24, x24, x25
        smulh x25, x23, x8
        smlal2 v0.2d, v18.4s, v3.s[2]
        add x29, x29, x25
        sub x25, x24, x29, lsl #52
        smlal2 v0.2d, v24.4s, v2.s[2]
        add x24, x25, x30, lsl #4
        smlal2 v0.2d, v28.4s, v3.s[1]
        mul x25, x0, x15
        smulh x30, x16, x15
        smlal2 v0.2d, v25.4s, v2.s[1]
        mul x0, x1, x14
        add x16, x25, x0
        smlal2 v0.2d, v29.4s, v3.s[0]
        smulh x25, x17, x14
        smlal2 v0.2d, v26.4s, v2.s[0]
        add x0, x30, x25
        mul x30, x2, x13
        smull2 v23.2d, v23.4s, v3.s[3]
        add x25, x16, x30
        smulh x16, x19, x13
        smlal2 v23.2d, v18.4s, v2.s[3]
        add x30, x0, x16
        smlal2 v23.2d, v24.4s, v3.s[2]
        mul x0, x3, x12
        add x16, x25, x0
        smlal2 v23.2d, v28.4s, v2.s[2]
        smulh x25, x20, x12
        add x0, x30, x25
        smlal2 v23.2d, v25.4s, v3.s[1]
        mul x30, x4, x11
        add x25, x16, x30
        smlal2 v23.2d, v29.4s, v2.s[1]
        smulh x16, x21, x11
        smlal2 v23.2d, v26.4s, v3.s[0]
        add x30, x0, x16
        mul x0, x5, x10
        smlal2 v23.2d, v30.4s, v2.s[0]
        add x16, x25, x0
        smulh x25, x22, x10
        smull2 v18.2d, v18.4s, v3.s[3]
        add x0, x30, x25
        smlal2 v18.2d, v24.4s, v2.s[3]
        mul x30, x6, x9
        add x25, x16, x30
        smlal2 v18.2d, v28.4s, v3.s[2]
        smulh x16, x23, x9
        add x30, x0, x16
        smlal2 v18.2d, v25.4s, v2.s[2]
        mul x0, x7, x8
        add x16, x25, x0
        smlal2 v18.2d, v29.4s, v3.s[1]
        ldr x25, [x28, #1928]
        smulh x0, x25, x8
        smlal2 v18.2d, v26.4s, v2.s[1]
        add x8, x30, x0
        sub x30, x16, x8, lsl #52
        smlal2 v18.2d, v30.4s, v3.s[0]
        add x0, x30, x29, lsl #4
        mul x16, x1, x15
        smull2 v24.2d, v24.4s, v3.s[3]
        smulh x30, x17, x15
        smlal2 v24.2d, v28.4s, v2.s[3]
        mul x29, x2, x14
        add x1, x16, x29
        smlal2 v24.2d, v25.4s, v3.s[2]
        smulh x17, x19, x14
        add x16, x30, x17
        smlal2 v24.2d, v29.4s, v2.s[2]
        mul x29, x3, x13
        smlal2 v24.2d, v26.4s, v3.s[1]
        add x30, x1, x29
        smulh x17, x20, x13
        smlal2 v24.2d, v30.4s, v2.s[1]
        add x1, x16, x17
        mul x29, x4, x12
        smull2 v28.2d, v28.4s, v3.s[3]
        add x16, x30, x29
        smulh x17, x21, x12
        smlal2 v28.2d, v25.4s, v2.s[3]
        add x30, x1, x17
        smlal2 v28.2d, v29.4s, v3.s[2]
        mul x29, x5, x11
        add x1, x16, x29
        smlal2 v28.2d, v26.4s, v2.s[2]
        smulh x17, x22, x11
        add x16, x30, x17
        smlal2 v28.2d, v30.4s, v3.s[1]
        mul x29, x6, x10
        smull2 v25.2d, v25.4s, v3.s[3]
        add x30, x1, x29
        smulh x17, x23, x10
        smlal2 v25.2d, v29.4s, v2.s[3]
        add x1, x16, x17
        mul x29, x7, x9
        smlal2 v25.2d, v26.4s, v3.s[2]
        add x16, x30, x29
        smulh x17, x25, x9
        smlal2 v25.2d, v30.4s, v2.s[2]
        add x30, x1, x17
        smull2 v29.2d, v29.4s, v3.s[3]
        sub x29, x16, x30, lsl #52
        add x9, x29, x8, lsl #4
        smlal2 v29.2d, v26.4s, v2.s[3]
        mul x1, x2, x15
        smulh x17, x19, x15
        smlal2 v29.2d, v30.4s, v3.s[2]
        mul x16, x3, x14
        smull2 v26.2d, v26.4s, v3.s[3]
        add x29, x1, x16
        smulh x8, x20, x14
        smlal2 v26.2d, v30.4s, v2.s[3]
        add x2, x17, x8
        mul x19, x4, x13
        smull2 v30.2d, v30.4s, v3.s[3]
        add x1, x29, x19
        smulh x16, x21, x13
        add v1.2d, v14.2d, v6.2d
        add x17, x2, x16
        smlal v1.2d, v19.2s, v4.s[0]
        mul x8, x5, x12
        add x29, x1, x8
        add v2.2d, v15.2d, v7.2d
        smulh x19, x22, x12
        add x2, x17, x19
        smlal v2.2d, v19.2s, v5.s[0]
        mul x16, x6, x11
        smlal v2.2d, v20.2s, v4.s[0]
        add x1, x29, x16
        smulh x8, x23, x11
        add v3.2d, v31.2d, v8.2d
        add x17, x2, x8
        mul x19, x7, x10
        smlal v3.2d, v19.2s, v4.s[1]
        add x29, x1, x19
        smlal v3.2d, v20.2s, v5.s[0]
        smulh x16, x25, x10
        add x2, x17, x16
        smlal v3.2d, v22.2s, v4.s[0]
        sub x8, x29, x2, lsl #52
        add x1, x8, x30, lsl #4
        str q3, [x28, #2624]
        add v3.2d, v13.2d, v9.2d
        mul x19, x3, x15
        smulh x10, x20, x15
        smlal v3.2d, v19.2s, v5.s[1]
        mul x17, x4, x14
        smlal v3.2d, v20.2s, v4.s[1]
        add x16, x19, x17
        smulh x29, x21, x14
        smlal v3.2d, v22.2s, v5.s[0]
        add x8, x10, x29
        mul x30, x5, x13
        smlal v3.2d, v21.2s, v4.s[0]
        add x3, x16, x30
        str q3, [x28, #2640]
        add v3.2d, v27.2d, v10.2d
        smulh x20, x22, x13
        add x19, x8, x20
        smlal v3.2d, v19.2s, v4.s[2]
        mul x17, x6, x12
        add x10, x3, x17
        smlal v3.2d, v20.2s, v5.s[1]
        smulh x29, x23, x12
        add x16, x19, x29
        smlal v3.2d, v22.2s, v4.s[1]
        mul x30, x7, x11
        smlal v3.2d, v21.2s, v5.s[0]
        add x8, x10, x30
        smulh x20, x25, x11
        smlal v3.2d, v16.2s, v4.s[0]
        add x3, x16, x20
        sub x17, x8, x3, lsl #52
        str q3, [x28, #2656]
        add v3.2d, v12.2d, v11.2d
        add x19, x17, x2, lsl #4
        smlal v3.2d, v19.2s, v5.s[2]
        mul x29, x4, x15
        smulh x10, x21, x15
        smlal v3.2d, v20.2s, v4.s[2]
        mul x30, x5, x14
        add x11, x29, x30
        smlal v3.2d, v22.2s, v5.s[1]
        smulh x16, x22, x14
        smlal v3.2d, v21.2s, v4.s[1]
        add x20, x10, x16
        mul x8, x6, x13
        smlal v3.2d, v16.2s, v5.s[0]
        add x17, x11, x8
        smulh x2, x23, x13
        smlal v3.2d, v17.2s, v4.s[0]
        add x4, x20, x2
        mul x21, x7, x12
        str q3, [x28, #2672]
        ldr q3, [x28, #2608]
        str q1, [x28, #2688]
        add v1.2d, v0.2d, v3.2d
        add x29, x17, x21
        smlal v1.2d, v19.2s, v4.s[3]
        smulh x30, x25, x12
        add x10, x4, x30
        smlal v1.2d, v20.2s, v5.s[2]
        sub x16, x29, x10, lsl #52
        add x11, x16, x3, lsl #4
        smlal v1.2d, v22.2s, v4.s[2]
        mul x8, x5, x15
        smlal v1.2d, v21.2s, v5.s[1]
        smulh x20, x22, x15
        mul x2, x6, x14
        smlal v1.2d, v16.2s, v4.s[1]
        add x17, x8, x2
        smulh x21, x23, x14
        smlal v1.2d, v17.2s, v5.s[0]
        add x12, x20, x21
        mul x4, x7, x13
        str q2, [x28, #2704]
        ldr q2, [x28, #2592]
        smlal v1.2d, v2.2s, v4.s[0]
        add x30, x17, x4
        str q1, [x28, #2720]
        ldr q1, [x28, #2576]
        add v3.2d, v23.2d, v1.2d
        smulh x29, x25, x13
        add x16, x12, x29
        smlal v3.2d, v19.2s, v5.s[3]
        sub x3, x30, x16, lsl #52
        add x5, x3, x10, lsl #4
        smlal v3.2d, v20.2s, v4.s[3]
        mul x22, x6, x15
        smlal v3.2d, v22.2s, v5.s[2]
        smulh x8, x23, x15
        mul x2, x7, x14
        smlal v3.2d, v21.2s, v4.s[2]
        add x20, x22, x2
        smulh x21, x25, x14
        smlal v3.2d, v16.2s, v5.s[1]
        add x17, x8, x21
        smlal v3.2d, v17.2s, v4.s[1]
        sub x4, x20, x17, lsl #52
        add x13, x4, x16, lsl #4
        smlal v3.2d, v2.2s, v5.s[0]
        mul x12, x7, x15
        smulh x29, x25, x15
        ldr q19, [x28, #2560]
        smlal v3.2d, v19.2s, v4.s[0]
        sub x30, x12, x29, lsl #52
        add x3, x30, x17, lsl #4
        add v14.2d, v14.2d, v18.2d
        lsl x10, x29, #4
        smlal v14.2d, v20.2s, v5.s[3]
        ubfiz x6, x3, #32, #16
        add x23, x9, x3
        smlal v14.2d, v22.2s, v4.s[3]
        add x22, x23, x6
        add x2, x1, x3, asr #16
        smlal v14.2d, v21.2s, v5.s[2]
        ubfiz x14, x10, #32, #16
        smlal v14.2d, v16.2s, v4.s[2]
        add x8, x2, x10
        add x21, x8, x14
        smlal v14.2d, v17.2s, v5.s[1]
        add x20, x19, x10, asr #16
        add x4, x0, x10
        smlal v14.2d, v2.2s, v4.s[1]
        add x16, x4, x13
        sub x7, x13, x10
        smlal v14.2d, v19.2s, v5.s[0]
        add x25, x7, x16, asr #32
        add v20.2d, v15.2d, v24.2d
        ldr x15, [x28, #1920]
        add x12, x15, x22
        add x30, x12, x25, asr #16
        smlal v20.2d, v22.2s, v5.s[3]
        neg x17, x22
        sub x29, x17, x25, asr #16
        smlal v20.2d, v21.2s, v4.s[3]
        add x9, x29, x30, asr #32
        smlal v20.2d, v16.2s, v5.s[2]
        ldr x23, [x28, #1936]
        add x6, x23, x21
        neg x1, x21
        smlal v20.2d, v17.2s, v4.s[2]
        add x2, x1, x6, asr #32
        ldr x8, [x28, #1944]
        add x14, x8, x20
        smlal v20.2d, v2.2s, v5.s[1]
        add x19, x14, x22
        add x0, x19, x25, asr #16
        smlal v20.2d, v19.2s, v4.s[1]
        sub x4, x22, x20
        add v22.2d, v31.2d, v28.2d
        add x10, x4, x25, asr #16
        add x7, x10, x0, asr #32
        smlal v22.2d, v21.2s, v5.s[3]
        ldr x15, [x28, #1952]
        add x12, x15, x11
        add x17, x12, x21
        smlal v22.2d, v16.2s, v4.s[3]
        sub x29, x21, x11
        smlal v22.2d, v17.2s, v5.s[2]
        add x23, x29, x17, asr #32
        ldr x1, [x28, #1960]
        add x8, x1, x5
        smlal v22.2d, v2.2s, v4.s[2]
        add x14, x8, x20
        sub x19, x20, x5
        smlal v22.2d, v19.2s, v5.s[1]
        add x22, x19, x14, asr #32
        add v31.2d, v13.2d, v25.2d
        ldr x4, [x28, #1968]
        add x10, x4, x13
        add x15, x10, x11
        smlal v31.2d, v16.2s, v5.s[3]
        sub x12, x11, x13
        add x21, x12, x15, asr #32
        smlal v31.2d, v17.2s, v4.s[3]
        add x29, x24, x3
        add x1, x29, x5
        smlal v31.2d, v2.2s, v5.s[2]
        sub x8, x5, x3
        smlal v31.2d, v19.2s, v4.s[2]
        add x20, x8, x1, asr #32
        and x19, x30, #0xffffffff
        add v21.2d, v27.2d, v29.2d
        bfi x19, x9, #32, #16
        and x4, x6, #0xffffffff
        smlal v21.2d, v17.2s, v5.s[3]
        bfi x4, x2, #32, #16
        smlal v21.2d, v2.2s, v4.s[3]
        add x10, x4, x9, asr #16
        and x11, x0, #0xffffffff
        smlal v21.2d, v19.2s, v5.s[2]
        bfi x11, x7, #32, #16
        add x13, x11, x2, asr #16
        add v16.2d, v12.2d, v26.2d
        and x12, x17, #0xffffffff
        bfi x12, x23, #32, #16
        smlal v16.2d, v2.2s, v5.s[3]
        add x24, x12, x7, asr #16
        smlal v16.2d, v19.2s, v4.s[3]
        and x29, x14, #0xffffffff
        bfi x29, x22, #32, #16
        add v27.2d, v0.2d, v30.2d
        add x5, x29, x23, asr #16
        and x3, x15, #0xffffffff
        smlal v27.2d, v19.2s, v5.s[3]
        bfi x3, x21, #32, #16
        shl v17.2d, v7.2d, #40
        add x8, x3, x22, asr #16
        and x30, x1, #0xffffffff
        usra v6.2d, v17.2d, #16
        bfi x30, x20, #32, #16
        add x6, x30, x21, asr #16
        shl v19.2d, v9.2d, #40
        and x4, x16, #0xffffffff
        usra v8.2d, v19.2d, #16
        bfi x4, x25, #32, #16
        add x9, x4, x20, asr #16
        ssra v8.2d, v7.2d, #24
        add x0, x19, x19
        add x11, x10, x10
        shl v17.2d, v11.2d, #40
        add x2, x13, x13
        add x17, x24, x24
        usra v10.2d, v17.2d, #16
        add x12, x5, x5
        add x7, x8, x8
        ssra v10.2d, v9.2d, #24
        add x14, x6, x6
        shl v19.2d, v1.2d, #40
        add x29, x9, x9
        and x23, x0, #0xffffffffffff
        ldr q17, [x28, #2608]
        usra v17.2d, v19.2d, #16
        and x15, x11, #0xffffffffffff
        and x3, x2, #0xffffffffffff
        ssra v17.2d, v11.2d, #24
        and x22, x17, #0xffffffffffff
        and x1, x12, #0xffffffffffff
        ldr q19, [x28, #2704]
        shl v15.2d, v19.2d, #40
        and x30, x7, #0xffffffffffff
        and x21, x14, #0xffffffffffff
        ldr q13, [x28, #2688]
        usra v13.2d, v15.2d, #16
        and x16, x29, #0xffffffffffff
        asr x25, x29, #48
        ssra v13.2d, v1.2d, #24
        add x4, x23, x25
        ldr q12, [x28, #2640]
        shl v2.2d, v12.2d, #40
        sub x20, x4, x25, lsl #32
        add x19, x15, x0, asr #48
        ldr q4, [x28, #2624]
        usra v4.2d, v2.2d, #16
        add x10, x3, x11, asr #48
        add x13, x10, x25
        ssra v4.2d, v19.2d, #24
        add x24, x13, x25, lsl #32
        add x5, x22, x2, asr #48
        ldr q19, [x28, #2672]
        shl v0.2d, v19.2d, #40
        add x8, x1, x17, asr #48
        add x6, x30, x12, asr #48
        ldr q5, [x28, #2656]
        usra v5.2d, v0.2d, #16
        add x9, x21, x7, asr #48
        add x29, x16, x14, asr #48
        ssra v5.2d, v12.2d, #24
        ldp x23, x4, [x28, #64]
        shl v7.2d, v3.2d, #40
        ldp x15, x0, [x28, #80]
        ldp x3, x11, [x28, #96]
        ldr q9, [x28, #2720]
        usra v9.2d, v7.2d, #16
        ldp x10, x13, [x28, #112]
        lsl x25, x23, #12
        ssra v9.2d, v19.2d, #24
        lsl x22, x4, #12
        shl v19.2d, v20.2d, #40
        lsl x2, x15, #12
        lsl x1, x0, #12
        usra v14.2d, v19.2d, #16
        lsl x17, x3, #12
        ssra v14.2d, v3.2d, #24
        lsl x30, x11, #12
        lsl x12, x10, #12
        shl v19.2d, v31.2d, #40
        lsl x21, x13, #12
        usra v22.2d, v19.2d, #16
        add x7, x4, x4
        add x16, x15, x15
        ssra v22.2d, v20.2d, #24
        add x14, x0, x0
        shl v19.2d, v16.2d, #40
        str x29, [x28, #1976]
        add x29, x3, x3
        usra v21.2d, v19.2d, #16
        str x9, [x28, #1984]
        add x9, x11, x11
        str x6, [x28, #1992]
        add x6, x10, x10
        ssra v21.2d, v31.2d, #24
        str x8, [x28, #2000]
        add x8, x13, x13
        shl v20.2d, v23.2d, #40
        str x5, [x28, #2008]
        mul x5, x23, x23
        str x24, [x28, #2016]
        smulh x24, x25, x23
        usra v27.2d, v20.2d, #16
        sub x5, x5, x24, lsl #52
        ssra v27.2d, v16.2d, #24
        str x19, [x28, #2024]
        mul x19, x23, x7
        smulh x7, x25, x7
        shl v19.2d, v24.2d, #40
        sub x19, x19, x7, lsl #52
        usra v18.2d, v19.2d, #16
        add x19, x19, x24, lsl #4
        mul x24, x4, x4
        ssra v18.2d, v23.2d, #24
        str x20, [x28, #2032]
        smulh x20, x22, x4
        shl v31.2d, v25.2d, #40
        str x19, [x28, #2040]
        mul x19, x23, x16
        usra v28.2d, v31.2d, #16
        add x24, x24, x19
        smulh x19, x25, x16
        ssra v28.2d, v24.2d, #24
        add x20, x20, x19
        shl v20.2d, v26.2d, #40
        sub x19, x24, x20, lsl #52
        add x24, x19, x7, lsl #4
        usra v29.2d, v20.2d, #16
        mul x19, x23, x14
        ssra v29.2d, v25.2d, #24
        smulh x7, x25, x14
        str x24, [x28, #2048]
        mul x24, x4, x16
        ssra v30.2d, v26.2d, #24
        add x19, x19, x24
        movi v16.2d, #0xffffffffffffffff
        smulh x24, x22, x16
        ushr v19.2d, v16.2d, #16
        add x16, x7, x24
        sub x7, x19, x16, lsl #52
        add v23.2d, v14.2d, v29.2d
        add x24, x7, x20, lsl #4
        shl v31.2d, v29.2d, #48
        mul x19, x15, x15
        smulh x7, x2, x15
        usra v23.2d, v31.2d, #16
        mul x20, x23, x29
        ssra v22.2d, v29.2d, #16
        add x19, x19, x20
        smulh x20, x25, x29
        add v24.2d, v22.2d, v30.2d
        add x7, x7, x20
        shl v20.2d, v30.2d, #48
        mul x20, x4, x14
        add x19, x19, x20
        usra v24.2d, v20.2d, #16
        smulh x20, x22, x14
        ssra v21.2d, v30.2d, #16
        add x7, x7, x20
        add v25.2d, v9.2d, v30.2d
        sub x20, x19, x7, lsl #52
        add x19, x20, x16, lsl #4
        add v26.2d, v25.2d, v28.2d
        mul x20, x23, x9
        sub v16.2d, v28.2d, v30.2d
        smulh x16, x25, x9
        str x19, [x28, #2056]
        mul x19, x4, x29
        ssra v16.2d, v26.2d, #32
        add x20, x20, x19
        sshr v31.2d, v16.2d, #16
        smulh x19, x22, x29
        add x16, x16, x19
        add v22.2d, v6.2d, v23.2d
        mul x19, x15, x14
        add v20.2d, v22.2d, v31.2d
        add x20, x20, x19
        smulh x19, x2, x14
        sshr v25.2d, v20.2d, #32
        add x14, x16, x19
        add v30.2d, v23.2d, v31.2d
        sub x16, x20, x14, lsl #52
        sub v22.2d, v25.2d, v30.2d
        add x19, x16, x7, lsl #4
        mul x20, x0, x0
        add v25.2d, v8.2d, v24.2d
        smulh x16, x1, x0
        sshr v30.2d, v25.2d, #32
        mul x7, x23, x6
        add x20, x20, x7
        sub v30.2d, v30.2d, v24.2d
        smulh x7, x25, x6
        add v11.2d, v10.2d, v21.2d
        add x16, x16, x7
        mul x7, x4, x9
        add v15.2d, v11.2d, v23.2d
        add x20, x20, x7
        add v1.2d, v15.2d, v31.2d
        smulh x7, x22, x9
        sub v23.2d, v23.2d, v21.2d
        add x16, x16, x7
        mul x7, x15, x29
        add v23.2d, v23.2d, v31.2d
        add x20, x20, x7
        ssra v23.2d, v1.2d, #32
        smulh x7, x2, x29
        add x16, x16, x7
        add v31.2d, v17.2d, v27.2d
        sub x7, x20, x16, lsl #52
        add v17.2d, v31.2d, v24.2d
        add x20, x7, x14, lsl #4
        mul x7, x23, x8
        sub v31.2d, v24.2d, v27.2d
        smulh x14, x25, x8
        ssra v31.2d, v17.2d, #32
        mul x25, x4, x6
        add x7, x7, x25
        add v24.2d, v13.2d, v18.2d
        smulh x25, x22, x6
        add v24.2d, v24.2d, v21.2d
        add x14, x14, x25
        sub v21.2d, v21.2d, v18.2d
        mul x25, x15, x9
        add x7, x7, x25
        ssra v21.2d, v24.2d, #32
        smulh x25, x2, x9
        add v2.2d, v4.2d, v28.2d
        add x14, x14, x25
        mul x25, x0, x29
        add v0.2d, v2.2d, v27.2d
        add x7, x7, x25
        sub v27.2d, v27.2d, v28.2d
        smulh x25, x1, x29
        add x29, x14, x25
        ssra v27.2d, v0.2d, #32
        sub x14, x7, x29, lsl #52
        add v28.2d, v5.2d, v29.2d
        add x25, x14, x16, lsl #4
        mul x7, x3, x3
        add v28.2d, v28.2d, v18.2d
        smulh x14, x17, x3
        sub v18.2d, v18.2d, v29.2d
        mul x16, x4, x8
        ssra v18.2d, v28.2d, #32
        add x7, x7, x16
        smulh x16, x22, x8
        sli v20.2d, v22.2d, #32
        add x22, x14, x16
        and v29.16b, v20.16b, v19.16b
        mul x14, x15, x6
        add x16, x7, x14
        sli v25.2d, v30.2d, #32
        smulh x7, x2, x6
        and v20.16b, v25.16b, v19.16b
        add x14, x22, x7
        mul x22, x0, x9
        ssra v20.2d, v22.2d, #16
        add x7, x16, x22
        sli v1.2d, v23.2d, #32
        smulh x16, x1, x9
        and v25.16b, v1.16b, v19.16b
        add x22, x14, x16
        sub x14, x7, x22, lsl #52
        ssra v25.2d, v30.2d, #16
        add x16, x14, x29, lsl #4
        sli v17.2d, v31.2d, #32
        mul x7, x15, x8
        smulh x14, x2, x8
        and v22.16b, v17.16b, v19.16b
        mul x29, x0, x6
        ssra v22.2d, v23.2d, #16
        add x2, x7, x29
        smulh x7, x1, x6
        sli v24.2d, v21.2d, #32
        add x29, x14, x7
        and v30.16b, v24.16b, v19.16b
        mul x14, x3, x9
        add x7, x2, x14
        ssra v30.2d, v31.2d, #16
        smulh x2, x17, x9
        sli v0.2d, v27.2d, #32
        add x14, x29, x2
        and v17.16b, v0.16b, v19.16b
        sub x9, x7, x14, lsl #52
        add x29, x9, x22, lsl #4
        ssra v17.2d, v21.2d, #16
        mul x2, x11, x11
        sli v28.2d, v18.2d, #32
        smulh x7, x30, x11
        mul x9, x0, x8
        and v23.16b, v28.16b, v19.16b
        add x22, x2, x9
        ssra v23.2d, v27.2d, #16
        smulh x2, x1, x8
        add x9, x7, x2
        sli v26.2d, v16.2d, #32
        mul x1, x3, x6
        and v24.16b, v26.16b, v19.16b
        add x7, x22, x1
        smulh x2, x17, x6
        ssra v24.2d, v18.2d, #16
        add x22, x9, x2
        stp q29, q20, [x28, #512]
        sub x1, x7, x22, lsl #52
        stp q25, q22, [x28, #544]
        add x9, x1, x14, lsl #4
        mul x2, x3, x8
        stp q30, q17, [x28, #576]
        smulh x7, x17, x8
        stp q23, q24, [x28, #608]
        mul x1, x11, x6
        add x14, x2, x1
        smulh x17, x30, x6
        add x2, x7, x17
        sub x1, x14, x2, lsl #52
        add x6, x1, x22, lsl #4
        mul x7, x10, x10
        smulh x17, x12, x10
        mul x14, x11, x8
        add x1, x7, x14
        smulh x22, x30, x8
        add x7, x17, x22
        sub x14, x1, x7, lsl #52
        add x30, x14, x2, lsl #4
        mul x17, x10, x8
        smulh x22, x12, x8
        sub x1, x17, x22, lsl #52
        add x14, x1, x7, lsl #4
        mul x2, x13, x13
        smulh x12, x21, x13
        sub x8, x2, x12, lsl #52
        add x17, x8, x22, lsl #4
        lsl x1, x12, #4
        ubfiz x7, x17, #32, #16
        add x21, x16, x17
        add x2, x21, x7
        add x8, x29, x17, asr #16
        ubfiz x22, x1, #32, #16
        add x12, x8, x1
        add x16, x12, x22
        add x21, x9, x1, asr #16
        add x7, x25, x1
        add x29, x7, x14
        sub x8, x14, x1
        add x12, x8, x29, asr #32
        add x22, x5, x2
        add x9, x22, x12, asr #16
        neg x25, x2
        sub x7, x25, x12, asr #16
        add x1, x7, x9, asr #32
        ldr x8, [x28, #2040]
        add x5, x8, x16
        neg x22, x16
        add x25, x22, x5, asr #32
        ldr x7, [x28, #2048]
        add x8, x7, x21
        add x22, x8, x2
        add x7, x22, x12, asr #16
        sub x8, x2, x21
        add x22, x8, x12, asr #16
        add x2, x22, x7, asr #32
        add x8, x24, x6
        add x22, x8, x16
        sub x24, x16, x6
        add x8, x24, x22, asr #32
        ldr x16, [x28, #2056]
        add x24, x16, x30
        add x16, x24, x21
        sub x24, x21, x30
        add x21, x24, x16, asr #32
        add x24, x19, x14
        add x19, x24, x6
        sub x24, x6, x14
        add x6, x24, x19, asr #32
        add x14, x20, x17
        add x24, x14, x30
        sub x20, x30, x17
        add x14, x20, x24, asr #32
        and x30, x9, #0xffffffff
        bfi x30, x1, #32, #16
        and x17, x5, #0xffffffff
        movi v31.2d, #0xffffffffffffffff
        bfi x17, x25, #32, #16
        add x20, x17, x1, asr #16
        ushr v21.4s, v31.4s, #8
        and x9, x7, #0xffffffff
        bfi x9, x2, #32, #16
        add x5, x9, x25, asr #16
        and x17, x22, #0xffffffff
        bfi x17, x8, #32, #16
        add x1, x17, x2, asr #16
        and x7, x16, #0xffffffff
        bfi x7, x21, #32, #16
        add x9, x7, x8, asr #16
        and x25, x19, #0xffffffff
        bfi x25, x6, #32, #16
        add x22, x25, x21, asr #16
        and x17, x24, #0xffffffff
        bfi x17, x14, #32, #16
        add x2, x17, x6, asr #16
        and x16, x29, #0xffffffff
        bfi x16, x12, #32, #16
        add x7, x16, x14, asr #16
        ldp x8, x19, [x28, #0]
        ldp x25, x21, [x28, #16]
        ldp x24, x17, [x28, #32]
        ldp x6, x29, [x28, #48]
        ldp x12, x16, [x28, #384]
        str x7, [x28, #2064]
        ldp x14, x7, [x28, #400]
        str x2, [x28, #2072]
        str x22, [x28, #2080]
        ldp x2, x22, [x28, #416]
        str x9, [x28, #2088]
        str x1, [x28, #2096]
        ldp x9, x1, [x28, #432]
        add x12, x12, x8, lsl #1
        add x8, x16, x19, lsl #1
        add x16, x14, x25, lsl #1
        add x19, x7, x21, lsl #1
        add x14, x2, x24, lsl #1
        add x25, x22, x17, lsl #1
        add x7, x9, x6, lsl #1
        add x21, x1, x29, lsl #1
        ldr x2, [x28, #512]
        ldr x24, [x28, #520]
        ldr x22, [x28, #528]
        ldr x17, [x28, #536]
        ldr x9, [x28, #544]
        ldr x6, [x28, #552]
        ldr x1, [x28, #560]
        ldr x29, [x28, #568]
        str x21, [x28, #2104]
        ldr x21, [x28, #576]
        str x7, [x28, #2112]
        ldr x7, [x28, #584]
        str x25, [x28, #2120]
        ldr x25, [x28, #592]
        str x14, [x28, #2128]
        ldr x14, [x28, #600]
        str x19, [x28, #2136]
        ldr x19, [x28, #608]
        str x16, [x28, #2144]
        ldr x16, [x28, #616]
        str x8, [x28, #2152]
        ldr x8, [x28, #624]
        str x12, [x28, #2160]
        ldr x12, [x28, #632]
        str x5, [x28, #2168]
        ldr x5, [x28, #2032]
        sub x5, x5, x24
        ldr x24, [x28, #2024]
        sub x24, x24, x17
        ldr x17, [x28, #2016]
        sub x17, x17, x6
        ldr x6, [x28, #2008]
        sub x6, x6, x29
        ldr x29, [x28, #2000]
        sub x29, x29, x7
        ldr x7, [x28, #1992]
        sub x7, x7, x14
        ldr x14, [x28, #1984]
        sub x14, x14, x16
        ldr x16, [x28, #1976]
        sub x16, x16, x12
        sub x12, x2, x5
        sub x2, x22, x24
        sub x22, x9, x17
        sub x9, x1, x6
        sub x1, x21, x29
        sub x21, x25, x7
        sub x25, x19, x14
        sub x19, x8, x16
        str x23, [x28, #640]
        str x12, [x28, #648]
        str x5, [x28, #768]
        str x12, [x28, #776]
        str x4, [x28, #656]
        str x2, [x28, #664]
        ldp q28, q27, [x28, #640]
        shrn v16.2s, v28.2d, #24
        shrn v26.2s, v27.2d, #24
        str x24, [x28, #784]
        str x2, [x28, #792]
        ldp q19, q18, [x28, #768]
        shrn v29.2s, v19.2d, #24
        shrn v20.2s, v18.2d, #24
        str x15, [x28, #672]
        str x22, [x28, #680]
        str x17, [x28, #800]
        str x22, [x28, #808]
        str x0, [x28, #688]
        str x9, [x28, #696]
        ldp q25, q22, [x28, #672]
        shrn v30.2s, v25.2d, #24
        shrn v17.2s, v22.2d, #24
        str x6, [x28, #816]
        str x9, [x28, #824]
        ldp q23, q24, [x28, #800]
        shrn v31.2s, v23.2d, #24
        shrn v12.2s, v24.2d, #24
        str x3, [x28, #704]
        str x1, [x28, #712]
        str x29, [x28, #832]
        str x1, [x28, #840]
        str x11, [x28, #720]
        str x21, [x28, #728]
        ldp q7, q3, [x28, #704]
        uzp1 v28.4s, v28.4s, v7.4s
        and v28.16b, v28.16b, v21.16b
        shrn2 v16.4s, v7.2d, #24
        uzp1 v27.4s, v27.4s, v3.4s
        and v27.16b, v27.16b, v21.16b
        shrn2 v26.4s, v3.2d, #24
        ext v14.16b, v28.16b, v28.16b, #8
        sub v9.4s, v28.4s, v14.4s
        ext v6.16b, v16.16b, v16.16b, #8
        sub v8.4s, v16.4s, v6.4s
        ext v10.16b, v27.16b, v27.16b, #8
        sub v11.4s, v27.4s, v10.4s
        ext v15.16b, v26.16b, v26.16b, #8
        sub v13.4s, v26.4s, v15.4s
        str x7, [x28, #848]
        str x21, [x28, #856]
        ldp q4, q2, [x28, #832]
        uzp1 v5.4s, v19.4s, v4.4s
        and v1.16b, v5.16b, v21.16b
        shrn2 v29.4s, v4.2d, #24
        uzp1 v0.4s, v18.4s, v2.4s
        and v7.16b, v0.16b, v21.16b
        shrn2 v20.4s, v2.2d, #24
        ext v3.16b, v1.16b, v1.16b, #8
        sub v14.4s, v3.4s, v1.4s
        ext v6.16b, v29.16b, v29.16b, #8
        sub v10.4s, v6.4s, v29.4s
        ext v15.16b, v7.16b, v7.16b, #8
        str x10, [x28, #736]
        str x25, [x28, #744]
        sub v5.4s, v15.4s, v7.4s
        str x14, [x28, #864]
        str x25, [x28, #872]
        ext v0.16b, v20.16b, v20.16b, #8
        str x13, [x28, #752]
        sub v3.4s, v0.4s, v20.4s
        str x19, [x28, #760]
        ldp q6, q15, [x28, #736]
        uzp1 v25.4s, v25.4s, v6.4s
        and v25.16b, v25.16b, v21.16b
        shrn2 v30.4s, v6.2d, #24
        uzp1 v22.4s, v22.4s, v15.4s
        and v22.16b, v22.16b, v21.16b
        shrn2 v17.4s, v15.2d, #24
        ext v0.16b, v25.16b, v25.16b, #8
        sub v6.4s, v25.4s, v0.4s
        ext v15.16b, v30.16b, v30.16b, #8
        sub v0.4s, v30.4s, v15.4s
        ext v15.16b, v22.16b, v22.16b, #8
        sub v15.4s, v22.4s, v15.4s
        ext v2.16b, v17.16b, v17.16b, #8
        sub v2.4s, v17.4s, v2.4s
        str x16, [x28, #880]
        str x19, [x28, #888]
        ldp q4, q18, [x28, #864]
        uzp1 v19.4s, v23.4s, v4.4s
        and v19.16b, v19.16b, v21.16b
        shrn2 v31.4s, v4.2d, #24
        uzp1 v4.4s, v24.4s, v18.4s
        and v21.16b, v4.16b, v21.16b
        shrn2 v12.4s, v18.2d, #24
        ext v4.16b, v19.16b, v19.16b, #8
        lsl x8, x30, #12
        sub v4.4s, v4.4s, v19.4s
        lsl x23, x20, #12
        ldr x5, [x28, #2168]
        lsl x12, x5, #12
        ext v18.16b, v31.16b, v31.16b, #8
        ldr x4, [x28, #2096]
        lsl x24, x4, #12
        sub v18.4s, v18.4s, v31.4s
        ldr x2, [x28, #2088]
        lsl x15, x2, #12
        ldr x17, [x28, #2080]
        lsl x22, x17, #12
        ext v24.16b, v21.16b, v21.16b, #8
        ldr x0, [x28, #2072]
        lsl x6, x0, #12
        ldr x9, [x28, #2064]
        lsl x3, x9, #12
        sub v24.4s, v24.4s, v21.4s
        ldr x29, [x28, #2160]
        mul x1, x30, x29
        ext v23.16b, v12.16b, v12.16b, #8
        smulh x11, x8, x29
        sub x7, x1, x11, lsl #52
        sub v23.4s, v23.4s, v12.4s
        ldr x21, [x28, #2152]
        mul x10, x30, x21
        smulh x14, x8, x21
        str q2, [x28, #2736]
        smull v2.2d, v28.2s, v1.2s
        mul x25, x20, x29
        str q23, [x28, #2752]
        smull v23.2d, v28.2s, v29.2s
        add x13, x10, x25
        smulh x16, x23, x29
        smlal v23.2d, v16.2s, v1.2s
        add x19, x14, x16
        sub x1, x13, x19, lsl #52
        str q15, [x28, #2768]
        smull v15.2d, v28.2s, v7.2s
        add x10, x1, x11, lsl #4
        smlal v15.2d, v16.2s, v29.2s
        ldr x25, [x28, #2144]
        mul x14, x30, x25
        smulh x16, x8, x25
        smlal v15.2d, v27.2s, v1.2s
        mul x13, x20, x21
        add x1, x14, x13
        str q24, [x28, #2784]
        smull v24.2d, v28.2s, v20.2s
        smulh x11, x23, x21
        add x14, x16, x11
        smlal v24.2d, v16.2s, v7.2s
        mul x13, x5, x29
        smlal v24.2d, v27.2s, v29.2s
        add x16, x1, x13
        smulh x11, x12, x29
        smlal v24.2d, v26.2s, v1.2s
        add x1, x14, x11
        sub x13, x16, x1, lsl #52
        str q0, [x28, #2800]
        smull v0.2d, v28.2s, v19.2s
        add x14, x13, x19, lsl #4
        smlal v0.2d, v16.2s, v20.2s
        ldr x11, [x28, #2136]
        mul x16, x30, x11
        smulh x13, x8, x11
        smlal v0.2d, v27.2s, v7.2s
        mul x19, x20, x25
        add x16, x16, x19
        smlal v0.2d, v26.2s, v29.2s
        smulh x19, x23, x25
        smlal v0.2d, v25.2s, v1.2s
        add x13, x13, x19
        mul x19, x5, x21
        str q18, [x28, #2816]
        smull v18.2d, v28.2s, v31.2s
        add x16, x16, x19
        smulh x19, x12, x21
        smlal v18.2d, v16.2s, v19.2s
        add x13, x13, x19
        smlal v18.2d, v27.2s, v20.2s
        mul x19, x4, x29
        add x16, x16, x19
        smlal v18.2d, v26.2s, v7.2s
        smulh x19, x24, x29
        add x13, x13, x19
        smlal v18.2d, v25.2s, v29.2s
        sub x19, x16, x13, lsl #52
        smlal v18.2d, v30.2s, v1.2s
        add x16, x19, x1, lsl #4
        ldr x19, [x28, #2128]
        mul x1, x30, x19
        str q18, [x28, #2832]
        smull v18.2d, v28.2s, v21.2s
        str x16, [x28, #2176]
        smulh x16, x8, x19
        str x14, [x28, #2184]
        mul x14, x20, x11
        smlal v18.2d, v16.2s, v31.2s
        add x1, x1, x14
        smlal v18.2d, v27.2s, v19.2s
        smulh x14, x23, x11
        add x16, x16, x14
        smlal v18.2d, v26.2s, v20.2s
        mul x14, x5, x25
        add x1, x1, x14
        smlal v18.2d, v25.2s, v7.2s
        smulh x14, x12, x25
        smlal v18.2d, v30.2s, v29.2s
        add x16, x16, x14
        mul x14, x4, x21
        smlal v18.2d, v22.2s, v1.2s
        add x1, x1, x14
        smulh x14, x24, x21
        str q18, [x28, #2848]
        smull v18.2d, v28.2s, v12.2s
        add x16, x16, x14
        mul x14, x2, x29
        smlal v18.2d, v16.2s, v21.2s
        add x1, x1, x14
        smlal v18.2d, v27.2s, v31.2s
        smulh x14, x15, x29
        add x16, x16, x14
        smlal v18.2d, v26.2s, v19.2s
        sub x14, x1, x16, lsl #52
        add x1, x14, x13, lsl #4
        smlal v18.2d, v25.2s, v20.2s
        ldr x14, [x28, #2120]
        mul x13, x30, x14
        smlal v18.2d, v30.2s, v7.2s
        str x1, [x28, #2192]
        smulh x1, x8, x14
        str x10, [x28, #2200]
        mul x10, x20, x19
        smlal v18.2d, v22.2s, v29.2s
        add x13, x13, x10
        smulh x10, x23, x19
        smlal v18.2d, v17.2s, v1.2s
        add x1, x1, x10
        str q18, [x28, #2864]
        smull v18.2d, v16.2s, v12.2s
        mul x10, x5, x11
        add x13, x13, x10
        smlal v18.2d, v27.2s, v21.2s
        smulh x10, x12, x11
        add x1, x1, x10
        smlal v18.2d, v26.2s, v31.2s
        mul x10, x4, x25
        smlal v18.2d, v25.2s, v19.2s
        add x13, x13, x10
        smulh x10, x24, x25
        smlal v18.2d, v30.2s, v20.2s
        add x1, x1, x10
        mul x10, x2, x21
        smlal v18.2d, v22.2s, v7.2s
        add x13, x13, x10
        smlal v18.2d, v17.2s, v29.2s
        smulh x10, x15, x21
        add x1, x1, x10
        smlal2 v18.2d, v28.4s, v1.4s
        mul x10, x17, x29
        add x13, x13, x10
        str q6, [x28, #2880]
        smull v6.2d, v27.2s, v12.2s
        smulh x10, x22, x29
        smlal v6.2d, v26.2s, v21.2s
        add x1, x1, x10
        sub x10, x13, x1, lsl #52
        smlal v6.2d, v25.2s, v31.2s
        add x13, x10, x16, lsl #4
        ldr x10, [x28, #2112]
        mul x16, x30, x10
        smlal v6.2d, v30.2s, v19.2s
        str x13, [x28, #2208]
        smulh x13, x8, x10
        smlal v6.2d, v22.2s, v20.2s
        str x7, [x28, #2216]
        mul x7, x20, x14
        add x16, x16, x7
        smlal v6.2d, v17.2s, v7.2s
        smulh x7, x23, x14
        add x13, x13, x7
        smlal2 v6.2d, v28.4s, v29.4s
        mul x7, x5, x19
        add x16, x16, x7
        smlal2 v6.2d, v16.4s, v1.4s
        smulh x7, x12, x19
        str q4, [x28, #2896]
        smull v4.2d, v26.2s, v12.2s
        add x13, x13, x7
        mul x7, x4, x11
        smlal v4.2d, v25.2s, v21.2s
        add x16, x16, x7
        smulh x7, x24, x11
        smlal v4.2d, v30.2s, v31.2s
        add x13, x13, x7
        smlal v4.2d, v22.2s, v19.2s
        mul x7, x2, x25
        add x16, x16, x7
        smlal v4.2d, v17.2s, v20.2s
        smulh x7, x15, x25
        add x13, x13, x7
        smlal2 v4.2d, v28.4s, v7.4s
        mul x7, x17, x21
        smlal2 v4.2d, v16.4s, v29.4s
        add x16, x16, x7
        smulh x7, x22, x21
        smlal2 v4.2d, v27.4s, v1.4s
        add x13, x13, x7
        mul x7, x0, x29
        str q0, [x28, #2912]
        smull v0.2d, v25.2s, v12.2s
        add x16, x16, x7
        smlal v0.2d, v30.2s, v21.2s
        smulh x7, x6, x29
        add x13, x13, x7
        smlal v0.2d, v22.2s, v31.2s
        sub x7, x16, x13, lsl #52
        add x16, x7, x1, lsl #4
        smlal v0.2d, v17.2s, v19.2s
        ldr x7, [x28, #2104]
        mul x1, x30, x7
        smlal2 v0.2d, v28.4s, v20.4s
        smulh x8, x8, x7
        str x30, [x28, #2224]
        mul x30, x20, x10
        smlal2 v0.2d, v16.4s, v7.4s
        add x1, x1, x30
        smulh x30, x23, x10
        smlal2 v0.2d, v27.4s, v29.4s
        add x8, x8, x30
        smlal2 v0.2d, v26.4s, v1.4s
        mul x30, x5, x14
        add x1, x1, x30
        str q13, [x28, #2928]
        smull v13.2d, v30.2s, v12.2s
        smulh x30, x12, x14
        add x8, x8, x30
        smlal v13.2d, v22.2s, v21.2s
        mul x30, x4, x19
        smlal v13.2d, v17.2s, v31.2s
        add x1, x1, x30
        smulh x30, x24, x19
        smlal2 v13.2d, v28.4s, v19.4s
        add x8, x8, x30
        mul x30, x2, x11
        smlal2 v13.2d, v16.4s, v20.4s
        add x1, x1, x30
        smulh x30, x15, x11
        smlal2 v13.2d, v27.4s, v7.4s
        add x8, x8, x30
        smlal2 v13.2d, v26.4s, v29.4s
        mul x30, x17, x25
        add x1, x1, x30
        smlal2 v13.2d, v25.4s, v1.4s
        smulh x30, x22, x25
        add x8, x8, x30
        str q13, [x28, #2944]
        smull v13.2d, v22.2s, v12.2s
        mul x30, x0, x21
        smlal v13.2d, v17.2s, v21.2s
        add x1, x1, x30
        smulh x30, x6, x21
        smlal2 v13.2d, v28.4s, v31.4s
        add x8, x8, x30
        mul x30, x9, x29
        smlal2 v13.2d, v16.4s, v19.4s
        add x1, x1, x30
        smlal2 v13.2d, v27.4s, v20.4s
        smulh x30, x3, x29
        add x29, x8, x30
        smlal2 v13.2d, v26.4s, v7.4s
        sub x8, x1, x29, lsl #52
        add x30, x8, x13, lsl #4
        smlal2 v13.2d, v25.4s, v29.4s
        mul x1, x20, x7
        smlal2 v13.2d, v30.4s, v1.4s
        smulh x8, x23, x7
        mul x13, x5, x10
        str q13, [x28, #2960]
        smull v13.2d, v17.2s, v12.2s
        add x23, x1, x13
        smulh x1, x12, x10
        smlal2 v13.2d, v28.4s, v21.4s
        add x13, x8, x1
        smlal2 v13.2d, v16.4s, v31.4s
        mul x8, x4, x14
        add x1, x23, x8
        smlal2 v13.2d, v27.4s, v19.4s
        smulh x23, x24, x14
        add x8, x13, x23
        smlal2 v13.2d, v26.4s, v20.4s
        mul x13, x2, x19
        smlal2 v13.2d, v25.4s, v7.4s
        add x23, x1, x13
        smulh x1, x15, x19
        smlal2 v13.2d, v30.4s, v29.4s
        add x13, x8, x1
        mul x8, x17, x11
        smlal2 v13.2d, v22.4s, v1.4s
        add x1, x23, x8
        smull2 v28.2d, v28.4s, v12.4s
        smulh x23, x22, x11
        add x8, x13, x23
        smlal2 v28.2d, v16.4s, v21.4s
        mul x13, x0, x25
        add x23, x1, x13
        smlal2 v28.2d, v27.4s, v31.4s
        smulh x1, x6, x25
        add x13, x8, x1
        smlal2 v28.2d, v26.4s, v19.4s
        mul x8, x9, x21
        smlal2 v28.2d, v25.4s, v20.4s
        add x1, x23, x8
        smulh x23, x3, x21
        smlal2 v28.2d, v30.4s, v7.4s
        add x8, x13, x23
        sub x21, x1, x8, lsl #52
        smlal2 v28.2d, v22.4s, v29.4s
        add x13, x21, x29, lsl #4
        smlal2 v28.2d, v17.4s, v1.4s
        mul x23, x5, x7
        smulh x1, x12, x7
        smull2 v16.2d, v16.4s, v12.4s
        mul x21, x4, x10
        add x29, x23, x21
        smlal2 v16.2d, v27.4s, v21.4s
        smulh x12, x24, x10
        smlal2 v16.2d, v26.4s, v31.4s
        add x23, x1, x12
        mul x21, x2, x14
        smlal2 v16.2d, v25.4s, v19.4s
        add x1, x29, x21
        smulh x12, x15, x14
        smlal2 v16.2d, v30.4s, v20.4s
        add x29, x23, x12
        smlal2 v16.2d, v22.4s, v7.4s
        mul x21, x17, x19
        add x23, x1, x21
        smlal2 v16.2d, v17.4s, v29.4s
        smulh x12, x22, x19
        add x1, x29, x12
        smull2 v29.2d, v27.4s, v12.4s
        mul x21, x0, x11
        smlal2 v29.2d, v26.4s, v21.4s
        add x29, x23, x21
        smulh x12, x6, x11
        smlal2 v29.2d, v25.4s, v31.4s
        add x23, x1, x12
        mul x21, x9, x25
        smlal2 v29.2d, v30.4s, v19.4s
        add x1, x29, x21
        smlal2 v29.2d, v22.4s, v20.4s
        smulh x12, x3, x25
        add x29, x23, x12
        smlal2 v29.2d, v17.4s, v7.4s
        sub x21, x1, x29, lsl #52
        add x25, x21, x8, lsl #4
        smull2 v27.2d, v26.4s, v12.4s
        mul x23, x4, x7
        smlal2 v27.2d, v25.4s, v21.4s
        smulh x12, x24, x7
        mul x1, x2, x10
        smlal2 v27.2d, v30.4s, v31.4s
        add x21, x23, x1
        smulh x8, x15, x10
        smlal2 v27.2d, v22.4s, v19.4s
        add x24, x12, x8
        smlal2 v27.2d, v17.4s, v20.4s
        mul x23, x17, x14
        add x1, x21, x23
        smull2 v26.2d, v25.4s, v12.4s
        smulh x12, x22, x14
        add x8, x24, x12
        smlal2 v26.2d, v30.4s, v21.4s
        mul x21, x0, x19
        add x23, x1, x21
        smlal2 v26.2d, v22.4s, v31.4s
        smulh x24, x6, x19
        smlal2 v26.2d, v17.4s, v19.4s
        add x12, x8, x24
        mul x1, x9, x11
        smull2 v20.2d, v30.4s, v12.4s
        add x21, x23, x1
        smulh x8, x3, x11
        smlal2 v20.2d, v22.4s, v21.4s
        add x24, x12, x8
        smlal2 v20.2d, v17.4s, v31.4s
        sub x23, x21, x24, lsl #52
        add x1, x23, x29, lsl #4
        smull2 v25.2d, v22.4s, v12.4s
        mul x11, x2, x7
        smulh x12, x15, x7
        smlal2 v25.2d, v17.4s, v21.4s
        mul x8, x17, x10
        smull2 v19.2d, v17.4s, v12.4s
        add x21, x11, x8
        smulh x23, x22, x10
        add v30.2d, v18.2d, v2.2d
        add x29, x12, x23
        mul x15, x0, x14
        smlal v30.2d, v9.2s, v14.2s
        add x11, x21, x15
        add v31.2d, v6.2d, v23.2d
        smulh x8, x6, x14
        add x12, x29, x8
        smlal v31.2d, v9.2s, v10.2s
        mul x23, x9, x19
        add x21, x11, x23
        smlal v31.2d, v8.2s, v14.2s
        smulh x15, x3, x19
        add v22.2d, v4.2d, v15.2d
        add x29, x12, x15
        sub x8, x21, x29, lsl #52
        smlal v22.2d, v9.2s, v5.2s
        add x11, x8, x24, lsl #4
        mul x23, x17, x7
        smlal v22.2d, v8.2s, v10.2s
        smulh x19, x22, x7
        smlal v22.2d, v11.2s, v14.2s
        mul x12, x0, x10
        add x15, x23, x12
        add v21.2d, v0.2d, v24.2d
        smulh x21, x6, x10
        add x8, x19, x21
        smlal v21.2d, v9.2s, v3.2s
        mul x24, x9, x14
        smlal v21.2d, v8.2s, v5.2s
        add x22, x15, x24
        smulh x23, x3, x14
        smlal v21.2d, v11.2s, v10.2s
        add x12, x8, x23
        sub x19, x22, x12, lsl #52
        ldr q17, [x28, #2928]
        smlal v21.2d, v17.2s, v14.2s
        add x21, x19, x29, lsl #4
        mul x15, x0, x7
        ldr q1, [x28, #2944]
        ldr q7, [x28, #2912]
        add v12.2d, v1.2d, v7.2d
        smulh x24, x6, x7
        str q22, [x28, #2976]
        ldr q22, [x28, #2896]
        smlal v12.2d, v9.2s, v22.2s
        mul x14, x9, x10
        add x8, x15, x14
        smlal v12.2d, v8.2s, v3.2s
        smulh x23, x3, x10
        add x22, x24, x23
        smlal v12.2d, v11.2s, v5.2s
        sub x19, x8, x22, lsl #52
        smlal v12.2d, v17.2s, v10.2s
        add x29, x19, x12, lsl #4
        mul x6, x9, x7
        str q21, [x28, #2992]
        ldr q21, [x28, #2880]
        smlal v12.2d, v21.2s, v14.2s
        smulh x15, x3, x7
        sub x14, x6, x15, lsl #52
        str q12, [x28, #3008]
        ldr q12, [x28, #2960]
        str q30, [x28, #3024]
        ldr q30, [x28, #2832]
        str q31, [x28, #3040]
        add v31.2d, v12.2d, v30.2d
        add x10, x14, x22, lsl #4
        ldr q7, [x28, #2816]
        smlal v31.2d, v9.2s, v7.2s
        lsl x24, x15, #4
        ubfiz x23, x10, #32, #16
        smlal v31.2d, v8.2s, v22.2s
        add x8, x13, x10
        add x19, x8, x23
        smlal v31.2d, v11.2s, v3.2s
        add x12, x25, x10, asr #16
        smlal v31.2d, v17.2s, v5.2s
        ubfiz x3, x24, #32, #16
        add x7, x12, x24
        smlal v31.2d, v21.2s, v10.2s
        add x6, x7, x3
        add x14, x1, x24, asr #16
        ldr q30, [x28, #2800]
        smlal v31.2d, v30.2s, v14.2s
        add x22, x30, x24
        str q31, [x28, #3056]
        ldr q31, [x28, #2848]
        str q15, [x28, #3072]
        add v15.2d, v13.2d, v31.2d
        add x15, x22, x29
        sub x13, x29, x24
        ldr q31, [x28, #2784]
        smlal v15.2d, v9.2s, v31.2s
        add x8, x13, x15, asr #32
        ldr x23, [x28, #2216]
        add x25, x23, x19
        smlal v15.2d, v8.2s, v7.2s
        add x12, x25, x8, asr #16
        smlal v15.2d, v11.2s, v22.2s
        neg x7, x19
        sub x3, x7, x8, asr #16
        smlal v15.2d, v17.2s, v3.2s
        add x1, x3, x12, asr #32
        ldr x30, [x28, #2200]
        add x22, x30, x6
        smlal v15.2d, v21.2s, v5.2s
        neg x24, x6
        smlal v15.2d, v30.2s, v10.2s
        add x13, x24, x22, asr #32
        ldr x23, [x28, #2184]
        add x25, x23, x14
        str q24, [x28, #3088]
        ldr q24, [x28, #2768]
        smlal v15.2d, v24.2s, v14.2s
        add x7, x25, x19
        add x3, x7, x8, asr #16
        str q15, [x28, #3104]
        ldr q15, [x28, #2864]
        str q2, [x28, #3120]
        add v2.2d, v28.2d, v15.2d
        sub x30, x19, x14
        add x24, x30, x8, asr #16
        str q28, [x28, #3136]
        ldr q28, [x28, #2752]
        smlal v2.2d, v9.2s, v28.2s
        add x23, x24, x3, asr #32
        smlal v2.2d, v8.2s, v31.2s
        ldr x25, [x28, #2176]
        add x7, x25, x11
        add x19, x7, x6
        smlal v2.2d, v11.2s, v7.2s
        sub x30, x6, x11
        add x24, x30, x19, asr #32
        smlal v2.2d, v17.2s, v22.2s
        ldr x25, [x28, #2192]
        add x7, x25, x21
        smlal v2.2d, v21.2s, v3.2s
        add x6, x7, x14
        sub x30, x14, x21
        smlal v2.2d, v30.2s, v5.2s
        add x25, x30, x6, asr #32
        ldr x7, [x28, #2208]
        add x14, x7, x29
        smlal v2.2d, v24.2s, v10.2s
        add x30, x14, x11
        ldr q9, [x28, #2736]
        smlal v2.2d, v9.2s, v14.2s
        sub x7, x11, x29
        add x14, x7, x30, asr #32
        add v18.2d, v18.2d, v16.2d
        add x11, x16, x10
        add x29, x11, x21
        smlal v18.2d, v8.2s, v28.2s
        sub x7, x21, x10
        smlal v18.2d, v11.2s, v31.2s
        add x16, x7, x29, asr #32
        and x11, x12, #0xffffffff
        smlal v18.2d, v17.2s, v7.2s
        bfi x11, x1, #32, #16
        and x21, x22, #0xffffffff
        smlal v18.2d, v21.2s, v22.2s
        bfi x21, x13, #32, #16
        smlal v18.2d, v30.2s, v3.2s
        add x10, x21, x1, asr #16
        and x7, x3, #0xffffffff
        smlal v18.2d, v24.2s, v5.2s
        bfi x7, x23, #32, #16
        add x12, x7, x13, asr #16
        smlal v18.2d, v9.2s, v10.2s
        and x22, x19, #0xffffffff
        add v14.2d, v6.2d, v29.2d
        bfi x22, x24, #32, #16
        add x21, x22, x23, asr #16
        smlal v14.2d, v11.2s, v28.2s
        and x1, x6, #0xffffffff
        bfi x1, x25, #32, #16
        smlal v14.2d, v17.2s, v31.2s
        add x3, x1, x24, asr #16
        smlal v14.2d, v21.2s, v7.2s
        and x7, x30, #0xffffffff
        bfi x7, x14, #32, #16
        smlal v14.2d, v30.2s, v22.2s
        add x13, x7, x25, asr #16
        and x19, x29, #0xffffffff
        smlal v14.2d, v24.2s, v3.2s
        bfi x19, x16, #32, #16
        add x22, x19, x14, asr #16
        smlal v14.2d, v9.2s, v5.2s
        and x23, x15, #0xffffffff
        add v8.2d, v4.2d, v27.2d
        bfi x23, x8, #32, #16
        add x6, x23, x16, asr #16
        smlal v8.2d, v17.2s, v28.2s
        smlal v8.2d, v21.2s, v31.2s
        smlal v8.2d, v30.2s, v7.2s
        smlal v8.2d, v24.2s, v22.2s
        smlal v8.2d, v9.2s, v3.2s
        add v17.2d, v0.2d, v26.2d
        smlal v17.2d, v21.2s, v28.2s
        smlal v17.2d, v30.2s, v31.2s
        smlal v17.2d, v24.2s, v7.2s
        smlal v17.2d, v9.2s, v22.2s
        add v21.2d, v1.2d, v20.2d
        smlal v21.2d, v30.2s, v28.2s
        smlal v21.2d, v24.2s, v31.2s
        smlal v21.2d, v9.2s, v7.2s
        add v22.2d, v12.2d, v25.2d
        smlal v22.2d, v24.2s, v28.2s
        smlal v22.2d, v9.2s, v31.2s
        add v30.2d, v13.2d, v19.2d
        smlal v30.2d, v9.2s, v28.2s
        shl v24.2d, v23.2d, #40
        ldr q31, [x28, #3120]
        usra v31.2d, v24.2d, #16
        ldr q28, [x28, #3088]
        shl v24.2d, v28.2d, #40
        ldr q10, [x28, #3072]
        usra v10.2d, v24.2d, #16
        ssra v10.2d, v23.2d, #24
        ldr q24, [x28, #2832]
        shl v23.2d, v24.2d, #40
        ldr q6, [x28, #2912]
        usra v6.2d, v23.2d, #16
        ssra v6.2d, v28.2d, #24
        shl v23.2d, v15.2d, #40
        ldr q28, [x28, #2848]
        usra v28.2d, v23.2d, #16
        ssra v28.2d, v24.2d, #24
        ldr q23, [x28, #3040]
        shl v24.2d, v23.2d, #40
        ldr q11, [x28, #3024]
        usra v11.2d, v24.2d, #16
        ssra v11.2d, v15.2d, #24
        ldr q24, [x28, #2992]
        shl v5.2d, v24.2d, #40
        ldr q4, [x28, #2976]
        usra v4.2d, v5.2d, #16
        ssra v4.2d, v23.2d, #24
        ldr q23, [x28, #3056]
        shl v3.2d, v23.2d, #40
        ldr q0, [x28, #3008]
        usra v0.2d, v3.2d, #16
        ssra v0.2d, v24.2d, #24
        shl v24.2d, v2.2d, #40
        ldr q1, [x28, #3104]
        usra v1.2d, v24.2d, #16
        ssra v1.2d, v23.2d, #24
        shl v24.2d, v14.2d, #40
        usra v18.2d, v24.2d, #16
        ssra v18.2d, v2.2d, #24
        shl v23.2d, v17.2d, #40
        usra v8.2d, v23.2d, #16
        ssra v8.2d, v14.2d, #24
        shl v24.2d, v22.2d, #40
        usra v21.2d, v24.2d, #16
        ssra v21.2d, v17.2d, #24
        ldr q23, [x28, #3136]
        shl v24.2d, v23.2d, #40
        usra v30.2d, v24.2d, #16
        ssra v30.2d, v22.2d, #24
        shl v17.2d, v29.2d, #40
        usra v16.2d, v17.2d, #16
        ssra v16.2d, v23.2d, #24
        shl v24.2d, v26.2d, #40
        usra v27.2d, v24.2d, #16
        ssra v27.2d, v29.2d, #24
        shl v22.2d, v25.2d, #40
        usra v20.2d, v22.2d, #16
        ssra v20.2d, v26.2d, #24
        ssra v19.2d, v25.2d, #24
        movi v17.2d, #0xffffffffffffffff
        ushr v23.2d, v17.2d, #16
        add v24.2d, v18.2d, v20.2d
        shl v29.2d, v20.2d, #48
        usra v24.2d, v29.2d, #16
        ssra v8.2d, v20.2d, #16
        add v22.2d, v8.2d, v19.2d
        shl v26.2d, v19.2d, #48
        usra v22.2d, v26.2d, #16
        ssra v21.2d, v19.2d, #16
        add v25.2d, v1.2d, v19.2d
        add v17.2d, v25.2d, v27.2d
        sub v18.2d, v27.2d, v19.2d
        ssra v18.2d, v17.2d, #32
        sshr v29.2d, v18.2d, #16
        add v26.2d, v31.2d, v24.2d
        add v25.2d, v26.2d, v29.2d
        sshr v19.2d, v25.2d, #32
        add v31.2d, v24.2d, v29.2d
        sub v26.2d, v19.2d, v31.2d
        add v19.2d, v10.2d, v22.2d
        sshr v31.2d, v19.2d, #32
        sub v31.2d, v31.2d, v22.2d
        add v7.2d, v6.2d, v21.2d
        add v12.2d, v7.2d, v24.2d
        add v13.2d, v12.2d, v29.2d
        sub v24.2d, v24.2d, v21.2d
        add v24.2d, v24.2d, v29.2d
        ssra v24.2d, v13.2d, #32
        add v29.2d, v28.2d, v30.2d
        add v28.2d, v29.2d, v22.2d
        sub v29.2d, v22.2d, v30.2d
        ssra v29.2d, v28.2d, #32
        add v22.2d, v11.2d, v16.2d
        add v22.2d, v22.2d, v21.2d
        sub v21.2d, v21.2d, v16.2d
        ssra v21.2d, v22.2d, #32
        add v9.2d, v4.2d, v27.2d
        add v15.2d, v9.2d, v30.2d
        sub v30.2d, v30.2d, v27.2d
        ssra v30.2d, v15.2d, #32
        add v27.2d, v0.2d, v20.2d
        add v27.2d, v27.2d, v16.2d
        sub v16.2d, v16.2d, v20.2d
        ssra v16.2d, v27.2d, #32
        sli v25.2d, v26.2d, #32
        and v20.16b, v25.16b, v23.16b
        sli v19.2d, v31.2d, #32
        and v25.16b, v19.16b, v23.16b
        ssra v25.2d, v26.2d, #16
        sli v13.2d, v24.2d, #32
        and v19.16b, v13.16b, v23.16b
        ssra v19.2d, v31.2d, #16
        sli v28.2d, v29.2d, #32
        and v26.16b, v28.16b, v23.16b
        ssra v26.2d, v24.2d, #16
        sli v22.2d, v21.2d, #32
        and v31.16b, v22.16b, v23.16b
        ssra v31.2d, v29.2d, #16
        sli v15.2d, v30.2d, #32
        and v28.16b, v15.16b, v23.16b
        ssra v28.2d, v21.2d, #16
        sli v27.2d, v16.2d, #32
        and v24.16b, v27.16b, v23.16b
        ssra v24.2d, v30.2d, #16
        sli v17.2d, v18.2d, #32
        and v22.16b, v17.16b, v23.16b
        ssra v22.2d, v16.2d, #16
        stp q20, q25, [x28, #896]
        stp q19, q26, [x28, #928]
        stp q31, q28, [x28, #960]
        stp q24, q22, [x28, #992]
        ldr q29, [x28, #768]
        ext v21.16b, v29.16b, v20.16b, #8
        ldr q27, [x28, #784]
        ext v30.16b, v27.16b, v25.16b, #8
        ldr q18, [x28, #800]
        ext v17.16b, v18.16b, v19.16b, #8
        ldr q23, [x28, #816]
        ext v16.16b, v23.16b, v26.16b, #8
        ldr q5, [x28, #832]
        ext v3.16b, v5.16b, v31.16b, #8
        ldr q2, [x28, #848]
        ext v14.16b, v2.16b, v28.16b, #8
        ldr q8, [x28, #864]
        ext v1.16b, v8.16b, v24.16b, #8
        ldr q10, [x28, #880]
        ext v6.16b, v10.16b, v22.16b, #8
        movi v7.2d, #0xffffffffffffffff
        ushr v12.4s, v7.4s, #8
        uzp1 v11.4s, v21.4s, v3.4s
        and v4.16b, v11.16b, v12.16b
        shrn v21.2s, v21.2d, #24
        shrn2 v21.4s, v3.2d, #24
        uzp1 v9.4s, v30.4s, v14.4s
        and v0.16b, v9.16b, v12.16b
        shrn v30.2s, v30.2d, #24
        shrn2 v30.4s, v14.2d, #24
        uzp1 v13.4s, v17.4s, v1.4s
        and v15.16b, v13.16b, v12.16b
        shrn v17.2s, v17.2d, #24
        shrn2 v17.4s, v1.2d, #24
        uzp1 v7.4s, v16.4s, v6.4s
        and v11.16b, v7.16b, v12.16b
        shrn v16.2s, v16.2d, #24
        shrn2 v16.4s, v6.2d, #24
        ldr x1, [x28, #904]
        ldr x24, [x28, #920]
        ldr x30, [x28, #936]
        ldr x7, [x28, #952]
        ldr x25, [x28, #968]
        ldr x29, [x28, #984]
        ldr x19, [x28, #1000]
        ldr x14, [x28, #1016]
        sub x15, x1, x11, lsl #2
        sub x8, x24, x10, lsl #2
        sub x23, x30, x12, lsl #2
        sub x16, x7, x21, lsl #2
        sub x1, x25, x3, lsl #2
        sub x11, x29, x13, lsl #2
        sub x24, x19, x22, lsl #2
        sub x10, x14, x6, lsl #2
        and x30, x15, #0xffffffffffff
        and x12, x8, #0xffffffffffff
        and x7, x23, #0xffffffffffff
        and x21, x16, #0xffffffffffff
        ext v3.16b, v4.16b, v4.16b, #8
        and x25, x1, #0xffffffffffff
        and x3, x11, #0xffffffffffff
        sub v9.4s, v4.4s, v3.4s
        and x29, x24, #0xffffffffffff
        ext v14.16b, v21.16b, v21.16b, #8
        and x13, x10, #0xffffffffffff
        asr x19, x10, #48
        sub v13.4s, v21.4s, v14.4s
        add x22, x30, x19
        sub x14, x22, x19, lsl #32
        ext v1.16b, v0.16b, v0.16b, #8
        add x6, x12, x15, asr #48
        add x10, x7, x8, asr #48
        sub v7.4s, v0.4s, v1.4s
        add x30, x10, x19
        ext v6.16b, v30.16b, v30.16b, #8
        add x22, x30, x19, lsl #32
        add x12, x21, x23, asr #48
        sub v3.4s, v30.4s, v6.4s
        add x15, x25, x16, asr #48
        add x7, x3, x1, asr #48
        ext v14.16b, v15.16b, v15.16b, #8
        add x8, x29, x11, asr #48
        add x10, x13, x24, asr #48
        sub v1.4s, v15.4s, v14.4s
        str x14, [x28, #1792]
        ext v6.16b, v17.16b, v17.16b, #8
        ldr x30, [x28, #2224]
        str x30, [x28, #1800]
        ldr q14, [x28, #1792]
        shrn v22.2s, v14.2d, #24
        str x6, [x28, #1808]
        sub v6.4s, v17.4s, v6.4s
        str x20, [x28, #1816]
        ldr q10, [x28, #1808]
        shrn v24.2s, v10.2d, #24
        str x22, [x28, #1824]
        ext v8.16b, v11.16b, v11.16b, #8
        str x5, [x28, #1832]
        ldr q28, [x28, #1824]
        shrn v2.2s, v28.2d, #24
        str x12, [x28, #1840]
        sub v8.4s, v11.4s, v8.4s
        str x4, [x28, #1848]
        ldr q31, [x28, #1840]
        shrn v5.2s, v31.2d, #24
        ext v26.16b, v16.16b, v16.16b, #8
        str x15, [x28, #1856]
        str x2, [x28, #1864]
        ldr q23, [x28, #1856]
        uzp1 v14.4s, v14.4s, v23.4s
        and v14.16b, v14.16b, v12.16b
        shrn2 v22.4s, v23.2d, #24
        sub v23.4s, v16.4s, v26.4s
        str x7, [x28, #1872]
        str x17, [x28, #1880]
        ldr q26, [x28, #1872]
        uzp1 v10.4s, v10.4s, v26.4s
        and v10.16b, v10.16b, v12.16b
        shrn2 v24.4s, v26.2d, #24
        ext v26.16b, v14.16b, v14.16b, #8
        str x8, [x28, #1888]
        str x0, [x28, #1896]
        ldr q19, [x28, #1888]
        uzp1 v28.4s, v28.4s, v19.4s
        and v28.16b, v28.16b, v12.16b
        shrn2 v2.4s, v19.2d, #24
        sub v19.4s, v26.4s, v14.4s
        str x10, [x28, #1904]
        ext v26.16b, v22.16b, v22.16b, #8
        str x9, [x28, #1912]
        ldr q18, [x28, #1904]
        uzp1 v31.4s, v31.4s, v18.4s
        and v31.16b, v31.16b, v12.16b
        shrn2 v5.4s, v18.2d, #24
        lsl x19, x14, #12
        sub v18.4s, v26.4s, v22.4s
        lsl x21, x6, #12
        ext v26.16b, v10.16b, v10.16b, #8
        lsl x23, x22, #12
        lsl x25, x12, #12
        sub v26.4s, v26.4s, v10.4s
        lsl x16, x15, #12
        ext v12.16b, v24.16b, v24.16b, #8
        lsl x3, x7, #12
        lsl x1, x8, #12
        sub v12.4s, v12.4s, v24.4s
        lsl x29, x10, #12
        ext v25.16b, v28.16b, v28.16b, #8
        add x11, x6, x6
        sub v25.4s, v25.4s, v28.4s
        add x13, x22, x22
        add x24, x12, x12
        ext v27.16b, v2.16b, v2.16b, #8
        add x30, x15, x15
        sub v27.4s, v27.4s, v2.4s
        add x20, x7, x7
        add x5, x8, x8
        ext v20.16b, v31.16b, v31.16b, #8
        add x4, x10, x10
        sub v20.4s, v20.4s, v31.4s
        mul x2, x14, x14
        ext v29.16b, v5.16b, v5.16b, #8
        smulh x17, x19, x14
        sub x0, x2, x17, lsl #52
        sub v29.4s, v29.4s, v5.4s
        mul x9, x14, x11
        str q23, [x28, #3152]
        smull v23.2d, v4.2s, v14.2s
        smulh x2, x19, x11
        sub x11, x9, x2, lsl #52
        str q29, [x28, #3168]
        smull v29.2d, v4.2s, v22.2s
        add x9, x11, x17, lsl #4
        smlal v29.2d, v21.2s, v14.2s
        mul x11, x6, x6
        str q8, [x28, #3184]
        smull v8.2d, v4.2s, v10.2s
        smulh x17, x21, x6
        str x9, [x28, #2232]
        mul x9, x14, x13
        smlal v8.2d, v21.2s, v22.2s
        add x11, x11, x9
        smlal v8.2d, v0.2s, v14.2s
        smulh x9, x19, x13
        add x17, x17, x9
        str q20, [x28, #3200]
        smull v20.2d, v4.2s, v24.2s
        sub x9, x11, x17, lsl #52
        smlal v20.2d, v21.2s, v10.2s
        add x11, x9, x2, lsl #4
        smlal v20.2d, v0.2s, v22.2s
        mul x9, x14, x24
        smulh x2, x19, x24
        smlal v20.2d, v30.2s, v14.2s
        str x11, [x28, #2240]
        mul x11, x6, x13
        str q6, [x28, #3216]
        smull v6.2d, v4.2s, v28.2s
        add x9, x9, x11
        smulh x11, x21, x13
        smlal v6.2d, v21.2s, v24.2s
        add x13, x2, x11
        smlal v6.2d, v0.2s, v10.2s
        sub x2, x9, x13, lsl #52
        smlal v6.2d, v30.2s, v22.2s
        add x11, x2, x17, lsl #4
        mul x9, x22, x22
        smlal v6.2d, v15.2s, v14.2s
        smulh x2, x23, x22
        str q27, [x28, #3232]
        smull v27.2d, v4.2s, v2.2s
        mul x17, x14, x30
        add x9, x9, x17
        smlal v27.2d, v21.2s, v28.2s
        smulh x17, x19, x30
        smlal v27.2d, v0.2s, v24.2s
        add x2, x2, x17
        smlal v27.2d, v30.2s, v10.2s
        mul x17, x6, x24
        add x9, x9, x17
        smlal v27.2d, v15.2s, v22.2s
        smulh x17, x21, x24
        smlal v27.2d, v17.2s, v14.2s
        add x2, x2, x17
        sub x17, x9, x2, lsl #52
        str q27, [x28, #3248]
        smull v27.2d, v4.2s, v31.2s
        add x9, x17, x13, lsl #4
        smlal v27.2d, v21.2s, v2.2s
        mul x17, x14, x20
        smlal v27.2d, v0.2s, v28.2s
        smulh x13, x19, x20
        str x9, [x28, #2248]
        mul x9, x6, x30
        smlal v27.2d, v30.2s, v24.2s
        add x17, x17, x9
        smlal v27.2d, v15.2s, v10.2s
        smulh x9, x21, x30
        add x13, x13, x9
        smlal v27.2d, v17.2s, v22.2s
        mul x9, x22, x24
        smlal v27.2d, v11.2s, v14.2s
        add x17, x17, x9
        str q27, [x28, #3264]
        smull v27.2d, v4.2s, v5.2s
        smulh x9, x23, x24
        add x24, x13, x9
        smlal v27.2d, v21.2s, v31.2s
        sub x13, x17, x24, lsl #52
        smlal v27.2d, v0.2s, v2.2s
        add x9, x13, x2, lsl #4
        mul x17, x12, x12
        smlal v27.2d, v30.2s, v28.2s
        smulh x13, x25, x12
        smlal v27.2d, v15.2s, v24.2s
        mul x2, x14, x5
        smlal v27.2d, v17.2s, v10.2s
        add x17, x17, x2
        smulh x2, x19, x5
        smlal v27.2d, v11.2s, v22.2s
        add x13, x13, x2
        smlal v27.2d, v16.2s, v14.2s
        mul x2, x6, x20
        add x17, x17, x2
        str q27, [x28, #3280]
        smull v27.2d, v21.2s, v5.2s
        smulh x2, x21, x20
        smlal v27.2d, v0.2s, v31.2s
        add x13, x13, x2
        smlal v27.2d, v30.2s, v2.2s
        mul x2, x22, x30
        add x17, x17, x2
        smlal v27.2d, v15.2s, v28.2s
        smulh x2, x23, x30
        smlal v27.2d, v17.2s, v24.2s
        add x13, x13, x2
        sub x2, x17, x13, lsl #52
        smlal v27.2d, v11.2s, v10.2s
        add x17, x2, x24, lsl #4
        smlal v27.2d, v16.2s, v22.2s
        mul x2, x14, x4
        smlal2 v27.2d, v4.4s, v14.4s
        smulh x24, x19, x4
        mul x19, x6, x5
        str q1, [x28, #3296]
        smull v1.2d, v0.2s, v5.2s
        add x2, x2, x19
        smlal v1.2d, v30.2s, v31.2s
        smulh x19, x21, x5
        add x24, x24, x19
        smlal v1.2d, v15.2s, v2.2s
        mul x19, x22, x20
        smlal v1.2d, v17.2s, v28.2s
        add x2, x2, x19
        smlal v1.2d, v11.2s, v24.2s
        smulh x19, x23, x20
        add x24, x24, x19
        smlal v1.2d, v16.2s, v10.2s
        mul x19, x12, x30
        smlal2 v1.2d, v4.4s, v22.4s
        add x2, x2, x19
        smulh x19, x25, x30
        smlal2 v1.2d, v21.4s, v14.4s
        add x30, x24, x19
        str q25, [x28, #3312]
        smull v25.2d, v30.2s, v5.2s
        sub x24, x2, x30, lsl #52
        smlal v25.2d, v15.2s, v31.2s
        add x19, x24, x13, lsl #4
        mul x2, x15, x15
        smlal v25.2d, v17.2s, v2.2s
        smulh x24, x16, x15
        smlal v25.2d, v11.2s, v28.2s
        mul x13, x6, x4
        add x2, x2, x13
        smlal v25.2d, v16.2s, v24.2s
        smulh x13, x21, x4
        smlal2 v25.2d, v4.4s, v10.4s
        add x21, x24, x13
        smlal2 v25.2d, v21.4s, v22.4s
        mul x24, x22, x5
        add x13, x2, x24
        smlal2 v25.2d, v0.4s, v14.4s
        smulh x2, x23, x5
        str q6, [x28, #3328]
        smull v6.2d, v15.2s, v5.2s
        add x24, x21, x2
        mul x21, x12, x20
        smlal v6.2d, v17.2s, v31.2s
        add x2, x13, x21
        smlal v6.2d, v11.2s, v2.2s
        smulh x13, x25, x20
        smlal v6.2d, v16.2s, v28.2s
        add x21, x24, x13
        sub x24, x2, x21, lsl #52
        smlal2 v6.2d, v4.4s, v24.4s
        add x13, x24, x30, lsl #4
        smlal2 v6.2d, v21.4s, v10.4s
        mul x2, x22, x4
        smulh x24, x23, x4
        smlal2 v6.2d, v0.4s, v22.4s
        mul x30, x12, x5
        smlal2 v6.2d, v30.4s, v14.4s
        add x23, x2, x30
        str q3, [x28, #3344]
        smull v3.2d, v17.2s, v5.2s
        smulh x2, x25, x5
        add x30, x24, x2
        smlal v3.2d, v11.2s, v31.2s
        mul x24, x15, x20
        smlal v3.2d, v16.2s, v2.2s
        add x2, x23, x24
        smulh x23, x16, x20
        smlal2 v3.2d, v4.4s, v28.4s
        add x24, x30, x23
        smlal2 v3.2d, v21.4s, v24.4s
        sub x20, x2, x24, lsl #52
        smlal2 v3.2d, v0.4s, v10.4s
        add x30, x20, x21, lsl #4
        mul x23, x7, x7
        smlal2 v3.2d, v30.4s, v22.4s
        smulh x2, x3, x7
        smlal2 v3.2d, v15.4s, v14.4s
        mul x20, x12, x4
        add x21, x23, x20
        str q3, [x28, #3360]
        smull v3.2d, v11.2s, v5.2s
        smulh x23, x25, x4
        smlal v3.2d, v16.2s, v31.2s
        add x20, x2, x23
        smlal2 v3.2d, v4.4s, v2.4s
        mul x25, x15, x5
        add x2, x21, x25
        smlal2 v3.2d, v21.4s, v28.4s
        smulh x23, x16, x5
        smlal2 v3.2d, v0.4s, v24.4s
        add x21, x20, x23
        sub x25, x2, x21, lsl #52
        smlal2 v3.2d, v30.4s, v10.4s
        add x20, x25, x24, lsl #4
        smlal2 v3.2d, v15.4s, v22.4s
        mul x23, x15, x4
        smlal2 v3.2d, v17.4s, v14.4s
        smulh x2, x16, x4
        mul x25, x7, x5
        str q3, [x28, #3376]
        smull v3.2d, v16.2s, v5.2s
        add x24, x23, x25
        smlal2 v3.2d, v4.4s, v31.4s
        smulh x16, x3, x5
        add x23, x2, x16
        smlal2 v3.2d, v21.4s, v2.4s
        sub x25, x24, x23, lsl #52
        smlal2 v3.2d, v0.4s, v28.4s
        add x5, x25, x21, lsl #4
        mul x2, x8, x8
        smlal2 v3.2d, v30.4s, v24.4s
        smulh x16, x1, x8
        smlal2 v3.2d, v15.4s, v10.4s
        mul x24, x7, x4
        smlal2 v3.2d, v17.4s, v22.4s
        add x25, x2, x24
        smulh x21, x3, x4
        smlal2 v3.2d, v11.4s, v14.4s
        add x2, x16, x21
        smull2 v4.2d, v4.4s, v5.4s
        sub x24, x25, x2, lsl #52
        add x3, x24, x23, lsl #4
        smlal2 v4.2d, v21.4s, v31.4s
        mul x16, x8, x4
        smlal2 v4.2d, v0.4s, v2.4s
        smulh x21, x1, x4
        smlal2 v4.2d, v30.4s, v28.4s
        sub x25, x16, x21, lsl #52
        add x24, x25, x2, lsl #4
        smlal2 v4.2d, v15.4s, v24.4s
        mul x23, x10, x10
        smlal2 v4.2d, v17.4s, v10.4s
        smulh x1, x29, x10
        sub x4, x23, x1, lsl #52
        smlal2 v4.2d, v11.4s, v22.4s
        add x16, x4, x21, lsl #4
        smlal2 v4.2d, v16.4s, v14.4s
        lsl x25, x1, #4
        smull2 v21.2d, v21.4s, v5.4s
        ubfiz x2, x16, #32, #16
        add x29, x13, x16
        smlal2 v21.2d, v0.4s, v31.4s
        add x23, x29, x2
        smlal2 v21.2d, v30.4s, v2.4s
        add x4, x30, x16, asr #16
        ubfiz x21, x25, #32, #16
        smlal2 v21.2d, v15.4s, v28.4s
        add x1, x4, x25
        smlal2 v21.2d, v17.4s, v24.4s
        add x13, x1, x21
        smlal2 v21.2d, v11.4s, v10.4s
        add x29, x20, x25, asr #16
        add x2, x19, x25
        smlal2 v21.2d, v16.4s, v22.4s
        add x30, x2, x24
        smull2 v22.2d, v0.4s, v5.4s
        sub x4, x24, x25
        add x1, x4, x30, asr #32
        smlal2 v22.2d, v30.4s, v31.4s
        add x21, x0, x23
        smlal2 v22.2d, v15.4s, v2.4s
        add x20, x21, x1, asr #16
        smlal2 v22.2d, v17.4s, v28.4s
        neg x19, x23
        sub x2, x19, x1, asr #16
        smlal2 v22.2d, v11.4s, v24.4s
        add x25, x2, x20, asr #32
        smlal2 v22.2d, v16.4s, v10.4s
        ldr x4, [x28, #2232]
        add x0, x4, x13
        neg x21, x13
        smull2 v30.2d, v30.4s, v5.4s
        add x19, x21, x0, asr #32
        smlal2 v30.2d, v15.4s, v31.4s
        ldr x2, [x28, #2240]
        add x4, x2, x29
        smlal2 v30.2d, v17.4s, v2.4s
        add x21, x4, x23
        add x2, x21, x1, asr #16
        smlal2 v30.2d, v11.4s, v28.4s
        sub x4, x23, x29
        smlal2 v30.2d, v16.4s, v24.4s
        add x21, x4, x1, asr #16
        add x23, x21, x2, asr #32
        smull2 v24.2d, v15.4s, v5.4s
        add x4, x11, x5
        smlal2 v24.2d, v17.4s, v31.4s
        add x21, x4, x13
        smlal2 v24.2d, v11.4s, v2.4s
        sub x11, x13, x5
        add x4, x11, x21, asr #32
        smlal2 v24.2d, v16.4s, v28.4s
        ldr x13, [x28, #2248]
        add x11, x13, x3
        smull2 v28.2d, v17.4s, v5.4s
        add x13, x11, x29
        sub x11, x29, x3
        smlal2 v28.2d, v11.4s, v31.4s
        add x29, x11, x13, asr #32
        smlal2 v28.2d, v16.4s, v2.4s
        add x11, x9, x24
        smull2 v17.2d, v11.4s, v5.4s
        add x9, x11, x5
        sub x11, x5, x24
        smlal2 v17.2d, v16.4s, v31.4s
        add x5, x11, x9, asr #32
        smull2 v31.2d, v16.4s, v5.4s
        add x24, x17, x16
        add x11, x24, x3
        add v16.2d, v27.2d, v23.2d
        sub x17, x3, x16
        smlal v16.2d, v9.2s, v19.2s
        add x24, x17, x11, asr #32
        add v14.2d, v1.2d, v29.2d
        and x3, x20, #0xffffffff
        bfi x3, x25, #32, #16
        smlal v14.2d, v9.2s, v18.2s
        and x16, x0, #0xffffffff
        smlal v14.2d, v13.2s, v19.2s
        bfi x16, x19, #32, #16
        add x17, x16, x25, asr #16
        add v0.2d, v25.2d, v8.2d
        and x20, x2, #0xffffffff
        smlal v0.2d, v9.2s, v26.2s
        bfi x20, x23, #32, #16
        smlal v0.2d, v13.2s, v18.2s
        add x0, x20, x19, asr #16
        and x16, x21, #0xffffffff
        smlal v0.2d, v7.2s, v19.2s
        bfi x16, x4, #32, #16
        add v10.2d, v6.2d, v20.2d
        add x25, x16, x23, asr #16
        and x2, x13, #0xffffffff
        smlal v10.2d, v9.2s, v12.2s
        bfi x2, x29, #32, #16
        smlal v10.2d, v13.2s, v26.2s
        add x20, x2, x4, asr #16
        smlal v10.2d, v7.2s, v18.2s
        and x19, x9, #0xffffffff
        bfi x19, x5, #32, #16
        ldr q15, [x28, #3344]
        smlal v10.2d, v15.2s, v19.2s
        add x21, x19, x29, asr #16
        ldr q2, [x28, #3360]
        ldr q11, [x28, #3328]
        add v5.2d, v2.2d, v11.2d
        and x16, x11, #0xffffffff
        bfi x16, x24, #32, #16
        str q0, [x28, #3392]
        ldr q0, [x28, #3312]
        smlal v5.2d, v9.2s, v0.2s
        add x23, x16, x5, asr #16
        smlal v5.2d, v13.2s, v12.2s
        and x13, x30, #0xffffffff
        smlal v5.2d, v7.2s, v26.2s
        bfi x13, x1, #32, #16
        add x2, x13, x24, asr #16
        smlal v5.2d, v15.2s, v18.2s
        ldp x4, x9, [x28, #128]
        str q10, [x28, #3408]
        ldr q10, [x28, #3296]
        smlal v5.2d, v10.2s, v19.2s
        ldp x19, x29, [x28, #144]
        ldp x11, x16, [x28, #160]
        str q5, [x28, #3424]
        ldr q5, [x28, #3376]
        str q16, [x28, #3440]
        ldr q16, [x28, #3248]
        str q14, [x28, #3456]
        add v14.2d, v5.2d, v16.2d
        ldp x5, x30, [x28, #176]
        ldr q11, [x28, #3232]
        smlal v14.2d, v9.2s, v11.2s
        lsl x1, x4, #12
        lsl x13, x9, #12
        smlal v14.2d, v13.2s, v0.2s
        lsl x24, x19, #12
        smlal v14.2d, v7.2s, v12.2s
        lsl x10, x29, #12
        lsl x8, x11, #12
        smlal v14.2d, v15.2s, v26.2s
        lsl x7, x16, #12
        lsl x15, x5, #12
        smlal v14.2d, v10.2s, v18.2s
        lsl x12, x30, #12
        ldr q16, [x28, #3216]
        smlal v14.2d, v16.2s, v19.2s
        mul x22, x4, x3
        smulh x6, x1, x3
        str q14, [x28, #3472]
        ldr q14, [x28, #3264]
        str q8, [x28, #3488]
        add v8.2d, v3.2d, v14.2d
        sub x22, x22, x6, lsl #52
        mul x14, x4, x17
        ldr q14, [x28, #3200]
        smlal v8.2d, v9.2s, v14.2s
        str x22, [x28, #2256]
        smulh x22, x1, x17
        smlal v8.2d, v13.2s, v11.2s
        str x12, [x28, #2264]
        mul x12, x9, x3
        add x14, x14, x12
        smlal v8.2d, v7.2s, v0.2s
        smulh x12, x13, x3
        smlal v8.2d, v15.2s, v12.2s
        add x22, x22, x12
        sub x12, x14, x22, lsl #52
        smlal v8.2d, v10.2s, v26.2s
        add x14, x12, x6, lsl #4
        mul x12, x4, x0
        smlal v8.2d, v16.2s, v18.2s
        smulh x6, x1, x0
        str q20, [x28, #3504]
        ldr q20, [x28, #3184]
        smlal v8.2d, v20.2s, v19.2s
        str x14, [x28, #2272]
        mul x14, x9, x17
        add x12, x12, x14
        str q8, [x28, #3520]
        ldr q8, [x28, #3280]
        str q23, [x28, #3536]
        add v23.2d, v4.2d, v8.2d
        smulh x14, x13, x17
        add x6, x6, x14
        str q4, [x28, #3552]
        ldr q4, [x28, #3168]
        smlal v23.2d, v9.2s, v4.2s
        mul x14, x19, x3
        smlal v23.2d, v13.2s, v14.2s
        add x12, x12, x14
        smulh x14, x24, x3
        smlal v23.2d, v7.2s, v11.2s
        add x6, x6, x14
        sub x14, x12, x6, lsl #52
        smlal v23.2d, v15.2s, v0.2s
        add x12, x14, x22, lsl #4
        smlal v23.2d, v10.2s, v12.2s
        mul x14, x4, x25
        smulh x22, x1, x25
        smlal v23.2d, v16.2s, v26.2s
        str x12, [x28, #2280]
        mul x12, x9, x0
        add x14, x14, x12
        smlal v23.2d, v20.2s, v18.2s
        smulh x12, x13, x0
        ldr q9, [x28, #3152]
        smlal v23.2d, v9.2s, v19.2s
        add x22, x22, x12
        mul x12, x19, x17
        add v19.2d, v27.2d, v21.2d
        add x14, x14, x12
        smulh x12, x24, x17
        smlal v19.2d, v13.2s, v4.2s
        add x22, x22, x12
        smlal v19.2d, v7.2s, v14.2s
        mul x12, x29, x3
        add x14, x14, x12
        smlal v19.2d, v15.2s, v11.2s
        smulh x12, x10, x3
        add x22, x22, x12
        smlal v19.2d, v10.2s, v0.2s
        sub x12, x14, x22, lsl #52
        smlal v19.2d, v16.2s, v12.2s
        add x14, x12, x6, lsl #4
        mul x12, x4, x20
        smlal v19.2d, v20.2s, v26.2s
        smulh x6, x1, x20
        smlal v19.2d, v9.2s, v18.2s
        str x14, [x28, #2288]
        mul x14, x9, x25
        add x12, x12, x14
        add v27.2d, v1.2d, v22.2d
        smulh x14, x13, x25
        add x6, x6, x14
        smlal v27.2d, v7.2s, v4.2s
        mul x14, x19, x0
        smlal v27.2d, v15.2s, v14.2s
        add x12, x12, x14
        smulh x14, x24, x0
        smlal v27.2d, v10.2s, v11.2s
        add x6, x6, x14
        mul x14, x29, x17
        smlal v27.2d, v16.2s, v0.2s
        add x12, x12, x14
        smlal v27.2d, v20.2s, v12.2s
        smulh x14, x10, x17
        add x6, x6, x14
        smlal v27.2d, v9.2s, v26.2s
        mul x14, x11, x3
        add x12, x12, x14
        add v18.2d, v25.2d, v30.2d
        smulh x14, x8, x3
        smlal v18.2d, v15.2s, v4.2s
        add x6, x6, x14
        sub x14, x12, x6, lsl #52
        smlal v18.2d, v10.2s, v14.2s
        add x12, x14, x22, lsl #4
        mul x14, x4, x21
        smlal v18.2d, v16.2s, v11.2s
        smulh x22, x1, x21
        smlal v18.2d, v20.2s, v0.2s
        str x12, [x28, #2296]
        mul x12, x9, x20
        add x14, x14, x12
        smlal v18.2d, v9.2s, v12.2s
        smulh x12, x13, x20
        add x22, x22, x12
        add v26.2d, v6.2d, v24.2d
        mul x12, x19, x25
        smlal v26.2d, v10.2s, v4.2s
        add x14, x14, x12
        smulh x12, x24, x25
        smlal v26.2d, v16.2s, v14.2s
        add x22, x22, x12
        mul x12, x29, x0
        smlal v26.2d, v20.2s, v11.2s
        add x14, x14, x12
        smlal v26.2d, v9.2s, v0.2s
        smulh x12, x10, x0
        add x22, x22, x12
        add v25.2d, v2.2d, v28.2d
        mul x12, x11, x17
        add x14, x14, x12
        smlal v25.2d, v16.2s, v4.2s
        smulh x12, x8, x17
        smlal v25.2d, v20.2s, v14.2s
        add x22, x22, x12
        mul x12, x16, x3
        smlal v25.2d, v9.2s, v11.2s
        add x14, x14, x12
        add v16.2d, v5.2d, v17.2d
        smulh x12, x7, x3
        add x22, x22, x12
        smlal v16.2d, v20.2s, v4.2s
        sub x12, x14, x22, lsl #52
        add x14, x12, x6, lsl #4
        smlal v16.2d, v9.2s, v14.2s
        mul x12, x4, x23
        add v20.2d, v3.2d, v31.2d
        smulh x6, x1, x23
        str x14, [x28, #2304]
        mul x14, x9, x21
        smlal v20.2d, v9.2s, v4.2s
        add x12, x12, x14
        smulh x14, x13, x21
        shl v13.2d, v29.2d, #40
        add x6, x6, x14
        ldr q1, [x28, #3536]
        usra v1.2d, v13.2d, #16
        mul x14, x19, x20
        add x12, x12, x14
        ldr q7, [x28, #3504]
        shl v15.2d, v7.2d, #40
        smulh x14, x24, x20
        add x6, x6, x14
        ldr q12, [x28, #3488]
        usra v12.2d, v15.2d, #16
        mul x14, x29, x25
        ssra v12.2d, v29.2d, #24
        add x12, x12, x14
        smulh x14, x10, x25
        ldr q29, [x28, #3248]
        shl v6.2d, v29.2d, #40
        add x6, x6, x14
        mul x14, x11, x0
        ldr q10, [x28, #3328]
        usra v10.2d, v6.2d, #16
        add x12, x12, x14
        ssra v10.2d, v7.2d, #24
        smulh x14, x8, x0
        add x6, x6, x14
        shl v0.2d, v8.2d, #40
        mul x14, x16, x17
        add x12, x12, x14
        ldr q2, [x28, #3264]
        usra v2.2d, v0.2d, #16
        smulh x14, x7, x17
        ssra v2.2d, v29.2d, #24
        add x6, x6, x14
        mul x14, x5, x3
        ldr q29, [x28, #3456]
        shl v11.2d, v29.2d, #40
        add x12, x12, x14
        smulh x14, x15, x3
        ldr q5, [x28, #3440]
        usra v5.2d, v11.2d, #16
        add x6, x6, x14
        ssra v5.2d, v8.2d, #24
        sub x14, x12, x6, lsl #52
        add x12, x14, x22, lsl #4
        ldr q14, [x28, #3408]
        shl v3.2d, v14.2d, #40
        mul x14, x4, x2
        smulh x22, x1, x2
        ldr q9, [x28, #3392]
        usra v9.2d, v3.2d, #16
        mul x4, x9, x23
        ssra v9.2d, v29.2d, #24
        add x1, x14, x4
        smulh x14, x13, x23
        ldr q29, [x28, #3472]
        shl v4.2d, v29.2d, #40
        add x4, x22, x14
        ldr q13, [x28, #3424]
        usra v13.2d, v4.2d, #16
        mul x22, x19, x21
        add x14, x1, x22
        ssra v13.2d, v14.2d, #24
        smulh x1, x24, x21
        add x22, x4, x1
        shl v15.2d, v23.2d, #40
        mul x4, x29, x20
        ldr q6, [x28, #3520]
        usra v6.2d, v15.2d, #16
        add x1, x14, x4
        smulh x14, x10, x20
        ssra v6.2d, v29.2d, #24
        add x4, x22, x14
        mul x22, x11, x25
        shl v29.2d, v27.2d, #40
        add x14, x1, x22
        usra v19.2d, v29.2d, #16
        smulh x1, x8, x25
        add x22, x4, x1
        ssra v19.2d, v23.2d, #24
        mul x4, x16, x0
        add x1, x14, x4
        shl v29.2d, v26.2d, #40
        smulh x14, x7, x0
        usra v18.2d, v29.2d, #16
        add x4, x22, x14
        mul x22, x5, x17
        ssra v18.2d, v27.2d, #24
        add x14, x1, x22
        smulh x1, x15, x17
        shl v23.2d, v16.2d, #40
        add x22, x4, x1
        usra v25.2d, v23.2d, #16
        mul x4, x30, x3
        add x1, x14, x4
        ssra v25.2d, v26.2d, #24
        ldr x14, [x28, #2264]
        smulh x4, x14, x3
        add x22, x22, x4
        ldr q29, [x28, #3552]
        shl v27.2d, v29.2d, #40
        sub x4, x1, x22, lsl #52
        usra v20.2d, v27.2d, #16
        add x1, x4, x6, lsl #4
        mul x4, x9, x2
        ssra v20.2d, v16.2d, #24
        smulh x6, x13, x2
        mul x9, x19, x23
        shl v23.2d, v22.2d, #40
        add x13, x4, x9
        usra v21.2d, v23.2d, #16
        smulh x4, x24, x23
        add x9, x6, x4
        ssra v21.2d, v29.2d, #24
        mul x6, x29, x21
        add x4, x13, x6
        shl v26.2d, v24.2d, #40
        smulh x13, x10, x21
        usra v30.2d, v26.2d, #16
        add x6, x9, x13
        mul x9, x11, x20
        ssra v30.2d, v22.2d, #24
        add x13, x4, x9
        shl v27.2d, v17.2d, #40
        smulh x4, x8, x20
        add x9, x6, x4
        usra v28.2d, v27.2d, #16
        mul x6, x16, x25
        add x4, x13, x6
        ssra v28.2d, v24.2d, #24
        smulh x13, x7, x25
        ssra v31.2d, v17.2d, #24
        add x6, x9, x13
        mul x9, x5, x0
        movi v16.2d, #0xffffffffffffffff
        add x13, x4, x9
        smulh x4, x15, x0
        ushr v23.2d, v16.2d, #16
        add x9, x6, x4
        add v29.2d, v19.2d, v28.2d
        mul x6, x30, x17
        add x4, x13, x6
        shl v26.2d, v28.2d, #48
        smulh x13, x14, x17
        add x6, x9, x13
        usra v29.2d, v26.2d, #16
        sub x9, x4, x6, lsl #52
        ssra v18.2d, v28.2d, #16
        add x13, x9, x22, lsl #4
        mul x4, x19, x2
        add v22.2d, v18.2d, v31.2d
        smulh x9, x24, x2
        mul x22, x29, x23
        shl v27.2d, v31.2d, #48
        add x19, x4, x22
        usra v22.2d, v27.2d, #16
        smulh x24, x10, x23
        add x4, x9, x24
        ssra v25.2d, v31.2d, #16
        mul x22, x11, x21
        add x9, x19, x22
        add v24.2d, v6.2d, v31.2d
        smulh x24, x8, x21
        add v17.2d, v24.2d, v30.2d
        add x19, x4, x24
        mul x22, x16, x20
        sub v16.2d, v30.2d, v31.2d
        add x4, x9, x22
        smulh x24, x7, x20
        ssra v16.2d, v17.2d, #32
        add x9, x19, x24
        sshr v19.2d, v16.2d, #16
        mul x22, x5, x25
        add x19, x4, x22
        add v26.2d, v1.2d, v29.2d
        smulh x24, x15, x25
        add x4, x9, x24
        add v18.2d, v26.2d, v19.2d
        mul x22, x30, x0
        sshr v27.2d, v18.2d, #32
        add x9, x19, x22
        smulh x24, x14, x0
        add v24.2d, v29.2d, v19.2d
        add x19, x4, x24
        sub v31.2d, v27.2d, v24.2d
        sub x22, x9, x19, lsl #52
        add x4, x22, x6, lsl #4
        add v26.2d, v12.2d, v22.2d
        mul x24, x29, x2
        smulh x9, x10, x2
        sshr v27.2d, v26.2d, #32
        mul x22, x11, x23
        sub v24.2d, v27.2d, v22.2d
        add x6, x24, x22
        smulh x29, x8, x23
        add v27.2d, v10.2d, v25.2d
        add x10, x9, x29
        mul x24, x16, x21
        add v27.2d, v27.2d, v29.2d
        add x22, x6, x24
        add v27.2d, v27.2d, v19.2d
        smulh x9, x7, x21
        add x29, x10, x9
        sub v29.2d, v29.2d, v25.2d
        mul x6, x5, x20
        add x24, x22, x6
        add v29.2d, v29.2d, v19.2d
        smulh x10, x15, x20
        ssra v29.2d, v27.2d, #32
        add x9, x29, x10
        mul x22, x30, x25
        add v19.2d, v2.2d, v20.2d
        add x6, x24, x22
        smulh x29, x14, x25
        add v19.2d, v19.2d, v22.2d
        add x10, x9, x29
        sub v22.2d, v22.2d, v20.2d
        sub x24, x6, x10, lsl #52
        add x22, x24, x19, lsl #4
        ssra v22.2d, v19.2d, #32
        mul x9, x11, x2
        smulh x29, x8, x2
        add v7.2d, v5.2d, v21.2d
        mul x6, x16, x23
        add v0.2d, v7.2d, v25.2d
        add x24, x9, x6
        smulh x19, x7, x23
        sub v25.2d, v25.2d, v21.2d
        add x11, x29, x19
        mul x8, x5, x21
        ssra v25.2d, v0.2d, #32
        add x9, x24, x8
        add v11.2d, v9.2d, v30.2d
        smulh x6, x15, x21
        add x29, x11, x6
        add v8.2d, v11.2d, v20.2d
        mul x19, x30, x20
        add x24, x9, x19
        sub v20.2d, v20.2d, v30.2d
        smulh x8, x14, x20
        ssra v20.2d, v8.2d, #32
        add x11, x29, x8
        sub x6, x24, x11, lsl #52
        add v30.2d, v13.2d, v28.2d
        add x9, x6, x10, lsl #4
        add v30.2d, v30.2d, v21.2d
        mul x19, x16, x2
        smulh x29, x7, x2
        sub v21.2d, v21.2d, v28.2d
        mul x8, x5, x23
        add x24, x19, x8
        ssra v21.2d, v30.2d, #32
        smulh x6, x15, x23
        sli v18.2d, v31.2d, #32
        add x10, x29, x6
        mul x16, x30, x21
        and v28.16b, v18.16b, v23.16b
        add x7, x24, x16
        smulh x19, x14, x21
        sli v26.2d, v24.2d, #32
        add x8, x10, x19
        and v18.16b, v26.16b, v23.16b
        sub x29, x7, x8, lsl #52
        add x6, x29, x11, lsl #4
        ssra v18.2d, v31.2d, #16
        mul x24, x5, x2
        smulh x16, x15, x2
        sli v27.2d, v29.2d, #32
        mul x10, x30, x23
        and v26.16b, v27.16b, v23.16b
        add x19, x24, x10
        smulh x7, x14, x23
        ssra v26.2d, v24.2d, #16
        add x29, x16, x7
        sub x11, x19, x29, lsl #52
        sli v19.2d, v22.2d, #32
        add x5, x11, x8, lsl #4
        and v31.16b, v19.16b, v23.16b
        mul x15, x30, x2
        smulh x24, x14, x2
        ssra v31.2d, v29.2d, #16
        sub x10, x15, x24, lsl #52
        add x16, x10, x29, lsl #4
        sli v0.2d, v25.2d, #32
        lsl x7, x24, #4
        and v27.16b, v0.16b, v23.16b
        ubfiz x19, x16, #32, #16
        add x11, x13, x16
        ssra v27.2d, v22.2d, #16
        add x8, x11, x19
        add x30, x4, x16, asr #16
        sli v8.2d, v20.2d, #32
        ubfiz x14, x7, #32, #16
        and v24.16b, v8.16b, v23.16b
        add x15, x30, x7
        add x10, x15, x14
        ssra v24.2d, v25.2d, #16
        add x29, x22, x7, asr #16
        add x24, x1, x7
        sli v30.2d, v21.2d, #32
        add x13, x24, x5
        and v19.16b, v30.16b, v23.16b
        sub x11, x5, x7
        add x19, x11, x13, asr #32
        ssra v19.2d, v20.2d, #16
        ldr x4, [x28, #2256]
        add x30, x4, x8
        sli v17.2d, v16.2d, #32
        add x15, x30, x19, asr #16
        neg x14, x8
        and v29.16b, v17.16b, v23.16b
        sub x22, x14, x19, asr #16
        add x1, x22, x15, asr #32
        ssra v29.2d, v21.2d, #16
        ldr x24, [x28, #2272]
        add x7, x24, x10
        str q28, [x28, #1152]
        neg x11, x10
        add x4, x11, x7, asr #32
        str q18, [x28, #1168]
        ldr x30, [x28, #2280]
        add x14, x30, x29
        add x22, x14, x8
        str q26, [x28, #1184]
        add x24, x22, x19, asr #16
        str q31, [x28, #1200]
        sub x11, x8, x29
        add x30, x11, x19, asr #16
        str q27, [x28, #1216]
        add x14, x30, x24, asr #32
        ldr x22, [x28, #2288]
        add x8, x22, x9
        str q24, [x28, #1232]
        add x11, x8, x10
        str q19, [x28, #1248]
        sub x30, x10, x9
        add x22, x30, x11, asr #32
        str q29, [x28, #1264]
        ldr x8, [x28, #2296]
        add x10, x8, x6
        add x30, x10, x29
        ldp q22, q25, [x27, #0]
        sub x8, x29, x6
        ldp q30, q20, [x27, #32]
        add x10, x8, x30, asr #32
        ldr x29, [x28, #2304]
        add x8, x29, x5
        ldp q16, q17, [x27, #128]
        add x29, x8, x9
        sub x8, x9, x5
        ldp q23, q21, [x27, #160]
        add x9, x8, x29, asr #32
        trn1 v28.2d, v22.2d, v16.2d
        add x5, x12, x16
        add x8, x5, x6
        trn2 v18.2d, v22.2d, v16.2d
        sub x12, x6, x16
        add x5, x12, x8, asr #32
        trn1 v26.2d, v25.2d, v17.2d
        and x6, x15, #0xffffffff
        trn2 v31.2d, v25.2d, v17.2d
        bfi x6, x1, #32, #16
        and x16, x7, #0xffffffff
        trn1 v27.2d, v30.2d, v23.2d
        bfi x16, x4, #32, #16
        trn2 v24.2d, v30.2d, v23.2d
        add x12, x16, x1, asr #16
        and x15, x24, #0xffffffff
        trn1 v19.2d, v20.2d, v21.2d
        bfi x15, x14, #32, #16
        add x7, x15, x4, asr #16
        trn2 v29.2d, v20.2d, v21.2d
        and x16, x11, #0xffffffff
        bfi x16, x22, #32, #16
        add x1, x16, x14, asr #16
        and x24, x30, #0xffffffff
        bfi x24, x10, #32, #16
        movi v22.2d, #0xffffffffffffffff
        add x15, x24, x22, asr #16
        ushr v16.4s, v22.4s, #8
        and x4, x29, #0xffffffff
        bfi x4, x9, #32, #16
        uzp1 v25.4s, v28.4s, v27.4s
        add x11, x4, x10, asr #16
        and x16, x8, #0xffffffff
        and v17.16b, v25.16b, v16.16b
        bfi x16, x5, #32, #16
        shrn v30.2s, v28.2d, #24
        add x14, x16, x9, asr #16
        and x30, x13, #0xffffffff
        shrn2 v30.4s, v27.2d, #24
        bfi x30, x19, #32, #16
        add x24, x30, x5, asr #16
        uzp1 v23.4s, v18.4s, v24.4s
        stp x6, x12, [x28, #128]
        and v20.16b, v23.16b, v16.16b
        stp x7, x1, [x28, #144]
        ldp q21, q22, [x28, #128]
        stp x15, x11, [x28, #160]
        shrn v25.2s, v18.2d, #24
        stp x14, x24, [x28, #176]
        ldp q28, q27, [x28, #160]
        shrn2 v25.4s, v24.2d, #24
        uzp1 v23.4s, v26.4s, v19.4s
        and v18.16b, v23.16b, v16.16b
        shrn v24.2s, v26.2d, #24
        shrn2 v24.4s, v19.2d, #24
        uzp1 v23.4s, v31.4s, v29.4s
        and v26.16b, v23.16b, v16.16b
        shrn v19.2s, v31.2d, #24
        shrn2 v19.4s, v29.2d, #24
        uzp1 v23.4s, v21.4s, v22.4s
        and v3.16b, v23.16b, v16.16b
        shrn v4.2s, v21.2d, #24
        shrn2 v4.4s, v22.2d, #24
        uzp1 v31.4s, v28.4s, v27.4s
        and v14.16b, v31.16b, v16.16b
        shrn v15.2s, v28.2d, #24
        shrn2 v15.4s, v27.2d, #24
        sub v6.4s, v14.4s, v3.4s
        sub v1.4s, v15.4s, v4.4s
        ext v29.16b, v17.16b, v17.16b, #8
        sub v23.4s, v17.4s, v29.4s
        ext v21.16b, v30.16b, v30.16b, #8
        sub v22.4s, v30.4s, v21.4s
        ext v31.16b, v20.16b, v20.16b, #8
        sub v16.4s, v20.4s, v31.4s
        ext v28.16b, v25.16b, v25.16b, #8
        sub v27.4s, v25.4s, v28.4s
        ext v29.16b, v18.16b, v18.16b, #8
        sub v21.4s, v18.4s, v29.4s
        ext v31.16b, v24.16b, v24.16b, #8
        sub v28.4s, v24.4s, v31.4s
        ext v29.16b, v26.16b, v26.16b, #8
        sub v31.4s, v26.4s, v29.4s
        ext v29.16b, v19.16b, v19.16b, #8
        sub v29.4s, v19.4s, v29.4s
        smull v12.2d, v17.2s, v3.s[0]
        smull v10.2d, v17.2s, v4.s[0]
        smlal v10.2d, v30.2s, v3.s[0]
        smull v2.2d, v17.2s, v3.s[1]
        smlal v2.2d, v30.2s, v4.s[0]
        smlal v2.2d, v20.2s, v3.s[0]
        smull v5.2d, v17.2s, v4.s[1]
        smlal v5.2d, v30.2s, v3.s[1]
        smlal v5.2d, v20.2s, v4.s[0]
        smlal v5.2d, v25.2s, v3.s[0]
        smull v7.2d, v17.2s, v3.s[2]
        ldr x22, [x28, #1152]
        smlal v7.2d, v30.2s, v4.s[1]
        ldr x29, [x28, #1160]
        smlal v7.2d, v20.2s, v3.s[1]
        ldr x4, [x28, #1168]
        ldr x10, [x28, #1176]
        smlal v7.2d, v25.2s, v4.s[0]
        ldr x8, [x28, #1184]
        ldr x16, [x28, #1192]
        smlal v7.2d, v18.2s, v3.s[0]
        ldr x9, [x28, #1200]
        ldr x13, [x28, #1208]
        smull v9.2d, v17.2s, v4.s[2]
        ldr x19, [x28, #1216]
        smlal v9.2d, v30.2s, v3.s[2]
        ldr x30, [x28, #1224]
        ldr x5, [x28, #1232]
        smlal v9.2d, v20.2s, v4.s[1]
        ldr x6, [x28, #1240]
        ldr x12, [x28, #1248]
        smlal v9.2d, v25.2s, v3.s[1]
        ldr x7, [x28, #1256]
        ldr x1, [x28, #1264]
        smlal v9.2d, v18.2s, v4.s[0]
        ldr x15, [x28, #1272]
        smlal v9.2d, v24.2s, v3.s[0]
        add x11, x22, x29, lsl #2
        add x14, x4, x10, lsl #2
        smull v11.2d, v17.2s, v3.s[3]
        add x24, x8, x16, lsl #2
        add x22, x9, x13, lsl #2
        smlal v11.2d, v30.2s, v4.s[2]
        add x4, x19, x30, lsl #2
        add x8, x5, x6, lsl #2
        smlal v11.2d, v20.2s, v3.s[2]
        add x9, x12, x7, lsl #2
        smlal v11.2d, v25.2s, v4.s[1]
        add x19, x1, x15, lsl #2
        and x5, x11, #0xffffffffffff
        smlal v11.2d, v18.2s, v3.s[1]
        and x12, x14, #0xffffffffffff
        and x1, x24, #0xffffffffffff
        smlal v11.2d, v24.2s, v4.s[0]
        str x2, [x28, #2312]
        and x2, x22, #0xffffffffffff
        smlal v11.2d, v26.2s, v3.s[0]
        str x23, [x28, #2320]
        and x23, x4, #0xffffffffffff
        str x21, [x28, #2328]
        and x21, x8, #0xffffffffffff
        smull v13.2d, v17.2s, v4.s[3]
        str x20, [x28, #2336]
        and x20, x9, #0xffffffffffff
        str x25, [x28, #2344]
        and x25, x19, #0xffffffffffff
        smlal v13.2d, v30.2s, v3.s[3]
        asr x19, x19, #48
        add x5, x5, x19
        smlal v13.2d, v20.2s, v4.s[2]
        sub x5, x5, x19, lsl #32
        smlal v13.2d, v25.2s, v3.s[2]
        add x12, x12, x11, asr #48
        add x11, x1, x14, asr #48
        smlal v13.2d, v18.2s, v4.s[1]
        add x1, x11, x19
        add x14, x1, x19, lsl #32
        smlal v13.2d, v24.2s, v3.s[1]
        add x11, x2, x24, asr #48
        add x1, x23, x22, asr #48
        smlal v13.2d, v26.2s, v4.s[0]
        add x19, x21, x4, asr #48
        smlal v13.2d, v19.2s, v3.s[0]
        add x2, x20, x8, asr #48
        add x24, x25, x9, asr #48
        smull v0.2d, v30.2s, v4.s[3]
        add x23, x5, x29, lsl #2
        add x22, x12, x10, lsl #2
        smlal v0.2d, v20.2s, v3.s[3]
        add x21, x14, x16, lsl #2
        add x4, x11, x13, lsl #2
        smlal v0.2d, v25.2s, v4.s[2]
        add x20, x1, x30, lsl #2
        smlal v0.2d, v18.2s, v3.s[2]
        add x8, x19, x6, lsl #2
        add x25, x2, x7, lsl #2
        smlal v0.2d, v24.2s, v4.s[1]
        add x9, x24, x15, lsl #2
        and x29, x23, #0xffffffffffff
        smlal v0.2d, v26.2s, v3.s[1]
        and x10, x22, #0xffffffffffff
        and x16, x21, #0xffffffffffff
        smlal v0.2d, v19.2s, v4.s[0]
        and x13, x4, #0xffffffffffff
        smlal2 v0.2d, v17.4s, v14.s[0]
        and x30, x20, #0xffffffffffff
        and x6, x8, #0xffffffffffff
        smull v8.2d, v20.2s, v4.s[3]
        and x7, x25, #0xffffffffffff
        and x15, x9, #0xffffffffffff
        smlal v8.2d, v25.2s, v3.s[3]
        asr x9, x9, #48
        add x29, x29, x9
        smlal v8.2d, v18.2s, v4.s[2]
        sub x29, x29, x9, lsl #32
        smlal v8.2d, v24.2s, v3.s[2]
        add x10, x10, x23, asr #48
        add x23, x16, x22, asr #48
        smlal v8.2d, v26.2s, v4.s[1]
        add x16, x23, x9
        add x22, x16, x9, lsl #32
        smlal v8.2d, v19.2s, v3.s[1]
        add x23, x13, x21, asr #48
        add x16, x30, x4, asr #48
        smlal2 v8.2d, v17.4s, v15.s[0]
        add x9, x6, x20, asr #48
        smlal2 v8.2d, v30.4s, v14.s[0]
        add x13, x7, x8, asr #48
        add x21, x15, x25, asr #48
        str q29, [x28, #3568]
        smull v29.2d, v25.2s, v4.s[3]
        str x5, [x28, #1280]
        str x29, [x28, #1288]
        smlal v29.2d, v18.2s, v3.s[3]
        str x12, [x28, #1296]
        smlal v29.2d, v24.2s, v4.s[2]
        str x10, [x28, #1304]
        str x14, [x28, #1312]
        smlal v29.2d, v26.2s, v3.s[2]
        str x22, [x28, #1320]
        str x11, [x28, #1328]
        smlal v29.2d, v19.2s, v4.s[1]
        str x23, [x28, #1336]
        str x1, [x28, #1344]
        smlal2 v29.2d, v17.4s, v14.s[1]
        str x16, [x28, #1352]
        smlal2 v29.2d, v30.4s, v15.s[0]
        str x19, [x28, #1360]
        str x9, [x28, #1368]
        smlal2 v29.2d, v20.4s, v14.s[0]
        str x2, [x28, #1376]
        str x13, [x28, #1384]
        str q13, [x28, #3584]
        smull v13.2d, v18.2s, v4.s[3]
        str x24, [x28, #1392]
        str x21, [x28, #1400]
        smlal v13.2d, v24.2s, v3.s[3]
        stp x5, x12, [x28, #256]
        smlal v13.2d, v26.2s, v4.s[2]
        stp x14, x11, [x28, #272]
        stp x1, x19, [x28, #288]
        smlal v13.2d, v19.2s, v3.s[2]
        stp x2, x24, [x28, #304]
        lsl x30, x3, #12
        smlal2 v13.2d, v17.4s, v15.s[1]
        lsl x4, x17, #12
        lsl x6, x0, #12
        smlal2 v13.2d, v30.4s, v14.s[1]
        ldr x20, [x28, #2344]
        lsl x7, x20, #12
        smlal2 v13.2d, v20.4s, v15.s[0]
        ldr x8, [x28, #2336]
        lsl x15, x8, #12
        ldr x25, [x28, #2328]
        lsl x29, x25, #12
        smlal2 v13.2d, v25.4s, v14.s[0]
        ldr x10, [x28, #2320]
        lsl x22, x10, #12
        str q31, [x28, #3600]
        smull v31.2d, v24.2s, v4.s[3]
        ldr x23, [x28, #2312]
        lsl x16, x23, #12
        ldr x9, [x28, #1792]
        mul x13, x3, x9
        smlal v31.2d, v26.2s, v3.s[3]
        smulh x21, x30, x9
        sub x5, x13, x21, lsl #52
        smlal v31.2d, v19.2s, v4.s[2]
        ldr x12, [x28, #1808]
        mul x14, x3, x12
        smlal2 v31.2d, v17.4s, v14.s[2]
        smulh x11, x30, x12
        mul x1, x17, x9
        smlal2 v31.2d, v30.4s, v15.s[1]
        add x19, x14, x1
        smulh x2, x4, x9
        smlal2 v31.2d, v20.4s, v14.s[1]
        add x24, x11, x2
        smlal2 v31.2d, v25.4s, v15.s[0]
        sub x13, x19, x24, lsl #52
        add x14, x13, x21, lsl #4
        smlal2 v31.2d, v18.4s, v14.s[0]
        ldr x1, [x28, #1824]
        mul x11, x3, x1
        smulh x2, x30, x1
        str q11, [x28, #3616]
        smull v11.2d, v26.2s, v4.s[3]
        mul x19, x17, x12
        smlal v11.2d, v19.2s, v3.s[3]
        add x13, x11, x19
        smulh x21, x4, x12
        smlal2 v11.2d, v17.4s, v15.s[2]
        add x11, x2, x21
        mul x19, x0, x9
        smlal2 v11.2d, v30.4s, v14.s[2]
        add x2, x13, x19
        smlal2 v11.2d, v20.4s, v15.s[1]
        smulh x21, x6, x9
        add x13, x11, x21
        smlal2 v11.2d, v25.4s, v14.s[1]
        sub x19, x2, x13, lsl #52
        add x11, x19, x24, lsl #4
        smlal2 v11.2d, v18.4s, v15.s[0]
        ldr x21, [x28, #1840]
        mul x2, x3, x21
        smlal2 v11.2d, v24.4s, v14.s[0]
        smulh x19, x30, x21
        mul x24, x17, x1
        smull v3.2d, v19.2s, v4.s[3]
        add x2, x2, x24
        smlal2 v3.2d, v17.4s, v14.s[3]
        smulh x24, x4, x1
        add x19, x19, x24
        smlal2 v3.2d, v30.4s, v15.s[2]
        mul x24, x0, x12
        add x2, x2, x24
        smlal2 v3.2d, v20.4s, v14.s[2]
        smulh x24, x6, x12
        smlal2 v3.2d, v25.4s, v15.s[1]
        add x19, x19, x24
        mul x24, x20, x9
        smlal2 v3.2d, v18.4s, v14.s[1]
        add x2, x2, x24
        smulh x24, x7, x9
        smlal2 v3.2d, v24.4s, v15.s[0]
        add x19, x19, x24
        smlal2 v3.2d, v26.4s, v14.s[0]
        sub x24, x2, x19, lsl #52
        add x2, x24, x13, lsl #4
        smull2 v17.2d, v17.4s, v15.s[3]
        ldr x24, [x28, #1856]
        mul x13, x3, x24
        str x2, [x28, #2352]
        smulh x2, x30, x24
        smlal2 v17.2d, v30.4s, v14.s[3]
        str x11, [x28, #2360]
        mul x11, x17, x21
        smlal2 v17.2d, v20.4s, v15.s[2]
        add x13, x13, x11
        smulh x11, x4, x21
        smlal2 v17.2d, v25.4s, v14.s[2]
        add x2, x2, x11
        mul x11, x0, x1
        smlal2 v17.2d, v18.4s, v15.s[1]
        add x13, x13, x11
        smlal2 v17.2d, v24.4s, v14.s[1]
        smulh x11, x6, x1
        add x2, x2, x11
        smlal2 v17.2d, v26.4s, v15.s[0]
        mul x11, x20, x12
        add x13, x13, x11
        smlal2 v17.2d, v19.4s, v14.s[0]
        smulh x11, x7, x12
        smull2 v30.2d, v30.4s, v15.s[3]
        add x2, x2, x11
        mul x11, x8, x9
        smlal2 v30.2d, v20.4s, v14.s[3]
        add x13, x13, x11
        smlal2 v30.2d, v25.4s, v15.s[2]
        smulh x11, x15, x9
        add x2, x2, x11
        smlal2 v30.2d, v18.4s, v14.s[2]
        sub x11, x13, x2, lsl #52
        add x13, x11, x19, lsl #4
        smlal2 v30.2d, v24.4s, v15.s[1]
        ldr x11, [x28, #1872]
        mul x19, x3, x11
        smlal2 v30.2d, v26.4s, v14.s[1]
        str x13, [x28, #2368]
        smulh x13, x30, x11
        str x14, [x28, #2376]
        mul x14, x17, x24
        smlal2 v30.2d, v19.4s, v15.s[0]
        add x19, x19, x14
        smulh x14, x4, x24
        smull2 v20.2d, v20.4s, v15.s[3]
        add x13, x13, x14
        smlal2 v20.2d, v25.4s, v14.s[3]
        mul x14, x0, x21
        add x19, x19, x14
        smlal2 v20.2d, v18.4s, v15.s[2]
        smulh x14, x6, x21
        add x13, x13, x14
        smlal2 v20.2d, v24.4s, v14.s[2]
        mul x14, x20, x1
        smlal2 v20.2d, v26.4s, v15.s[1]
        add x19, x19, x14
        smulh x14, x7, x1
        smlal2 v20.2d, v19.4s, v14.s[1]
        add x13, x13, x14
        mul x14, x8, x12
        smull2 v25.2d, v25.4s, v15.s[3]
        add x19, x19, x14
        smlal2 v25.2d, v18.4s, v14.s[3]
        smulh x14, x15, x12
        add x13, x13, x14
        smlal2 v25.2d, v24.4s, v15.s[2]
        mul x14, x25, x9
        add x19, x19, x14
        smlal2 v25.2d, v26.4s, v14.s[2]
        smulh x14, x29, x9
        smlal2 v25.2d, v19.4s, v15.s[1]
        add x13, x13, x14
        sub x14, x19, x13, lsl #52
        smull2 v18.2d, v18.4s, v15.s[3]
        add x19, x14, x2, lsl #4
        smlal2 v18.2d, v24.4s, v14.s[3]
        ldr x14, [x28, #1888]
        mul x2, x3, x14
        str x19, [x28, #2384]
        smulh x19, x30, x14
        smlal2 v18.2d, v26.4s, v15.s[2]
        str x5, [x28, #2392]
        mul x5, x17, x11
        add x2, x2, x5
        smlal2 v18.2d, v19.4s, v14.s[2]
        smulh x5, x4, x11
        smull2 v24.2d, v24.4s, v15.s[3]
        add x19, x19, x5
        mul x5, x0, x24
        smlal2 v24.2d, v26.4s, v14.s[3]
        add x2, x2, x5
        smulh x5, x6, x24
        smlal2 v24.2d, v19.4s, v15.s[2]
        add x19, x19, x5
        smull2 v26.2d, v26.4s, v15.s[3]
        mul x5, x20, x21
        add x2, x2, x5
        smlal2 v26.2d, v19.4s, v14.s[3]
        smulh x5, x7, x21
        add x19, x19, x5
        smull2 v19.2d, v19.4s, v15.s[3]
        mul x5, x8, x1
        add v4.2d, v0.2d, v12.2d
        add x2, x2, x5
        smulh x5, x15, x1
        smlal v4.2d, v23.2s, v6.s[0]
        add x19, x19, x5
        mul x5, x25, x12
        add v14.2d, v8.2d, v10.2d
        add x2, x2, x5
        smlal v14.2d, v23.2s, v1.s[0]
        smulh x5, x29, x12
        add x19, x19, x5
        smlal v14.2d, v22.2s, v6.s[0]
        mul x5, x10, x9
        add x2, x2, x5
        add v15.2d, v29.2d, v2.2d
        smulh x5, x22, x9
        smlal v15.2d, v23.2s, v6.s[1]
        add x19, x19, x5
        sub x5, x2, x19, lsl #52
        smlal v15.2d, v22.2s, v1.s[0]
        add x2, x5, x13, lsl #4
        smlal v15.2d, v16.2s, v6.s[0]
        ldr x5, [x28, #1904]
        mul x13, x3, x5
        smulh x30, x30, x5
        str q15, [x28, #3632]
        add v15.2d, v13.2d, v5.2d
        str x3, [x28, #2400]
        mul x3, x17, x14
        add x13, x13, x3
        smlal v15.2d, v23.2s, v1.s[1]
        smulh x3, x4, x14
        smlal v15.2d, v22.2s, v6.s[1]
        add x30, x30, x3
        mul x3, x0, x11
        smlal v15.2d, v16.2s, v1.s[0]
        add x13, x13, x3
        smulh x3, x6, x11
        smlal v15.2d, v27.2s, v6.s[0]
        add x30, x30, x3
        str q15, [x28, #3648]
        add v15.2d, v31.2d, v7.2d
        mul x3, x20, x24
        add x13, x13, x3
        smlal v15.2d, v23.2s, v6.s[2]
        smulh x3, x7, x24
        add x30, x30, x3
        smlal v15.2d, v22.2s, v1.s[1]
        mul x3, x8, x21
        smlal v15.2d, v16.2s, v6.s[1]
        add x13, x13, x3
        smulh x3, x15, x21
        smlal v15.2d, v27.2s, v1.s[0]
        add x30, x30, x3
        mul x3, x25, x1
        smlal v15.2d, v21.2s, v6.s[0]
        add x13, x13, x3
        str q15, [x28, #3664]
        add v15.2d, v11.2d, v9.2d
        smulh x3, x29, x1
        add x30, x30, x3
        smlal v15.2d, v23.2s, v1.s[2]
        mul x3, x10, x12
        add x13, x13, x3
        smlal v15.2d, v22.2s, v6.s[2]
        smulh x3, x22, x12
        smlal v15.2d, v16.2s, v1.s[1]
        add x30, x30, x3
        mul x3, x23, x9
        smlal v15.2d, v27.2s, v6.s[1]
        add x13, x13, x3
        smlal v15.2d, v21.2s, v1.s[0]
        smulh x3, x16, x9
        add x9, x30, x3
        smlal v15.2d, v28.2s, v6.s[0]
        sub x30, x13, x9, lsl #52
        add x3, x30, x19, lsl #4
        str q15, [x28, #3680]
        ldr q15, [x28, #3616]
        str q4, [x28, #3696]
        add v4.2d, v3.2d, v15.2d
        mul x13, x17, x5
        smlal v4.2d, v23.2s, v6.s[3]
        smulh x30, x4, x5
        mul x19, x0, x14
        smlal v4.2d, v22.2s, v1.s[2]
        add x4, x13, x19
        smulh x13, x6, x14
        smlal v4.2d, v16.2s, v6.s[2]
        add x19, x30, x13
        smlal v4.2d, v27.2s, v1.s[1]
        mul x30, x20, x11
        add x13, x4, x30
        smlal v4.2d, v21.2s, v6.s[1]
        smulh x4, x7, x11
        add x30, x19, x4
        smlal v4.2d, v28.2s, v1.s[0]
        mul x19, x8, x24
        str q14, [x28, #3712]
        ldr q14, [x28, #3600]
        smlal v4.2d, v14.2s, v6.s[0]
        add x4, x13, x19
        smulh x13, x15, x24
        str q4, [x28, #3728]
        ldr q4, [x28, #3584]
        add v15.2d, v17.2d, v4.2d
        add x19, x30, x13
        mul x30, x25, x21
        smlal v15.2d, v23.2s, v1.s[3]
        add x13, x4, x30
        smlal v15.2d, v22.2s, v6.s[3]
        smulh x4, x29, x21
        add x30, x19, x4
        smlal v15.2d, v16.2s, v1.s[2]
        mul x19, x10, x1
        add x4, x13, x19
        smlal v15.2d, v27.2s, v6.s[2]
        smulh x13, x22, x1
        smlal v15.2d, v21.2s, v1.s[1]
        add x19, x30, x13
        mul x30, x23, x12
        smlal v15.2d, v28.2s, v6.s[1]
        add x13, x4, x30
        smlal v15.2d, v14.2s, v1.s[0]
        smulh x4, x16, x12
        add x30, x19, x4
        ldr q23, [x28, #3568]
        smlal v15.2d, v23.2s, v6.s[0]
        sub x12, x13, x30, lsl #52
        add x19, x12, x9, lsl #4
        add v0.2d, v0.2d, v30.2d
        mul x4, x0, x5
        smlal v0.2d, v22.2s, v1.s[3]
        smulh x13, x6, x5
        mul x12, x20, x14
        smlal v0.2d, v16.2s, v6.s[3]
        add x9, x4, x12
        smulh x6, x7, x14
        smlal v0.2d, v27.2s, v1.s[2]
        add x4, x13, x6
        smlal v0.2d, v21.2s, v6.s[2]
        mul x12, x8, x11
        add x13, x9, x12
        smlal v0.2d, v28.2s, v1.s[1]
        smulh x6, x15, x11
        add x9, x4, x6
        smlal v0.2d, v14.2s, v6.s[1]
        mul x12, x25, x24
        smlal v0.2d, v23.2s, v1.s[0]
        add x4, x13, x12
        smulh x6, x29, x24
        add v22.2d, v8.2d, v20.2d
        add x13, x9, x6
        mul x12, x10, x21
        smlal v22.2d, v16.2s, v1.s[3]
        add x9, x4, x12
        smlal v22.2d, v27.2s, v6.s[3]
        smulh x6, x22, x21
        add x4, x13, x6
        smlal v22.2d, v21.2s, v1.s[2]
        mul x12, x23, x1
        add x13, x9, x12
        smlal v22.2d, v28.2s, v6.s[2]
        smulh x6, x16, x1
        smlal v22.2d, v14.2s, v1.s[1]
        add x9, x4, x6
        sub x12, x13, x9, lsl #52
        smlal v22.2d, v23.2s, v6.s[1]
        add x1, x12, x30, lsl #4
        add v16.2d, v29.2d, v25.2d
        mul x4, x20, x5
        smulh x6, x7, x5
        smlal v16.2d, v27.2s, v1.s[3]
        mul x13, x8, x14
        add x12, x4, x13
        smlal v16.2d, v21.2s, v6.s[3]
        smulh x30, x15, x14
        smlal v16.2d, v28.2s, v1.s[2]
        add x7, x6, x30
        mul x4, x25, x11
        smlal v16.2d, v14.2s, v6.s[2]
        add x13, x12, x4
        smulh x6, x29, x11
        smlal v16.2d, v23.2s, v1.s[1]
        add x30, x7, x6
        add v29.2d, v13.2d, v18.2d
        mul x12, x10, x24
        add x4, x13, x12
        smlal v29.2d, v21.2s, v1.s[3]
        smulh x7, x22, x24
        add x6, x30, x7
        smlal v29.2d, v28.2s, v6.s[3]
        mul x13, x23, x21
        smlal v29.2d, v14.2s, v1.s[2]
        add x12, x4, x13
        smulh x30, x16, x21
        smlal v29.2d, v23.2s, v6.s[2]
        add x7, x6, x30
        sub x4, x12, x7, lsl #52
        add v27.2d, v31.2d, v24.2d
        add x13, x4, x9, lsl #4
        smlal v27.2d, v28.2s, v1.s[3]
        mul x21, x8, x5
        smulh x6, x15, x5
        smlal v27.2d, v14.2s, v6.s[3]
        mul x30, x25, x14
        add x12, x21, x30
        smlal v27.2d, v23.2s, v1.s[2]
        smulh x4, x29, x14
        add v21.2d, v11.2d, v26.2d
        add x9, x6, x4
        mul x15, x10, x11
        smlal v21.2d, v14.2s, v1.s[3]
        add x21, x12, x15
        smlal v21.2d, v23.2s, v6.s[3]
        smulh x30, x22, x11
        add x6, x9, x30
        add v31.2d, v3.2d, v19.2d
        mul x4, x23, x24
        add x12, x21, x4
        smlal v31.2d, v23.2s, v1.s[3]
        smulh x15, x16, x24
        shl v28.2d, v10.2d, #40
        add x9, x6, x15
        sub x30, x12, x9, lsl #52
        usra v12.2d, v28.2d, #16
        add x21, x30, x7, lsl #4
        mul x4, x25, x5
        shl v23.2d, v5.2d, #40
        smulh x24, x29, x5
        usra v2.2d, v23.2d, #16
        mul x6, x10, x14
        add x15, x4, x6
        ssra v2.2d, v10.2d, #24
        smulh x12, x22, x14
        add x30, x24, x12
        shl v28.2d, v9.2d, #40
        mul x7, x23, x11
        usra v7.2d, v28.2d, #16
        add x29, x15, x7
        smulh x4, x16, x11
        ssra v7.2d, v5.2d, #24
        add x6, x30, x4
        sub x24, x29, x6, lsl #52
        shl v23.2d, v4.2d, #40
        add x12, x24, x9, lsl #4
        ldr q28, [x28, #3616]
        usra v28.2d, v23.2d, #16
        mul x15, x10, x5
        smulh x7, x22, x5
        ssra v28.2d, v9.2d, #24
        mul x11, x23, x14
        add x30, x15, x11
        ldr q23, [x28, #3712]
        shl v8.2d, v23.2d, #40
        smulh x4, x16, x14
        ldr q13, [x28, #3696]
        usra v13.2d, v8.2d, #16
        add x29, x7, x4
        sub x24, x30, x29, lsl #52
        ssra v13.2d, v4.2d, #24
        add x9, x24, x6, lsl #4
        ldr q11, [x28, #3648]
        shl v14.2d, v11.2d, #40
        mul x22, x23, x5
        smulh x15, x16, x5
        ldr q6, [x28, #3632]
        usra v6.2d, v14.2d, #16
        sub x11, x22, x15, lsl #52
        add x14, x11, x29, lsl #4
        ssra v6.2d, v23.2d, #24
        lsl x7, x15, #4
        ldr q23, [x28, #3680]
        shl v3.2d, v23.2d, #40
        ubfiz x4, x14, #32, #16
        add x30, x19, x14
        ldr q1, [x28, #3664]
        usra v1.2d, v3.2d, #16
        add x24, x30, x4
        add x6, x1, x14, asr #16
        ssra v1.2d, v11.2d, #24
        ubfiz x16, x7, #32, #16
        shl v10.2d, v15.2d, #40
        add x5, x6, x7
        add x22, x5, x16
        ldr q5, [x28, #3728]
        usra v5.2d, v10.2d, #16
        add x11, x13, x7, asr #16
        add x29, x3, x7
        ssra v5.2d, v23.2d, #24
        add x15, x29, x9
        shl v23.2d, v22.2d, #40
        sub x19, x9, x7
        add x30, x19, x15, asr #32
        usra v0.2d, v23.2d, #16
        ldr x4, [x28, #2392]
        add x1, x4, x24
        add x6, x1, x30, asr #16
        ssra v0.2d, v15.2d, #24
        neg x5, x24
        shl v23.2d, v29.2d, #40
        sub x16, x5, x30, asr #16
        add x13, x16, x6, asr #32
        usra v16.2d, v23.2d, #16
        ldr x3, [x28, #2376]
        add x29, x3, x22
        neg x7, x22
        ssra v16.2d, v22.2d, #24
        add x19, x7, x29, asr #32
        shl v23.2d, v21.2d, #40
        ldr x4, [x28, #2360]
        add x1, x4, x11
        add x5, x1, x24
        usra v27.2d, v23.2d, #16
        add x16, x5, x30, asr #16
        ssra v27.2d, v29.2d, #24
        sub x3, x24, x11
        add x7, x3, x30, asr #16
        shl v22.2d, v17.2d, #40
        add x4, x7, x16, asr #32
        ldr x1, [x28, #2352]
        add x5, x1, x21
        usra v31.2d, v22.2d, #16
        add x24, x5, x22
        ssra v31.2d, v21.2d, #24
        sub x3, x22, x21
        add x7, x3, x24, asr #32
        shl v23.2d, v20.2d, #40
        ldr x1, [x28, #2368]
        add x5, x1, x12
        add x22, x5, x11
        usra v30.2d, v23.2d, #16
        sub x3, x11, x12
        ssra v30.2d, v17.2d, #24
        add x1, x3, x22, asr #32
        ldr x5, [x28, #2384]
        add x11, x5, x9
        shl v29.2d, v18.2d, #40
        add x3, x11, x21
        sub x5, x21, x9
        usra v25.2d, v29.2d, #16
        add x11, x5, x3, asr #32
        ssra v25.2d, v20.2d, #24
        add x21, x2, x14
        add x9, x21, x12
        shl v22.2d, v26.2d, #40
        sub x5, x12, x14
        add x2, x5, x9, asr #32
        usra v24.2d, v22.2d, #16
        and x21, x6, #0xffffffff
        ssra v24.2d, v18.2d, #24
        bfi x21, x13, #32, #16
        and x12, x29, #0xffffffff
        ssra v19.2d, v26.2d, #24
        bfi x12, x19, #32, #16
        add x14, x12, x13, asr #16
        movi v21.2d, #0xffffffffffffffff
        and x5, x16, #0xffffffff
        ushr v23.2d, v21.2d, #16
        bfi x5, x4, #32, #16
        add x6, x5, x19, asr #16
        add v17.2d, v0.2d, v24.2d
        and x29, x24, #0xffffffff
        shl v29.2d, v24.2d, #48
        bfi x29, x7, #32, #16
        add x12, x29, x4, asr #16
        usra v17.2d, v29.2d, #16
        and x13, x22, #0xffffffff
        bfi x13, x1, #32, #16
        ssra v16.2d, v24.2d, #16
        add x16, x13, x7, asr #16
        add v20.2d, v16.2d, v19.2d
        and x5, x3, #0xffffffff
        bfi x5, x11, #32, #16
        shl v22.2d, v19.2d, #48
        add x19, x5, x1, asr #16
        and x24, x9, #0xffffffff
        usra v20.2d, v22.2d, #16
        bfi x24, x2, #32, #16
        ssra v27.2d, v19.2d, #16
        add x29, x24, x11, asr #16
        and x4, x15, #0xffffffff
        add v18.2d, v5.2d, v19.2d
        bfi x4, x30, #32, #16
        add x22, x4, x2, asr #16
        add v26.2d, v18.2d, v25.2d
        ldp x13, x7, [x28, #192]
        sub v21.2d, v25.2d, v19.2d
        ldp x3, x5, [x28, #208]
        ldp x1, x9, [x28, #224]
        ssra v21.2d, v26.2d, #32
        ldp x24, x11, [x28, #240]
        lsl x15, x13, #12
        sshr v29.2d, v21.2d, #16
        lsl x30, x7, #12
        add v16.2d, v12.2d, v17.2d
        lsl x4, x3, #12
        lsl x2, x5, #12
        add v22.2d, v16.2d, v29.2d
        lsl x23, x1, #12
        sshr v18.2d, v22.2d, #32
        lsl x10, x9, #12
        lsl x25, x24, #12
        add v19.2d, v17.2d, v29.2d
        lsl x8, x11, #12
        mul x20, x13, x21
        sub v16.2d, v18.2d, v19.2d
        str x0, [x28, #2408]
        smulh x0, x15, x21
        add v18.2d, v2.2d, v20.2d
        sub x20, x20, x0, lsl #52
        str x17, [x28, #2416]
        mul x17, x13, x14
        sshr v19.2d, v18.2d, #32
        str x20, [x28, #2424]
        smulh x20, x15, x14
        str x8, [x28, #2432]
        mul x8, x7, x21
        sub v19.2d, v19.2d, v20.2d
        add x17, x17, x8
        add v9.2d, v7.2d, v27.2d
        smulh x8, x30, x21
        add x20, x20, x8
        add v8.2d, v9.2d, v17.2d
        sub x8, x17, x20, lsl #52
        add v4.2d, v8.2d, v29.2d
        add x17, x8, x0, lsl #4
        mul x8, x13, x6
        sub v17.2d, v17.2d, v27.2d
        smulh x0, x15, x6
        str x17, [x28, #2440]
        mul x17, x7, x14
        add v17.2d, v17.2d, v29.2d
        add x8, x8, x17
        ssra v17.2d, v4.2d, #32
        smulh x17, x30, x14
        add x0, x0, x17
        add v29.2d, v28.2d, v31.2d
        mul x17, x3, x21
        add x8, x8, x17
        add v28.2d, v29.2d, v20.2d
        smulh x17, x4, x21
        sub v29.2d, v20.2d, v31.2d
        add x0, x0, x17
        sub x17, x8, x0, lsl #52
        ssra v29.2d, v28.2d, #32
        add x8, x17, x20, lsl #4
        add v20.2d, v13.2d, v30.2d
        mul x17, x13, x12
        smulh x20, x15, x12
        add v20.2d, v20.2d, v27.2d
        str x8, [x28, #2448]
        mul x8, x7, x6
        add x17, x17, x8
        sub v27.2d, v27.2d, v30.2d
        smulh x8, x30, x6
        ssra v27.2d, v20.2d, #32
        add x20, x20, x8
        mul x8, x3, x14
        add v14.2d, v6.2d, v25.2d
        add x17, x17, x8
        smulh x8, x4, x14
        add v3.2d, v14.2d, v31.2d
        add x20, x20, x8
        sub v31.2d, v31.2d, v25.2d
        mul x8, x5, x21
        add x17, x17, x8
        ssra v31.2d, v3.2d, #32
        smulh x8, x2, x21
        add v25.2d, v1.2d, v24.2d
        add x20, x20, x8
        sub x8, x17, x20, lsl #52
        add v25.2d, v25.2d, v30.2d
        add x17, x8, x0, lsl #4
        mul x8, x13, x16
        sub v30.2d, v30.2d, v24.2d
        smulh x0, x15, x16
        ssra v30.2d, v25.2d, #32
        str x17, [x28, #2456]
        mul x17, x7, x12
        add x8, x8, x17
        sli v22.2d, v16.2d, #32
        smulh x17, x30, x12
        add x0, x0, x17
        and v24.16b, v22.16b, v23.16b
        mul x17, x3, x6
        sli v18.2d, v19.2d, #32
        add x8, x8, x17
        smulh x17, x4, x6
        and v22.16b, v18.16b, v23.16b
        add x0, x0, x17
        mul x17, x5, x14
        ssra v22.2d, v16.2d, #16
        add x8, x8, x17
        sli v4.2d, v17.2d, #32
        smulh x17, x2, x14
        add x0, x0, x17
        and v18.16b, v4.16b, v23.16b
        mul x17, x1, x21
        ssra v18.2d, v19.2d, #16
        add x8, x8, x17
        smulh x17, x23, x21
        sli v28.2d, v29.2d, #32
        add x0, x0, x17
        sub x17, x8, x0, lsl #52
        and v16.16b, v28.16b, v23.16b
        add x8, x17, x20, lsl #4
        ssra v16.2d, v17.2d, #16
        mul x17, x13, x19
        smulh x20, x15, x19
        sli v20.2d, v27.2d, #32
        str x8, [x28, #2464]
        mul x8, x7, x16
        add x17, x17, x8
        and v19.16b, v20.16b, v23.16b
        smulh x8, x30, x16
        ssra v19.2d, v29.2d, #16
        add x20, x20, x8
        mul x8, x3, x12
        sli v3.2d, v31.2d, #32
        add x17, x17, x8
        and v28.16b, v3.16b, v23.16b
        smulh x8, x4, x12
        add x20, x20, x8
        ssra v28.2d, v27.2d, #16
        mul x8, x5, x6
        add x17, x17, x8
        sli v25.2d, v30.2d, #32
        smulh x8, x2, x6
        and v17.16b, v25.16b, v23.16b
        add x20, x20, x8
        mul x8, x1, x14
        ssra v17.2d, v31.2d, #16
        add x17, x17, x8
        smulh x8, x23, x14
        sli v26.2d, v21.2d, #32
        add x20, x20, x8
        and v20.16b, v26.16b, v23.16b
        mul x8, x9, x21
        add x17, x17, x8
        ssra v20.2d, v30.2d, #16
        smulh x8, x10, x21
        str q24, [x28, #1536]
        add x20, x20, x8
        sub x8, x17, x20, lsl #52
        str q22, [x28, #1552]
        add x17, x8, x0, lsl #4
        mul x8, x13, x29
        str q18, [x28, #1568]
        smulh x0, x15, x29
        str q16, [x28, #1584]
        str x17, [x28, #2472]
        mul x17, x7, x19
        add x8, x8, x17
        str q19, [x28, #1600]
        smulh x17, x30, x19
        add x0, x0, x17
        str q28, [x28, #1616]
        mul x17, x3, x16
        str q17, [x28, #1632]
        add x8, x8, x17
        smulh x17, x4, x16
        str q20, [x28, #1648]
        add x0, x0, x17
        ldr q29, [x28, #896]
        ldr q27, [x28, #768]
        trn1 v25.2d, v29.2d, v27.2d
        mul x17, x5, x12
        add x8, x8, x17
        ldr q31, [x28, #912]
        ldr q21, [x28, #784]
        trn1 v26.2d, v31.2d, v21.2d
        smulh x17, x2, x12
        add x0, x0, x17
        ldr q23, [x28, #928]
        ldr q30, [x28, #800]
        trn1 v24.2d, v23.2d, v30.2d
        mul x17, x1, x6
        ldr q22, [x28, #944]
        ldr q18, [x28, #816]
        trn1 v16.2d, v22.2d, v18.2d
        add x8, x8, x17
        smulh x17, x23, x6
        ldr q19, [x28, #960]
        ldr q28, [x28, #832]
        trn1 v17.2d, v19.2d, v28.2d
        add x0, x0, x17
        mul x17, x9, x14
        ldr q20, [x28, #976]
        ldr q29, [x28, #848]
        trn1 v27.2d, v20.2d, v29.2d
        add x8, x8, x17
        ldr q31, [x28, #992]
        ldr q21, [x28, #864]
        trn1 v23.2d, v31.2d, v21.2d
        smulh x17, x10, x14
        add x0, x0, x17
        ldr q30, [x28, #1008]
        ldr q22, [x28, #880]
        trn1 v18.2d, v30.2d, v22.2d
        mul x17, x24, x21
        add x8, x8, x17
        ldr q19, [x28, #1280]
        smulh x17, x25, x21
        ldr q28, [x28, #1296]
        add x0, x0, x17
        sub x17, x8, x0, lsl #52
        ldr q20, [x28, #1312]
        add x8, x17, x20, lsl #4
        ldr q29, [x28, #1328]
        mul x17, x13, x22
        smulh x20, x15, x22
        ldr q31, [x28, #1344]
        mul x13, x7, x29
        add x15, x17, x13
        ldr q21, [x28, #1360]
        smulh x17, x30, x29
        ldr q30, [x28, #1376]
        add x13, x20, x17
        mul x20, x3, x19
        ldr q22, [x28, #1392]
        add x17, x15, x20
        smulh x15, x4, x19
        movi v11.2d, #0xffffffffffffffff
        add x20, x13, x15
        ushr v10.4s, v11.4s, #8
        mul x13, x5, x16
        add x15, x17, x13
        uzp1 v15.4s, v25.4s, v17.4s
        smulh x17, x2, x16
        and v0.16b, v15.16b, v10.16b
        add x13, x20, x17
        mul x20, x1, x12
        shrn v25.2s, v25.2d, #24
        add x17, x15, x20
        smulh x15, x23, x12
        shrn2 v25.4s, v17.2d, #24
        add x20, x13, x15
        uzp1 v17.4s, v26.4s, v27.4s
        mul x13, x9, x6
        add x15, x17, x13
        and v17.16b, v17.16b, v10.16b
        smulh x17, x10, x6
        add x13, x20, x17
        shrn v26.2s, v26.2d, #24
        mul x20, x24, x14
        shrn2 v26.4s, v27.2d, #24
        add x17, x15, x20
        smulh x15, x25, x14
        uzp1 v27.4s, v24.4s, v23.4s
        add x20, x13, x15
        mul x13, x11, x21
        and v27.16b, v27.16b, v10.16b
        add x15, x17, x13
        shrn v24.2s, v24.2d, #24
        ldr x17, [x28, #2432]
        smulh x13, x17, x21
        add x21, x20, x13
        shrn2 v24.4s, v23.2d, #24
        sub x20, x15, x21, lsl #52
        uzp1 v23.4s, v16.4s, v18.4s
        add x13, x20, x0, lsl #4
        mul x15, x7, x22
        and v23.16b, v23.16b, v10.16b
        smulh x20, x30, x22
        mul x0, x3, x29
        shrn v16.2s, v16.2d, #24
        add x7, x15, x0
        shrn2 v16.4s, v18.2d, #24
        smulh x30, x4, x29
        add x15, x20, x30
        uzp1 v18.4s, v19.4s, v31.4s
        mul x0, x5, x19
        add x20, x7, x0
        and v18.16b, v18.16b, v10.16b
        smulh x30, x2, x19
        shrn v19.2s, v19.2d, #24
        add x7, x15, x30
        mul x0, x1, x16
        shrn2 v19.4s, v31.2d, #24
        add x15, x20, x0
        uzp1 v31.4s, v28.4s, v21.4s
        smulh x30, x23, x16
        add x20, x7, x30
        and v31.16b, v31.16b, v10.16b
        mul x0, x9, x12
        add x7, x15, x0
        shrn v28.2s, v28.2d, #24
        smulh x30, x10, x12
        shrn2 v28.4s, v21.2d, #24
        add x15, x20, x30
        mul x0, x24, x6
        uzp1 v21.4s, v20.4s, v30.4s
        add x20, x7, x0
        smulh x30, x25, x6
        and v21.16b, v21.16b, v10.16b
        add x7, x15, x30
        shrn v20.2s, v20.2d, #24
        mul x0, x11, x14
        add x15, x20, x0
        shrn2 v20.4s, v30.2d, #24
        smulh x30, x17, x14
        add x20, x7, x30
        uzp1 v30.4s, v29.4s, v22.4s
        sub x0, x15, x20, lsl #52
        and v30.16b, v30.16b, v10.16b
        add x14, x0, x21, lsl #4
        mul x7, x3, x22
        shrn v29.2s, v29.2d, #24
        smulh x30, x4, x22
        shrn2 v29.4s, v22.2d, #24
        mul x15, x5, x29
        add x0, x7, x15
        ext v22.16b, v0.16b, v0.16b, #8
        smulh x21, x2, x29
        add x3, x30, x21
        sub v22.4s, v0.4s, v22.4s
        mul x4, x1, x19
        ext v5.16b, v25.16b, v25.16b, #8
        add x7, x0, x4
        smulh x15, x23, x19
        sub v12.4s, v25.4s, v5.4s
        add x30, x3, x15
        mul x21, x9, x16
        ext v2.16b, v17.16b, v17.16b, #8
        add x0, x7, x21
        sub v7.4s, v17.4s, v2.4s
        smulh x4, x10, x16
        add x3, x30, x4
        ext v9.16b, v26.16b, v26.16b, #8
        mul x15, x24, x12
        sub v8.4s, v26.4s, v9.4s
        add x7, x0, x15
        smulh x21, x25, x12
        ext v13.16b, v27.16b, v27.16b, #8
        add x30, x3, x21
        mul x4, x11, x6
        sub v6.4s, v27.4s, v13.4s
        add x0, x7, x4
        ext v14.16b, v24.16b, v24.16b, #8
        smulh x15, x17, x6
        add x3, x30, x15
        sub v1.4s, v24.4s, v14.4s
        sub x21, x0, x3, lsl #52
        add x7, x21, x20, lsl #4
        ext v4.16b, v23.16b, v23.16b, #8
        mul x4, x5, x22
        sub v3.4s, v23.4s, v4.4s
        smulh x6, x2, x22
        mul x30, x1, x29
        ext v11.16b, v16.16b, v16.16b, #8
        add x15, x4, x30
        smulh x0, x23, x29
        sub v15.4s, v16.4s, v11.4s
        add x21, x6, x0
        ext v10.16b, v18.16b, v18.16b, #8
        mul x20, x9, x19
        add x5, x15, x20
        sub v5.4s, v10.4s, v18.4s
        smulh x2, x10, x19
        ext v2.16b, v19.16b, v19.16b, #8
        add x4, x21, x2
        mul x30, x24, x16
        sub v9.4s, v2.4s, v19.4s
        add x6, x5, x30
        smulh x0, x25, x16
        ext v13.16b, v31.16b, v31.16b, #8
        add x15, x4, x0
        sub v14.4s, v13.4s, v31.4s
        mul x20, x11, x12
        add x21, x6, x20
        ext v4.16b, v28.16b, v28.16b, #8
        smulh x2, x17, x12
        add x5, x15, x2
        sub v11.4s, v4.4s, v28.4s
        sub x30, x21, x5, lsl #52
        ext v10.16b, v21.16b, v21.16b, #8
        add x4, x30, x3, lsl #4
        mul x0, x1, x22
        sub v2.4s, v10.4s, v21.4s
        smulh x6, x23, x22
        ext v13.16b, v20.16b, v20.16b, #8
        mul x20, x9, x29
        add x12, x0, x20
        sub v4.4s, v13.4s, v20.4s
        smulh x15, x10, x29
        add x2, x6, x15
        ext v10.16b, v30.16b, v30.16b, #8
        mul x21, x24, x19
        sub v13.4s, v10.4s, v30.4s
        add x30, x12, x21
        smulh x3, x25, x19
        ext v10.16b, v29.16b, v29.16b, #8
        add x1, x2, x3
        mul x23, x11, x16
        sub v10.4s, v10.4s, v29.4s
        add x0, x30, x23
        str q15, [x28, #3744]
        smull v15.2d, v0.2s, v18.2s
        smulh x20, x17, x16
        add x6, x1, x20
        str q10, [x28, #3760]
        smull v10.2d, v0.2s, v19.2s
        sub x15, x0, x6, lsl #52
        add x12, x15, x5, lsl #4
        smlal v10.2d, v25.2s, v18.2s
        mul x21, x9, x22
        str q3, [x28, #3776]
        smull v3.2d, v0.2s, v31.2s
        smulh x2, x10, x22
        mul x3, x24, x29
        smlal v3.2d, v25.2s, v19.2s
        add x30, x21, x3
        smlal v3.2d, v17.2s, v18.2s
        smulh x23, x25, x29
        add x16, x2, x23
        str q13, [x28, #3792]
        smull v13.2d, v0.2s, v28.2s
        mul x1, x11, x19
        add x20, x30, x1
        smlal v13.2d, v25.2s, v31.2s
        smulh x0, x17, x19
        smlal v13.2d, v17.2s, v19.2s
        add x15, x16, x0
        sub x5, x20, x15, lsl #52
        smlal v13.2d, v26.2s, v18.2s
        add x9, x5, x6, lsl #4
        mul x10, x24, x22
        str q1, [x28, #3808]
        smull v1.2d, v0.2s, v21.2s
        smulh x21, x25, x22
        smlal v1.2d, v25.2s, v28.2s
        mul x3, x11, x29
        add x2, x10, x3
        smlal v1.2d, v17.2s, v31.2s
        smulh x23, x17, x29
        add x30, x21, x23
        smlal v1.2d, v26.2s, v19.2s
        sub x1, x2, x30, lsl #52
        smlal v1.2d, v27.2s, v18.2s
        add x19, x1, x15, lsl #4
        mul x16, x11, x22
        str q4, [x28, #3824]
        smull v4.2d, v0.2s, v20.2s
        smulh x0, x17, x22
        smlal v4.2d, v25.2s, v21.2s
        sub x20, x16, x0, lsl #52
        add x5, x20, x30, lsl #4
        smlal v4.2d, v17.2s, v28.2s
        lsl x6, x0, #4
        ubfiz x24, x5, #32, #16
        smlal v4.2d, v26.2s, v31.2s
        add x25, x14, x5
        smlal v4.2d, v27.2s, v19.2s
        add x10, x25, x24
        add x3, x7, x5, asr #16
        smlal v4.2d, v24.2s, v18.2s
        ubfiz x29, x6, #32, #16
        add x21, x3, x6
        str q4, [x28, #3840]
        smull v4.2d, v0.2s, v30.2s
        add x23, x21, x29
        smlal v4.2d, v25.2s, v20.2s
        add x2, x4, x6, asr #16
        add x1, x13, x6
        smlal v4.2d, v17.2s, v21.2s
        add x15, x1, x19
        smlal v4.2d, v26.2s, v28.2s
        sub x11, x19, x6
        add x17, x11, x15, asr #32
        smlal v4.2d, v27.2s, v31.2s
        ldr x22, [x28, #2424]
        add x16, x22, x10
        add x20, x16, x17, asr #16
        smlal v4.2d, v24.2s, v19.2s
        neg x30, x10
        smlal v4.2d, v23.2s, v18.2s
        sub x0, x30, x17, asr #16
        add x14, x0, x20, asr #32
        str q4, [x28, #3856]
        smull v4.2d, v0.2s, v29.2s
        ldr x25, [x28, #2440]
        add x24, x25, x23
        neg x7, x23
        smlal v4.2d, v25.2s, v30.2s
        add x3, x7, x24, asr #32
        smlal v4.2d, v17.2s, v20.2s
        ldr x21, [x28, #2448]
        add x29, x21, x2
        add x4, x29, x10
        smlal v4.2d, v26.2s, v21.2s
        add x13, x4, x17, asr #16
        sub x1, x10, x2
        smlal v4.2d, v27.2s, v28.2s
        add x6, x1, x17, asr #16
        smlal v4.2d, v24.2s, v31.2s
        add x11, x6, x13, asr #32
        ldr x22, [x28, #2456]
        add x16, x22, x12
        smlal v4.2d, v23.2s, v19.2s
        add x30, x16, x23
        smlal v4.2d, v16.2s, v18.2s
        sub x0, x23, x12
        add x25, x0, x30, asr #32
        str q4, [x28, #3872]
        smull v4.2d, v25.2s, v29.2s
        ldr x7, [x28, #2464]
        add x21, x7, x9
        add x29, x21, x2
        smlal v4.2d, v17.2s, v30.2s
        sub x4, x2, x9
        smlal v4.2d, v26.2s, v20.2s
        add x10, x4, x29, asr #32
        ldr x1, [x28, #2472]
        add x6, x1, x19
        smlal v4.2d, v27.2s, v21.2s
        add x22, x6, x12
        sub x16, x12, x19
        smlal v4.2d, v24.2s, v28.2s
        add x23, x16, x22, asr #32
        smlal v4.2d, v23.2s, v31.2s
        add x0, x8, x5
        add x7, x0, x9
        smlal v4.2d, v16.2s, v19.2s
        sub x21, x9, x5
        smlal2 v4.2d, v0.4s, v18.4s
        add x2, x21, x7, asr #32
        and x4, x20, #0xffffffff
        str q6, [x28, #3888]
        smull v6.2d, v17.2s, v29.2s
        bfi x4, x14, #32, #16
        and x1, x24, #0xffffffff
        smlal v6.2d, v26.2s, v30.2s
        bfi x1, x3, #32, #16
        smlal v6.2d, v27.2s, v20.2s
        add x6, x1, x14, asr #16
        and x12, x13, #0xffffffff
        smlal v6.2d, v24.2s, v21.2s
        bfi x12, x11, #32, #16
        add x19, x12, x3, asr #16
        smlal v6.2d, v23.2s, v28.2s
        and x16, x30, #0xffffffff
        smlal v6.2d, v16.2s, v31.2s
        bfi x16, x25, #32, #16
        add x8, x16, x11, asr #16
        smlal2 v6.2d, v0.4s, v19.4s
        and x0, x29, #0xffffffff
        bfi x0, x10, #32, #16
        smlal2 v6.2d, v25.4s, v18.4s
        add x9, x0, x25, asr #16
        str q2, [x28, #3904]
        smull v2.2d, v26.2s, v29.2s
        and x5, x22, #0xffffffff
        bfi x5, x23, #32, #16
        smlal v2.2d, v27.2s, v30.2s
        add x21, x5, x10, asr #16
        smlal v2.2d, v24.2s, v20.2s
        and x20, x7, #0xffffffff
        bfi x20, x2, #32, #16
        smlal v2.2d, v23.2s, v21.2s
        add x24, x20, x23, asr #16
        and x1, x15, #0xffffffff
        smlal v2.2d, v16.2s, v28.2s
        bfi x1, x17, #32, #16
        smlal2 v2.2d, v0.4s, v31.4s
        add x14, x1, x2, asr #16
        smlal2 v2.2d, v25.4s, v19.4s
        smlal2 v2.2d, v17.4s, v18.4s
        str q1, [x28, #3920]
        smull v1.2d, v27.2s, v29.2s
        smlal v1.2d, v24.2s, v30.2s
        smlal v1.2d, v23.2s, v20.2s
        smlal v1.2d, v16.2s, v21.2s
        smlal2 v1.2d, v0.4s, v28.4s
        smlal2 v1.2d, v25.4s, v31.4s
        smlal2 v1.2d, v17.4s, v19.4s
        smlal2 v1.2d, v26.4s, v18.4s
        str q8, [x28, #3936]
        smull v8.2d, v24.2s, v29.2s
        smlal v8.2d, v23.2s, v30.2s
        smlal v8.2d, v16.2s, v20.2s
        smlal2 v8.2d, v0.4s, v21.4s
        smlal2 v8.2d, v25.4s, v28.4s
        smlal2 v8.2d, v17.4s, v31.4s
        smlal2 v8.2d, v26.4s, v19.4s
        smlal2 v8.2d, v27.4s, v18.4s
        str q8, [x28, #3952]
        smull v8.2d, v23.2s, v29.2s
        smlal v8.2d, v16.2s, v30.2s
        smlal2 v8.2d, v0.4s, v20.4s
        smlal2 v8.2d, v25.4s, v21.4s
        smlal2 v8.2d, v17.4s, v28.4s
        smlal2 v8.2d, v26.4s, v31.4s
        smlal2 v8.2d, v27.4s, v19.4s
        smlal2 v8.2d, v24.4s, v18.4s
        str q8, [x28, #3968]
        smull v8.2d, v16.2s, v29.2s
        smlal2 v8.2d, v0.4s, v30.4s
        smlal2 v8.2d, v25.4s, v20.4s
        smlal2 v8.2d, v17.4s, v21.4s
        smlal2 v8.2d, v26.4s, v28.4s
        smlal2 v8.2d, v27.4s, v31.4s
        smlal2 v8.2d, v24.4s, v19.4s
        smlal2 v8.2d, v23.4s, v18.4s
        smull2 v0.2d, v0.4s, v29.4s
        smlal2 v0.2d, v25.4s, v30.4s
        smlal2 v0.2d, v17.4s, v20.4s
        smlal2 v0.2d, v26.4s, v21.4s
        smlal2 v0.2d, v27.4s, v28.4s
        smlal2 v0.2d, v24.4s, v31.4s
        smlal2 v0.2d, v23.4s, v19.4s
        smlal2 v0.2d, v16.4s, v18.4s
        smull2 v18.2d, v25.4s, v29.4s
        smlal2 v18.2d, v17.4s, v30.4s
        smlal2 v18.2d, v26.4s, v20.4s
        smlal2 v18.2d, v27.4s, v21.4s
        smlal2 v18.2d, v24.4s, v28.4s
        smlal2 v18.2d, v23.4s, v31.4s
        smlal2 v18.2d, v16.4s, v19.4s
        smull2 v25.2d, v17.4s, v29.4s
        smlal2 v25.2d, v26.4s, v30.4s
        smlal2 v25.2d, v27.4s, v20.4s
        smlal2 v25.2d, v24.4s, v21.4s
        smlal2 v25.2d, v23.4s, v28.4s
        smlal2 v25.2d, v16.4s, v31.4s
        smull2 v19.2d, v26.4s, v29.4s
        smlal2 v19.2d, v27.4s, v30.4s
        smlal2 v19.2d, v24.4s, v20.4s
        smlal2 v19.2d, v23.4s, v21.4s
        smlal2 v19.2d, v16.4s, v28.4s
        smull2 v17.2d, v27.4s, v29.4s
        smlal2 v17.2d, v24.4s, v30.4s
        smlal2 v17.2d, v23.4s, v20.4s
        smlal2 v17.2d, v16.4s, v21.4s
        smull2 v31.2d, v24.4s, v29.4s
        smlal2 v31.2d, v23.4s, v30.4s
        smlal2 v31.2d, v16.4s, v20.4s
        smull2 v26.2d, v23.4s, v29.4s
        smlal2 v26.2d, v16.4s, v30.4s
        smull2 v28.2d, v16.4s, v29.4s
        add v27.2d, v4.2d, v15.2d
        smlal v27.2d, v22.2s, v5.2s
        add v21.2d, v6.2d, v10.2d
        smlal v21.2d, v22.2s, v9.2s
        smlal v21.2d, v12.2s, v5.2s
        add v24.2d, v2.2d, v3.2d
        smlal v24.2d, v22.2s, v14.2s
        smlal v24.2d, v12.2s, v9.2s
        smlal v24.2d, v7.2s, v5.2s
        add v20.2d, v1.2d, v13.2d
        smlal v20.2d, v22.2s, v11.2s
        smlal v20.2d, v12.2s, v14.2s
        smlal v20.2d, v7.2s, v9.2s
        ldr q23, [x28, #3936]
        smlal v20.2d, v23.2s, v5.2s
        ldr q30, [x28, #3952]
        ldr q16, [x28, #3920]
        add v29.2d, v30.2d, v16.2d
        str q24, [x28, #3984]
        ldr q24, [x28, #3904]
        smlal v29.2d, v22.2s, v24.2s
        smlal v29.2d, v12.2s, v11.2s
        smlal v29.2d, v7.2s, v14.2s
        smlal v29.2d, v23.2s, v9.2s
        str q20, [x28, #4000]
        ldr q20, [x28, #3888]
        smlal v29.2d, v20.2s, v5.2s
        str q29, [x28, #4016]
        ldr q29, [x28, #3968]
        str q27, [x28, #4032]
        ldr q27, [x28, #3840]
        str q21, [x28, #4048]
        add v21.2d, v29.2d, v27.2d
        ldr q16, [x28, #3824]
        smlal v21.2d, v22.2s, v16.2s
        smlal v21.2d, v12.2s, v24.2s
        smlal v21.2d, v7.2s, v11.2s
        smlal v21.2d, v23.2s, v14.2s
        smlal v21.2d, v20.2s, v9.2s
        ldr q27, [x28, #3808]
        smlal v21.2d, v27.2s, v5.2s
        str q21, [x28, #4064]
        ldr q21, [x28, #3856]
        str q3, [x28, #4080]
        add v3.2d, v8.2d, v21.2d
        ldr q21, [x28, #3792]
        smlal v3.2d, v22.2s, v21.2s
        smlal v3.2d, v12.2s, v16.2s
        smlal v3.2d, v7.2s, v24.2s
        smlal v3.2d, v23.2s, v11.2s
        smlal v3.2d, v20.2s, v14.2s
        smlal v3.2d, v27.2s, v9.2s
        str q13, [x28, #4096]
        ldr q13, [x28, #3776]
        smlal v3.2d, v13.2s, v5.2s
        str q3, [x28, #4112]
        ldr q3, [x28, #3872]
        str q15, [x28, #4128]
        add v15.2d, v0.2d, v3.2d
        str q0, [x28, #4144]
        ldr q0, [x28, #3760]
        smlal v15.2d, v22.2s, v0.2s
        smlal v15.2d, v12.2s, v21.2s
        smlal v15.2d, v7.2s, v16.2s
        smlal v15.2d, v23.2s, v24.2s
        smlal v15.2d, v20.2s, v11.2s
        smlal v15.2d, v27.2s, v14.2s
        smlal v15.2d, v13.2s, v9.2s
        ldr q22, [x28, #3744]
        smlal v15.2d, v22.2s, v5.2s
        add v5.2d, v4.2d, v18.2d
        smlal v5.2d, v12.2s, v0.2s
        smlal v5.2d, v7.2s, v21.2s
        smlal v5.2d, v23.2s, v16.2s
        smlal v5.2d, v20.2s, v24.2s
        smlal v5.2d, v27.2s, v11.2s
        smlal v5.2d, v13.2s, v14.2s
        smlal v5.2d, v22.2s, v9.2s
        add v4.2d, v6.2d, v25.2d
        smlal v4.2d, v7.2s, v0.2s
        smlal v4.2d, v23.2s, v21.2s
        smlal v4.2d, v20.2s, v16.2s
        smlal v4.2d, v27.2s, v24.2s
        smlal v4.2d, v13.2s, v11.2s
        smlal v4.2d, v22.2s, v14.2s
        add v12.2d, v2.2d, v19.2d
        smlal v12.2d, v23.2s, v0.2s
        smlal v12.2d, v20.2s, v21.2s
        smlal v12.2d, v27.2s, v16.2s
        smlal v12.2d, v13.2s, v24.2s
        smlal v12.2d, v22.2s, v11.2s
        add v23.2d, v1.2d, v17.2d
        smlal v23.2d, v20.2s, v0.2s
        smlal v23.2d, v27.2s, v21.2s
        smlal v23.2d, v13.2s, v16.2s
        smlal v23.2d, v22.2s, v24.2s
        add v20.2d, v30.2d, v31.2d
        smlal v20.2d, v27.2s, v0.2s
        smlal v20.2d, v13.2s, v21.2s
        smlal v20.2d, v22.2s, v16.2s
        add v24.2d, v29.2d, v26.2d
        smlal v24.2d, v13.2s, v0.2s
        smlal v24.2d, v22.2s, v21.2s
        add v30.2d, v8.2d, v28.2d
        smlal v30.2d, v22.2s, v0.2s
        shl v27.2d, v10.2d, #40
        ldr q16, [x28, #4128]
        usra v16.2d, v27.2d, #16
        ldr q29, [x28, #4096]
        shl v21.2d, v29.2d, #40
        ldr q22, [x28, #4080]
        usra v22.2d, v21.2d, #16
        ssra v22.2d, v10.2d, #24
        ldr q27, [x28, #3840]
        shl v21.2d, v27.2d, #40
        ldr q9, [x28, #3920]
        usra v9.2d, v21.2d, #16
        ssra v9.2d, v29.2d, #24
        shl v21.2d, v3.2d, #40
        ldr q29, [x28, #3856]
        usra v29.2d, v21.2d, #16
        ssra v29.2d, v27.2d, #24
        ldr q21, [x28, #4048]
        shl v27.2d, v21.2d, #40
        ldr q6, [x28, #4032]
        usra v6.2d, v27.2d, #16
        ssra v6.2d, v3.2d, #24
        ldr q27, [x28, #4000]
        shl v7.2d, v27.2d, #40
        ldr q14, [x28, #3984]
        usra v14.2d, v7.2d, #16
        ssra v14.2d, v21.2d, #24
        ldr q21, [x28, #4064]
        shl v2.2d, v21.2d, #40
        ldr q11, [x28, #4016]
        usra v11.2d, v2.2d, #16
        ssra v11.2d, v27.2d, #24
        shl v27.2d, v15.2d, #40
        ldr q1, [x28, #4112]
        usra v1.2d, v27.2d, #16
        ssra v1.2d, v21.2d, #24
        shl v27.2d, v4.2d, #40
        usra v5.2d, v27.2d, #16
        ssra v5.2d, v15.2d, #24
        shl v21.2d, v23.2d, #40
        usra v12.2d, v21.2d, #16
        ssra v12.2d, v4.2d, #24
        shl v27.2d, v24.2d, #40
        usra v20.2d, v27.2d, #16
        ssra v20.2d, v23.2d, #24
        ldr q21, [x28, #4144]
        shl v27.2d, v21.2d, #40
        usra v30.2d, v27.2d, #16
        ssra v30.2d, v24.2d, #24
        shl v23.2d, v25.2d, #40
        usra v18.2d, v23.2d, #16
        ssra v18.2d, v21.2d, #24
        shl v27.2d, v17.2d, #40
        usra v19.2d, v27.2d, #16
        ssra v19.2d, v25.2d, #24
        shl v24.2d, v26.2d, #40
        usra v31.2d, v24.2d, #16
        ssra v31.2d, v17.2d, #24
        ssra v28.2d, v26.2d, #24
        movi v23.2d, #0xffffffffffffffff
        ushr v21.2d, v23.2d, #16
        add v27.2d, v5.2d, v31.2d
        shl v25.2d, v31.2d, #48
        usra v27.2d, v25.2d, #16
        ssra v12.2d, v31.2d, #16
        add v24.2d, v12.2d, v28.2d
        shl v17.2d, v28.2d, #48
        usra v24.2d, v17.2d, #16
        ssra v20.2d, v28.2d, #16
        add v26.2d, v1.2d, v28.2d
        add v23.2d, v26.2d, v19.2d
        sub v25.2d, v19.2d, v28.2d
        ssra v25.2d, v23.2d, #32
        sshr v17.2d, v25.2d, #16
        add v26.2d, v16.2d, v27.2d
        add v28.2d, v26.2d, v17.2d
        sshr v16.2d, v28.2d, #32
        add v26.2d, v27.2d, v17.2d
        sub v16.2d, v16.2d, v26.2d
        add v26.2d, v22.2d, v24.2d
        sshr v22.2d, v26.2d, #32
        sub v22.2d, v22.2d, v24.2d
        add v13.2d, v9.2d, v20.2d
        add v8.2d, v13.2d, v27.2d
        add v0.2d, v8.2d, v17.2d
        sub v27.2d, v27.2d, v20.2d
        add v27.2d, v27.2d, v17.2d
        ssra v27.2d, v0.2d, #32
        add v17.2d, v29.2d, v30.2d
        add v29.2d, v17.2d, v24.2d
        sub v17.2d, v24.2d, v30.2d
        ssra v17.2d, v29.2d, #32
        add v24.2d, v6.2d, v18.2d
        add v24.2d, v24.2d, v20.2d
        sub v20.2d, v20.2d, v18.2d
        ssra v20.2d, v24.2d, #32
        add v10.2d, v14.2d, v19.2d
        add v3.2d, v10.2d, v30.2d
        sub v30.2d, v30.2d, v19.2d
        ssra v30.2d, v3.2d, #32
        add v19.2d, v11.2d, v31.2d
        add v19.2d, v19.2d, v18.2d
        sub v18.2d, v18.2d, v31.2d
        ssra v18.2d, v19.2d, #32
        sli v28.2d, v16.2d, #32
        and v31.16b, v28.16b, v21.16b
        sli v26.2d, v22.2d, #32
        and v28.16b, v26.16b, v21.16b
        ssra v28.2d, v16.2d, #16
        sli v0.2d, v27.2d, #32
        and v26.16b, v0.16b, v21.16b
        ssra v26.2d, v22.2d, #16
        sli v29.2d, v17.2d, #32
        and v16.16b, v29.16b, v21.16b
        ssra v16.2d, v27.2d, #16
        sli v24.2d, v20.2d, #32
        and v22.16b, v24.16b, v21.16b
        ssra v22.2d, v17.2d, #16
        sli v3.2d, v30.2d, #32
        and v29.16b, v3.16b, v21.16b
        ssra v29.2d, v20.2d, #16
        sli v19.2d, v18.2d, #32
        and v27.16b, v19.16b, v21.16b
        ssra v27.2d, v30.2d, #16
        sli v23.2d, v25.2d, #32
        and v24.16b, v23.16b, v21.16b
        ssra v24.2d, v18.2d, #16
        str q31, [x28, #1408]
        str q28, [x28, #1424]
        str q26, [x28, #1440]
        str q16, [x28, #1456]
        str q22, [x28, #1472]
        str q29, [x28, #1488]
        str q27, [x28, #1504]
        str q24, [x28, #1520]
        stp x4, x6, [x28, #192]
        stp x19, x8, [x28, #208]
        stp x9, x21, [x28, #224]
        stp x24, x14, [x28, #240]
        ldr x13, [x28, #1416]
        ldr x12, [x28, #1432]
        ldr x3, [x28, #1448]
        ldr x30, [x28, #1464]
        ldr x16, [x28, #1480]
        ldr x11, [x28, #1496]
        ldr x29, [x28, #1512]
        ldr x0, [x28, #1528]
        ldr x25, [x28, #2400]
        add x22, x25, x13, lsl #1
        ldr x5, [x28, #2416]
        add x10, x5, x12, lsl #1
        ldr x7, [x28, #2408]
        add x20, x7, x3, lsl #1
        ldr x23, [x28, #2344]
        add x15, x23, x30, lsl #1
        ldr x17, [x28, #2336]
        add x1, x17, x16, lsl #1
        ldr x2, [x28, #2328]
        add x4, x2, x11, lsl #1
        ldr x6, [x28, #2320]
        add x19, x6, x29, lsl #1
        ldr x8, [x28, #2312]
        add x9, x8, x0, lsl #1
        stp x22, x10, [x28, #320]
        stp x20, x15, [x28, #336]
        stp x1, x4, [x28, #352]
        stp x19, x9, [x28, #368]
        ldr x21, [x28, #1408]
        ldr x24, [x28, #1424]
        ldr x14, [x28, #1440]
        ldr x25, [x28, #1456]
        ldr x13, [x28, #1472]
        ldr x5, [x28, #1488]
        ldr x12, [x28, #1504]
        ldr x7, [x28, #1520]
        ldr x3, [x28, #1536]
        ldr x23, [x28, #1544]
        ldr x30, [x28, #1552]
        ldr x17, [x28, #1560]
        ldr x16, [x28, #1568]
        ldr x2, [x28, #1576]
        ldr x11, [x28, #1584]
        ldr x6, [x28, #1592]
        ldr x29, [x28, #1600]
        ldr x8, [x28, #1608]
        ldr x0, [x28, #1616]
        ldr x22, [x28, #1624]
        ldr x10, [x28, #1632]
        ldr x20, [x28, #1640]
        ldr x15, [x28, #1648]
        ldr x1, [x28, #1656]
        add x4, x3, x21, lsl #2
        add x19, x30, x24, lsl #2
        add x9, x16, x14, lsl #2
        add x3, x11, x25, lsl #2
        add x21, x29, x13, lsl #2
        add x30, x0, x5, lsl #2
        add x24, x10, x12, lsl #2
        add x16, x15, x7, lsl #2
        and x14, x4, #0xffffffffffff
        and x11, x19, #0xffffffffffff
        and x25, x9, #0xffffffffffff
        and x29, x3, #0xffffffffffff
        and x13, x21, #0xffffffffffff
        and x0, x30, #0xffffffffffff
        and x5, x24, #0xffffffffffff
        and x10, x16, #0xffffffffffff
        asr x12, x16, #48
        add x15, x14, x12
        sub x7, x15, x12, lsl #32
        add x16, x11, x4, asr #48
        add x14, x25, x19, asr #48
        add x15, x14, x12
        add x11, x15, x12, lsl #32
        add x4, x29, x9, asr #48
        add x25, x13, x3, asr #48
        add x19, x0, x21, asr #48
        add x14, x5, x30, asr #48
        add x15, x10, x24, asr #48
        sub x12, x23, x7
        sub x29, x17, x16
        sub x9, x2, x11
        sub x13, x6, x4
        sub x3, x8, x25
        sub x0, x22, x19
        sub x21, x20, x14
        sub x5, x1, x15
        stp x7, x16, [x28, #0]
        stp x11, x4, [x28, #16]
        stp x25, x19, [x28, #32]
        stp x14, x15, [x28, #48]
        stp x12, x29, [x28, #64]
        stp x9, x13, [x28, #80]
        stp x3, x0, [x28, #96]
        stp x21, x5, [x28, #112]
        stp x23, x17, [x28, #384]
        stp x2, x6, [x28, #400]
        stp x8, x22, [x28, #416]
        stp x20, x1, [x28, #432]
        add x27, x27, #128
        subs x26, x26, #1
        b.ne Lp384_jscalarmul_alt_step_loop
        add x9, sp, #3, lsl #12
        add x9, x9, #1984
        ldr x1, [x9, #8]
        add x1, x1, #96
        add x0, sp, #2, lsl #12
        add x0, x0, #2368
        ldp x3, x4, [x1]
        ldp x5, x6, [x1, #16]
        ldp x7, x8, [x1, #32]
        and x9, x3, #0xffffffffffff
        extr x10, x4, x3, #48
        and x10, x10, #0xffffffffffff
        stp x9, x10, [x0]
        extr x9, x5, x4, #32
        and x9, x9, #0xffffffffffff
        lsr x10, x5, #16
        stp x9, x10, [x0, #16]
        and x9, x6, #0xffffffffffff
        extr x10, x7, x6, #48
        and x10, x10, #0xffffffffffff
        stp x9, x10, [x0, #32]
        extr x9, x8, x7, #32
        and x9, x9, #0xffffffffffff
        lsr x10, x8, #16
        stp x9, x10, [x0, #48]
        add x27, sp, #3, lsl #12
        add x28, sp, #3, lsl #12
        add x28, x28, #128
        sub x0, x27, #1920
        sub x1, x27, #1856
        sub x8, x27, #1664
        sub x2, x27, #2368
        sub x3, x27, #1984
        sub x9, x27, #1600
        add x4, x27, #2112
        sub x5, x27, #1728
        sub x10, x27, #1536
        sub x6, x27, #2176
        sub x7, x27, #2048
        sub x11, x27, #1472
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #2000
        ldp q0, q1, [x0, #336]
        ldp q2, q3, [x0, #368]
        add v4.2d, v0.2d, v0.2d
        add v5.2d, v1.2d, v1.2d
        add v6.2d, v2.2d, v2.2d
        add v7.2d, v3.2d, v3.2d
        ldp q8, q9, [x0, #400]
        ldp q10, q11, [x0, #432]
        sub v12.2d, v4.2d, v8.2d
        sub v13.2d, v5.2d, v9.2d
        sub v14.2d, v6.2d, v10.2d
        sub v15.2d, v7.2d, v11.2d
        stp q12, q13, [x0, #-176]
        stp q14, q15, [x0, #-144]
        ldp q16, q17, [x0, #528]
        ldp q18, q19, [x0, #560]
        shl v20.2d, v16.2d, #2
        shl v21.2d, v17.2d, #2
        shl v22.2d, v18.2d, #2
        shl v23.2d, v19.2d, #2
        movi v24.2d, #0
        movi v25.2d, #0x0000ffffffffffff
        sshr v26.2d, v20.2d, #48
        sshr v27.2d, v21.2d, #48
        sshr v28.2d, v22.2d, #48
        sshr v29.2d, v23.2d, #48
        and v30.16b, v20.16b, v25.16b
        and v31.16b, v21.16b, v25.16b
        and v0.16b, v22.16b, v25.16b
        and v1.16b, v23.16b, v25.16b
        ext v2.16b, v29.16b, v26.16b, #8
        ext v3.16b, v26.16b, v27.16b, #8
        ext v4.16b, v27.16b, v28.16b, #8
        ext v8.16b, v28.16b, v29.16b, #8
        shl v5.2d, v29.2d, #32
        add v9.2d, v29.2d, v5.2d
        ext v6.16b, v5.16b, v24.16b, #8
        ext v10.16b, v9.16b, v24.16b, #8
        add v7.2d, v30.2d, v2.2d
        add v11.2d, v31.2d, v3.2d
        add v12.2d, v0.2d, v4.2d
        add v13.2d, v1.2d, v8.2d
        sub v14.2d, v7.2d, v6.2d
        add v15.2d, v11.2d, v10.2d
        stp q14, q15, [x0, #272]
        stp q12, q13, [x0, #304]
        ldp q16, q17, [x0, #464]
        ldp q18, q19, [x0, #496]
        add v20.2d, v16.2d, v16.2d
        add v21.2d, v17.2d, v17.2d
        add v22.2d, v18.2d, v18.2d
        add v23.2d, v19.2d, v19.2d
        add x1, x27, #2000
        stp q20, q21, [x1, #112]
        stp q22, q23, [x1, #144]
        sub x0, x27, #2176
        sub x1, x27, #1984
        sub x8, x27, #1536
        sub x2, x27, #2048
        add x3, x27, #2112
        sub x9, x27, #1472
        sub x4, x27, #2176
        sub x5, x27, #1984
        add x10, x28, #704
        sub x6, x27, #2176
        sub x7, x27, #1984
        add x11, x28, #768
        bl Lp384_jscalarmul_alt_k4
        sub x0, x27, #2000
        ldp q0, q1, [x0, #464]
        ldp q2, q3, [x0, #496]
        shl v4.2d, v0.2d, #2
        shl v5.2d, v1.2d, #2
        shl v6.2d, v2.2d, #2
        shl v7.2d, v3.2d, #2
        movi v8.2d, #0
        movi v9.2d, #0x0000ffffffffffff
        sshr v10.2d, v4.2d, #48
        sshr v11.2d, v5.2d, #48
        sshr v12.2d, v6.2d, #48
        sshr v13.2d, v7.2d, #48
        and v14.16b, v4.16b, v9.16b
        and v15.16b, v5.16b, v9.16b
        and v16.16b, v6.16b, v9.16b
        and v17.16b, v7.16b, v9.16b
        ext v18.16b, v13.16b, v10.16b, #8
        ext v19.16b, v10.16b, v11.16b, #8
        ext v20.16b, v11.16b, v12.16b, #8
        ext v21.16b, v12.16b, v13.16b, #8
        shl v22.2d, v13.2d, #32
        add v23.2d, v13.2d, v22.2d
        ext v24.16b, v22.16b, v8.16b, #8
        ext v25.16b, v23.16b, v8.16b, #8
        add v26.2d, v14.2d, v18.2d
        add v27.2d, v15.2d, v19.2d
        add v28.2d, v16.2d, v20.2d
        add v29.2d, v17.2d, v21.2d
        sub v30.2d, v26.2d, v24.2d
        add v31.2d, v27.2d, v25.2d
        add x1, x27, #2000
        stp q30, q31, [x1, #112]
        stp q28, q29, [x1, #144]
        add x9, sp, #3, lsl #12
        add x9, x9, #1984
        ldr x0, [x9]
        add x1, sp, #2, lsl #12
        add x1, x1, #2368
        add x2, x0, #0
        ldp x3, x4, [x1]
        ldp x5, x6, [x1, #16]
        ldp x7, x8, [x1, #32]
        ldp x9, x10, [x1, #48]
        add x4, x4, x3, asr #48
        and x3, x3, #0xffffffffffff
        add x5, x5, x4, asr #48
        and x4, x4, #0xffffffffffff
        add x6, x6, x5, asr #48
        and x5, x5, #0xffffffffffff
        add x7, x7, x6, asr #48
        and x6, x6, #0xffffffffffff
        add x8, x8, x7, asr #48
        and x7, x7, #0xffffffffffff
        add x9, x9, x8, asr #48
        and x8, x8, #0xffffffffffff
        add x10, x10, x9, asr #48
        and x9, x9, #0xffffffffffff
        asr x11, x10, #48
        and x10, x10, #0xffffffffffff
        orr x12, x3, x4, lsl #48
        lsr x13, x4, #16
        orr x13, x13, x5, lsl #32
        lsr x14, x5, #32
        orr x14, x14, x6, lsl #16
        orr x15, x7, x8, lsl #48
        lsr x16, x8, #16
        orr x16, x16, x9, lsl #32
        lsr x17, x9, #32
        orr x17, x17, x10, lsl #16
        sub x3, x11, x11, lsl #32
        lsl x4, x11, #32
        asr x5, x3, #63
        asr x6, x11, #63
        adds x12, x12, x3
        adcs x13, x13, x5
        adcs x14, x14, x5
        adcs x15, x15, x5
        adcs x16, x16, x5
        adcs x17, x17, x5
        adc x7, x5, xzr
        adds x13, x13, x4
        adcs x14, x14, x6
        adcs x15, x15, x6
        adcs x16, x16, x6
        adcs x17, x17, x6
        adc x7, x7, x6
        adds x14, x14, x11
        adcs x15, x15, x6
        adcs x16, x16, x6
        adcs x17, x17, x6
        adc x7, x7, x6
        movz x10, #0xffff, lsl #0
        movk x10, #0xffff, lsl #16
        subs x3, x12, x10
        movz x10, #0xffff, lsl #32
        movk x10, #0xffff, lsl #48
        sbcs x4, x13, x10
        movz x10, #0xfffe, lsl #0
        movk x10, #0xffff, lsl #16
        movk x10, #0xffff, lsl #32
        movk x10, #0xffff, lsl #48
        sbcs x5, x14, x10
        mov x10, #-1
        sbcs x6, x15, x10
        mov x10, #-1
        sbcs x8, x16, x10
        mov x10, #-1
        sbcs x9, x17, x10
        sbc x11, x7, xzr
        cmp x11, #0
        csel x12, x3, x12, ge
        csel x13, x4, x13, ge
        csel x14, x5, x14, ge
        csel x15, x6, x15, ge
        csel x16, x8, x16, ge
        csel x17, x9, x17, ge
        csel x7, x11, x7, ge
        asr x11, x7, #63
        movz x10, #0xffff, lsl #0
        movk x10, #0xffff, lsl #16
        and x10, x10, x11
        adds x12, x12, x10
        movz x10, #0xffff, lsl #32
        movk x10, #0xffff, lsl #48
        and x10, x10, x11
        adcs x13, x13, x10
        movz x10, #0xfffe, lsl #0
        movk x10, #0xffff, lsl #16
        movk x10, #0xffff, lsl #32
        movk x10, #0xffff, lsl #48
        and x10, x10, x11
        adcs x14, x14, x10
        mov x10, #-1
        and x10, x10, x11
        adcs x15, x15, x10
        mov x10, #-1
        and x10, x10, x11
        adcs x16, x16, x10
        mov x10, #-1
        and x10, x10, x11
        adcs x17, x17, x10
        stp x12, x13, [x2]
        stp x14, x15, [x2, #16]
        stp x16, x17, [x2, #32]
        add x1, sp, #3, lsl #12
        add x1, x1, #2112
        add x2, x0, #48
        ldp x3, x4, [x1]
        ldp x5, x6, [x1, #16]
        ldp x7, x8, [x1, #32]
        ldp x9, x10, [x1, #48]
        add x4, x4, x3, asr #48
        and x3, x3, #0xffffffffffff
        add x5, x5, x4, asr #48
        and x4, x4, #0xffffffffffff
        add x6, x6, x5, asr #48
        and x5, x5, #0xffffffffffff
        add x7, x7, x6, asr #48
        and x6, x6, #0xffffffffffff
        add x8, x8, x7, asr #48
        and x7, x7, #0xffffffffffff
        add x9, x9, x8, asr #48
        and x8, x8, #0xffffffffffff
        add x10, x10, x9, asr #48
        and x9, x9, #0xffffffffffff
        asr x11, x10, #48
        and x10, x10, #0xffffffffffff
        orr x12, x3, x4, lsl #48
        lsr x13, x4, #16
        orr x13, x13, x5, lsl #32
        lsr x14, x5, #32
        orr x14, x14, x6, lsl #16
        orr x15, x7, x8, lsl #48
        lsr x16, x8, #16
        orr x16, x16, x9, lsl #32
        lsr x17, x9, #32
        orr x17, x17, x10, lsl #16
        sub x3, x11, x11, lsl #32
        lsl x4, x11, #32
        asr x5, x3, #63
        asr x6, x11, #63
        adds x12, x12, x3
        adcs x13, x13, x5
        adcs x14, x14, x5
        adcs x15, x15, x5
        adcs x16, x16, x5
        adcs x17, x17, x5
        adc x7, x5, xzr
        adds x13, x13, x4
        adcs x14, x14, x6
        adcs x15, x15, x6
        adcs x16, x16, x6
        adcs x17, x17, x6
        adc x7, x7, x6
        adds x14, x14, x11
        adcs x15, x15, x6
        adcs x16, x16, x6
        adcs x17, x17, x6
        adc x7, x7, x6
        movz x10, #0xffff, lsl #0
        movk x10, #0xffff, lsl #16
        subs x3, x12, x10
        movz x10, #0xffff, lsl #32
        movk x10, #0xffff, lsl #48
        sbcs x4, x13, x10
        movz x10, #0xfffe, lsl #0
        movk x10, #0xffff, lsl #16
        movk x10, #0xffff, lsl #32
        movk x10, #0xffff, lsl #48
        sbcs x5, x14, x10
        mov x10, #-1
        sbcs x6, x15, x10
        mov x10, #-1
        sbcs x8, x16, x10
        mov x10, #-1
        sbcs x9, x17, x10
        sbc x11, x7, xzr
        cmp x11, #0
        csel x12, x3, x12, ge
        csel x13, x4, x13, ge
        csel x14, x5, x14, ge
        csel x15, x6, x15, ge
        csel x16, x8, x16, ge
        csel x17, x9, x17, ge
        csel x7, x11, x7, ge
        asr x11, x7, #63
        movz x10, #0xffff, lsl #0
        movk x10, #0xffff, lsl #16
        and x10, x10, x11
        adds x12, x12, x10
        movz x10, #0xffff, lsl #32
        movk x10, #0xffff, lsl #48
        and x10, x10, x11
        adcs x13, x13, x10
        movz x10, #0xfffe, lsl #0
        movk x10, #0xffff, lsl #16
        movk x10, #0xffff, lsl #32
        movk x10, #0xffff, lsl #48
        and x10, x10, x11
        adcs x14, x14, x10
        mov x10, #-1
        and x10, x10, x11
        adcs x15, x15, x10
        mov x10, #-1
        and x10, x10, x11
        adcs x16, x16, x10
        mov x10, #-1
        and x10, x10, x11
        adcs x17, x17, x10
        stp x12, x13, [x2]
        stp x14, x15, [x2, #16]
        stp x16, x17, [x2, #32]
        add x1, sp, #2, lsl #12
        add x1, x1, #2624
        add x2, x0, #96
        ldp x3, x4, [x1]
        ldp x5, x6, [x1, #16]
        ldp x7, x8, [x1, #32]
        ldp x9, x10, [x1, #48]
        add x4, x4, x3, asr #48
        and x3, x3, #0xffffffffffff
        add x5, x5, x4, asr #48
        and x4, x4, #0xffffffffffff
        add x6, x6, x5, asr #48
        and x5, x5, #0xffffffffffff
        add x7, x7, x6, asr #48
        and x6, x6, #0xffffffffffff
        add x8, x8, x7, asr #48
        and x7, x7, #0xffffffffffff
        add x9, x9, x8, asr #48
        and x8, x8, #0xffffffffffff
        add x10, x10, x9, asr #48
        and x9, x9, #0xffffffffffff
        asr x11, x10, #48
        and x10, x10, #0xffffffffffff
        orr x12, x3, x4, lsl #48
        lsr x13, x4, #16
        orr x13, x13, x5, lsl #32
        lsr x14, x5, #32
        orr x14, x14, x6, lsl #16
        orr x15, x7, x8, lsl #48
        lsr x16, x8, #16
        orr x16, x16, x9, lsl #32
        lsr x17, x9, #32
        orr x17, x17, x10, lsl #16
        sub x3, x11, x11, lsl #32
        lsl x4, x11, #32
        asr x5, x3, #63
        asr x6, x11, #63
        adds x12, x12, x3
        adcs x13, x13, x5
        adcs x14, x14, x5
        adcs x15, x15, x5
        adcs x16, x16, x5
        adcs x17, x17, x5
        adc x7, x5, xzr
        adds x13, x13, x4
        adcs x14, x14, x6
        adcs x15, x15, x6
        adcs x16, x16, x6
        adcs x17, x17, x6
        adc x7, x7, x6
        adds x14, x14, x11
        adcs x15, x15, x6
        adcs x16, x16, x6
        adcs x17, x17, x6
        adc x7, x7, x6
        movz x10, #0xffff, lsl #0
        movk x10, #0xffff, lsl #16
        subs x3, x12, x10
        movz x10, #0xffff, lsl #32
        movk x10, #0xffff, lsl #48
        sbcs x4, x13, x10
        movz x10, #0xfffe, lsl #0
        movk x10, #0xffff, lsl #16
        movk x10, #0xffff, lsl #32
        movk x10, #0xffff, lsl #48
        sbcs x5, x14, x10
        mov x10, #-1
        sbcs x6, x15, x10
        mov x10, #-1
        sbcs x8, x16, x10
        mov x10, #-1
        sbcs x9, x17, x10
        sbc x11, x7, xzr
        cmp x11, #0
        csel x12, x3, x12, ge
        csel x13, x4, x13, ge
        csel x14, x5, x14, ge
        csel x15, x6, x15, ge
        csel x16, x8, x16, ge
        csel x17, x9, x17, ge
        csel x7, x11, x7, ge
        asr x11, x7, #63
        movz x10, #0xffff, lsl #0
        movk x10, #0xffff, lsl #16
        and x10, x10, x11
        adds x12, x12, x10
        movz x10, #0xffff, lsl #32
        movk x10, #0xffff, lsl #48
        and x10, x10, x11
        adcs x13, x13, x10
        movz x10, #0xfffe, lsl #0
        movk x10, #0xffff, lsl #16
        movk x10, #0xffff, lsl #32
        movk x10, #0xffff, lsl #48
        and x10, x10, x11
        adcs x14, x14, x10
        mov x10, #-1
        and x10, x10, x11
        adcs x15, x15, x10
        mov x10, #-1
        and x10, x10, x11
        adcs x16, x16, x10
        mov x10, #-1
        and x10, x10, x11
        adcs x17, x17, x10
        stp x12, x13, [x2]
        stp x14, x15, [x2, #16]
        stp x16, x17, [x2, #32]

// Restore registers and return

        CFI_INC_SP(2176)
        CFI_INC_SP(12288)
        CFI_POP2(d14,d15)
        CFI_POP2(d12,d13)
        CFI_POP2(d10,d11)
        CFI_POP2(d8,d9)
        CFI_POP2(x29,x30)
        CFI_POP2(x27,x28)
        CFI_POP2(x25,x26)
        CFI_POP2(x23,x24)
        CFI_POP2(x21,x22)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(p384_jscalarmul_alt)

// Doublings: x27 of them on the state at x28

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_alt_dbl)

.balign 64
Lp384_jscalarmul_alt_dbl:
        CFI_START
        CFI_PUSH1Z(x30)
.balign 64
Lp384_jscalarmul_alt_dbl_loop:
        ldr x0, [x28, #392]
        ldr x1, [x28, #408]
        ldr x2, [x28, #424]
        ldr x3, [x28, #440]
        ldr x4, [x28, #456]
        ldr x5, [x28, #472]
        ldr x6, [x28, #488]
        ldr x7, [x28, #504]
        ldp x8, x9, [x28, #0]
        ldp x10, x11, [x28, #16]
        ldp x12, x13, [x28, #32]
        ldp x14, x15, [x28, #48]
        ldp x16, x17, [x28, #64]
        ldp x19, x20, [x28, #80]
        ldp x21, x22, [x28, #96]
        ldp x23, x24, [x28, #112]
        sub x25, x0, x8
        sub x26, x1, x10
        sub x29, x2, x12
        sub x30, x3, x14
        sub x0, x4, x16
        sub x1, x5, x19
        sub x2, x6, x21
        sub x3, x7, x23
        sub x4, x25, x9
        sub x5, x26, x11
        sub x6, x29, x13
        sub x7, x30, x15
        str x30, [x28, #640]
        sub x30, x0, x17
        str x0, [x28, #648]
        sub x0, x1, x20
        str x1, [x28, #656]
        sub x1, x2, x22
        str x2, [x28, #664]
        sub x2, x3, x24
        stp x4, x9, [x28, #256]
        stp x5, x11, [x28, #272]
        stp x6, x13, [x28, #288]
        stp x7, x15, [x28, #304]
        ldp q16, q17, [x28, #288]
        ldp q18, q19, [x28, #256]
        stp x30, x17, [x28, #320]
        stp x0, x20, [x28, #336]
        ldp q20, q21, [x28, #320]
        movi v22.2d, #0xffffffffffffffff
        movi v23.2d, #0xffffffffffffffff
        stp x1, x22, [x28, #352]
        stp x2, x24, [x28, #368]
        ldp q24, q25, [x28, #352]
        ushr v26.4s, v22.4s, #8
        ushr v27.2d, v23.2d, #16
        shrn v28.2s, v17.2d, #24
        uzp1 v29.4s, v18.4s, v20.4s
        shrn v30.2s, v18.2d, #24
        uzp1 v31.4s, v19.4s, v21.4s
        uzp1 v22.4s, v17.4s, v25.4s
        shrn v23.2s, v19.2d, #24
        shrn v18.2s, v16.2d, #24
        uzp1 v17.4s, v16.4s, v24.4s
        shrn2 v28.4s, v25.2d, #24
        and v19.16b, v29.16b, v26.16b
        shrn2 v30.4s, v20.2d, #24
        and v16.16b, v31.16b, v26.16b
        and v25.16b, v22.16b, v26.16b
        shrn2 v23.4s, v21.2d, #24
        shrn2 v18.4s, v24.2d, #24
        and v29.16b, v17.16b, v26.16b
        lsl x9, x8, #12
        lsl x11, x10, #12
        add v20.4s, v28.4s, v28.4s
        lsl x13, x12, #12
        lsl x15, x14, #12
        smull v31.2d, v28.2s, v28.2s
        lsl x17, x16, #12
        lsl x20, x19, #12
        add v22.4s, v16.4s, v16.4s
        lsl x22, x21, #12
        ext v21.16b, v28.16b, v28.16b, #8
        lsl x24, x23, #12
        str x3, [x28, #672]
        mul x3, x8, x4
        add v24.4s, v25.4s, v25.4s
        str x29, [x28, #680]
        smulh x29, x9, x4
        sub x3, x3, x29, lsl #52
        add v17.4s, v18.4s, v18.4s
        str x26, [x28, #688]
        mul x26, x8, x5
        str x25, [x28, #696]
        smulh x25, x9, x5
        add v26.4s, v29.4s, v29.4s
        str x3, [x28, #704]
        mul x3, x10, x4
        add v0.4s, v23.4s, v23.4s
        add x26, x26, x3
        smulh x3, x11, x4
        smull v1.2d, v19.2s, v20.2s
        add x25, x25, x3
        sub x3, x26, x25, lsl #52
        smull v2.2d, v30.2s, v20.2s
        add x26, x3, x29, lsl #4
        mul x3, x8, x6
        ext v3.16b, v19.16b, v19.16b, #8
        smulh x29, x9, x6
        ext v4.16b, v25.16b, v25.16b, #8
        str x26, [x28, #712]
        mul x26, x10, x5
        add x3, x3, x26
        smull2 v5.2d, v19.4s, v20.4s
        smulh x26, x11, x5
        add x29, x29, x26
        smull v6.2d, v19.2s, v24.2s
        mul x26, x12, x4
        sub v21.4s, v28.4s, v21.4s
        add x3, x3, x26
        smulh x26, x13, x4
        add v7.4s, v30.4s, v30.4s
        add x29, x29, x26
        sub x26, x3, x29, lsl #52
        smlal2 v31.2d, v19.4s, v24.4s
        add x3, x26, x25, lsl #4
        mul x26, x8, x7
        smlal v1.2d, v30.2s, v24.2s
        smulh x25, x9, x7
        sub v8.4s, v19.4s, v3.4s
        str x3, [x28, #720]
        mul x3, x10, x6
        add x26, x26, x3
        sub v9.4s, v25.4s, v4.4s
        smulh x3, x11, x6
        add x25, x25, x3
        smlal v2.2d, v16.2s, v24.2s
        mul x3, x12, x5
        add x26, x26, x3
        smlal2 v5.2d, v30.4s, v24.4s
        smulh x3, x13, x5
        add v10.4s, v19.4s, v19.4s
        add x25, x25, x3
        mul x3, x14, x4
        add v11.4s, v21.4s, v21.4s
        add x26, x26, x3
        smulh x3, x15, x4
        smlal v6.2d, v30.2s, v17.2s
        add x25, x25, x3
        sub x3, x26, x25, lsl #52
        smlal2 v31.2d, v30.4s, v17.4s
        add x26, x3, x29, lsl #4
        add v12.4s, v8.4s, v8.4s
        mul x3, x8, x30
        smulh x29, x9, x30
        ext v13.16b, v30.16b, v30.16b, #8
        str x26, [x28, #728]
        mul x26, x10, x7
        add x3, x3, x26
        smlal v1.2d, v16.2s, v17.2s
        smulh x26, x11, x7
        add x29, x29, x26
        smlal v2.2d, v23.2s, v17.2s
        mul x26, x12, x6
        ext v14.16b, v18.16b, v18.16b, #8
        add x3, x3, x26
        smulh x26, x13, x6
        add v15.4s, v9.4s, v9.4s
        add x29, x29, x26
        mul x26, x14, x5
        smlal2 v5.2d, v16.4s, v17.4s
        add x3, x3, x26
        smlal v6.2d, v16.2s, v26.2s
        smulh x26, x15, x5
        add x29, x29, x26
        sub v3.4s, v30.4s, v13.4s
        mul x26, x16, x4
        add x3, x3, x26
        ext v4.16b, v16.16b, v16.16b, #8
        smulh x26, x17, x4
        add x29, x29, x26
        smlal2 v31.2d, v16.4s, v26.4s
        sub x26, x3, x29, lsl #52
        smlal v1.2d, v23.2s, v26.2s
        add x3, x26, x25, lsl #4
        mul x26, x8, x0
        sub v10.4s, v18.4s, v14.4s
        smulh x25, x9, x0
        str x3, [x28, #736]
        mul x3, x10, x30
        ext v12.16b, v23.16b, v23.16b, #8
        add x26, x26, x3
        smulh x3, x11, x30
        smlal v2.2d, v29.2s, v29.2s
        add x25, x25, x3
        smlal2 v5.2d, v23.4s, v26.4s
        mul x3, x12, x7
        add x26, x26, x3
        sub v13.4s, v16.4s, v4.4s
        smulh x3, x13, x7
        add x25, x25, x3
        smlal v6.2d, v23.2s, v23.2s
        mul x3, x14, x6
        add x26, x26, x3
        smlal2 v31.2d, v23.4s, v23.4s
        smulh x3, x15, x6
        sub v14.4s, v23.4s, v12.4s
        add x25, x25, x3
        mul x3, x16, x5
        smlal2 v2.2d, v19.4s, v19.4s
        add x26, x26, x3
        smulh x3, x17, x5
        smull2 v28.2d, v28.4s, v28.4s
        add x25, x25, x3
        mul x3, x19, x4
        ext v4.16b, v29.16b, v29.16b, #8
        add x26, x26, x3
        sub v12.4s, v29.4s, v4.4s
        smulh x3, x20, x4
        add x25, x25, x3
        smull v4.2d, v23.2s, v20.2s
        sub x3, x26, x25, lsl #52
        add x26, x3, x29, lsl #4
        smlal v4.2d, v29.2s, v24.2s
        mul x3, x8, x1
        smlal v4.2d, v18.2s, v18.2s
        smulh x29, x9, x1
        str x26, [x28, #744]
        mul x26, x10, x0
        smlal2 v4.2d, v19.4s, v22.4s
        add x3, x3, x26
        smulh x26, x11, x0
        smlal2 v4.2d, v30.4s, v30.4s
        add x29, x29, x26
        mul x26, x12, x30
        str q27, [x28, #1024]
        smull2 v27.2d, v30.4s, v20.4s
        add x3, x3, x26
        smlal2 v27.2d, v16.4s, v24.4s
        smulh x26, x13, x30
        add x29, x29, x26
        smlal2 v27.2d, v23.4s, v17.4s
        mul x26, x14, x7
        add x3, x3, x26
        smlal2 v27.2d, v29.4s, v29.4s
        smulh x26, x15, x7
        add x29, x29, x26
        str q9, [x28, #1040]
        smull v9.2d, v16.2s, v20.2s
        mul x26, x16, x6
        smlal v9.2d, v23.2s, v24.2s
        add x3, x3, x26
        smulh x26, x17, x6
        smlal v9.2d, v29.2s, v17.2s
        add x29, x29, x26
        mul x26, x19, x5
        smlal2 v9.2d, v19.4s, v7.4s
        add x3, x3, x26
        smulh x26, x20, x5
        smull v7.2d, v19.2s, v7.2s
        add x29, x29, x26
        str q4, [x28, #1056]
        add v4.2d, v5.2d, v1.2d
        mul x26, x21, x4
        add x3, x3, x26
        smlsl v4.2d, v8.2s, v11.2s
        smulh x26, x22, x4
        add x29, x29, x26
        smlsl v4.2d, v3.2s, v15.2s
        sub x26, x3, x29, lsl #52
        add x3, x26, x25, lsl #4
        str q1, [x28, #1072]
        smull v1.2d, v29.2s, v20.2s
        mul x26, x8, x2
        smlal v1.2d, v18.2s, v24.2s
        smulh x25, x9, x2
        mul x8, x10, x1
        smlal2 v1.2d, v19.4s, v0.4s
        add x9, x26, x8
        smulh x26, x11, x1
        smlal2 v1.2d, v30.4s, v22.4s
        add x8, x25, x26
        str q5, [x28, #1088]
        smull v5.2d, v18.2s, v20.2s
        mul x25, x12, x0
        add x26, x9, x25
        smlal v5.2d, v25.2s, v25.2s
        smulh x9, x13, x0
        add x25, x8, x9
        smlal2 v5.2d, v19.4s, v26.4s
        mul x8, x14, x30
        add x9, x26, x8
        smlal2 v5.2d, v30.4s, v0.4s
        smulh x26, x15, x30
        smlal2 v5.2d, v16.4s, v16.4s
        add x8, x25, x26
        mul x25, x16, x7
        str q5, [x28, #1104]
        smull v5.2d, v25.2s, v20.2s
        add x26, x9, x25
        smulh x9, x17, x7
        smlal2 v5.2d, v19.4s, v17.4s
        add x25, x8, x9
        mul x8, x19, x6
        smlal2 v5.2d, v30.4s, v26.4s
        add x9, x26, x8
        smlal2 v5.2d, v16.4s, v0.4s
        smulh x26, x20, x6
        add x8, x25, x26
        str q1, [x28, #1120]
        smull2 v1.2d, v16.4s, v20.4s
        mul x25, x21, x5
        add x26, x9, x25
        smlal2 v1.2d, v23.4s, v24.4s
        smulh x9, x22, x5
        add x25, x8, x9
        smull2 v23.2d, v23.4s, v20.4s
        mul x8, x23, x4
        smlal2 v23.2d, v29.4s, v24.4s
        add x9, x26, x8
        smulh x26, x24, x4
        smlal2 v1.2d, v29.4s, v17.4s
        add x8, x25, x26
        sub x4, x9, x8, lsl #52
        smull v17.2d, v19.2s, v17.2s
        add x25, x4, x29, lsl #4
        mul x26, x10, x2
        smull2 v29.2d, v29.4s, v20.4s
        smulh x9, x11, x2
        smlal2 v29.2d, v18.4s, v24.4s
        mul x4, x12, x1
        add x29, x26, x4
        smlal v17.2d, v30.2s, v26.2s
        smulh x10, x13, x1
        add x11, x9, x10
        smull v24.2d, v19.2s, v26.2s
        mul x26, x14, x0
        smlal2 v23.2d, v18.4s, v18.4s
        add x4, x29, x26
        smulh x9, x15, x0
        smlal v24.2d, v30.2s, v0.2s
        add x10, x11, x9
        mul x29, x16, x30
        smlal v17.2d, v16.2s, v0.2s
        add x26, x4, x29
        smulh x11, x17, x30
        smlal v24.2d, v16.2s, v16.2s
        add x9, x10, x11
        smull2 v26.2d, v18.4s, v20.4s
        mul x4, x19, x7
        add x29, x26, x4
        smull v16.2d, v19.2s, v0.2s
        smulh x10, x20, x7
        add x11, x9, x10
        smlal2 v26.2d, v25.4s, v25.4s
        mul x26, x21, x6
        add x4, x29, x26
        smull2 v18.2d, v25.4s, v20.4s
        smulh x9, x22, x6
        smlal v16.2d, v30.2s, v22.2s
        add x10, x11, x9
        mul x29, x23, x5
        smull v25.2d, v19.2s, v22.2s
        add x26, x4, x29
        smulh x11, x24, x5
        smull v20.2d, v19.2s, v19.2s
        add x9, x10, x11
        sub x4, x26, x9, lsl #52
        smlal v25.2d, v30.2s, v30.2s
        add x29, x4, x8, lsl #4
        add v22.2d, v31.2d, v6.2d
        mul x5, x12, x2
        smulh x10, x13, x2
        add v19.2d, v31.2d, v28.2d
        mul x11, x14, x1
        add x26, x5, x11
        smlsl v19.2d, v21.2s, v21.2s
        smulh x4, x15, x1
        add x8, x10, x4
        smlsl v22.2d, v8.2s, v15.2s
        mul x12, x16, x0
        ssra v28.2d, v18.2d, #24
        add x13, x26, x12
        smulh x5, x17, x0
        add v30.2d, v2.2d, v27.2d
        add x11, x8, x5
        mul x10, x19, x30
        add v31.2d, v2.2d, v20.2d
        add x4, x13, x10
        smlsl v30.2d, v3.2s, v11.2s
        smulh x26, x20, x30
        add x12, x11, x26
        smlsl v30.2d, v13.2s, v15.2s
        mul x8, x21, x7
        add x5, x4, x8
        smlsl v31.2d, v8.2s, v8.2s
        smulh x13, x22, x7
        add x10, x12, x13
        add v21.4s, v10.4s, v10.4s
        mul x11, x23, x6
        smlsl v22.2d, v3.2s, v21.2s
        add x26, x5, x11
        smulh x4, x24, x6
        smlsl v4.2d, v13.2s, v21.2s
        add x8, x10, x4
        sub x12, x26, x8, lsl #52
        smlsl v30.2d, v14.2s, v21.2s
        add x13, x12, x9, lsl #4
        mul x5, x14, x2
        smlsl v30.2d, v12.2s, v12.2s
        smulh x11, x15, x2
        add v0.2d, v9.2d, v1.2d
        mul x6, x16, x1
        add x10, x5, x6
        add v2.2d, v9.2d, v7.2d
        smulh x4, x17, x1
        add x26, x11, x4
        smlsl v0.2d, v13.2s, v11.2s
        mul x12, x19, x0
        add x9, x10, x12
        smlsl v0.2d, v14.2s, v15.2s
        smulh x14, x20, x0
        smlsl v0.2d, v12.2s, v21.2s
        add x15, x26, x14
        mul x5, x21, x30
        ldr q9, [x28, #1056]
        str q20, [x28, #1136]
        add v20.2d, v9.2d, v23.2d
        add x6, x9, x5
        smulh x11, x22, x30
        add v9.2d, v9.2d, v25.2d
        add x4, x15, x11
        mul x10, x23, x7
        smlsl v20.2d, v14.2s, v11.2s
        add x12, x6, x10
        smlsl v20.2d, v12.2s, v15.2s
        smulh x26, x24, x7
        add x14, x4, x26
        smlsl v20.2d, v10.2s, v10.2s
        sub x9, x12, x14, lsl #52
        add x5, x9, x8, lsl #4
        str q6, [x28, #1152]
        add v6.2d, v5.2d, v17.2d
        mul x15, x16, x2
        add v5.2d, v5.2d, v18.2d
        smulh x11, x17, x2
        mul x6, x19, x1
        shl v18.2d, v18.2d, #40
        add x10, x15, x6
        smulh x7, x20, x1
        smlsl v6.2d, v8.2s, v21.2s
        add x4, x11, x7
        mul x26, x21, x0
        ldr q21, [x28, #1040]
        smlsl v5.2d, v21.2s, v11.2s
        add x12, x10, x26
        str q7, [x28, #1168]
        ldr q7, [x28, #1120]
        str q25, [x28, #1184]
        add v25.2d, v7.2d, v29.2d
        smulh x9, x22, x0
        add x8, x4, x9
        add v7.2d, v7.2d, v16.2d
        mul x16, x23, x30
        add x17, x12, x16
        smlsl v25.2d, v12.2s, v11.2s
        smulh x15, x24, x30
        add x6, x8, x15
        add v12.4s, v12.4s, v12.4s
        sub x11, x17, x6, lsl #52
        smlsl v25.2d, v10.2s, v15.2s
        add x7, x11, x14, lsl #4
        mul x10, x19, x2
        smlsl v22.2d, v13.2s, v12.2s
        smulh x26, x20, x2
        mul x4, x21, x1
        smlsl v6.2d, v3.2s, v12.2s
        add x9, x10, x4
        smulh x12, x22, x1
        smlsl v4.2d, v14.2s, v12.2s
        add x16, x26, x12
        smlsl v22.2d, v14.2s, v14.2s
        mul x30, x23, x0
        add x8, x9, x30
        add v15.4s, v14.4s, v14.4s
        smulh x15, x24, x0
        add x17, x16, x15
        smlsl v7.2d, v8.2s, v15.2s
        sub x11, x8, x17, lsl #52
        add x14, x11, x6, lsl #4
        smlsl v6.2d, v13.2s, v15.2s
        mul x19, x21, x2
        ldr q14, [x28, #1104]
        str q16, [x28, #1200]
        add v16.2d, v14.2d, v24.2d
        smulh x20, x22, x2
        mul x10, x23, x1
        add v14.2d, v14.2d, v26.2d
        add x4, x19, x10
        smulh x26, x24, x1
        usra v26.2d, v18.2d, #16
        add x12, x20, x26
        smlsl v14.2d, v10.2s, v11.2s
        sub x9, x4, x12, lsl #52
        add x30, x9, x17, lsl #4
        smlsl v16.2d, v8.2s, v12.2s
        mul x0, x23, x2
        smulh x16, x24, x2
        smlsl v16.2d, v3.2s, v15.2s
        sub x15, x0, x16, lsl #52
        add x8, x15, x12, lsl #4
        smlsl v14.2d, v21.2s, v21.2s
        lsl x11, x16, #4
        ssra v26.2d, v29.2d, #24
        ubfiz x6, x8, #32, #16
        add x21, x29, x8
        shl v18.2d, v29.2d, #40
        add x22, x21, x6
        add x19, x13, x8, asr #16
        smlsl v16.2d, v13.2s, v13.2s
        ubfiz x10, x11, #32, #16
        add x1, x19, x11
        add v21.4s, v13.4s, v13.4s
        add x20, x1, x10
        usra v23.2d, v18.2d, #16
        add x26, x5, x11, asr #16
        add x4, x25, x11
        smlsl v9.2d, v8.2s, v21.2s
        add x9, x4, x30
        sub x17, x30, x11
        smlsl v7.2d, v3.2s, v21.2s
        add x23, x17, x9, asr #32
        ldr x24, [x28, #704]
        add x2, x24, x22
        smlsl v9.2d, v3.2s, v3.2s
        add x0, x2, x23, asr #16
        add v29.4s, v3.4s, v3.4s
        neg x15, x22
        sub x12, x15, x23, asr #16
        ssra v23.2d, v1.2d, #24
        add x16, x12, x0, asr #32
        ldr x29, [x28, #712]
        add x21, x29, x20
        shl v18.2d, v1.2d, #40
        neg x6, x20
        add x13, x6, x21, asr #32
        smlsl v2.2d, v8.2s, v29.2s
        ldr x19, [x28, #720]
        add x1, x19, x26
        usra v27.2d, v18.2d, #16
        add x10, x1, x22
        add x5, x10, x23, asr #16
        shl v21.2d, v4.2d, #40
        sub x25, x22, x26
        add x4, x25, x23, asr #16
        usra v22.2d, v21.2d, #16
        add x11, x4, x5, asr #32
        ldr q29, [x28, #1088]
        ssra v27.2d, v29.2d, #24
        ldr x17, [x28, #728]
        add x24, x17, x7
        add x2, x24, x20
        sub v18.2d, v23.2d, v28.2d
        sub x15, x20, x7
        add x12, x15, x2, asr #32
        shl v21.2d, v29.2d, #40
        ldr x29, [x28, #736]
        add x6, x29, x14
        add x19, x6, x26
        ssra v22.2d, v6.2d, #24
        sub x1, x26, x14
        shl v29.2d, v6.2d, #40
        add x10, x1, x19, asr #32
        ldr x22, [x28, #744]
        add x25, x22, x30
        usra v19.2d, v21.2d, #16
        add x4, x25, x7
        sub x17, x7, x30
        shl v21.2d, v25.2d, #40
        add x24, x17, x4, asr #32
        add x20, x3, x8
        usra v16.2d, v29.2d, #16
        add x15, x20, x14
        add v29.2d, v22.2d, v28.2d
        sub x29, x14, x8
        add x6, x29, x15, asr #32
        shl v22.2d, v0.2d, #40
        and x26, x0, #0xffffffff
        bfi x26, x16, #32, #16
        usra v20.2d, v21.2d, #16
        and x1, x21, #0xffffffff
        bfi x1, x13, #32, #16
        ssra v19.2d, v5.2d, #24
        add x22, x1, x16, asr #16
        sub v21.2d, v27.2d, v26.2d
        and x25, x5, #0xffffffff
        bfi x25, x11, #32, #16
        usra v30.2d, v22.2d, #16
        add x7, x25, x13, asr #16
        and x30, x2, #0xffffffff
        shl v22.2d, v5.2d, #40
        bfi x30, x12, #32, #16
        add x17, x30, x11, asr #16
        add v29.2d, v29.2d, v23.2d
        and x3, x19, #0xffffffff
        ssra v20.2d, v0.2d, #24
        bfi x3, x10, #32, #16
        add x20, x3, x12, asr #16
        ssra v16.2d, v7.2d, #24
        and x14, x4, #0xffffffff
        bfi x14, x24, #32, #16
        sub v10.2d, v19.2d, v23.2d
        add x8, x14, x10, asr #16
        usra v14.2d, v22.2d, #16
        and x29, x15, #0xffffffff
        bfi x29, x6, #32, #16
        ssra v30.2d, v4.2d, #24
        add x0, x29, x24, asr #16
        and x21, x9, #0xffffffff
        shl v22.2d, v7.2d, #40
        bfi x21, x23, #32, #16
        add x1, x21, x6, asr #16
        ssra v20.2d, v26.2d, #16
        ldr x16, [x28, #696]
        lsl x5, x16, #12
        add v16.2d, v16.2d, v26.2d
        ldr x25, [x28, #688]
        lsl x13, x25, #12
        ldr x2, [x28, #680]
        lsl x30, x2, #12
        ssra v14.2d, v25.2d, #24
        ldr x11, [x28, #640]
        lsl x19, x11, #12
        ldr x3, [x28, #648]
        lsl x12, x3, #12
        add v25.2d, v30.2d, v26.2d
        ldr x4, [x28, #656]
        lsl x14, x4, #12
        ldr x10, [x28, #664]
        lsl x15, x10, #12
        shl v30.2d, v26.2d, #48
        ldr x29, [x28, #672]
        lsl x24, x29, #12
        usra v9.2d, v22.2d, #16
        add x9, x25, x25
        add x23, x2, x2
        add v26.2d, v20.2d, v28.2d
        add x21, x11, x11
        add x6, x3, x3
        ssra v18.2d, v29.2d, #32
        str x1, [x28, #752]
        add x1, x4, x4
        str x0, [x28, #760]
        add x0, x10, x10
        add v22.2d, v16.2d, v27.2d
        str x8, [x28, #768]
        add x8, x29, x29
        usra v25.2d, v30.2d, #16
        str x20, [x28, #776]
        mul x20, x16, x16
        str x17, [x28, #784]
        smulh x17, x5, x16
        ssra v14.2d, v28.2d, #16
        sub x20, x20, x17, lsl #52
        str x7, [x28, #792]
        mul x7, x16, x9
        shl v20.2d, v28.2d, #48
        smulh x9, x5, x9
        sub x7, x7, x9, lsl #52
        ssra v9.2d, v2.2d, #24
        add x7, x7, x17, lsl #4
        shl v16.2d, v2.2d, #40
        mul x17, x25, x25
        str x22, [x28, #800]
        smulh x22, x13, x25
        ssra v21.2d, v22.2d, #32
        str x26, [x28, #808]
        mul x26, x16, x23
        add x17, x17, x26
        sub v30.2d, v25.2d, v14.2d
        smulh x26, x5, x23
        sub v28.2d, v14.2d, v27.2d
        add x22, x22, x26
        sub x26, x17, x22, lsl #52
        usra v26.2d, v20.2d, #16
        add x17, x26, x9, lsl #4
        mul x26, x16, x21
        add v20.2d, v9.2d, v23.2d
        smulh x9, x5, x21
        str x17, [x28, #816]
        mul x17, x25, x23
        sli v29.2d, v18.2d, #32
        add x26, x26, x17
        usra v31.2d, v16.2d, #16
        smulh x17, x13, x23
        add x23, x9, x17
        shl v23.2d, v17.2d, #40
        sub x9, x26, x23, lsl #52
        add x17, x9, x22, lsl #4
        sshr v16.2d, v18.2d, #16
        mul x26, x2, x2
        smulh x9, x30, x2
        add v18.2d, v20.2d, v19.2d
        mul x22, x16, x6
        sli v22.2d, v21.2d, #32
        add x26, x26, x22
        smulh x22, x5, x6
        ldr q20, [x28, #1024]
        and v29.16b, v29.16b, v20.16b
        add x9, x9, x22
        mul x22, x25, x21
        usra v24.2d, v23.2d, #16
        add x26, x26, x22
        smulh x22, x13, x21
        ldr q23, [x28, #1200]
        shl v11.2d, v23.2d, #40
        add x9, x9, x22
        sub v12.2d, v26.2d, v19.2d
        sub x22, x26, x9, lsl #52
        add x26, x22, x23, lsl #4
        ssra v29.2d, v21.2d, #16
        mul x22, x16, x1
        smulh x23, x5, x1
        ldr q21, [x28, #1072]
        ssra v31.2d, v21.2d, #24
        str x26, [x28, #824]
        mul x26, x25, x6
        add x22, x22, x26
        add v30.2d, v30.2d, v16.2d
        smulh x26, x13, x6
        and v22.16b, v22.16b, v20.16b
        add x23, x23, x26
        mul x26, x2, x21
        ldr q15, [x28, #1184]
        usra v15.2d, v11.2d, #16
        add x22, x22, x26
        smulh x26, x30, x21
        shl v21.2d, v21.2d, #40
        add x21, x23, x26
        add v13.2d, v25.2d, v16.2d
        sub x23, x22, x21, lsl #52
        add x26, x23, x9, lsl #4
        ssra v24.2d, v23.2d, #24
        mul x22, x11, x11
        smulh x23, x19, x11
        ldr q23, [x28, #1168]
        shl v3.2d, v23.2d, #40
        mul x9, x16, x0
        add x22, x22, x9
        add v31.2d, v31.2d, v27.2d
        smulh x9, x5, x0
        ldr q27, [x28, #1152]
        usra v27.2d, v21.2d, #16
        add x23, x23, x9
        mul x9, x25, x1
        ssra v15.2d, v23.2d, #24
        add x22, x22, x9
        smulh x9, x13, x1
        ldr q21, [x28, #1136]
        usra v21.2d, v3.2d, #16
        add x23, x23, x9
        mul x9, x2, x6
        add v23.2d, v24.2d, v14.2d
        add x22, x22, x9
        add v24.2d, v31.2d, v14.2d
        smulh x9, x30, x6
        add x23, x23, x9
        ssra v10.2d, v18.2d, #32
        sub x9, x22, x23, lsl #52
        add x22, x9, x21, lsl #4
        ssra v27.2d, v17.2d, #24
        mul x9, x16, x8
        smulh x21, x5, x8
        add v31.2d, v15.2d, v26.2d
        mul x16, x25, x0
        add v17.2d, v21.2d, v25.2d
        add x5, x9, x16
        smulh x9, x13, x0
        add v21.2d, v23.2d, v25.2d
        add x16, x21, x9
        mul x21, x2, x1
        ssra v28.2d, v24.2d, #32
        add x9, x5, x21
        smulh x5, x30, x1
        sli v18.2d, v10.2d, #32
        add x21, x16, x5
        add v23.2d, v27.2d, v19.2d
        mul x16, x11, x6
        add x5, x9, x16
        sshr v25.2d, v31.2d, #32
        smulh x9, x19, x6
        add x16, x21, x9
        ssra v22.2d, v10.2d, #16
        sub x6, x5, x16, lsl #52
        add v27.2d, v17.2d, v16.2d
        add x21, x6, x23, lsl #4
        mul x9, x3, x3
        add v19.2d, v21.2d, v16.2d
        smulh x5, x12, x3
        mul x6, x25, x8
        sli v24.2d, v28.2d, #32
        add x23, x9, x6
        smulh x25, x13, x8
        and v17.16b, v18.16b, v20.16b
        add x9, x5, x25
        add v21.2d, v23.2d, v26.2d
        mul x6, x2, x0
        add x13, x23, x6
        sub v16.2d, v25.2d, v26.2d
        smulh x5, x30, x0
        add x25, x9, x5
        stp q22, q29, [x28, #608]
        mul x23, x11, x1
        add x6, x13, x23
        sshr v18.2d, v27.2d, #32
        smulh x9, x19, x1
        ssra v30.2d, v19.2d, #32
        add x5, x25, x9
        sub x13, x6, x5, lsl #52
        and v23.16b, v24.16b, v20.16b
        add x23, x13, x16, lsl #4
        mul x25, x2, x8
        ssra v12.2d, v21.2d, #32
        smulh x9, x30, x8
        mul x6, x11, x0
        sli v31.2d, v16.2d, #32
        add x13, x25, x6
        sub v25.2d, v18.2d, v13.2d
        smulh x16, x19, x0
        add x2, x9, x16
        sli v19.2d, v30.2d, #32
        mul x30, x3, x1
        add x25, x13, x30
        ssra v17.2d, v28.2d, #16
        smulh x6, x12, x1
        add x9, x2, x6
        sli v21.2d, v12.2d, #32
        sub x16, x25, x9, lsl #52
        and v26.16b, v31.16b, v20.16b
        add x13, x16, x5, lsl #4
        mul x30, x4, x4
        ssra v23.2d, v12.2d, #16
        smulh x1, x14, x4
        mul x2, x11, x8
        sli v27.2d, v25.2d, #32
        add x6, x30, x2
        and v24.16b, v19.16b, v20.16b
        smulh x25, x19, x8
        add x16, x1, x25
        and v18.16b, v21.16b, v20.16b
        mul x5, x3, x0
        add x11, x6, x5
        ssra v26.2d, v25.2d, #16
        smulh x30, x12, x0
        add x2, x16, x30
        stp q23, q17, [x28, #576]
        sub x19, x11, x2, lsl #52
        and v28.16b, v27.16b, v20.16b
        add x1, x19, x9, lsl #4
        mul x25, x3, x8
        ssra v24.2d, v16.2d, #16
        smulh x6, x12, x8
        mul x5, x4, x0
        ssra v18.2d, v30.2d, #16
        add x16, x25, x5
        smulh x30, x14, x0
        stp q28, q26, [x28, #512]
        add x11, x6, x30
        stp q24, q18, [x28, #544]
        sub x19, x16, x11, lsl #52
        add x9, x19, x2, lsl #4
        ldp q31, q19, [x28, #384]
        mul x3, x10, x10
        smulh x12, x15, x10
        ldp q21, q25, [x28, #448]
        mul x25, x4, x8
        add x5, x3, x25
        smulh x0, x14, x8
        add x6, x12, x0
        sub x30, x5, x6, lsl #52
        add x16, x30, x11, lsl #4
        mul x19, x10, x8
        smulh x2, x15, x8
        sub x4, x19, x2, lsl #52
        add x3, x4, x6, lsl #4
        mul x25, x29, x29
        smulh x14, x24, x29
        sub x12, x25, x14, lsl #52
        add x0, x12, x2, lsl #4
        lsl x5, x14, #4
        ubfiz x30, x0, #32, #16
        add x11, x23, x0
        add x10, x11, x30
        add x15, x13, x0, asr #16
        ubfiz x8, x5, #32, #16
        add x19, x15, x5
        add x4, x19, x8
        add x6, x1, x5, asr #16
        add x24, x21, x5
        add x29, x24, x3
        sub x25, x3, x5
        add x12, x25, x29, asr #32
        add x2, x20, x10
        add x14, x2, x12, asr #16
        neg x23, x10
        sub x11, x23, x12, asr #16
        add x30, x11, x14, asr #32
        add x13, x7, x4
        neg x15, x4
        add x19, x15, x13, asr #32
        ldr x8, [x28, #816]
        add x1, x8, x6
        add x21, x1, x10
        add x24, x21, x12, asr #16
        sub x5, x10, x6
        add x25, x5, x12, asr #16
        add x20, x25, x24, asr #32
        add x2, x17, x9
        add x23, x2, x4
        sub x11, x4, x9
        add x7, x11, x23, asr #32
        ldr x15, [x28, #824]
        add x8, x15, x16
        add x1, x8, x6
        sub x21, x6, x16
        add x10, x21, x1, asr #32
        add x5, x26, x3
        add x25, x5, x9
        sub x17, x9, x3
        add x2, x17, x25, asr #32
        add x4, x22, x0
        add x11, x4, x16
        sub x15, x16, x0
        add x8, x15, x11, asr #32
        and x6, x14, #0xffffffff
        bfi x6, x30, #32, #16
        and x21, x13, #0xffffffff
        bfi x21, x19, #32, #16
        add x26, x21, x30, asr #16
        and x5, x24, #0xffffffff
        bfi x5, x20, #32, #16
        add x9, x5, x19, asr #16
        and x3, x23, #0xffffffff
        bfi x3, x7, #32, #16
        add x17, x3, x20, asr #16
        and x22, x1, #0xffffffff
        bfi x22, x10, #32, #16
        add x4, x22, x7, asr #16
        and x16, x25, #0xffffffff
        bfi x16, x2, #32, #16
        add x0, x16, x10, asr #16
        and x15, x11, #0xffffffff
        bfi x15, x8, #32, #16
        add x14, x15, x2, asr #16
        and x13, x29, #0xffffffff
        bfi x13, x12, #32, #16
        add x21, x13, x8, asr #16
        ldr x30, [x28, #808]
        sub x24, x30, x6
        ldr x5, [x28, #800]
        sub x19, x5, x26
        ldr x23, [x28, #792]
        sub x3, x23, x9
        ldr x20, [x28, #784]
        sub x1, x20, x17
        ldr x22, [x28, #776]
        sub x7, x22, x4
        ldr x25, [x28, #768]
        sub x16, x25, x0
        ldr x10, [x28, #760]
        sub x11, x10, x14
        ldr x15, [x28, #752]
        sub x2, x15, x21
        stp x24, x19, [x28, #128]
        stp x3, x1, [x28, #144]
        ldp q27, q20, [x28, #128]
        movi v16.2d, #0xffffffffffffffff
        movi v30.2d, #0xffffffffffffffff
        stp x7, x16, [x28, #160]
        stp x11, x2, [x28, #176]
        ldp q1, q8, [x28, #160]
        ldp q6, q5, [x28, #416]
        ldp q0, q4, [x28, #480]
        ushr v16.4s, v16.4s, #8
        ushr v30.2d, v30.2d, #16
        mov v31.d[1], v28.d[1]
        mov v21.d[1], v23.d[1]
        shrn v7.2s, v27.2d, #24
        uzp1 v28.4s, v27.4s, v20.4s
        shrn v2.2s, v1.2d, #24
        mov v5.d[1], v18.d[1]
        uzp1 v23.4s, v1.4s, v8.4s
        mov v19.d[1], v26.d[1]
        uzp1 v27.4s, v31.4s, v21.4s
        shrn2 v7.4s, v20.2d, #24
        shrn v18.2s, v31.2d, #24
        mov v25.d[1], v17.d[1]
        shrn2 v2.4s, v8.2d, #24
        mov v4.d[1], v29.d[1]
        shrn v26.2s, v5.2d, #24
        and v9.16b, v28.16b, v16.16b
        and v20.16b, v27.16b, v16.16b
        shrn2 v18.4s, v21.2d, #24
        and v11.16b, v23.16b, v16.16b
        uzp1 v31.4s, v19.4s, v25.4s
        shrn2 v26.4s, v4.2d, #24
        shrn v17.2s, v19.2d, #24
        uzp1 v29.4s, v5.4s, v4.4s
        mov v6.d[1], v24.d[1]
        smull v28.2d, v20.2s, v7.s[3]
        smull2 v27.2d, v20.4s, v2.s[3]
        and v21.16b, v31.16b, v16.16b
        mov v0.d[1], v22.d[1]
        smlal v28.2d, v18.2s, v9.s[3]
        smlal2 v27.2d, v18.4s, v11.s[3]
        shrn2 v17.4s, v25.2d, #24
        and v23.16b, v29.16b, v16.16b
        smull v19.2d, v26.2s, v7.s[3]
        smlal v28.2d, v21.2s, v7.s[2]
        uzp1 v24.4s, v6.4s, v0.4s
        shrn v31.2s, v6.2d, #24
        smull v22.2d, v18.2s, v7.s[3]
        smlal2 v27.2d, v21.4s, v2.s[2]
        ext v25.16b, v20.16b, v20.16b, #8
        sub v3.4s, v2.4s, v7.4s
        smull v29.2d, v20.2s, v9.s[3]
        smull v14.2d, v21.2s, v7.s[3]
        and v24.16b, v24.16b, v16.16b
        shrn2 v31.4s, v0.2d, #24
        smlal2 v19.2d, v20.4s, v11.s[3]
        ldr x29, [x28, #512]
        ldr x12, [x28, #528]
        smlal v28.2d, v17.2s, v9.s[2]
        ldr x13, [x28, #544]
        sub v16.4s, v20.4s, v25.4s
        ldr x8, [x28, #560]
        ldr x6, [x28, #576]
        ext v25.16b, v18.16b, v18.16b, #8
        ldr x26, [x28, #592]
        ldr x9, [x28, #608]
        smlal v22.2d, v21.2s, v9.s[3]
        ldr x17, [x28, #624]
        lsl x4, x30, #12
        smull v15.2d, v23.2s, v7.s[3]
        lsl x0, x5, #12
        sub v10.4s, v11.4s, v9.4s
        lsl x14, x23, #12
        lsl x21, x20, #12
        ext v13.16b, v21.16b, v21.16b, #8
        lsl x2, x22, #12
        lsl x11, x25, #12
        smlal2 v27.2d, v17.4s, v11.s[2]
        lsl x16, x10, #12
        smlal v29.2d, v18.2s, v7.s[2]
        lsl x7, x15, #12
        mul x1, x30, x29
        sub v25.4s, v18.4s, v25.4s
        smulh x3, x4, x29
        sub x1, x1, x3, lsl #52
        ext v12.16b, v17.16b, v17.16b, #8
        mul x19, x30, x12
        smulh x24, x4, x12
        smlal v14.2d, v17.2s, v9.s[3]
        str x1, [x28, #832]
        mul x1, x5, x29
        smlal2 v19.2d, v18.4s, v2.s[2]
        add x19, x19, x1
        smulh x1, x0, x29
        sub v1.4s, v21.4s, v13.4s
        add x24, x24, x1
        sub x1, x19, x24, lsl #52
        ext v8.16b, v24.16b, v24.16b, #8
        add x19, x1, x3, lsl #4
        mul x1, x30, x13
        smlal v28.2d, v24.2s, v7.s[1]
        smulh x3, x4, x13
        smlal v22.2d, v17.2s, v7.s[2]
        str x19, [x28, #840]
        mul x19, x5, x12
        add x1, x1, x19
        sub v5.4s, v17.4s, v12.4s
        smulh x19, x0, x12
        add x3, x3, x19
        ext v4.16b, v31.16b, v31.16b, #8
        mul x19, x23, x29
        add x1, x1, x19
        smlal v15.2d, v26.2s, v9.s[3]
        smulh x19, x14, x29
        smlal2 v27.2d, v24.4s, v2.s[1]
        add x3, x3, x19
        sub x19, x1, x3, lsl #52
        sub v6.4s, v24.4s, v8.4s
        add x1, x19, x24, lsl #4
        mul x19, x30, x8
        ext v0.16b, v23.16b, v23.16b, #8
        smulh x24, x4, x8
        str x1, [x28, #848]
        mul x1, x5, x13
        smlal v29.2d, v21.2s, v9.s[2]
        add x19, x19, x1
        smlal v14.2d, v24.2s, v7.s[2]
        smulh x1, x0, x13
        add x24, x24, x1
        sub v13.4s, v31.4s, v4.4s
        mul x1, x23, x12
        add x19, x19, x1
        ext v12.16b, v26.16b, v26.16b, #8
        smulh x1, x14, x12
        smlal2 v19.2d, v21.4s, v11.s[2]
        add x24, x24, x1
        mul x1, x20, x29
        smlal v28.2d, v31.2s, v9.s[1]
        add x19, x19, x1
        smulh x1, x21, x29
        sub v8.4s, v23.4s, v0.4s
        add x24, x24, x1
        sub x1, x19, x24, lsl #52
        smlal v22.2d, v24.2s, v9.s[2]
        add x19, x1, x3, lsl #4
        smlal2 v15.2d, v20.4s, v2.s[2]
        mul x1, x30, x6
        smulh x3, x4, x6
        sub v4.4s, v26.4s, v12.4s
        str x19, [x28, #856]
        mul x19, x5, x8
        add x1, x1, x19
        smlal2 v27.2d, v31.4s, v11.s[1]
        smulh x19, x0, x8
        add x3, x3, x19
        smlal v29.2d, v17.2s, v7.s[1]
        mul x19, x23, x13
        smlal v14.2d, v31.2s, v9.s[2]
        add x1, x1, x19
        smulh x19, x14, x13
        smlal2 v19.2d, v17.4s, v2.s[1]
        add x3, x3, x19
        mul x19, x20, x12
        smlal v28.2d, v23.2s, v7.s[0]
        add x1, x1, x19
        smulh x19, x21, x12
        smlal v22.2d, v31.2s, v7.s[1]
        add x3, x3, x19
        smlal2 v15.2d, v18.4s, v11.s[2]
        mul x19, x22, x29
        add x1, x1, x19
        smlal2 v27.2d, v23.4s, v2.s[0]
        smulh x19, x2, x29
        add x3, x3, x19
        smlal v29.2d, v24.2s, v9.s[1]
        sub x19, x1, x3, lsl #52
        add x1, x19, x24, lsl #4
        smlal v14.2d, v23.2s, v7.s[1]
        mul x19, x30, x26
        smlal2 v19.2d, v24.4s, v11.s[1]
        smulh x24, x4, x26
        str x1, [x28, #864]
        mul x1, x5, x6
        smlal v28.2d, v26.2s, v9.s[0]
        add x19, x19, x1
        smulh x1, x0, x6
        smlal v22.2d, v23.2s, v9.s[1]
        add x24, x24, x1
        smlal2 v15.2d, v21.4s, v2.s[1]
        mul x1, x23, x8
        add x19, x19, x1
        smlal2 v27.2d, v26.4s, v11.s[0]
        smulh x1, x14, x8
        add x24, x24, x1
        smlal v29.2d, v31.2s, v7.s[0]
        mul x1, x20, x13
        add x19, x19, x1
        smlal v14.2d, v26.2s, v9.s[1]
        smulh x1, x21, x13
        smlal2 v19.2d, v31.4s, v2.s[0]
        add x24, x24, x1
        mul x1, x22, x12
        smlal v22.2d, v26.2s, v7.s[0]
        add x19, x19, x1
        smulh x1, x2, x12
        smlal2 v15.2d, v17.4s, v11.s[1]
        add x24, x24, x1
        mul x1, x25, x29
        smlal v29.2d, v23.2s, v9.s[0]
        add x19, x19, x1
        smlal2 v14.2d, v20.4s, v2.s[0]
        smulh x1, x11, x29
        add x24, x24, x1
        smlal2 v19.2d, v23.4s, v11.s[0]
        sub x1, x19, x24, lsl #52
        add x19, x1, x3, lsl #4
        smlal2 v22.2d, v20.4s, v11.s[0]
        mul x1, x30, x9
        smulh x3, x4, x9
        smlal2 v15.2d, v24.4s, v2.s[0]
        str x19, [x28, #872]
        mul x19, x5, x26
        smlal2 v14.2d, v18.4s, v11.s[0]
        add x1, x1, x19
        smulh x19, x0, x26
        smlal2 v15.2d, v31.4s, v11.s[0]
        add x3, x3, x19
        mul x19, x23, x6
        smull2 v0.2d, v18.4s, v2.s[3]
        add x1, x1, x19
        smulh x19, x14, x6
        smlal2 v0.2d, v21.4s, v11.s[3]
        add x3, x3, x19
        smlal2 v0.2d, v17.4s, v2.s[2]
        mul x19, x20, x8
        add x1, x1, x19
        smlal2 v0.2d, v24.4s, v11.s[2]
        smulh x19, x21, x8
        add x3, x3, x19
        smlal2 v0.2d, v31.4s, v2.s[1]
        mul x19, x22, x13
        smlal2 v0.2d, v23.4s, v11.s[1]
        add x1, x1, x19
        smulh x19, x2, x13
        smlal2 v0.2d, v26.4s, v2.s[0]
        add x3, x3, x19
        mul x19, x25, x12
        smull v12.2d, v17.2s, v7.s[3]
        add x1, x1, x19
        smulh x19, x11, x12
        smlal v12.2d, v24.2s, v9.s[3]
        add x3, x3, x19
        smlal v12.2d, v31.2s, v7.s[2]
        mul x19, x10, x29
        add x1, x1, x19
        smlal v12.2d, v23.2s, v9.s[2]
        smulh x19, x16, x29
        add x3, x3, x19
        smlal v12.2d, v26.2s, v7.s[1]
        sub x19, x1, x3, lsl #52
        add x1, x19, x24, lsl #4
        smlal2 v12.2d, v20.4s, v11.s[1]
        mul x19, x30, x17
        smlal2 v12.2d, v18.4s, v2.s[0]
        smulh x24, x4, x17
        mul x30, x5, x9
        smlal2 v12.2d, v21.4s, v11.s[0]
        add x4, x19, x30
        smulh x19, x0, x9
        str q30, [x28, #1216]
        smull v30.2d, v24.2s, v7.s[3]
        add x30, x24, x19
        mul x24, x23, x26
        smlal v30.2d, v31.2s, v9.s[3]
        add x19, x4, x24
        smlal v30.2d, v23.2s, v7.s[2]
        smulh x4, x14, x26
        add x24, x30, x4
        smlal v30.2d, v26.2s, v9.s[2]
        mul x30, x20, x6
        add x4, x19, x30
        smlal2 v30.2d, v20.4s, v2.s[1]
        smulh x19, x21, x6
        add x30, x24, x19
        smlal2 v30.2d, v18.4s, v11.s[1]
        mul x24, x22, x8
        smlal2 v30.2d, v21.4s, v2.s[0]
        add x19, x4, x24
        smulh x4, x2, x8
        smlal2 v30.2d, v17.4s, v11.s[0]
        add x24, x30, x4
        mul x30, x25, x13
        str q30, [x28, #1232]
        smull2 v30.2d, v21.4s, v2.s[3]
        add x4, x19, x30
        smlal2 v30.2d, v17.4s, v11.s[3]
        smulh x19, x11, x13
        add x30, x24, x19
        smlal2 v30.2d, v24.4s, v2.s[2]
        mul x24, x10, x12
        add x19, x4, x24
        smlal2 v30.2d, v31.4s, v11.s[2]
        smulh x4, x16, x12
        add x24, x30, x4
        smlal2 v30.2d, v23.4s, v2.s[1]
        mul x30, x15, x29
        smlal2 v30.2d, v26.4s, v11.s[1]
        add x4, x19, x30
        smulh x19, x7, x29
        str q12, [x28, #1248]
        smull v12.2d, v20.2s, v7.s[2]
        add x30, x24, x19
        sub x29, x4, x30, lsl #52
        smlal v12.2d, v18.2s, v9.s[2]
        add x24, x29, x3, lsl #4
        mul x19, x5, x17
        smlal v12.2d, v21.2s, v7.s[1]
        smulh x4, x0, x17
        smlal v12.2d, v17.2s, v9.s[1]
        mul x29, x23, x9
        add x3, x19, x29
        smlal v12.2d, v24.2s, v7.s[0]
        smulh x5, x14, x9
        add x0, x4, x5
        smlal v12.2d, v31.2s, v9.s[0]
        mul x19, x20, x26
        add x29, x3, x19
        str q15, [x28, #1264]
        smull v15.2d, v31.2s, v7.s[3]
        smulh x4, x21, x26
        smlal v15.2d, v23.2s, v9.s[3]
        add x5, x0, x4
        mul x3, x22, x6
        smlal v15.2d, v26.2s, v7.s[2]
        add x19, x29, x3
        smulh x0, x2, x6
        smlal2 v15.2d, v20.4s, v11.s[2]
        add x4, x5, x0
        mul x29, x25, x8
        smlal2 v15.2d, v18.4s, v2.s[1]
        add x3, x19, x29
        smlal2 v15.2d, v21.4s, v11.s[1]
        smulh x5, x11, x8
        add x0, x4, x5
        smlal2 v15.2d, v17.4s, v2.s[0]
        mul x19, x10, x13
        add x29, x3, x19
        smlal2 v15.2d, v24.4s, v11.s[0]
        smulh x4, x16, x13
        str q15, [x28, #1280]
        smull2 v15.2d, v17.4s, v2.s[3]
        add x5, x0, x4
        mul x3, x15, x12
        smlal2 v15.2d, v24.4s, v11.s[3]
        add x19, x29, x3
        smulh x0, x7, x12
        smlal2 v15.2d, v31.4s, v2.s[2]
        add x4, x5, x0
        sub x29, x19, x4, lsl #52
        smlal2 v15.2d, v23.4s, v11.s[2]
        add x3, x29, x30, lsl #4
        smlal2 v15.2d, v26.4s, v2.s[1]
        mul x12, x23, x17
        smulh x5, x14, x17
        str q15, [x28, #1296]
        smull v15.2d, v20.2s, v9.s[2]
        mul x0, x20, x9
        add x19, x12, x0
        smlal v15.2d, v18.2s, v7.s[1]
        smulh x29, x21, x9
        add x30, x5, x29
        smlal v15.2d, v21.2s, v9.s[1]
        mul x23, x22, x26
        smlal v15.2d, v17.2s, v7.s[0]
        add x14, x19, x23
        smulh x12, x2, x26
        smlal v15.2d, v24.2s, v9.s[0]
        add x0, x30, x12
        mul x5, x25, x6
        smull2 v24.2d, v24.4s, v2.s[3]
        add x29, x14, x5
        smulh x19, x11, x6
        smlal2 v24.2d, v31.4s, v11.s[3]
        add x23, x0, x19
        smull2 v31.2d, v31.4s, v2.s[3]
        mul x30, x10, x8
        add x12, x29, x30
        smlal2 v24.2d, v23.4s, v2.s[2]
        smulh x14, x16, x8
        add x5, x23, x14
        smlal2 v31.2d, v23.4s, v11.s[3]
        mul x0, x15, x13
        add x19, x12, x0
        smlal2 v24.2d, v26.4s, v11.s[2]
        smulh x29, x7, x13
        smull2 v23.2d, v23.4s, v2.s[3]
        add x30, x5, x29
        sub x23, x19, x30, lsl #52
        smlal2 v23.2d, v26.4s, v11.s[3]
        add x14, x23, x4, lsl #4
        mul x12, x20, x17
        smlal2 v31.2d, v26.4s, v2.s[2]
        smulh x0, x21, x17
        smull2 v26.2d, v26.4s, v2.s[3]
        mul x13, x22, x9
        add x5, x12, x13
        add v11.2d, v27.2d, v28.2d
        smulh x29, x2, x9
        add x19, x0, x29
        smlal v11.2d, v16.2s, v3.s[3]
        mul x23, x25, x26
        add x4, x5, x23
        smlal v11.2d, v25.2s, v10.s[3]
        smulh x20, x11, x26
        smlal v11.2d, v1.2s, v3.s[2]
        add x21, x19, x20
        mul x12, x10, x6
        smlal v11.2d, v5.2s, v10.s[2]
        add x13, x4, x12
        smulh x0, x16, x6
        smlal v11.2d, v6.2s, v3.s[1]
        add x29, x21, x0
        mul x5, x15, x8
        smlal v11.2d, v13.2s, v10.s[1]
        add x23, x13, x5
        smlal v11.2d, v8.2s, v3.s[0]
        smulh x19, x7, x8
        add x20, x29, x19
        smlal v11.2d, v4.2s, v10.s[0]
        sub x4, x23, x20, lsl #52
        add x12, x4, x30, lsl #4
        smull v2.2d, v20.2s, v7.s[1]
        mul x21, x22, x17
        smulh x0, x2, x17
        smlal v2.2d, v18.2s, v9.s[1]
        mul x13, x25, x9
        smlal v2.2d, v21.2s, v7.s[0]
        add x5, x21, x13
        smulh x8, x11, x9
        smlal v2.2d, v17.2s, v9.s[0]
        add x29, x0, x8
        mul x19, x10, x26
        add v17.2d, v19.2d, v29.2d
        add x23, x5, x19
        smulh x4, x16, x26
        add v19.2d, v19.2d, v26.2d
        add x30, x29, x4
        ssra v26.2d, v23.2d, #24
        mul x22, x15, x6
        add x2, x23, x22
        smlal v17.2d, v16.2s, v10.s[3]
        smulh x21, x7, x6
        add x13, x30, x21
        smlal v19.2d, v4.2s, v3.s[3]
        sub x0, x2, x13, lsl #52
        smlal v17.2d, v25.2s, v3.s[2]
        add x8, x0, x20, lsl #4
        mul x5, x25, x17
        smlal v17.2d, v1.2s, v10.s[2]
        smulh x19, x11, x17
        mul x29, x10, x9
        smlal v17.2d, v5.2s, v3.s[1]
        add x4, x5, x29
        smulh x23, x16, x9
        smlal v17.2d, v6.2s, v10.s[1]
        add x22, x19, x23
        smlal v17.2d, v13.2s, v3.s[0]
        mul x6, x15, x26
        add x30, x4, x6
        smlal v17.2d, v8.2s, v10.s[0]
        smulh x21, x7, x26
        add x2, x22, x21
        str q29, [x28, #1312]
        add v29.2d, v22.2d, v0.2d
        sub x0, x30, x2, lsl #52
        add x20, x0, x13, lsl #4
        smlal v29.2d, v25.2s, v3.s[3]
        mul x25, x10, x17
        smlal v29.2d, v1.2s, v10.s[3]
        smulh x11, x16, x17
        mul x5, x15, x9
        smlal v29.2d, v5.2s, v3.s[2]
        add x29, x25, x5
        smulh x19, x7, x9
        smlal v29.2d, v6.2s, v10.s[2]
        add x23, x11, x19
        sub x4, x29, x23, lsl #52
        smlal v29.2d, v13.2s, v3.s[1]
        add x6, x4, x2, lsl #4
        smlal v29.2d, v8.2s, v10.s[1]
        mul x26, x15, x17
        smulh x22, x7, x17
        smlal v29.2d, v4.2s, v3.s[0]
        sub x21, x26, x22, lsl #52
        add x30, x21, x23, lsl #4
        str q28, [x28, #1328]
        add v28.2d, v14.2d, v30.2d
        lsl x0, x22, #4
        ubfiz x13, x30, #32, #16
        smlal v28.2d, v1.2s, v3.s[3]
        add x10, x3, x30
        smlal v28.2d, v5.2s, v10.s[3]
        add x16, x10, x13
        add x25, x14, x30, asr #16
        smlal v28.2d, v6.2s, v3.s[2]
        ubfiz x5, x0, #32, #16
        add x9, x25, x0
        smlal v28.2d, v13.2s, v10.s[2]
        add x11, x9, x5
        smlal v28.2d, v8.2s, v3.s[1]
        add x19, x12, x0, asr #16
        add x29, x24, x0
        smlal v28.2d, v4.2s, v10.s[1]
        add x4, x29, x6
        sub x2, x6, x0
        str q29, [x28, #1344]
        ldr q29, [x28, #1264]
        str q28, [x28, #1360]
        add v28.2d, v29.2d, v12.2d
        add x15, x2, x4, asr #32
        ldr x7, [x28, #832]
        add x17, x7, x16
        add v29.2d, v29.2d, v23.2d
        add x26, x17, x15, asr #16
        shl v23.2d, v23.2d, #40
        neg x21, x16
        sub x23, x21, x15, asr #16
        smlal v28.2d, v16.2s, v3.s[2]
        add x22, x23, x26, asr #32
        ldr x3, [x28, #840]
        add x10, x3, x11
        smlal v29.2d, v8.2s, v3.s[3]
        neg x13, x11
        add x14, x13, x10, asr #32
        smlal v28.2d, v25.2s, v10.s[2]
        ldr x25, [x28, #848]
        add x9, x25, x19
        smlal v29.2d, v4.2s, v10.s[3]
        add x5, x9, x16
        add x12, x5, x15, asr #16
        smlal v28.2d, v1.2s, v3.s[1]
        sub x24, x16, x19
        add x29, x24, x15, asr #16
        smlal v28.2d, v5.2s, v10.s[1]
        add x0, x29, x12, asr #32
        ldr x2, [x28, #856]
        add x7, x2, x8
        smlal v28.2d, v6.2s, v3.s[0]
        add x17, x7, x11
        smlal v28.2d, v13.2s, v10.s[0]
        sub x21, x11, x8
        add x23, x21, x17, asr #32
        str q12, [x28, #1376]
        ldr q12, [x28, #1248]
        str q29, [x28, #1392]
        ldr q29, [x28, #1296]
        str q19, [x28, #1408]
        add v19.2d, v12.2d, v29.2d
        ldr x3, [x28, #864]
        add x13, x3, x20
        add x25, x13, x19
        smlal v19.2d, v5.2s, v3.s[3]
        sub x9, x19, x20
        add x5, x9, x25, asr #32
        smlal v19.2d, v6.2s, v10.s[3]
        ldr x16, [x28, #872]
        add x24, x16, x6
        smlal v19.2d, v13.2s, v3.s[2]
        add x29, x24, x8
        sub x2, x8, x6
        smlal v19.2d, v8.2s, v10.s[2]
        add x7, x2, x29, asr #32
        add x11, x1, x30
        smlal v19.2d, v4.2s, v3.s[1]
        add x21, x11, x20
        str q19, [x28, #1424]
        smull v19.2d, v20.2s, v9.s[1]
        sub x3, x20, x30
        add x13, x3, x21, asr #32
        smlal v19.2d, v18.2s, v7.s[0]
        and x19, x26, #0xffffffff
        bfi x19, x22, #32, #16
        smull v7.2d, v20.2s, v7.s[0]
        and x9, x10, #0xffffffff
        bfi x9, x14, #32, #16
        smlal v19.2d, v21.2s, v9.s[0]
        add x16, x9, x22, asr #16
        smlal v7.2d, v18.2s, v9.s[0]
        and x24, x12, #0xffffffff
        bfi x24, x0, #32, #16
        smull v21.2d, v20.2s, v9.s[0]
        add x8, x24, x14, asr #16
        and x6, x17, #0xffffffff
        add v18.2d, v12.2d, v19.2d
        bfi x6, x23, #32, #16
        add x2, x6, x0, asr #16
        add v20.2d, v14.2d, v7.2d
        and x1, x25, #0xffffffff
        add v22.2d, v22.2d, v21.2d
        bfi x1, x5, #32, #16
        add x11, x1, x23, asr #16
        smlal v18.2d, v16.2s, v10.s[1]
        and x20, x29, #0xffffffff
        bfi x20, x7, #32, #16
        smlal v20.2d, v16.2s, v3.s[0]
        add x30, x20, x5, asr #16
        and x3, x21, #0xffffffff
        smlal v18.2d, v25.2s, v3.s[0]
        bfi x3, x13, #32, #16
        smlal v20.2d, v25.2s, v10.s[0]
        add x26, x3, x7, asr #16
        and x10, x4, #0xffffffff
        smlal v22.2d, v16.2s, v10.s[0]
        bfi x10, x15, #32, #16
        add x9, x10, x13, asr #16
        smlal v18.2d, v1.2s, v10.s[0]
        ldr x22, [x28, #128]
        lsl x12, x22, #12
        ldr x24, [x28, #136]
        lsl x14, x24, #12
        ldr q9, [x28, #1232]
        add v12.2d, v9.2d, v24.2d
        ldr x17, [x28, #144]
        lsl x6, x17, #12
        add v14.2d, v9.2d, v2.2d
        ldr x0, [x28, #152]
        lsl x25, x0, #12
        ldr x1, [x28, #160]
        lsl x23, x1, #12
        smlal v12.2d, v6.2s, v3.s[3]
        ldr x29, [x28, #168]
        lsl x20, x29, #12
        ldr x5, [x28, #176]
        lsl x21, x5, #12
        smlal v14.2d, v16.2s, v3.s[1]
        ldr x3, [x28, #184]
        lsl x7, x3, #12
        smlal v12.2d, v13.2s, v10.s[3]
        add x4, x24, x24
        add x15, x17, x17
        smlal v14.2d, v25.2s, v10.s[1]
        add x10, x0, x0
        add x13, x1, x1
        smlal v12.2d, v8.2s, v3.s[2]
        str x9, [x28, #880]
        add x9, x29, x29
        str x26, [x28, #888]
        add x26, x5, x5
        smlal v14.2d, v1.2s, v3.s[0]
        str x30, [x28, #896]
        add x30, x3, x3
        smlal v12.2d, v4.2s, v10.s[2]
        str x11, [x28, #904]
        mul x11, x22, x22
        str x2, [x28, #912]
        smulh x2, x12, x22
        smlal v14.2d, v5.2s, v10.s[0]
        sub x11, x11, x2, lsl #52
        str x8, [x28, #920]
        mul x8, x22, x4
        ldr q9, [x28, #1280]
        str q21, [x28, #1440]
        add v21.2d, v9.2d, v15.2d
        smulh x4, x12, x4
        sub x8, x8, x4, lsl #52
        add v9.2d, v9.2d, v31.2d
        add x8, x8, x2, lsl #4
        usra v31.2d, v23.2d, #16
        mul x2, x24, x24
        str x16, [x28, #928]
        smulh x16, x14, x24
        smlal v21.2d, v16.2s, v10.s[2]
        str x19, [x28, #936]
        mul x19, x22, x15
        add x2, x2, x19
        smlal v9.2d, v13.2s, v3.s[3]
        smulh x19, x12, x15
        add x16, x16, x19
        smlal v21.2d, v25.2s, v3.s[1]
        sub x19, x2, x16, lsl #52
        smlal v9.2d, v8.2s, v10.s[3]
        add x2, x19, x4, lsl #4
        mul x19, x22, x10
        ssra v31.2d, v24.2d, #24
        smulh x4, x12, x10
        str x2, [x28, #944]
        mul x2, x24, x15
        shl v23.2d, v24.2d, #40
        add x19, x19, x2
        smulh x2, x14, x15
        smlal v21.2d, v1.2s, v10.s[1]
        add x15, x4, x2
        smlal v9.2d, v4.2s, v3.s[2]
        sub x4, x19, x15, lsl #52
        add x2, x4, x16, lsl #4
        smlal v21.2d, v5.2s, v3.s[0]
        mul x19, x17, x17
        smulh x4, x6, x17
        usra v29.2d, v23.2d, #16
        mul x16, x22, x13
        smlal v21.2d, v6.2s, v10.s[0]
        add x19, x19, x16
        smulh x16, x12, x13
        ssra v29.2d, v30.2d, #24
        add x4, x4, x16
        mul x16, x24, x10
        shl v16.2d, v30.2d, #40
        add x19, x19, x16
        smulh x16, x14, x10
        usra v0.2d, v16.2d, #16
        add x4, x4, x16
        shl v25.2d, v11.2d, #40
        sub x16, x19, x4, lsl #52
        add x19, x16, x15, lsl #4
        usra v17.2d, v25.2d, #16
        mul x16, x22, x9
        smulh x15, x12, x9
        ssra v0.2d, v27.2d, #24
        str x19, [x28, #952]
        mul x19, x24, x13
        add x16, x16, x19
        sub v24.2d, v29.2d, v26.2d
        smulh x19, x14, x13
        shl v23.2d, v27.2d, #40
        add x15, x15, x19
        mul x19, x17, x10
        ssra v17.2d, v28.2d, #24
        add x16, x16, x19
        smulh x19, x6, x10
        shl v30.2d, v28.2d, #40
        add x10, x15, x19
        sub x15, x16, x10, lsl #52
        ldr q16, [x28, #1408]
        usra v16.2d, v23.2d, #16
        add x19, x15, x4, lsl #4
        shl v25.2d, v12.2d, #40
        mul x16, x0, x0
        smulh x15, x25, x0
        usra v21.2d, v30.2d, #16
        mul x4, x22, x26
        add x16, x16, x4
        add v27.2d, v17.2d, v26.2d
        smulh x4, x12, x26
        add x15, x15, x4
        ldr q28, [x28, #1360]
        shl v23.2d, v28.2d, #40
        mul x4, x24, x9
        ldr q30, [x28, #1424]
        usra v30.2d, v25.2d, #16
        add x16, x16, x4
        smulh x4, x14, x9
        ldr q17, [x28, #1392]
        ssra v16.2d, v17.2d, #24
        add x15, x15, x4
        mul x4, x17, x13
        sub v25.2d, v0.2d, v31.2d
        add x16, x16, x4
        ldr q13, [x28, #1344]
        usra v13.2d, v23.2d, #16
        smulh x4, x6, x13
        add x15, x15, x4
        shl v23.2d, v17.2d, #40
        sub x4, x16, x15, lsl #52
        add x16, x4, x10, lsl #4
        add v17.2d, v27.2d, v29.2d
        mul x4, x22, x30
        smulh x10, x12, x30
        ssra v30.2d, v28.2d, #24
        mul x22, x24, x26
        ssra v21.2d, v14.2d, #24
        add x12, x4, x22
        smulh x4, x14, x26
        sub v27.2d, v16.2d, v29.2d
        add x22, x10, x4
        mul x10, x17, x9
        usra v9.2d, v23.2d, #16
        add x4, x12, x10
        smulh x12, x6, x9
        ssra v13.2d, v11.2d, #24
        add x10, x22, x12
        shl v28.2d, v14.2d, #40
        mul x22, x0, x13
        add x12, x4, x22
        ssra v30.2d, v31.2d, #16
        smulh x4, x25, x13
        add x22, x10, x4
        add v23.2d, v21.2d, v31.2d
        sub x13, x12, x22, lsl #52
        add x10, x13, x15, lsl #4
        ssra v9.2d, v12.2d, #24
        mul x4, x1, x1
        add v21.2d, v13.2d, v31.2d
        smulh x12, x23, x1
        mul x13, x24, x30
        shl v31.2d, v31.2d, #48
        add x15, x4, x13
        smulh x24, x14, x30
        usra v18.2d, v28.2d, #16
        add x4, x12, x24
        mul x13, x17, x26
        add v28.2d, v30.2d, v26.2d
        add x14, x15, x13
        ssra v24.2d, v17.2d, #32
        smulh x12, x6, x26
        add x24, x4, x12
        add v30.2d, v23.2d, v0.2d
        mul x15, x0, x9
        add x13, x14, x15
        usra v21.2d, v31.2d, #16
        smulh x4, x25, x9
        ssra v9.2d, v26.2d, #16
        add x12, x24, x4
        sub x14, x13, x12, lsl #52
        shl v23.2d, v26.2d, #48
        add x15, x14, x22, lsl #4
        mul x24, x17, x30
        ssra v18.2d, v20.2d, #24
        smulh x4, x6, x30
        mul x13, x0, x26
        shl v31.2d, v20.2d, #40
        add x14, x24, x13
        ssra v25.2d, v30.2d, #32
        smulh x22, x25, x26
        add x17, x4, x22
        sub v26.2d, v21.2d, v9.2d
        mul x6, x1, x9
        add x24, x14, x6
        sub v20.2d, v9.2d, v0.2d
        smulh x13, x23, x9
        add x4, x17, x13
        usra v28.2d, v23.2d, #16
        sub x22, x24, x4, lsl #52
        add v23.2d, v18.2d, v29.2d
        add x14, x22, x12, lsl #4
        mul x6, x29, x29
        sli v17.2d, v24.2d, #32
        smulh x9, x20, x29
        mul x17, x0, x30
        usra v22.2d, v31.2d, #16
        add x13, x6, x17
        smulh x24, x25, x30
        ldr q18, [x28, #1376]
        shl v29.2d, v18.2d, #40
        add x22, x9, x24
        sshr v31.2d, v24.2d, #16
        mul x12, x1, x26
        add x0, x13, x12
        add v24.2d, v23.2d, v16.2d
        smulh x6, x23, x26
        add x17, x22, x6
        sli v30.2d, v25.2d, #32
        sub x25, x0, x17, lsl #52
        add x9, x25, x4, lsl #4
        ldr q23, [x28, #1216]
        and v17.16b, v17.16b, v23.16b
        mul x24, x1, x30
        usra v15.2d, v29.2d, #16
        smulh x13, x23, x30
        mul x12, x29, x26
        shl v29.2d, v2.2d, #40
        add x22, x24, x12
        smulh x6, x20, x26
        sub v8.2d, v28.2d, v16.2d
        add x0, x13, x6
        ssra v17.2d, v25.2d, #16
        sub x25, x22, x0, lsl #52
        add x4, x25, x17, lsl #4
        ldr q25, [x28, #1328]
        ssra v22.2d, v25.2d, #24
        mul x1, x5, x5
        smulh x23, x21, x5
        add v26.2d, v26.2d, v31.2d
        mul x24, x29, x30
        add x12, x1, x24
        and v30.16b, v30.16b, v23.16b
        smulh x26, x20, x30
        usra v19.2d, v29.2d, #16
        add x13, x23, x26
        sub x6, x12, x13, lsl #52
        shl v29.2d, v25.2d, #40
        add x22, x6, x0, lsl #4
        mul x25, x5, x30
        add v25.2d, v21.2d, v31.2d
        smulh x17, x21, x30
        sub x29, x25, x17, lsl #52
        ssra v15.2d, v2.2d, #24
        add x1, x29, x13, lsl #4
        shl v1.2d, v7.2d, #40
        mul x24, x3, x3
        smulh x20, x7, x3
        add v22.2d, v22.2d, v0.2d
        sub x23, x24, x20, lsl #52
        add x26, x23, x17, lsl #4
        ldr q4, [x28, #1312]
        usra v4.2d, v29.2d, #16
        lsl x12, x20, #4
        ubfiz x6, x26, #32, #16
        ssra v19.2d, v7.2d, #24
        add x0, x15, x26
        ldr q29, [x28, #1440]
        usra v29.2d, v1.2d, #16
        add x5, x0, x6
        add x21, x14, x26, asr #16
        add v5.2d, v15.2d, v9.2d
        ubfiz x30, x12, #32, #16
        add x25, x21, x12
        add v22.2d, v22.2d, v9.2d
        add x29, x25, x30
        add x13, x9, x12, asr #16
        ssra v27.2d, v24.2d, #32
        add x7, x10, x12
        ssra v4.2d, v18.2d, #24
        add x3, x7, x1
        sub x24, x1, x12
        add v18.2d, v19.2d, v28.2d
        add x23, x24, x3, asr #32
        add x17, x11, x5
        add v19.2d, v29.2d, v21.2d
        add x20, x17, x23, asr #16
        add v29.2d, v5.2d, v21.2d
        neg x15, x5
        sub x0, x15, x23, asr #16
        ssra v20.2d, v22.2d, #32
        add x6, x0, x20, asr #32
        add x14, x8, x29
        sli v24.2d, v27.2d, #32
        neg x21, x29
        add x25, x21, x14, asr #32
        add v21.2d, v4.2d, v16.2d
        ldr x30, [x28, #944]
        add x9, x30, x13
        sshr v16.2d, v18.2d, #32
        add x10, x9, x5
        add x7, x10, x23, asr #16
        ssra v30.2d, v27.2d, #16
        sub x12, x5, x13
        add x24, x12, x23, asr #16
        add v27.2d, v19.2d, v31.2d
        add x11, x24, x7, asr #32
        add x17, x2, x4
        add v19.2d, v29.2d, v31.2d
        add x15, x17, x29
        sli v22.2d, v20.2d, #32
        sub x0, x29, x4
        add x8, x0, x15, asr #32
        and v29.16b, v24.16b, v23.16b
        ldr x21, [x28, #952]
        add x30, x21, x22
        add x9, x30, x13
        add v31.2d, v21.2d, v28.2d
        sub x10, x13, x22
        add x5, x10, x9, asr #32
        sub v24.2d, v16.2d, v28.2d
        add x12, x19, x1
        stp q30, q17, [x28, #480]
        add x24, x12, x4
        sub x2, x4, x1
        sshr v21.2d, v27.2d, #32
        add x17, x2, x24, asr #32
        add x29, x16, x26
        ssra v26.2d, v19.2d, #32
        add x0, x29, x22
        sub x21, x22, x26
        and v16.16b, v22.16b, v23.16b
        add x30, x21, x0, asr #32
        ssra v8.2d, v31.2d, #32
        and x13, x20, #0xffffffff
        bfi x13, x6, #32, #16
        sli v18.2d, v24.2d, #32
        and x10, x14, #0xffffffff
        bfi x10, x25, #32, #16
        sub v28.2d, v21.2d, v25.2d
        add x19, x10, x6, asr #16
        sli v19.2d, v26.2d, #32
        and x12, x7, #0xffffffff
        bfi x12, x11, #32, #16
        ssra v29.2d, v20.2d, #16
        add x4, x12, x25, asr #16
        and x1, x15, #0xffffffff
        sli v31.2d, v8.2d, #32
        bfi x1, x8, #32, #16
        add x2, x1, x11, asr #16
        and v30.16b, v18.16b, v23.16b
        and x16, x9, #0xffffffff
        ssra v16.2d, v8.2d, #16
        bfi x16, x5, #32, #16
        add x29, x16, x8, asr #16
        sli v27.2d, v28.2d, #32
        and x22, x24, #0xffffffff
        bfi x22, x17, #32, #16
        and v17.16b, v19.16b, v23.16b
        add x26, x22, x5, asr #16
        and x21, x0, #0xffffffff
        and v22.16b, v31.16b, v23.16b
        bfi x21, x30, #32, #16
        ssra v30.2d, v28.2d, #16
        add x20, x21, x17, asr #16
        and x14, x3, #0xffffffff
        stp q16, q29, [x28, #448]
        bfi x14, x23, #32, #16
        add x10, x14, x30, asr #16
        and v21.16b, v27.16b, v23.16b
        ldr x6, [x28, #936]
        stp x6, x13, [x28, #0]
        ldr x7, [x28, #928]
        stp x7, x19, [x28, #16]
        ssra v17.2d, v24.2d, #16
        ldr x12, [x28, #920]
        stp x12, x4, [x28, #32]
        ssra v22.2d, v26.2d, #16
        ldr x25, [x28, #912]
        stp x25, x2, [x28, #48]
        ldr x15, [x28, #904]
        stp x15, x29, [x28, #64]
        stp q21, q30, [x28, #384]
        ldr x1, [x28, #896]
        stp x1, x26, [x28, #80]
        ldr x11, [x28, #888]
        stp x11, x20, [x28, #96]
        stp q17, q22, [x28, #416]
        ldr x9, [x28, #880]
        stp x9, x10, [x28, #112]
        subs x27, x27, #1
        b.ne Lp384_jscalarmul_alt_dbl_loop
        CFI_POP1Z(x30)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_alt_dbl)

// Exit from the doubling chain: the program EXIT on the cells at x27

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_alt_exit)

.balign 64
Lp384_jscalarmul_alt_exit:
        CFI_START
        CFI_PUSH1Z(x30)
        ldp q0, q1, [x27, #192]
        ldp q2, q3, [x27, #224]
        ldp q4, q5, [x27, #64]
        ldp q6, q7, [x27, #96]
        add v8.2d, v0.2d, v4.2d
        add v9.2d, v1.2d, v5.2d
        add v10.2d, v2.2d, v6.2d
        add v11.2d, v3.2d, v7.2d
        stp q8, q9, [x27, #384]
        stp q10, q11, [x27, #416]
        add x0, x27, #64
        mov x1, x27
        add x8, x27, #448
        mov x2, x27
        add x3, x27, #128
        add x9, x27, #512
        add x4, x27, #128
        add x5, x27, #128
        add x10, x27, #576
        add x6, x27, #384
        add x7, x27, #384
        add x11, x27, #640
        bl Lp384_jscalarmul_alt_k4
        ldp q0, q1, [x27, #448]
        ldp q2, q3, [x27, #480]
        shl v4.2d, v0.2d, #2
        shl v5.2d, v1.2d, #2
        shl v6.2d, v2.2d, #2
        shl v7.2d, v3.2d, #2
        movi v8.2d, #0
        movi v9.2d, #0x0000ffffffffffff
        sshr v10.2d, v4.2d, #48
        sshr v11.2d, v5.2d, #48
        sshr v12.2d, v6.2d, #48
        sshr v13.2d, v7.2d, #48
        and v14.16b, v4.16b, v9.16b
        and v15.16b, v5.16b, v9.16b
        and v16.16b, v6.16b, v9.16b
        and v17.16b, v7.16b, v9.16b
        ext v18.16b, v13.16b, v10.16b, #8
        ext v19.16b, v10.16b, v11.16b, #8
        ext v20.16b, v11.16b, v12.16b, #8
        ext v21.16b, v12.16b, v13.16b, #8
        shl v22.2d, v13.2d, #32
        add v23.2d, v13.2d, v22.2d
        ext v24.16b, v22.16b, v8.16b, #8
        ext v25.16b, v23.16b, v8.16b, #8
        add v26.2d, v14.2d, v18.2d
        add v27.2d, v15.2d, v19.2d
        add v28.2d, v16.2d, v20.2d
        add v29.2d, v17.2d, v21.2d
        sub v30.2d, v26.2d, v24.2d
        add v31.2d, v27.2d, v25.2d
        stp q30, q31, [x27, #128]
        stp q28, q29, [x27, #160]
        ldp q0, q1, [x27, #640]
        ldp q2, q3, [x27, #672]
        add v4.2d, v0.2d, v30.2d
        add v5.2d, v1.2d, v31.2d
        add v6.2d, v2.2d, v28.2d
        add v7.2d, v3.2d, v29.2d
        stp q4, q5, [x27, #0]
        stp q6, q7, [x27, #32]
        add x0, x27, #576
        add x1, x27, #512
        add x8, x27, #640
        add x2, x27, #128
        add x3, x27, #192
        add x9, x27, #448
        mov x4, x27
        mov x5, x27
        add x10, x27, #64
        add x6, x27, #576
        add x7, x27, #512
        add x11, x28, #768
        bl Lp384_jscalarmul_alt_k4
        add x0, x27, #384
        add x1, x27, #448
        add x8, x27, #192
        add x2, x27, #640
        add x3, x27, #640
        add x9, x27, #128
        add x4, x27, #448
        add x5, x27, #320
        add x10, x27, #512
        add x6, x27, #640
        add x7, x27, #256
        add x11, x27, #576
        bl Lp384_jscalarmul_alt_k4
        ldp q0, q1, [x27, #192]
        ldp q2, q3, [x27, #224]
        shl v4.2d, v0.2d, #1
        add v5.2d, v4.2d, v0.2d
        shl v6.2d, v5.2d, #1
        shl v7.2d, v1.2d, #1
        add v8.2d, v7.2d, v1.2d
        shl v9.2d, v8.2d, #1
        shl v10.2d, v2.2d, #1
        add v11.2d, v10.2d, v2.2d
        shl v12.2d, v11.2d, #1
        shl v13.2d, v3.2d, #1
        add v14.2d, v13.2d, v3.2d
        shl v15.2d, v14.2d, #1
        ldp q16, q17, [x27, #64]
        ldp q18, q19, [x27, #96]
        sub v20.2d, v16.2d, v6.2d
        sub v21.2d, v17.2d, v9.2d
        sub v22.2d, v18.2d, v12.2d
        sub v23.2d, v19.2d, v15.2d
        movi v24.2d, #0
        movi v25.2d, #0x0000ffffffffffff
        sshr v26.2d, v20.2d, #48
        sshr v27.2d, v21.2d, #48
        sshr v28.2d, v22.2d, #48
        sshr v29.2d, v23.2d, #48
        and v30.16b, v20.16b, v25.16b
        and v31.16b, v21.16b, v25.16b
        and v4.16b, v22.16b, v25.16b
        and v0.16b, v23.16b, v25.16b
        ext v5.16b, v29.16b, v26.16b, #8
        ext v7.16b, v26.16b, v27.16b, #8
        ext v1.16b, v27.16b, v28.16b, #8
        ext v8.16b, v28.16b, v29.16b, #8
        shl v10.2d, v29.2d, #32
        add v2.2d, v29.2d, v10.2d
        ext v11.16b, v10.16b, v24.16b, #8
        ext v13.16b, v2.16b, v24.16b, #8
        add v3.2d, v30.2d, v5.2d
        add v14.2d, v31.2d, v7.2d
        add v16.2d, v4.2d, v1.2d
        add v6.2d, v0.2d, v8.2d
        sub v17.2d, v3.2d, v11.2d
        add v9.2d, v14.2d, v13.2d
        stp q17, q9, [x27, #256]
        stp q16, q6, [x27, #288]
        mov x0, x27
        add x1, x27, #256
        add x8, x27, #64
        add x2, x27, #512
        add x3, x27, #128
        add x9, x27, #192
        mov x4, x27
        add x5, x27, #256
        add x10, x28, #704
        mov x6, x27
        add x7, x27, #256
        add x11, x28, #768
        bl Lp384_jscalarmul_alt_k4
        ldp q0, q1, [x27, #64]
        ldp q2, q3, [x27, #96]
        shl v4.2d, v0.2d, #1
        add v5.2d, v4.2d, v0.2d
        shl v6.2d, v5.2d, #3
        add v7.2d, v6.2d, v5.2d
        shl v8.2d, v1.2d, #1
        add v9.2d, v8.2d, v1.2d
        shl v10.2d, v9.2d, #3
        add v11.2d, v10.2d, v9.2d
        shl v12.2d, v2.2d, #1
        add v13.2d, v12.2d, v2.2d
        shl v14.2d, v13.2d, #3
        add v15.2d, v14.2d, v13.2d
        shl v16.2d, v3.2d, #1
        add v17.2d, v16.2d, v3.2d
        shl v18.2d, v17.2d, #3
        add v19.2d, v18.2d, v17.2d
        movi v20.2d, #0
        movi v21.2d, #0x0000ffffffffffff
        sshr v22.2d, v7.2d, #48
        sshr v23.2d, v11.2d, #48
        sshr v24.2d, v15.2d, #48
        sshr v25.2d, v19.2d, #48
        and v26.16b, v7.16b, v21.16b
        and v27.16b, v11.16b, v21.16b
        and v28.16b, v15.16b, v21.16b
        and v29.16b, v19.16b, v21.16b
        ext v30.16b, v25.16b, v22.16b, #8
        ext v31.16b, v22.16b, v23.16b, #8
        ext v4.16b, v23.16b, v24.16b, #8
        ext v0.16b, v24.16b, v25.16b, #8
        shl v6.2d, v25.2d, #32
        add v5.2d, v25.2d, v6.2d
        ext v8.16b, v6.16b, v20.16b, #8
        ext v1.16b, v5.16b, v20.16b, #8
        add v10.2d, v26.2d, v30.2d
        add v9.2d, v27.2d, v31.2d
        add v12.2d, v28.2d, v4.2d
        add v2.2d, v29.2d, v0.2d
        sub v14.2d, v10.2d, v8.2d
        add v13.2d, v9.2d, v1.2d
        stp q14, q13, [x27, #128]
        stp q12, q2, [x27, #160]
        ldp q16, q3, [x27, #192]
        ldp q18, q17, [x27, #224]
        shl v7.2d, v16.2d, #1
        add v11.2d, v7.2d, v16.2d
        shl v15.2d, v11.2d, #3
        add v19.2d, v15.2d, v11.2d
        shl v22.2d, v19.2d, #1
        shl v23.2d, v3.2d, #1
        add v24.2d, v23.2d, v3.2d
        shl v25.2d, v24.2d, #3
        add v6.2d, v25.2d, v24.2d
        shl v5.2d, v6.2d, #1
        shl v26.2d, v18.2d, #1
        add v30.2d, v26.2d, v18.2d
        shl v27.2d, v30.2d, #3
        add v31.2d, v27.2d, v30.2d
        shl v28.2d, v31.2d, #1
        shl v4.2d, v17.2d, #1
        add v29.2d, v4.2d, v17.2d
        shl v0.2d, v29.2d, #3
        add v10.2d, v0.2d, v29.2d
        shl v8.2d, v10.2d, #1
        sshr v9.2d, v22.2d, #48
        sshr v1.2d, v5.2d, #48
        sshr v14.2d, v28.2d, #48
        sshr v13.2d, v8.2d, #48
        and v12.16b, v22.16b, v21.16b
        and v2.16b, v5.16b, v21.16b
        and v7.16b, v28.16b, v21.16b
        and v16.16b, v8.16b, v21.16b
        ext v15.16b, v13.16b, v9.16b, #8
        ext v11.16b, v9.16b, v1.16b, #8
        ext v19.16b, v1.16b, v14.16b, #8
        ext v23.16b, v14.16b, v13.16b, #8
        shl v3.2d, v13.2d, #32
        add v25.2d, v13.2d, v3.2d
        ext v24.16b, v3.16b, v20.16b, #8
        ext v6.16b, v25.16b, v20.16b, #8
        add v26.2d, v12.2d, v15.2d
        add v18.2d, v2.2d, v11.2d
        add v27.2d, v7.2d, v19.2d
        add v30.2d, v16.2d, v23.2d
        sub v31.2d, v26.2d, v24.2d
        add v4.2d, v18.2d, v6.2d
        stp q31, q4, [x27, #512]
        stp q27, q30, [x27, #544]
        CFI_POP1Z(x30)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_alt_exit)

// Four multiplications: [x8] = [x0] * [x1], [x9] = [x2] * [x3],
// [x10] = [x4] * [x5], [x11] = [x6] * [x7]; scratch space at x28

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp384_jscalarmul_alt_k4)

.balign 64
Lp384_jscalarmul_alt_k4:
        CFI_START
        stp x0, x1, [x28, #0]
        stp x2, x3, [x28, #16]
        stp x4, x5, [x28, #32]
        stp x6, x7, [x28, #48]
        stp x8, x9, [x28, #64]
        stp x10, x11, [x28, #80]
        ldr x0, [x28, #0]
        ldr x1, [x28, #32]
        ldp x2, x3, [x1, #0]
        ldp q0, q1, [x0, #0]
        ldp x4, x5, [x1, #16]
        ldp x6, x7, [x1, #32]
        ldp q2, q3, [x0, #32]
        ldp x8, x9, [x1, #48]
        ldr x10, [x28, #16]
        ldr x11, [x28, #40]
        ldp x12, x13, [x11, #0]
        ldp q4, q5, [x10, #0]
        ldp x14, x15, [x11, #16]
        ldp x16, x17, [x11, #32]
        ldp q6, q7, [x10, #32]
        ldp x19, x20, [x11, #48]
        trn1 v8.2d, v0.2d, v4.2d
        lsl x21, x2, #12
        lsl x22, x3, #12
        trn2 v9.2d, v0.2d, v4.2d
        lsl x23, x4, #12
        lsl x24, x5, #12
        trn1 v10.2d, v1.2d, v5.2d
        lsl x25, x6, #12
        trn2 v11.2d, v1.2d, v5.2d
        lsl x26, x7, #12
        lsl x29, x8, #12
        trn1 v12.2d, v2.2d, v6.2d
        lsl x0, x9, #12
        trn2 v13.2d, v2.2d, v6.2d
        mul x1, x2, x12
        smulh x10, x21, x12
        trn1 v14.2d, v3.2d, v7.2d
        sub x11, x1, x10, lsl #52
        mul x1, x2, x13
        trn2 v15.2d, v3.2d, v7.2d
        str x11, [x28, #96]
        smulh x11, x21, x13
        str x0, [x28, #104]
        ldr x0, [x28, #8]
        str x9, [x28, #112]
        mul x9, x3, x12
        add x1, x1, x9
        ldp q16, q17, [x0, #0]
        smulh x9, x22, x12
        add x11, x11, x9
        ldp q18, q19, [x0, #32]
        sub x9, x1, x11, lsl #52
        ldr x0, [x28, #24]
        add x1, x9, x10, lsl #4
        mul x9, x2, x14
        ldp q20, q21, [x0, #0]
        smulh x10, x21, x14
        str x1, [x28, #120]
        mul x1, x3, x13
        ldp q22, q23, [x0, #32]
        add x0, x9, x1
        trn1 v24.2d, v16.2d, v20.2d
        smulh x9, x22, x13
        add x1, x10, x9
        trn2 v25.2d, v16.2d, v20.2d
        mul x10, x4, x12
        trn1 v26.2d, v17.2d, v21.2d
        add x9, x0, x10
        smulh x0, x23, x12
        trn2 v27.2d, v17.2d, v21.2d
        add x10, x1, x0
        sub x1, x9, x10, lsl #52
        trn1 v28.2d, v18.2d, v22.2d
        add x0, x1, x11, lsl #4
        trn2 v29.2d, v18.2d, v22.2d
        mul x9, x2, x15
        smulh x1, x21, x15
        trn1 v30.2d, v19.2d, v23.2d
        mul x11, x3, x14
        add x9, x9, x11
        trn2 v31.2d, v19.2d, v23.2d
        smulh x11, x22, x14
        movi v0.2d, #0xffffffffffffffff
        add x1, x1, x11
        mul x11, x4, x13
        ushr v4.4s, v0.4s, #8
        add x9, x9, x11
        smulh x11, x23, x13
        uzp1 v1.4s, v8.4s, v12.4s
        add x1, x1, x11
        and v5.16b, v1.16b, v4.16b
        mul x11, x5, x12
        add x9, x9, x11
        shrn v2.2s, v8.2d, #24
        smulh x11, x24, x12
        shrn2 v2.4s, v12.2d, #24
        add x1, x1, x11
        sub x11, x9, x1, lsl #52
        uzp1 v6.4s, v9.4s, v13.4s
        add x9, x11, x10, lsl #4
        mul x11, x2, x16
        and v3.16b, v6.16b, v4.16b
        smulh x10, x21, x16
        shrn v7.2s, v9.2d, #24
        str x9, [x28, #128]
        mul x9, x3, x15
        add x11, x11, x9
        shrn2 v7.4s, v13.2d, #24
        smulh x9, x22, x15
        add x10, x10, x9
        uzp1 v16.4s, v10.4s, v14.4s
        mul x9, x4, x14
        and v20.16b, v16.16b, v4.16b
        add x11, x11, x9
        smulh x9, x23, x14
        shrn v17.2s, v10.2d, #24
        add x10, x10, x9
        mul x9, x5, x13
        shrn2 v17.4s, v14.2d, #24
        add x11, x11, x9
        uzp1 v21.4s, v11.4s, v15.4s
        smulh x9, x24, x13
        add x10, x10, x9
        and v18.16b, v21.16b, v4.16b
        mul x9, x6, x12
        shrn v22.2s, v11.2d, #24
        add x11, x11, x9
        smulh x9, x25, x12
        shrn2 v22.4s, v15.2d, #24
        add x10, x10, x9
        sub x9, x11, x10, lsl #52
        uzp1 v19.4s, v24.4s, v28.4s
        add x11, x9, x1, lsl #4
        and v23.16b, v19.16b, v4.16b
        mul x9, x2, x17
        smulh x1, x21, x17
        shrn v0.2s, v24.2d, #24
        str x11, [x28, #136]
        mul x11, x3, x16
        add x9, x9, x11
        shrn2 v0.4s, v28.2d, #24
        smulh x11, x22, x16
        uzp1 v1.4s, v25.4s, v29.4s
        add x1, x1, x11
        mul x11, x4, x15
        and v8.16b, v1.16b, v4.16b
        add x9, x9, x11
        smulh x11, x23, x15
        shrn v12.2s, v25.2d, #24
        add x1, x1, x11
        shrn2 v12.4s, v29.2d, #24
        mul x11, x5, x14
        add x9, x9, x11
        uzp1 v6.4s, v26.4s, v30.4s
        smulh x11, x24, x14
        and v9.16b, v6.16b, v4.16b
        add x1, x1, x11
        mul x11, x6, x13
        shrn v13.2s, v26.2d, #24
        add x9, x9, x11
        smulh x11, x25, x13
        shrn2 v13.4s, v30.2d, #24
        add x1, x1, x11
        uzp1 v16.4s, v27.4s, v31.4s
        mul x11, x7, x12
        add x9, x9, x11
        and v10.16b, v16.16b, v4.16b
        smulh x11, x26, x12
        add x1, x1, x11
        shrn v14.2s, v27.2d, #24
        sub x11, x9, x1, lsl #52
        shrn2 v14.4s, v31.2d, #24
        add x9, x11, x10, lsl #4
        mul x11, x2, x19
        ext v21.16b, v5.16b, v5.16b, #8
        smulh x10, x21, x19
        sub v11.4s, v5.4s, v21.4s
        str x9, [x28, #144]
        mul x9, x3, x17
        add x11, x11, x9
        ext v15.16b, v2.16b, v2.16b, #8
        smulh x9, x22, x17
        add x10, x10, x9
        sub v19.4s, v2.4s, v15.4s
        mul x9, x4, x16
        ext v24.16b, v3.16b, v3.16b, #8
        add x11, x11, x9
        smulh x9, x23, x16
        sub v28.4s, v3.4s, v24.4s
        add x10, x10, x9
        mul x9, x5, x15
        ext v1.16b, v7.16b, v7.16b, #8
        add x11, x11, x9
        sub v25.4s, v7.4s, v1.4s
        smulh x9, x24, x15
        add x10, x10, x9
        ext v29.16b, v20.16b, v20.16b, #8
        mul x9, x6, x14
        add x11, x11, x9
        sub v6.4s, v20.4s, v29.4s
        smulh x9, x25, x14
        ext v26.16b, v17.16b, v17.16b, #8
        add x10, x10, x9
        mul x9, x7, x13
        sub v30.4s, v17.4s, v26.4s
        add x11, x11, x9
        ext v16.16b, v18.16b, v18.16b, #8
        smulh x9, x26, x13
        add x10, x10, x9
        sub v4.4s, v18.4s, v16.4s
        mul x9, x8, x12
        add x11, x11, x9
        ext v27.16b, v22.16b, v22.16b, #8
        smulh x9, x29, x12
        sub v31.4s, v22.4s, v27.4s
        add x10, x10, x9
        sub x9, x11, x10, lsl #52
        ext v21.16b, v23.16b, v23.16b, #8
        add x11, x9, x1, lsl #4
        mul x9, x2, x20
        sub v15.4s, v21.4s, v23.4s
        smulh x1, x21, x20
        ext v24.16b, v0.16b, v0.16b, #8
        mul x2, x3, x19
        add x21, x9, x2
        sub v1.4s, v24.4s, v0.4s
        smulh x9, x22, x19
        add x2, x1, x9
        ext v29.16b, v8.16b, v8.16b, #8
        mul x1, x4, x17
        sub v26.4s, v29.4s, v8.4s
        add x9, x21, x1
        smulh x21, x23, x17
        ext v16.16b, v12.16b, v12.16b, #8
        add x1, x2, x21
        sub v27.4s, v16.4s, v12.4s
        mul x2, x5, x16
        add x21, x9, x2
        ext v21.16b, v9.16b, v9.16b, #8
        smulh x9, x24, x16
        add x2, x1, x9
        sub v24.4s, v21.4s, v9.4s
        mul x1, x6, x15
        ext v29.16b, v13.16b, v13.16b, #8
        add x9, x21, x1
        smulh x21, x25, x15
        sub v16.4s, v29.4s, v13.4s
        add x1, x2, x21
        mul x2, x7, x14
        ext v21.16b, v10.16b, v10.16b, #8
        add x21, x9, x2
        sub v29.4s, v21.4s, v10.4s
        smulh x9, x26, x14
        add x2, x1, x9
        ext v21.16b, v14.16b, v14.16b, #8
        mul x1, x8, x13
        add x9, x21, x1
        sub v21.4s, v21.4s, v14.4s
        smulh x21, x29, x13
        str q31, [x28, #224]
        smull v31.2d, v5.2s, v23.2s
        add x1, x2, x21
        ldr x2, [x28, #112]
        mul x21, x2, x12
        str q21, [x28, #240]
        smull v21.2d, v5.2s, v0.2s
        add x9, x9, x21
        smlal v21.2d, v2.2s, v23.2s
        ldr x21, [x28, #104]
        smulh x12, x21, x12
        add x1, x1, x12
        str q4, [x28, #256]
        smull v4.2d, v5.2s, v8.2s
        sub x12, x9, x1, lsl #52
        add x9, x12, x10, lsl #4
        smlal v4.2d, v2.2s, v0.2s
        mul x12, x3, x20
        smlal v4.2d, v3.2s, v23.2s
        smulh x10, x22, x20
        mul x3, x4, x19
        str q29, [x28, #272]
        smull v29.2d, v5.2s, v12.2s
        add x22, x12, x3
        smulh x12, x23, x19
        smlal v29.2d, v2.2s, v8.2s
        add x3, x10, x12
        smlal v29.2d, v3.2s, v0.2s
        mul x10, x5, x17
        add x12, x22, x10
        smlal v29.2d, v7.2s, v23.2s
        smulh x22, x24, x17
        add x10, x3, x22
        str q30, [x28, #288]
        smull v30.2d, v5.2s, v9.2s
        mul x3, x6, x16
        smlal v30.2d, v2.2s, v12.2s
        add x22, x12, x3
        smulh x12, x25, x16
        smlal v30.2d, v3.2s, v8.2s
        add x3, x10, x12
        smlal v30.2d, v7.2s, v0.2s
        mul x10, x7, x15
        add x12, x22, x10
        smlal v30.2d, v20.2s, v23.2s
        smulh x22, x26, x15
        add x10, x3, x22
        str q16, [x28, #304]
        smull v16.2d, v5.2s, v13.2s
        mul x3, x8, x14
        smlal v16.2d, v2.2s, v9.2s
        add x22, x12, x3
        smulh x12, x29, x14
        smlal v16.2d, v3.2s, v12.2s
        add x3, x10, x12
        mul x10, x2, x13
        smlal v16.2d, v7.2s, v8.2s
        add x12, x22, x10
        smlal v16.2d, v20.2s, v0.2s
        smulh x22, x21, x13
        add x10, x3, x22
        smlal v16.2d, v17.2s, v23.2s
        sub x13, x12, x10, lsl #52
        add x3, x13, x1, lsl #4
        str q16, [x28, #320]
        smull v16.2d, v5.2s, v10.2s
        mul x22, x4, x20
        smlal v16.2d, v2.2s, v13.2s
        smulh x12, x23, x20
        mul x13, x5, x19
        smlal v16.2d, v3.2s, v9.2s
        add x1, x22, x13
        smlal v16.2d, v7.2s, v12.2s
        smulh x4, x24, x19
        add x23, x12, x4
        smlal v16.2d, v20.2s, v8.2s
        mul x22, x6, x17
        add x13, x1, x22
        smlal v16.2d, v17.2s, v0.2s
        smulh x12, x25, x17
        smlal v16.2d, v18.2s, v23.2s
        add x4, x23, x12
        mul x1, x7, x16
        str q16, [x28, #336]
        smull v16.2d, v5.2s, v14.2s
        add x22, x13, x1
        smulh x23, x26, x16
        smlal v16.2d, v2.2s, v10.2s
        add x12, x4, x23
        smlal v16.2d, v3.2s, v13.2s
        mul x13, x8, x15
        add x1, x22, x13
        smlal v16.2d, v7.2s, v9.2s
        smulh x4, x29, x15
        smlal v16.2d, v20.2s, v12.2s
        add x23, x12, x4
        mul x22, x2, x14
        smlal v16.2d, v17.2s, v8.2s
        add x13, x1, x22
        smulh x12, x21, x14
        smlal v16.2d, v18.2s, v0.2s
        add x4, x23, x12
        smlal v16.2d, v22.2s, v23.2s
        sub x1, x13, x4, lsl #52
        add x22, x1, x10, lsl #4
        str q16, [x28, #352]
        smull v16.2d, v2.2s, v14.2s
        mul x14, x5, x20
        smulh x23, x24, x20
        smlal v16.2d, v3.2s, v10.2s
        mul x12, x6, x19
        smlal v16.2d, v7.2s, v13.2s
        add x13, x14, x12
        smulh x1, x25, x19
        smlal v16.2d, v20.2s, v9.2s
        add x10, x23, x1
        mul x5, x7, x17
        smlal v16.2d, v17.2s, v12.2s
        add x24, x13, x5
        smlal v16.2d, v18.2s, v8.2s
        smulh x14, x26, x17
        add x12, x10, x14
        smlal v16.2d, v22.2s, v0.2s
        mul x23, x8, x16
        smlal2 v16.2d, v5.4s, v23.4s
        add x1, x24, x23
        smulh x13, x29, x16
        str q6, [x28, #368]
        smull v6.2d, v3.2s, v14.2s
        add x5, x12, x13
        mul x10, x2, x15
        smlal v6.2d, v7.2s, v10.2s
        add x14, x1, x10
        smlal v6.2d, v20.2s, v13.2s
        smulh x24, x21, x15
        add x23, x5, x24
        smlal v6.2d, v17.2s, v9.2s
        sub x12, x14, x23, lsl #52
        add x13, x12, x4, lsl #4
        smlal v6.2d, v18.2s, v12.2s
        mul x1, x6, x20
        smlal v6.2d, v22.2s, v8.2s
        smulh x10, x25, x20
        mul x15, x7, x19
        smlal2 v6.2d, v5.4s, v0.4s
        add x5, x1, x15
        smulh x24, x26, x19
        smlal2 v6.2d, v2.4s, v23.4s
        add x14, x10, x24
        str q24, [x28, #384]
        smull v24.2d, v7.2s, v14.2s
        mul x12, x8, x17
        add x4, x5, x12
        smlal v24.2d, v20.2s, v10.2s
        smulh x6, x29, x17
        smlal v24.2d, v17.2s, v13.2s
        add x25, x14, x6
        mul x1, x2, x16
        smlal v24.2d, v18.2s, v9.2s
        add x15, x4, x1
        smulh x10, x21, x16
        smlal v24.2d, v22.2s, v12.2s
        add x24, x25, x10
        smlal2 v24.2d, v5.4s, v8.4s
        sub x5, x15, x24, lsl #52
        add x12, x5, x23, lsl #4
        smlal2 v24.2d, v2.4s, v0.4s
        mul x14, x7, x20
        smulh x6, x26, x20
        smlal2 v24.2d, v3.4s, v23.4s
        mul x4, x8, x19
        str q30, [x28, #400]
        smull v30.2d, v20.2s, v14.2s
        add x1, x14, x4
        smulh x16, x29, x19
        smlal v30.2d, v17.2s, v10.2s
        add x25, x6, x16
        mul x10, x2, x17
        smlal v30.2d, v18.2s, v13.2s
        add x15, x1, x10
        smlal v30.2d, v22.2s, v9.2s
        smulh x5, x21, x17
        add x23, x25, x5
        smlal2 v30.2d, v5.4s, v12.4s
        sub x7, x15, x23, lsl #52
        smlal2 v30.2d, v2.4s, v8.4s
        add x26, x7, x24, lsl #4
        mul x14, x8, x20
        smlal2 v30.2d, v3.4s, v0.4s
        smulh x4, x29, x20
        mul x6, x2, x19
        smlal2 v30.2d, v7.4s, v23.4s
        add x16, x14, x6
        str q25, [x28, #416]
        smull v25.2d, v17.2s, v14.2s
        smulh x1, x21, x19
        add x10, x4, x1
        smlal v25.2d, v18.2s, v10.2s
        sub x17, x16, x10, lsl #52
        add x25, x17, x23, lsl #4
        smlal v25.2d, v22.2s, v13.2s
        mul x5, x2, x20
        smlal2 v25.2d, v5.4s, v9.4s
        smulh x15, x21, x20
        sub x7, x5, x15, lsl #52
        smlal2 v25.2d, v2.4s, v12.4s
        add x24, x7, x10, lsl #4
        lsl x8, x15, #4
        smlal2 v25.2d, v3.4s, v8.4s
        ubfiz x29, x24, #32, #16
        smlal2 v25.2d, v7.4s, v0.4s
        add x14, x3, x24
        add x6, x14, x29
        smlal2 v25.2d, v20.4s, v23.4s
        add x19, x22, x24, asr #16
        str q25, [x28, #432]
        smull v25.2d, v18.2s, v14.2s
        ubfiz x4, x8, #32, #16
        add x1, x19, x8
        smlal v25.2d, v22.2s, v10.2s
        add x16, x1, x4
        add x17, x13, x8, asr #16
        smlal2 v25.2d, v5.4s, v13.4s
        add x23, x9, x8
        smlal2 v25.2d, v2.4s, v9.4s
        add x2, x23, x25
        sub x21, x25, x8
        smlal2 v25.2d, v3.4s, v12.4s
        add x20, x21, x2, asr #32
        ldr x5, [x28, #96]
        add x7, x5, x6
        smlal2 v25.2d, v7.4s, v8.4s
        add x10, x7, x20, asr #16
        smlal2 v25.2d, v20.4s, v0.4s
        neg x15, x6
        sub x3, x15, x20, asr #16
        smlal2 v25.2d, v17.4s, v23.4s
        add x14, x3, x10, asr #32
        ldr x29, [x28, #120]
        add x22, x29, x16
        str q25, [x28, #448]
        smull v25.2d, v22.2s, v14.2s
        neg x19, x16
        smlal2 v25.2d, v5.4s, v10.4s
        add x1, x19, x22, asr #32
        add x4, x0, x17
        smlal2 v25.2d, v2.4s, v13.4s
        add x13, x4, x6
        smlal2 v25.2d, v3.4s, v9.4s
        add x9, x13, x20, asr #16
        sub x23, x6, x17
        smlal2 v25.2d, v7.4s, v12.4s
        add x8, x23, x20, asr #16
        add x21, x8, x9, asr #32
        smlal2 v25.2d, v20.4s, v8.4s
        ldr x5, [x28, #128]
        add x7, x5, x12
        smlal2 v25.2d, v17.4s, v0.4s
        add x15, x7, x16
        sub x3, x16, x12
        smlal2 v25.2d, v18.4s, v23.4s
        add x29, x3, x15, asr #32
        ldr x19, [x28, #136]
        add x0, x19, x26
        smull2 v5.2d, v5.4s, v14.4s
        add x4, x0, x17
        smlal2 v5.2d, v2.4s, v10.4s
        sub x13, x17, x26
        add x6, x13, x4, asr #32
        smlal2 v5.2d, v3.4s, v13.4s
        ldr x23, [x28, #144]
        add x8, x23, x25
        smlal2 v5.2d, v7.4s, v9.4s
        add x5, x8, x12
        sub x7, x12, x25
        smlal2 v5.2d, v20.4s, v12.4s
        add x16, x7, x5, asr #32
        add x3, x11, x24
        smlal2 v5.2d, v17.4s, v8.4s
        add x19, x3, x26
        smlal2 v5.2d, v18.4s, v0.4s
        sub x0, x26, x24
        add x17, x0, x19, asr #32
        smlal2 v5.2d, v22.4s, v23.4s
        and x13, x10, #0xffffffff
        bfi x13, x14, #32, #16
        smull2 v23.2d, v2.4s, v14.4s
        and x23, x22, #0xffffffff
        smlal2 v23.2d, v3.4s, v10.4s
        bfi x23, x1, #32, #16
        add x8, x23, x14, asr #16
        smlal2 v23.2d, v7.4s, v13.4s
        and x12, x9, #0xffffffff
        bfi x12, x21, #32, #16
        smlal2 v23.2d, v20.4s, v9.4s
        add x25, x12, x1, asr #16
        smlal2 v23.2d, v17.4s, v12.4s
        and x7, x15, #0xffffffff
        bfi x7, x29, #32, #16
        smlal2 v23.2d, v18.4s, v8.4s
        add x11, x7, x21, asr #16
        smlal2 v23.2d, v22.4s, v0.4s
        and x3, x4, #0xffffffff
        bfi x3, x6, #32, #16
        smull2 v2.2d, v3.4s, v14.4s
        add x26, x3, x29, asr #16
        and x24, x5, #0xffffffff
        smlal2 v2.2d, v7.4s, v10.4s
        bfi x24, x16, #32, #16
        smlal2 v2.2d, v20.4s, v13.4s
        add x0, x24, x6, asr #16
        and x10, x19, #0xffffffff
        smlal2 v2.2d, v17.4s, v9.4s
        bfi x10, x17, #32, #16
        add x22, x10, x16, asr #16
        smlal2 v2.2d, v18.4s, v12.4s
        and x23, x2, #0xffffffff
        smlal2 v2.2d, v22.4s, v8.4s
        bfi x23, x20, #32, #16
        add x14, x23, x17, asr #16
        smull2 v0.2d, v7.4s, v14.4s
        ldr x9, [x28, #80]
        stp x13, x8, [x9, #0]
        smlal2 v0.2d, v20.4s, v10.4s
        stp x25, x11, [x9, #16]
        smlal2 v0.2d, v17.4s, v13.4s
        stp x26, x0, [x9, #32]
        stp x22, x14, [x9, #48]
        smlal2 v0.2d, v18.4s, v9.4s
        ldr x12, [x28, #48]
        smlal2 v0.2d, v22.4s, v12.4s
        ldp x1, x15, [x12, #0]
        ldp x7, x21, [x12, #16]
        smull2 v3.2d, v20.4s, v14.4s
        ldp x4, x3, [x12, #32]
        ldp x29, x5, [x12, #48]
        smlal2 v3.2d, v17.4s, v10.4s
        ldr x24, [x28, #56]
        smlal2 v3.2d, v18.4s, v13.4s
        ldp x6, x19, [x24, #0]
        ldp x10, x16, [x24, #16]
        smlal2 v3.2d, v22.4s, v9.4s
        ldp x2, x20, [x24, #32]
        ldp x23, x17, [x24, #48]
        smull2 v8.2d, v17.4s, v14.4s
        lsl x13, x1, #12
        smlal2 v8.2d, v18.4s, v10.4s
        lsl x8, x15, #12
        lsl x25, x7, #12
        smlal2 v8.2d, v22.4s, v13.4s
        lsl x11, x21, #12
        lsl x26, x4, #12
        smull2 v7.2d, v18.4s, v14.4s
        lsl x0, x3, #12
        smlal2 v7.2d, v22.4s, v10.4s
        lsl x22, x29, #12
        lsl x14, x5, #12
        smull2 v12.2d, v22.4s, v14.4s
        mul x9, x1, x6
        add v20.2d, v16.2d, v31.2d
        smulh x12, x13, x6
        sub x24, x9, x12, lsl #52
        smlal v20.2d, v11.2s, v15.2s
        mul x9, x1, x19
        str x24, [x28, #152]
        smulh x24, x13, x19
        add v9.2d, v6.2d, v21.2d
        str x14, [x28, #160]
        mul x14, x15, x6
        smlal v9.2d, v11.2s, v1.2s
        add x9, x9, x14
        smulh x14, x8, x6
        smlal v9.2d, v19.2s, v15.2s
        add x24, x24, x14
        sub x14, x9, x24, lsl #52
        add v17.2d, v24.2d, v4.2d
        add x9, x14, x12, lsl #4
        smlal v17.2d, v11.2s, v26.2s
        mul x14, x1, x10
        smulh x12, x13, x10
        smlal v17.2d, v19.2s, v1.2s
        str x9, [x28, #168]
        mul x9, x15, x19
        add x14, x14, x9
        smlal v17.2d, v28.2s, v15.2s
        smulh x9, x8, x19
        add v13.2d, v30.2d, v29.2d
        add x12, x12, x9
        mul x9, x7, x6
        smlal v13.2d, v11.2s, v27.2s
        add x14, x14, x9
        smlal v13.2d, v19.2s, v26.2s
        smulh x9, x25, x6
        add x12, x12, x9
        smlal v13.2d, v28.2s, v1.2s
        sub x9, x14, x12, lsl #52
        add x14, x9, x24, lsl #4
        ldr q18, [x28, #416]
        smlal v13.2d, v18.2s, v15.2s
        mul x9, x1, x16
        ldr q10, [x28, #432]
        ldr q22, [x28, #400]
        add v14.2d, v10.2d, v22.2d
        smulh x24, x13, x16
        str x14, [x28, #176]
        mul x14, x15, x10
        str q17, [x28, #464]
        ldr q17, [x28, #384]
        smlal v14.2d, v11.2s, v17.2s
        add x9, x9, x14
        smulh x14, x8, x10
        smlal v14.2d, v19.2s, v27.2s
        add x24, x24, x14
        smlal v14.2d, v28.2s, v26.2s
        mul x14, x7, x19
        add x9, x9, x14
        smlal v14.2d, v18.2s, v1.2s
        smulh x14, x25, x19
        add x24, x24, x14
        str q13, [x28, #480]
        ldr q13, [x28, #368]
        smlal v14.2d, v13.2s, v15.2s
        mul x14, x21, x6
        str q14, [x28, #496]
        ldr q14, [x28, #448]
        str q20, [x28, #512]
        ldr q20, [x28, #320]
        str q9, [x28, #528]
        add v9.2d, v14.2d, v20.2d
        add x9, x9, x14
        smulh x14, x11, x6
        ldr q22, [x28, #304]
        smlal v9.2d, v11.2s, v22.2s
        add x24, x24, x14
        smlal v9.2d, v19.2s, v17.2s
        sub x14, x9, x24, lsl #52
        add x9, x14, x12, lsl #4
        smlal v9.2d, v28.2s, v27.2s
        mul x14, x1, x2
        smulh x12, x13, x2
        smlal v9.2d, v18.2s, v26.2s
        str x9, [x28, #184]
        mul x9, x15, x16
        smlal v9.2d, v13.2s, v1.2s
        add x14, x14, x9
        smulh x9, x8, x16
        ldr q20, [x28, #288]
        smlal v9.2d, v20.2s, v15.2s
        add x12, x12, x9
        mul x9, x7, x10
        str q9, [x28, #544]
        ldr q9, [x28, #336]
        str q4, [x28, #560]
        add v4.2d, v25.2d, v9.2d
        add x14, x14, x9
        ldr q9, [x28, #272]
        smlal v4.2d, v11.2s, v9.2s
        smulh x9, x25, x10
        add x12, x12, x9
        smlal v4.2d, v19.2s, v22.2s
        mul x9, x21, x19
        smlal v4.2d, v28.2s, v17.2s
        add x14, x14, x9
        smulh x9, x11, x19
        smlal v4.2d, v18.2s, v27.2s
        add x12, x12, x9
        mul x9, x4, x6
        smlal v4.2d, v13.2s, v26.2s
        add x14, x14, x9
        smlal v4.2d, v20.2s, v1.2s
        smulh x9, x26, x6
        add x12, x12, x9
        str q29, [x28, #576]
        ldr q29, [x28, #256]
        smlal v4.2d, v29.2s, v15.2s
        sub x9, x14, x12, lsl #52
        add x14, x9, x24, lsl #4
        str q4, [x28, #592]
        ldr q4, [x28, #352]
        str q31, [x28, #608]
        add v31.2d, v5.2d, v4.2d
        mul x9, x1, x20
        str q5, [x28, #624]
        ldr q5, [x28, #240]
        smlal v31.2d, v11.2s, v5.2s
        smulh x24, x13, x20
        str x14, [x28, #192]
        mul x14, x15, x2
        smlal v31.2d, v19.2s, v9.2s
        add x9, x9, x14
        smulh x14, x8, x2
        smlal v31.2d, v28.2s, v22.2s
        add x24, x24, x14
        smlal v31.2d, v18.2s, v17.2s
        mul x14, x7, x16
        add x9, x9, x14
        smlal v31.2d, v13.2s, v27.2s
        smulh x14, x25, x16
        smlal v31.2d, v20.2s, v26.2s
        add x24, x24, x14
        mul x14, x21, x10
        smlal v31.2d, v29.2s, v1.2s
        add x9, x9, x14
        smulh x14, x11, x10
        ldr q11, [x28, #224]
        smlal v31.2d, v11.2s, v15.2s
        add x24, x24, x14
        add v15.2d, v16.2d, v23.2d
        mul x14, x4, x19
        add x9, x9, x14
        smlal v15.2d, v19.2s, v5.2s
        smulh x14, x26, x19
        add x24, x24, x14
        smlal v15.2d, v28.2s, v9.2s
        mul x14, x3, x6
        smlal v15.2d, v18.2s, v22.2s
        add x9, x9, x14
        smulh x14, x0, x6
        smlal v15.2d, v13.2s, v17.2s
        add x24, x24, x14
        sub x14, x9, x24, lsl #52
        smlal v15.2d, v20.2s, v27.2s
        add x9, x14, x12, lsl #4
        smlal v15.2d, v29.2s, v26.2s
        mul x14, x1, x23
        smulh x12, x13, x23
        smlal v15.2d, v11.2s, v1.2s
        str x9, [x28, #200]
        mul x9, x15, x20
        add v16.2d, v6.2d, v2.2d
        add x14, x14, x9
        smulh x9, x8, x20
        smlal v16.2d, v28.2s, v5.2s
        add x12, x12, x9
        mul x9, x7, x2
        smlal v16.2d, v18.2s, v9.2s
        add x14, x14, x9
        smlal v16.2d, v13.2s, v22.2s
        smulh x9, x25, x2
        add x12, x12, x9
        smlal v16.2d, v20.2s, v17.2s
        mul x9, x21, x16
        add x14, x14, x9
        smlal v16.2d, v29.2s, v27.2s
        smulh x9, x11, x16
        smlal v16.2d, v11.2s, v26.2s
        add x12, x12, x9
        mul x9, x4, x10
        add v19.2d, v24.2d, v0.2d
        add x14, x14, x9
        smulh x9, x26, x10
        smlal v19.2d, v18.2s, v5.2s
        add x12, x12, x9
        smlal v19.2d, v13.2s, v9.2s
        mul x9, x3, x19
        add x14, x14, x9
        smlal v19.2d, v20.2s, v22.2s
        smulh x9, x0, x19
        smlal v19.2d, v29.2s, v17.2s
        add x12, x12, x9
        mul x9, x29, x6
        smlal v19.2d, v11.2s, v27.2s
        add x14, x14, x9
        smulh x9, x22, x6
        add v1.2d, v30.2d, v3.2d
        add x12, x12, x9
        smlal v1.2d, v13.2s, v5.2s
        sub x9, x14, x12, lsl #52
        add x14, x9, x24, lsl #4
        smlal v1.2d, v20.2s, v9.2s
        mul x9, x1, x17
        smulh x24, x13, x17
        smlal v1.2d, v29.2s, v22.2s
        mul x1, x15, x23
        smlal v1.2d, v11.2s, v17.2s
        add x13, x9, x1
        smulh x9, x8, x23
        add v6.2d, v10.2d, v8.2d
        add x1, x24, x9
        mul x24, x7, x20
        smlal v6.2d, v20.2s, v5.2s
        add x9, x13, x24
        smlal v6.2d, v29.2s, v9.2s
        smulh x13, x25, x20
        add x24, x1, x13
        smlal v6.2d, v11.2s, v22.2s
        mul x1, x21, x2
        add v28.2d, v14.2d, v7.2d
        add x13, x9, x1
        smulh x9, x11, x2
        smlal v28.2d, v29.2s, v5.2s
        add x1, x24, x9
        mul x24, x4, x16
        smlal v28.2d, v11.2s, v9.2s
        add x9, x13, x24
        add v26.2d, v25.2d, v12.2d
        smulh x13, x26, x16
        add x24, x1, x13
        smlal v26.2d, v11.2s, v5.2s
        mul x1, x3, x10
        add x13, x9, x1
        shl v24.2d, v21.2d, #40
        smulh x9, x0, x10
        ldr q18, [x28, #608]
        usra v18.2d, v24.2d, #16
        add x1, x24, x9
        mul x24, x29, x19
        ldr q27, [x28, #576]
        shl v30.2d, v27.2d, #40
        add x9, x13, x24
        smulh x13, x22, x19
        ldr q13, [x28, #560]
        usra v13.2d, v30.2d, #16
        add x24, x1, x13
        ssra v13.2d, v21.2d, #24
        mul x1, x5, x6
        add x13, x9, x1
        ldr q17, [x28, #320]
        shl v10.2d, v17.2d, #40
        ldr x9, [x28, #160]
        smulh x1, x9, x6
        ldr q20, [x28, #400]
        usra v20.2d, v10.2d, #16
        add x6, x24, x1
        sub x24, x13, x6, lsl #52
        ssra v20.2d, v27.2d, #24
        add x1, x24, x12, lsl #4
        mul x13, x15, x17
        shl v22.2d, v4.2d, #40
        smulh x24, x8, x17
        ldr q14, [x28, #336]
        usra v14.2d, v22.2d, #16
        mul x12, x7, x23
        add x15, x13, x12
        ssra v14.2d, v17.2d, #24
        smulh x8, x25, x23
        add x13, x24, x8
        ldr q29, [x28, #528]
        shl v9.2d, v29.2d, #40
        mul x12, x21, x20
        ldr q25, [x28, #512]
        usra v25.2d, v9.2d, #16
        add x24, x15, x12
        smulh x8, x11, x20
        ssra v25.2d, v4.2d, #24
        add x15, x13, x8
        ldr q11, [x28, #480]
        shl v5.2d, v11.2d, #40
        mul x12, x4, x2
        add x13, x24, x12
        ldr q24, [x28, #464]
        usra v24.2d, v5.2d, #16
        smulh x8, x26, x2
        add x24, x15, x8
        ssra v24.2d, v29.2d, #24
        mul x12, x3, x16
        ldr q30, [x28, #544]
        shl v21.2d, v30.2d, #40
        add x15, x13, x12
        smulh x8, x0, x16
        ldr q10, [x28, #496]
        usra v10.2d, v21.2d, #16
        add x13, x24, x8
        mul x12, x29, x10
        ssra v10.2d, v11.2d, #24
        add x24, x15, x12
        shl v27.2d, v31.2d, #40
        smulh x8, x22, x10
        add x15, x13, x8
        ldr q22, [x28, #592]
        usra v22.2d, v27.2d, #16
        mul x12, x5, x19
        add x13, x24, x12
        ssra v22.2d, v30.2d, #24
        smulh x8, x9, x19
        shl v17.2d, v16.2d, #40
        add x24, x15, x8
        sub x12, x13, x24, lsl #52
        usra v15.2d, v17.2d, #16
        add x19, x12, x6, lsl #4
        ssra v15.2d, v31.2d, #24
        mul x15, x7, x17
        smulh x8, x25, x17
        shl v9.2d, v1.2d, #40
        mul x13, x21, x23
        add x12, x15, x13
        usra v19.2d, v9.2d, #16
        smulh x6, x11, x23
        ssra v19.2d, v16.2d, #24
        add x7, x8, x6
        mul x25, x4, x20
        shl v4.2d, v28.2d, #40
        add x15, x12, x25
        smulh x13, x26, x20
        usra v6.2d, v4.2d, #16
        add x8, x7, x13
        ssra v6.2d, v1.2d, #24
        mul x6, x3, x2
        add x12, x15, x6
        ldr q5, [x28, #624]
        shl v29.2d, v5.2d, #40
        smulh x25, x0, x2
        add x7, x8, x25
        usra v26.2d, v29.2d, #16
        mul x13, x29, x16
        ssra v26.2d, v28.2d, #24
        add x15, x12, x13
        smulh x6, x22, x16
        shl v21.2d, v2.2d, #40
        add x8, x7, x6
        usra v23.2d, v21.2d, #16
        mul x25, x5, x10
        add x12, x15, x25
        ssra v23.2d, v5.2d, #24
        smulh x13, x9, x10
        add x7, x8, x13
        shl v11.2d, v3.2d, #40
        sub x6, x12, x7, lsl #52
        usra v0.2d, v11.2d, #16
        add x15, x6, x24, lsl #4
        mul x25, x21, x17
        ssra v0.2d, v2.2d, #24
        smulh x10, x11, x17
        mul x8, x4, x23
        shl v27.2d, v7.2d, #40
        add x13, x25, x8
        usra v8.2d, v27.2d, #16
        smulh x12, x26, x23
        add x6, x10, x12
        ssra v8.2d, v3.2d, #24
        mul x24, x3, x20
        add x21, x13, x24
        ssra v12.2d, v7.2d, #24
        smulh x11, x0, x20
        movi v30.2d, #0xffffffffffffffff
        add x25, x6, x11
        mul x8, x29, x2
        ushr v17.2d, v30.2d, #16
        add x10, x21, x8
        add v31.2d, v15.2d, v8.2d
        smulh x12, x22, x2
        add x13, x25, x12
        shl v9.2d, v8.2d, #48
        mul x24, x5, x16
        add x6, x10, x24
        usra v31.2d, v9.2d, #16
        smulh x11, x9, x16
        ssra v19.2d, v8.2d, #16
        add x21, x13, x11
        sub x8, x6, x21, lsl #52
        add v16.2d, v19.2d, v12.2d
        add x25, x8, x7, lsl #4
        mul x12, x4, x17
        shl v4.2d, v12.2d, #48
        smulh x10, x26, x17
        usra v16.2d, v4.2d, #16
        mul x24, x3, x23
        add x16, x12, x24
        ssra v6.2d, v12.2d, #16
        smulh x13, x0, x23
        add x11, x10, x13
        add v1.2d, v22.2d, v12.2d
        mul x6, x29, x20
        add v29.2d, v1.2d, v0.2d
        add x8, x16, x6
        smulh x7, x22, x20
        sub v28.2d, v0.2d, v12.2d
        add x4, x11, x7
        ssra v28.2d, v29.2d, #32
        mul x26, x5, x2
        add x12, x8, x26
        sshr v21.2d, v28.2d, #16
        smulh x24, x9, x2
        add x10, x4, x24
        add v5.2d, v18.2d, v31.2d
        sub x13, x12, x10, lsl #52
        add v11.2d, v5.2d, v21.2d
        add x16, x13, x21, lsl #4
        mul x6, x3, x17
        sshr v2.2d, v11.2d, #32
        smulh x11, x0, x17
        mul x7, x29, x23
        add v27.2d, v31.2d, v21.2d
        add x8, x6, x7
        sub v3.2d, v2.2d, v27.2d
        smulh x26, x22, x23
        add x2, x11, x26
        add v7.2d, v13.2d, v16.2d
        mul x4, x5, x20
        sshr v30.2d, v7.2d, #32
        add x24, x8, x4
        smulh x12, x9, x20
        sub v15.2d, v30.2d, v16.2d
        add x13, x2, x12
        sub x21, x24, x13, lsl #52
        add v9.2d, v20.2d, v6.2d
        add x3, x21, x10, lsl #4
        add v19.2d, v9.2d, v31.2d
        mul x0, x29, x17
        smulh x6, x22, x17
        add v4.2d, v19.2d, v21.2d
        mul x7, x5, x23
        add x11, x0, x7
        sub v22.2d, v31.2d, v6.2d
        smulh x26, x9, x23
        add v1.2d, v22.2d, v21.2d
        add x8, x6, x26
        sub x4, x11, x8, lsl #52
        ssra v1.2d, v4.2d, #32
        add x20, x4, x13, lsl #4
        mul x2, x5, x17
        add v12.2d, v14.2d, v26.2d
        smulh x12, x9, x17
        add v18.2d, v12.2d, v16.2d
        sub x24, x2, x12, lsl #52
        add x21, x24, x8, lsl #4
        sub v5.2d, v16.2d, v26.2d
        lsl x10, x12, #4
        ssra v5.2d, v18.2d, #32
        ubfiz x29, x21, #32, #16
        add x22, x19, x21
        add v2.2d, v25.2d, v23.2d
        add x0, x22, x29
        add x7, x15, x21, asr #16
        add v27.2d, v2.2d, v6.2d
        ubfiz x23, x10, #32, #16
        sub v13.2d, v6.2d, v23.2d
        add x6, x7, x10
        add x26, x6, x23
        ssra v13.2d, v27.2d, #32
        add x11, x25, x10, asr #16
        add x4, x1, x10
        add v30.2d, v24.2d, v0.2d
        add x13, x4, x20
        add v20.2d, v30.2d, v26.2d
        sub x5, x20, x10
        add x9, x5, x13, asr #32
        sub v9.2d, v26.2d, v0.2d
        ldr x17, [x28, #152]
        add x2, x17, x0
        add x24, x2, x9, asr #16
        ssra v9.2d, v20.2d, #32
        neg x8, x0
        add v19.2d, v10.2d, v8.2d
        sub x12, x8, x9, asr #16
        add x19, x12, x24, asr #32
        add v31.2d, v19.2d, v23.2d
        ldr x22, [x28, #168]
        add x29, x22, x26
        sub v22.2d, v23.2d, v8.2d
        neg x15, x26
        add x7, x15, x29, asr #32
        ssra v22.2d, v31.2d, #32
        ldr x6, [x28, #176]
        add x23, x6, x11
        add x25, x23, x0
        sli v11.2d, v3.2d, #32
        add x1, x25, x9, asr #16
        and v21.16b, v11.16b, v17.16b
        sub x4, x0, x11
        add x10, x4, x9, asr #16
        sli v7.2d, v15.2d, #32
        add x5, x10, x1, asr #32
        ldr x17, [x28, #184]
        add x2, x17, x16
        and v14.16b, v7.16b, v17.16b
        add x8, x2, x26
        ssra v14.2d, v3.2d, #16
        sub x12, x26, x16
        add x22, x12, x8, asr #32
        sli v4.2d, v1.2d, #32
        ldr x15, [x28, #192]
        add x6, x15, x3
        add x23, x6, x11
        and v12.16b, v4.16b, v17.16b
        sub x25, x11, x3
        ssra v12.2d, v15.2d, #16
        add x0, x25, x23, asr #32
        ldr x4, [x28, #200]
        add x10, x4, x20
        sli v18.2d, v5.2d, #32
        add x17, x10, x16
        and v16.16b, v18.16b, v17.16b
        sub x2, x16, x20
        add x26, x2, x17, asr #32
        ssra v16.2d, v1.2d, #16
        add x12, x14, x21
        add x15, x12, x3
        sli v27.2d, v13.2d, #32
        sub x6, x3, x21
        and v25.16b, v27.16b, v17.16b
        add x11, x6, x15, asr #32
        and x25, x24, #0xffffffff
        ssra v25.2d, v5.2d, #16
        bfi x25, x19, #32, #16
        and x4, x29, #0xffffffff
        sli v20.2d, v9.2d, #32
        bfi x4, x7, #32, #16
        and v2.16b, v20.16b, v17.16b
        add x10, x4, x19, asr #16
        and x16, x1, #0xffffffff
        ssra v2.2d, v13.2d, #16
        bfi x16, x5, #32, #16
        add x20, x16, x7, asr #16
        sli v31.2d, v22.2d, #32
        and x2, x8, #0xffffffff
        and v6.16b, v31.16b, v17.16b
        bfi x2, x22, #32, #16
        add x14, x2, x5, asr #16
        ssra v6.2d, v9.2d, #16
        and x12, x23, #0xffffffff
        sli v29.2d, v28.2d, #32
        bfi x12, x0, #32, #16
        add x3, x12, x22, asr #16
        and v24.16b, v29.16b, v17.16b
        and x21, x17, #0xffffffff
        bfi x21, x26, #32, #16
        ssra v24.2d, v22.2d, #16
        add x6, x21, x0, asr #16
        ldr x24, [x28, #64]
        and x29, x15, #0xffffffff
        bfi x29, x11, #32, #16
        ldr x4, [x28, #72]
        add x19, x29, x26, asr #16
        and x1, x13, #0xffffffff
        trn1 v30.2d, v21.2d, v14.2d
        bfi x1, x9, #32, #16
        trn1 v26.2d, v12.2d, v16.2d
        add x16, x1, x11, asr #16
        ldr x7, [x28, #88]
        trn2 v0.2d, v21.2d, v14.2d
        stp x25, x10, [x7, #0]
        stp x20, x14, [x7, #16]
        trn2 v10.2d, v12.2d, v16.2d
        stp x3, x6, [x7, #32]
        stp q30, q26, [x24, #0]
        stp x19, x16, [x7, #48]
        stp q0, q10, [x4, #0]
        trn1 v19.2d, v25.2d, v2.2d
        trn1 v23.2d, v6.2d, v24.2d
        trn2 v8.2d, v25.2d, v2.2d
        trn2 v11.2d, v6.2d, v24.2d
        stp q19, q23, [x24, #32]
        stp q8, q11, [x4, #32]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp384_jscalarmul_alt_k4)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
