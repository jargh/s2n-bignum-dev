// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Jacobian form scalar multiplication for P-521
// Input scalar[9], point[27]; output res[27]
//
// extern void p521_jscalarmul_alt
//   (uint64_t res[static 27],
//    const uint64_t scalar[static 9],
//    const uint64_t point[static 27]);
//
// This function is a variant of its affine point version p521_scalarmul.
// Here, input and output points are assumed to be in Jacobian form with
// a triple (x,y,z) representing the affine point (x/z^2,y/z^3) when
// z is nonzero or the point at infinity (group identity) if z = 0.
//
// Given scalar = n and point = P, assumed to be on the NIST elliptic
// curve P-521, returns a representation of n * P. If the result is the
// point at infinity (either because the input point was or because the
// scalar was a multiple of n_521) then the output is guaranteed to
// represent the point at infinity, i.e. to have its z coordinate zero.
//
// The scalar is reduced mod n_521 to k, and K = k if k is odd, else
// K = n_521 - k (the result is then negated at the end), so that K is odd
// and 1 <= K <= n_521. With E = K DIV 2 + 2^521 = sum_{w < 87} e_w * 2^(6w)
// (0 <= e_w < 64), K = sum_w d_w * 2^(6w) with the odd digits
// d_w = 2 * e_w - 63, so |d_w| < 64 and d_86 > 0. A table of the odd
// multiples P, 3 * P, ..., 63 * P is computed by a co-Z doubling and 31
// co-Z additions and then scaled to a common denominator F, so that its
// entries are affine points on the curve isomorphic to P-521 by the
// scaling (x,y) |-> (F^2 * x,F^3 * y). The result is computed as
// R := d_86 * P and then, for w = 85 down to 0, R := 64 * R + d_w * P
// (six doublings and a mixed addition of the table entry for |d_w|,
// negated if d_w < 0); then R is mapped back by the inverse scaling. The
// table entries are selected by reading the whole table and then
// conditionally negated, so the timing and the memory access pattern do
// not depend on the scalar. No addition is exceptional except the last
// when K = n_521, which gives z = 0 as it should; if the input point has
// z = 0 then F = 0, and the result has z = 0 too.
//
// The accumulator R is kept as (X,N,Z) with x = X / Z^2, y = N / (2 * Z^3)
// and three more values U, V and F' with U * V - F' + N^2 = (3 * x^2 + a) *
// Z^4, so that a doubling takes 7 field multiplications and a mixed
// addition 13; each of them also negates the point, which is accounted for
// in the negations of the table entries and of the result.
//
// The field arithmetic is in radix 2^58: an element is nine limbs, each
// times 8, held in the 64-bit lanes of five 128-bit vectors (the "R-form";
// limbs i and i + 5 share a vector). A product uses the 9 limb products
// x_i * y_i and the 36 products of limb differences (x_i - x_j) *
// (y_i - y_j), computed in the integer unit, and sums, carries and
// reduces them in the SIMD unit. Each call of the local subroutine
// "kp_leaf_rr" (or "kp_leaf_ss" for a square) does the integer part of one
// product and the SIMD part of the previous one, so that the two units
// work in parallel; the main body is a chain of such calls and of linear
// combinations ("kp_lin_uv", "kp_linA", "kp_linB" and "kp_vlin_*").
//
// Standard ARM ABI: X0 = res, X1 = scalar, X2 = point
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p521_jscalarmul_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p521_jscalarmul_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p521_jscalarmul_alt)

        .text
        .balign 4

// The entry point branches to the main body, which is placed after the
// local subroutines since that code layout is faster.

S2N_BN_SYMBOL(p521_jscalarmul_alt):
        CFI_START
        b       Lp521_jscalarmul_alt_main
        .cfi_endproc
        .balign 64

// ----------------------------------------------------------------------------
// Local subroutines kp_leaf_rr and kp_leaf_ss: the integer part of one
// field multiplication X0 * X1 (kp_leaf_rr) or square X1^2 (kp_leaf_ss)
// of R-forms, with its words to the room around X2, and the SIMD part
// of the previous one (its words in the room around X2 XOR 1024),
// adding the R-form in V0-V4 and writing the result R-form to X4.
// X2 is switched to the other room on return. When the Z flag is
// set, a tail also writes a linear combination of the result P
// (carried): 2 * P + [X27] to X4 + 80 for kp_leaf_rr, and P plus
// the R-form at a fixed stack offset (v of the doubling) to X27
// for kp_leaf_ss. The callers set the flag by tst xzr, xzr and
// clear it by cmp sp, #1 (SP is a multiple of 2048 there, so it
// is not 1).
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_alt_kp_leaf_rr)

        .balign 64
Lp521_jscalarmul_alt_kp_leaf_rr:
        CFI_START
        eor     x3, x2, #1024
        ldp     x5, x6, [x1]
        ldp     q5, q6, [x3, #-368]
        ldp     x7, x8, [x1, #16]
        ldp     x9, x10, [x1, #32]
        ldp     q7, q8, [x3, #-336]
        ldp     x11, x12, [x1, #48]
        ldr     x1, [x1, #64]
        ldp     q9, q10, [x3, #-304]
        ldp     x13, x14, [x0]
        ldp     x15, x16, [x0, #16]
        ldp     q11, q12, [x3, #-272]
        ldp     x17, x19, [x0, #32]
        ldur    q13, [x3, #-240]
        ldp     x20, x21, [x0, #48]
        ldr     x0, [x0, #64]
        ushr    v5.2d, v5.2d, #6
        mul     x22, x13, x5
        umulh   x23, x13, x5
        add     v5.2d, v5.2d, v6.2d
        mul     x24, x14, x6
        umulh   x25, x14, x6
        ushr    v7.2d, v7.2d, #6
        stp     x22, x24, [x2, #-368]
        stp     x23, x25, [x2, #-352]
        add     v7.2d, v7.2d, v8.2d
        mul     x22, x15, x7
        umulh   x23, x15, x7
        ushr    v9.2d, v9.2d, #6
        mul     x24, x16, x8
        umulh   x25, x16, x8
        add     v9.2d, v9.2d, v10.2d
        stp     x22, x24, [x2, #-336]
        ushr    v11.2d, v11.2d, #6
        stp     x23, x25, [x2, #-320]
        mul     x22, x17, x9
        add     v11.2d, v11.2d, v12.2d
        umulh   x23, x17, x9
        mul     x24, x19, x10
        ushl    v14.2d, v13.2d, v23.2d
        umulh   x25, x19, x10
        stp     x22, x24, [x2, #-304]
        addp    v14.2d, v14.2d, v25.2d
        stp     x23, x25, [x2, #-288]
        mul     x22, x20, x11
        zip2    v13.2d, v13.2d, v25.2d
        umulh   x23, x20, x11
        mul     x24, x21, x12
        add     v11.2d, v11.2d, v14.2d
        umulh   x25, x21, x12
        stp     x22, x24, [x2, #-272]
        add     v15.2d, v9.2d, v11.2d
        stp     x23, x25, [x2, #-256]
        add     v7.2d, v7.2d, v9.2d
        mul     x22, x0, x1
        umulh   x23, x0, x1
        add     v7.2d, v7.2d, v11.2d
        stp     x22, x23, [x2, #-240]
        sub     x22, x14, x0
        add     v5.2d, v5.2d, v7.2d
        sub     x23, x6, x1
        lsl     x23, x23, #1
        addp    v9.2d, v5.2d, v5.2d
        mul     x24, x22, x23
        smulh   x22, x22, x23
        ext     v5.16b, v5.16b, v25.16b, #8
        sub     x23, x17, x20
        sub     x25, x9, x11
        add     v5.2d, v9.2d, v5.2d
        mul     x26, x23, x25
        smulh   x23, x23, x25
        add     v5.2d, v5.2d, v27.2d
        stp     x24, x26, [x2, #-224]
        stp     x22, x23, [x2, #-208]
        add     v7.2d, v5.2d, v7.2d
        sub     x22, x15, x21
        add     v6.2d, v7.2d, v6.2d
        sub     x23, x7, x12
        lsl     x23, x23, #1
        add     v7.2d, v5.2d, v15.2d
        mul     x24, x22, x23
        smulh   x22, x22, x23
        add     v7.2d, v7.2d, v8.2d
        sub     x23, x15, x0
        sub     x25, x7, x1
        add     v8.2d, v5.2d, v11.2d
        mul     x26, x23, x25
        smulh   x23, x23, x25
        add     v8.2d, v8.2d, v10.2d
        stp     x24, x26, [x2, #-192]
        stp     x22, x23, [x2, #-176]
        add     v9.2d, v5.2d, v14.2d
        sub     x22, x16, x20
        sub     x23, x8, x11
        add     v9.2d, v9.2d, v12.2d
        lsl     x23, x23, #1
        add     v9.2d, v9.2d, v26.2d
        mul     x24, x22, x23
        smulh   x22, x22, x23
        zip1    v5.2d, v5.2d, v25.2d
        sub     x23, x16, x21
        sub     x25, x8, x12
        add     v5.2d, v5.2d, v13.2d
        lsl     x25, x25, #1
        mul     x26, x23, x25
        ssra    v6.2d, v0.2d, #3
        smulh   x23, x23, x25
        stp     x24, x26, [x2, #-160]
        ssra    v7.2d, v1.2d, #3
        stp     x22, x23, [x2, #-144]
        sub     x22, x17, x19
        ssra    v8.2d, v2.2d, #3
        sub     x23, x9, x10
        lsl     x23, x23, #1
        ssra    v9.2d, v3.2d, #3
        mul     x24, x22, x23
        ssra    v5.2d, v4.2d, #3
        smulh   x22, x22, x23
        sub     x23, x13, x14
        ldp     q10, q11, [x3, #288]
        sub     x25, x5, x6
        mul     x26, x23, x25
        ldp     q12, q13, [x3, #320]
        smulh   x23, x23, x25
        stp     x24, x26, [x2, #-128]
        ushr    v10.2d, v10.2d, #6
        stp     x22, x23, [x2, #-112]
        sub     x22, x13, x15
        usra    v10.2d, v12.2d, #6
        sub     x23, x5, x7
        mul     x24, x22, x23
        add     v11.2d, v11.2d, v13.2d
        smulh   x22, x22, x23
        sub     x23, x19, x21
        addp    v10.2d, v10.2d, v11.2d
        sub     x25, x10, x12
        lsl     x25, x25, #1
        ldp     q11, q12, [x3, #-224]
        mul     x26, x23, x25
        ushr    v11.2d, v11.2d, #6
        smulh   x23, x23, x25
        stp     x24, x26, [x2, #-96]
        ldp     q13, q14, [x3, #-192]
        stp     x22, x23, [x2, #-80]
        sub     x22, x16, x0
        usra    v11.2d, v13.2d, #6
        sub     x23, x8, x1
        lsl     x23, x23, #1
        sub     v6.2d, v6.2d, v11.2d
        mul     x24, x22, x23
        smulh   x22, x22, x23
        ldp     q11, q13, [x3, #-160]
        sub     x23, x17, x0
        sub     x25, x9, x1
        ushr    v11.2d, v11.2d, #6
        mul     x26, x23, x25
        smulh   x23, x23, x25
        ldp     q15, q16, [x3, #-128]
        stp     x24, x26, [x2, #-64]
        usra    v11.2d, v15.2d, #6
        stp     x22, x23, [x2, #-48]
        sub     x22, x17, x21
        sub     v6.2d, v6.2d, v11.2d
        sub     x23, x9, x12
        lsl     x23, x23, #1
        ldp     q11, q15, [x3, #-96]
        mul     x24, x22, x23
        smulh   x22, x22, x23
        usra    v12.2d, v11.2d, #6
        sub     x23, x13, x16
        sub     x25, x5, x8
        ldp     q11, q17, [x3, #-64]
        mul     x26, x23, x25
        smulh   x23, x23, x25
        usra    v14.2d, v11.2d, #6
        stp     x24, x26, [x2, #-32]
        stp     x22, x23, [x2, #-16]
        add     v11.2d, v12.2d, v14.2d
        sub     x22, x19, x20
        sub     x23, x10, x11
        sub     v7.2d, v7.2d, v11.2d
        lsl     x23, x23, #1
        ldp     q11, q12, [x3, #-32]
        mul     x24, x22, x23
        smulh   x22, x22, x23
        usra    v13.2d, v11.2d, #6
        sub     x23, x14, x15
        sub     x25, x6, x7
        ldp     q11, q14, [x3, #0]
        mul     x26, x23, x25
        smulh   x23, x23, x25
        usra    v16.2d, v11.2d, #6
        stp     x24, x26, [x2]
        stp     x22, x23, [x2, #16]
        add     v11.2d, v13.2d, v16.2d
        sub     x22, x14, x16
        sub     x23, x6, x8
        sub     v7.2d, v7.2d, v11.2d
        lsl     x23, x23, #1
        mul     x24, x22, x23
        ldp     q11, q13, [x3, #32]
        smulh   x22, x22, x23
        usra    v15.2d, v11.2d, #6
        sub     x23, x20, x0
        sub     x25, x11, x1
        ldp     q11, q16, [x3, #64]
        mul     x26, x23, x25
        smulh   x23, x23, x25
        usra    v17.2d, v11.2d, #6
        stp     x24, x26, [x2, #32]
        stp     x22, x23, [x2, #48]
        add     v11.2d, v15.2d, v17.2d
        sub     x22, x13, x17
        sub     x23, x5, x9
        sub     v8.2d, v8.2d, v11.2d
        mul     x24, x22, x23
        smulh   x22, x22, x23
        ldp     q11, q15, [x3, #96]
        sub     x23, x13, x19
        sub     x25, x5, x10
        usra    v12.2d, v11.2d, #6
        mul     x26, x23, x25
        ldp     q11, q17, [x3, #128]
        smulh   x23, x23, x25
        stp     x24, x26, [x2, #64]
        usra    v14.2d, v11.2d, #6
        stp     x22, x23, [x2, #80]
        sub     x22, x19, x0
        add     v11.2d, v12.2d, v14.2d
        sub     x23, x10, x1
        lsl     x23, x23, #1
        sub     v8.2d, v8.2d, v11.2d
        mul     x24, x22, x23
        smulh   x22, x22, x23
        ldp     q11, q12, [x3, #160]
        sub     x23, x14, x17
        sub     x25, x6, x9
        usra    v13.2d, v11.2d, #6
        mul     x26, x23, x25
        smulh   x23, x23, x25
        ldp     q11, q14, [x3, #192]
        stp     x24, x26, [x2, #96]
        stp     x22, x23, [x2, #112]
        usra    v16.2d, v11.2d, #6
        sub     x22, x20, x21
        add     v11.2d, v12.2d, v14.2d
        sub     x23, x11, x12
        lsl     x23, x23, #1
        add     v12.2d, v13.2d, v16.2d
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     v9.2d, v9.2d, v12.2d
        sub     x23, x15, x16
        sub     x25, x7, x8
        ldp     q12, q13, [x3, #224]
        mul     x26, x23, x25
        smulh   x23, x23, x25
        usra    v15.2d, v12.2d, #6
        stp     x24, x26, [x2, #128]
        stp     x22, x23, [x2, #144]
        add     v11.2d, v11.2d, v13.2d
        sub     x22, x13, x20
        sub     x23, x5, x11
        ldp     q12, q13, [x3, #256]
        mul     x24, x22, x23
        usra    v17.2d, v12.2d, #6
        smulh   x22, x22, x23
        sub     x23, x13, x21
        add     v11.2d, v11.2d, v13.2d
        sub     x25, x5, x12
        mul     x26, x23, x25
        add     v12.2d, v15.2d, v17.2d
        smulh   x23, x23, x25
        stp     x24, x26, [x2, #160]
        sub     v9.2d, v9.2d, v12.2d
        stp     x22, x23, [x2, #176]
        sub     x22, x21, x0
        zip2    v12.2d, v11.2d, v10.2d
        sub     x23, x12, x1
        lsl     x23, x23, #1
        ushl    v12.2d, v12.2d, v24.2d
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     v6.2d, v6.2d, v12.2d
        sub     x23, x14, x20
        add     v10.2d, v11.2d, v10.2d
        sub     x25, x6, x11
        mul     x26, x23, x25
        sub     v5.2d, v5.2d, v10.2d
        smulh   x23, x23, x25
        stp     x24, x26, [x2, #192]
        and     v10.16b, v6.16b, v31.16b
        stp     x22, x23, [x2, #208]
        sub     x22, x14, x19
        and     v11.16b, v7.16b, v31.16b
        sub     x23, x6, x10
        lsl     x23, x23, #1
        and     v12.16b, v8.16b, v31.16b
        mul     x24, x22, x23
        smulh   x22, x22, x23
        and     v13.16b, v9.16b, v30.16b
        sub     x23, x15, x19
        sub     x25, x7, x10
        and     v14.16b, v5.16b, v29.16b
        mul     x26, x23, x25
        smulh   x23, x23, x25
        ushr    v6.2d, v6.2d, #58
        stp     x24, x26, [x2, #224]
        ushr    v7.2d, v7.2d, #58
        stp     x22, x23, [x2, #240]
        sub     x22, x15, x17
        ushr    v8.2d, v8.2d, #58
        sub     x23, x7, x9
        mul     x24, x22, x23
        ushl    v9.2d, v9.2d, v28.2d
        smulh   x22, x22, x23
        sub     x17, x16, x17
        ushr    v5.2d, v5.2d, #58
        sub     x9, x8, x9
        mul     x23, x17, x9
        ext     v5.16b, v9.16b, v5.16b, #8
        smulh   x9, x17, x9
        stp     x24, x23, [x2, #256]
        add     v5.2d, v10.2d, v5.2d
        stp     x22, x9, [x2, #272]
        sub     x0, x13, x0
        add     v6.2d, v11.2d, v6.2d
        sub     x1, x5, x1
        add     v7.2d, v12.2d, v7.2d
        mul     x5, x0, x1
        smulh   x0, x0, x1
        add     v8.2d, v13.2d, v8.2d
        sub     x1, x14, x21
        sub     x6, x6, x12
        add     v9.2d, v14.2d, v9.2d
        lsl     x6, x6, #1
        mul     x9, x1, x6
        shl     v5.2d, v5.2d, #3
        smulh   x1, x1, x6
        stp     x5, x9, [x2, #288]
        shl     v6.2d, v6.2d, #3
        stp     x0, x1, [x2, #304]
        sub     x0, x16, x19
        shl     v7.2d, v7.2d, #3
        sub     x1, x8, x10
        lsl     x1, x1, #1
        shl     v8.2d, v8.2d, #3
        mul     x5, x0, x1
        shl     v9.2d, v9.2d, #3
        smulh   x0, x0, x1
        sub     x1, x15, x20
        stp     q5, q6, [x4, #0]
        sub     x6, x7, x11
        mul     x7, x1, x6
        stp     q7, q8, [x4, #32]
        smulh   x1, x1, x6
        stp     x5, x7, [x2, #320]
        str     q9, [x4, #64]
        stp     x0, x1, [x2, #336]
        b.ne    Lp521_jscalarmul_alt_kp_n1_1
        ldp     q10, q11, [x27, #0]
        ldp     q12, q13, [x27, #32]
        ldr     q14, [x27, #64]
        shl     v5.2d, v5.2d, #1
        add     v5.2d, v5.2d, v10.2d
        shl     v6.2d, v6.2d, #1
        add     v6.2d, v6.2d, v11.2d
        shl     v7.2d, v7.2d, #1
        add     v7.2d, v7.2d, v12.2d
        shl     v8.2d, v8.2d, #1
        add     v8.2d, v8.2d, v13.2d
        shl     v9.2d, v9.2d, #1
        add     v9.2d, v9.2d, v14.2d
        shl     v10.2d, v31.2d, #3
        shl     v11.2d, v30.2d, #3
        and     v12.16b, v5.16b, v10.16b
        and     v13.16b, v6.16b, v10.16b
        and     v14.16b, v7.16b, v10.16b
        and     v11.16b, v8.16b, v11.16b
        and     v10.16b, v9.16b, v10.16b
        sub     v5.2d, v5.2d, v12.2d
        sub     v6.2d, v6.2d, v13.2d
        sub     v7.2d, v7.2d, v14.2d
        sub     v8.2d, v8.2d, v11.2d
        sub     v9.2d, v9.2d, v10.2d
        usra    v13.2d, v5.2d, #58
        usra    v14.2d, v6.2d, #58
        usra    v11.2d, v7.2d, #58
        ushl    v5.2d, v8.2d, v28.2d
        ushr    v6.2d, v9.2d, #58
        add     v7.2d, v10.2d, v5.2d
        ext     v5.16b, v5.16b, v6.16b, #8
        add     v5.2d, v12.2d, v5.2d
        stp     q5, q13, [x4, #80]
        stp     q14, q11, [x4, #112]
        str     q7, [x4, #144]
Lp521_jscalarmul_alt_kp_n1_1:
        eor     x2, x2, #1024
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_alt_kp_leaf_rr)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_alt_kp_leaf_ss)

        .balign 64
Lp521_jscalarmul_alt_kp_leaf_ss:
        CFI_START
        eor     x3, x2, #1024
        ldp     q5, q6, [x3, #-368]
        ldp     q7, q8, [x3, #-336]
        ldp     q9, q10, [x3, #-304]
        ldp     q11, q12, [x3, #-272]
        ldur    q13, [x3, #-240]
        ushr    v5.2d, v5.2d, #6
        add     v5.2d, v5.2d, v6.2d
        ushr    v7.2d, v7.2d, #6
        add     v7.2d, v7.2d, v8.2d
        ushr    v9.2d, v9.2d, #6
        add     v9.2d, v9.2d, v10.2d
        ushr    v11.2d, v11.2d, #6
        add     v11.2d, v11.2d, v12.2d
        ldp     x5, x6, [x1]
        ldp     x7, x8, [x1, #16]
        ushl    v14.2d, v13.2d, v23.2d
        ldp     x9, x10, [x1, #32]
        addp    v14.2d, v14.2d, v25.2d
        ldp     x11, x12, [x1, #48]
        ldr     x1, [x1, #64]
        zip2    v13.2d, v13.2d, v25.2d
        mul     x13, x5, x5
        add     v11.2d, v11.2d, v14.2d
        umulh   x14, x5, x5
        mul     x15, x6, x6
        add     v15.2d, v9.2d, v11.2d
        umulh   x16, x6, x6
        add     v7.2d, v7.2d, v9.2d
        stp     x13, x15, [x2, #-368]
        stp     x14, x16, [x2, #-352]
        add     v7.2d, v7.2d, v11.2d
        mul     x13, x7, x7
        add     v5.2d, v5.2d, v7.2d
        umulh   x14, x7, x7
        mul     x15, x8, x8
        addp    v9.2d, v5.2d, v5.2d
        umulh   x16, x8, x8
        ext     v5.16b, v5.16b, v25.16b, #8
        stp     x13, x15, [x2, #-336]
        stp     x14, x16, [x2, #-320]
        add     v5.2d, v9.2d, v5.2d
        mul     x13, x9, x9
        add     v5.2d, v5.2d, v27.2d
        umulh   x14, x9, x9
        mul     x15, x10, x10
        add     v7.2d, v5.2d, v7.2d
        umulh   x16, x10, x10
        stp     x13, x15, [x2, #-304]
        add     v6.2d, v7.2d, v6.2d
        stp     x14, x16, [x2, #-288]
        add     v7.2d, v5.2d, v15.2d
        mul     x13, x11, x11
        umulh   x14, x11, x11
        add     v7.2d, v7.2d, v8.2d
        mul     x15, x12, x12
        add     v8.2d, v5.2d, v11.2d
        umulh   x16, x12, x12
        stp     x13, x15, [x2, #-272]
        add     v8.2d, v8.2d, v10.2d
        stp     x14, x16, [x2, #-256]
        add     v9.2d, v5.2d, v14.2d
        mul     x13, x1, x1
        umulh   x14, x1, x1
        add     v9.2d, v9.2d, v12.2d
        stp     x13, x14, [x2, #-240]
        add     v9.2d, v9.2d, v26.2d
        sub     x13, x6, x1
        lsl     x14, x13, #1
        zip1    v5.2d, v5.2d, v25.2d
        mul     x15, x13, x14
        add     v5.2d, v5.2d, v13.2d
        smulh   x13, x13, x14
        sub     x14, x9, x11
        ssra    v6.2d, v0.2d, #3
        mul     x16, x14, x14
        ssra    v7.2d, v1.2d, #3
        smulh   x14, x14, x14
        stp     x15, x16, [x2, #-224]
        ssra    v8.2d, v2.2d, #3
        stp     x13, x14, [x2, #-208]
        ssra    v9.2d, v3.2d, #3
        sub     x13, x7, x12
        lsl     x14, x13, #1
        ssra    v5.2d, v4.2d, #3
        mul     x15, x13, x14
        smulh   x13, x13, x14
        ldp     q10, q11, [x3, #288]
        sub     x14, x7, x1
        ldp     q12, q13, [x3, #320]
        mul     x16, x14, x14
        smulh   x14, x14, x14
        ushr    v10.2d, v10.2d, #6
        stp     x15, x16, [x2, #-192]
        usra    v10.2d, v12.2d, #6
        stp     x13, x14, [x2, #-176]
        sub     x13, x8, x11
        add     v11.2d, v11.2d, v13.2d
        lsl     x14, x13, #1
        addp    v10.2d, v10.2d, v11.2d
        mul     x15, x13, x14
        smulh   x13, x13, x14
        ldp     q11, q12, [x3, #-224]
        sub     x14, x8, x12
        ushr    v11.2d, v11.2d, #6
        lsl     x16, x14, #1
        mul     x17, x14, x16
        ldp     q13, q14, [x3, #-192]
        smulh   x14, x14, x16
        usra    v11.2d, v13.2d, #6
        stp     x15, x17, [x2, #-160]
        stp     x13, x14, [x2, #-144]
        sub     v6.2d, v6.2d, v11.2d
        sub     x13, x9, x10
        ldp     q11, q13, [x3, #-160]
        lsl     x14, x13, #1
        mul     x15, x13, x14
        ushr    v11.2d, v11.2d, #6
        smulh   x13, x13, x14
        sub     x14, x5, x6
        ldp     q15, q16, [x3, #-128]
        mul     x16, x14, x14
        usra    v11.2d, v15.2d, #6
        smulh   x14, x14, x14
        stp     x15, x16, [x2, #-128]
        sub     v6.2d, v6.2d, v11.2d
        stp     x13, x14, [x2, #-112]
        ldp     q11, q15, [x3, #-96]
        sub     x13, x5, x7
        mul     x14, x13, x13
        usra    v12.2d, v11.2d, #6
        smulh   x13, x13, x13
        ldp     q11, q17, [x3, #-64]
        sub     x15, x10, x12
        lsl     x16, x15, #1
        usra    v14.2d, v11.2d, #6
        mul     x17, x15, x16
        add     v11.2d, v12.2d, v14.2d
        smulh   x15, x15, x16
        stp     x14, x17, [x2, #-96]
        sub     v7.2d, v7.2d, v11.2d
        stp     x13, x15, [x2, #-80]
        ldp     q11, q12, [x3, #-32]
        sub     x13, x8, x1
        lsl     x14, x13, #1
        usra    v13.2d, v11.2d, #6
        mul     x15, x13, x14
        ldp     q11, q14, [x3, #0]
        smulh   x13, x13, x14
        sub     x14, x9, x1
        usra    v16.2d, v11.2d, #6
        mul     x16, x14, x14
        add     v11.2d, v13.2d, v16.2d
        smulh   x14, x14, x14
        stp     x15, x16, [x2, #-64]
        sub     v7.2d, v7.2d, v11.2d
        stp     x13, x14, [x2, #-48]
        sub     x13, x9, x12
        ldp     q11, q13, [x3, #32]
        lsl     x14, x13, #1
        usra    v15.2d, v11.2d, #6
        mul     x15, x13, x14
        smulh   x13, x13, x14
        ldp     q11, q16, [x3, #64]
        sub     x14, x5, x8
        usra    v17.2d, v11.2d, #6
        mul     x16, x14, x14
        smulh   x14, x14, x14
        add     v11.2d, v15.2d, v17.2d
        stp     x15, x16, [x2, #-32]
        sub     v8.2d, v8.2d, v11.2d
        stp     x13, x14, [x2, #-16]
        sub     x13, x10, x11
        ldp     q11, q15, [x3, #96]
        lsl     x14, x13, #1
        usra    v12.2d, v11.2d, #6
        mul     x15, x13, x14
        smulh   x13, x13, x14
        ldp     q11, q17, [x3, #128]
        sub     x14, x6, x7
        usra    v14.2d, v11.2d, #6
        mul     x16, x14, x14
        smulh   x14, x14, x14
        add     v11.2d, v12.2d, v14.2d
        stp     x15, x16, [x2]
        sub     v8.2d, v8.2d, v11.2d
        stp     x13, x14, [x2, #16]
        sub     x13, x6, x8
        ldp     q11, q12, [x3, #160]
        lsl     x14, x13, #1
        mul     x15, x13, x14
        usra    v13.2d, v11.2d, #6
        smulh   x13, x13, x14
        ldp     q11, q14, [x3, #192]
        sub     x14, x11, x1
        mul     x16, x14, x14
        usra    v16.2d, v11.2d, #6
        smulh   x14, x14, x14
        add     v11.2d, v12.2d, v14.2d
        stp     x15, x16, [x2, #32]
        stp     x13, x14, [x2, #48]
        add     v12.2d, v13.2d, v16.2d
        sub     x13, x5, x9
        sub     v9.2d, v9.2d, v12.2d
        mul     x14, x13, x13
        smulh   x13, x13, x13
        ldp     q12, q13, [x3, #224]
        sub     x15, x5, x10
        usra    v15.2d, v12.2d, #6
        mul     x16, x15, x15
        smulh   x15, x15, x15
        add     v11.2d, v11.2d, v13.2d
        stp     x14, x16, [x2, #64]
        ldp     q12, q13, [x3, #256]
        stp     x13, x15, [x2, #80]
        sub     x13, x10, x1
        usra    v17.2d, v12.2d, #6
        lsl     x14, x13, #1
        add     v11.2d, v11.2d, v13.2d
        mul     x15, x13, x14
        smulh   x13, x13, x14
        add     v12.2d, v15.2d, v17.2d
        sub     x14, x6, x9
        sub     v9.2d, v9.2d, v12.2d
        mul     x16, x14, x14
        smulh   x14, x14, x14
        zip2    v12.2d, v11.2d, v10.2d
        stp     x15, x16, [x2, #96]
        stp     x13, x14, [x2, #112]
        ushl    v12.2d, v12.2d, v24.2d
        sub     x13, x11, x12
        sub     v6.2d, v6.2d, v12.2d
        lsl     x14, x13, #1
        mul     x15, x13, x14
        add     v10.2d, v11.2d, v10.2d
        smulh   x13, x13, x14
        sub     v5.2d, v5.2d, v10.2d
        sub     x14, x7, x8
        mul     x16, x14, x14
        and     v10.16b, v6.16b, v31.16b
        smulh   x14, x14, x14
        and     v11.16b, v7.16b, v31.16b
        stp     x15, x16, [x2, #128]
        stp     x13, x14, [x2, #144]
        and     v12.16b, v8.16b, v31.16b
        sub     x13, x5, x11
        and     v13.16b, v9.16b, v30.16b
        mul     x14, x13, x13
        smulh   x13, x13, x13
        and     v14.16b, v5.16b, v29.16b
        sub     x15, x5, x12
        ushr    v6.2d, v6.2d, #58
        mul     x16, x15, x15
        smulh   x15, x15, x15
        ushr    v7.2d, v7.2d, #58
        stp     x14, x16, [x2, #160]
        ushr    v8.2d, v8.2d, #58
        stp     x13, x15, [x2, #176]
        sub     x13, x12, x1
        ushl    v9.2d, v9.2d, v28.2d
        lsl     x14, x13, #1
        mul     x15, x13, x14
        ushr    v5.2d, v5.2d, #58
        smulh   x13, x13, x14
        ext     v5.16b, v9.16b, v5.16b, #8
        sub     x14, x6, x11
        mul     x16, x14, x14
        add     v5.2d, v10.2d, v5.2d
        smulh   x14, x14, x14
        add     v6.2d, v11.2d, v6.2d
        stp     x15, x16, [x2, #192]
        stp     x13, x14, [x2, #208]
        add     v7.2d, v12.2d, v7.2d
        sub     x13, x6, x10
        add     v8.2d, v13.2d, v8.2d
        lsl     x14, x13, #1
        mul     x15, x13, x14
        add     v9.2d, v14.2d, v9.2d
        smulh   x13, x13, x14
        shl     v5.2d, v5.2d, #3
        sub     x14, x7, x10
        mul     x16, x14, x14
        shl     v6.2d, v6.2d, #3
        smulh   x14, x14, x14
        shl     v7.2d, v7.2d, #3
        stp     x15, x16, [x2, #224]
        stp     x13, x14, [x2, #240]
        shl     v8.2d, v8.2d, #3
        sub     x13, x7, x9
        shl     v9.2d, v9.2d, #3
        mul     x14, x13, x13
        smulh   x13, x13, x13
        stp     q5, q6, [x4, #0]
        sub     x9, x8, x9
        stp     q7, q8, [x4, #32]
        mul     x15, x9, x9
        smulh   x9, x9, x9
        str     q9, [x4, #64]
        stp     x14, x15, [x2, #256]
        stp     x13, x9, [x2, #272]
        sub     x1, x5, x1
        mul     x5, x1, x1
        smulh   x1, x1, x1
        sub     x6, x6, x12
        lsl     x9, x6, #1
        mul     x12, x6, x9
        smulh   x6, x6, x9
        stp     x5, x12, [x2, #288]
        stp     x1, x6, [x2, #304]
        sub     x1, x8, x10
        lsl     x5, x1, #1
        mul     x6, x1, x5
        smulh   x1, x1, x5
        sub     x5, x7, x11
        mul     x7, x5, x5
        smulh   x5, x5, x5
        stp     x6, x7, [x2, #320]
        stp     x1, x5, [x2, #336]
        b.ne    Lp521_jscalarmul_alt_kp_n1_2
        add     x1, sp, #2384
        ldp     q10, q11, [x1, #0]
        ldp     q12, q13, [x1, #32]
        ldr     q14, [x1, #64]
        add     v5.2d, v5.2d, v10.2d
        add     v6.2d, v6.2d, v11.2d
        add     v7.2d, v7.2d, v12.2d
        add     v8.2d, v8.2d, v13.2d
        add     v9.2d, v9.2d, v14.2d
        shl     v10.2d, v31.2d, #3
        shl     v11.2d, v30.2d, #3
        and     v12.16b, v5.16b, v10.16b
        and     v13.16b, v6.16b, v10.16b
        and     v14.16b, v7.16b, v10.16b
        and     v11.16b, v8.16b, v11.16b
        and     v10.16b, v9.16b, v10.16b
        sub     v5.2d, v5.2d, v12.2d
        sub     v6.2d, v6.2d, v13.2d
        sub     v7.2d, v7.2d, v14.2d
        sub     v8.2d, v8.2d, v11.2d
        sub     v9.2d, v9.2d, v10.2d
        usra    v13.2d, v5.2d, #58
        usra    v14.2d, v6.2d, #58
        usra    v11.2d, v7.2d, #58
        ushl    v5.2d, v8.2d, v28.2d
        ushr    v6.2d, v9.2d, #58
        add     v7.2d, v10.2d, v5.2d
        ext     v5.16b, v5.16b, v6.16b, #8
        add     v5.2d, v12.2d, v5.2d
        stp     q5, q13, [x27, #0]
        stp     q14, q11, [x27, #32]
        str     q7, [x27, #64]
Lp521_jscalarmul_alt_kp_n1_2:
        eor     x2, x2, #1024
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_alt_kp_leaf_ss)

// ----------------------------------------------------------------------------
// Local subroutines for linear combinations of R-forms (each output
// carried): kp_lin_uv computes U = D + N and V = D - N + L (D, N, L at
// X0, X1, X3; U, V to X4, X5) after a doubling, kp_linA and kp_linB
// the linear steps of the mixed addition (fixed stack offsets), and
// kp_vlin_sub, kp_vlin_add, kp_vlin_uv0 and kp_vlin_24 those of the
// table computation: X0 - X1, X0 + X1, (3 * X0 + 3 * X1, X0 - X1)
// and (2 * X0, 4 * X0), to X4 (and X5 or X4 + 80).
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_alt_kp_lin_uv)

        .balign 64
Lp521_jscalarmul_alt_kp_lin_uv:
        CFI_START
        ldp     q5, q6, [x0, #0]
        ldp     q7, q8, [x0, #32]
        ldr     q9, [x0, #64]
        ldp     q10, q11, [x1, #0]
        ldp     q12, q13, [x1, #32]
        ldr     q14, [x1, #64]
        ldp     q15, q16, [x3, #0]
        ldp     q17, q18, [x3, #32]
        ldr     q19, [x3, #64]
        shl     v20.2d, v31.2d, #4
        shl     v21.2d, v30.2d, #4
        add     v15.2d, v5.2d, v15.2d
        sub     v15.2d, v15.2d, v10.2d
        add     v15.2d, v15.2d, v20.2d
        add     v16.2d, v6.2d, v16.2d
        sub     v16.2d, v16.2d, v11.2d
        add     v16.2d, v16.2d, v20.2d
        add     v17.2d, v7.2d, v17.2d
        sub     v17.2d, v17.2d, v12.2d
        add     v17.2d, v17.2d, v20.2d
        add     v18.2d, v8.2d, v18.2d
        sub     v18.2d, v18.2d, v13.2d
        add     v18.2d, v18.2d, v21.2d
        add     v19.2d, v9.2d, v19.2d
        sub     v19.2d, v19.2d, v14.2d
        add     v19.2d, v19.2d, v20.2d
        add     v5.2d, v5.2d, v10.2d
        add     v6.2d, v6.2d, v11.2d
        add     v7.2d, v7.2d, v12.2d
        add     v8.2d, v8.2d, v13.2d
        add     v9.2d, v9.2d, v14.2d
        shl     v10.2d, v31.2d, #3
        shl     v11.2d, v30.2d, #3
        and     v12.16b, v15.16b, v10.16b
        and     v13.16b, v16.16b, v10.16b
        and     v14.16b, v17.16b, v10.16b
        and     v20.16b, v18.16b, v11.16b
        and     v21.16b, v19.16b, v10.16b
        sub     v15.2d, v15.2d, v12.2d
        sub     v16.2d, v16.2d, v13.2d
        sub     v17.2d, v17.2d, v14.2d
        sub     v18.2d, v18.2d, v20.2d
        sub     v19.2d, v19.2d, v21.2d
        usra    v13.2d, v15.2d, #58
        usra    v14.2d, v16.2d, #58
        usra    v20.2d, v17.2d, #58
        ushl    v15.2d, v18.2d, v28.2d
        ushr    v16.2d, v19.2d, #58
        add     v17.2d, v21.2d, v15.2d
        ext     v15.16b, v15.16b, v16.16b, #8
        add     v12.2d, v12.2d, v15.2d
        stp     q12, q13, [x5, #0]
        stp     q14, q20, [x5, #32]
        str     q17, [x5, #64]
        and     v12.16b, v5.16b, v10.16b
        and     v13.16b, v6.16b, v10.16b
        and     v14.16b, v7.16b, v10.16b
        and     v11.16b, v8.16b, v11.16b
        and     v10.16b, v9.16b, v10.16b
        sub     v5.2d, v5.2d, v12.2d
        sub     v6.2d, v6.2d, v13.2d
        sub     v7.2d, v7.2d, v14.2d
        sub     v8.2d, v8.2d, v11.2d
        sub     v9.2d, v9.2d, v10.2d
        usra    v13.2d, v5.2d, #58
        usra    v14.2d, v6.2d, #58
        usra    v11.2d, v7.2d, #58
        ushl    v5.2d, v8.2d, v28.2d
        ushr    v6.2d, v9.2d, #58
        add     v7.2d, v10.2d, v5.2d
        ext     v5.16b, v5.16b, v6.16b, #8
        add     v5.2d, v12.2d, v5.2d
        stp     q5, q13, [x4, #0]
        stp     q14, q11, [x4, #32]
        str     q7, [x4, #64]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_alt_kp_lin_uv)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_alt_kp_linA)

        .balign 64
Lp521_jscalarmul_alt_kp_linA:
        CFI_START
        add     x9, sp, #3104
        add     x10, sp, #3184
        add     x11, sp, #3264
        shl     v5.2d, v31.2d, #3
        shl     v6.2d, v31.2d, #5
        add     v5.2d, v5.2d, v6.2d
        shl     v6.2d, v30.2d, #3
        shl     v7.2d, v30.2d, #5
        add     v6.2d, v6.2d, v7.2d
        ldr     q7, [x9, #0]
        ldr     q8, [x10, #0]
        ldr     q9, [x11, #0]
        add     v7.2d, v7.2d, v5.2d
        sub     v7.2d, v7.2d, v8.2d
        shl     v8.2d, v9.2d, #1
        add     v8.2d, v8.2d, v9.2d
        sub     v7.2d, v7.2d, v8.2d
        ldr     q8, [x9, #16]
        ldr     q9, [x10, #16]
        ldr     q10, [x11, #16]
        add     v8.2d, v8.2d, v5.2d
        sub     v8.2d, v8.2d, v9.2d
        shl     v9.2d, v10.2d, #1
        add     v9.2d, v9.2d, v10.2d
        sub     v8.2d, v8.2d, v9.2d
        ldr     q9, [x9, #32]
        ldr     q10, [x10, #32]
        ldr     q11, [x11, #32]
        add     v9.2d, v9.2d, v5.2d
        sub     v9.2d, v9.2d, v10.2d
        shl     v10.2d, v11.2d, #1
        add     v10.2d, v10.2d, v11.2d
        sub     v9.2d, v9.2d, v10.2d
        ldr     q10, [x9, #48]
        ldr     q11, [x10, #48]
        ldr     q12, [x11, #48]
        add     v6.2d, v10.2d, v6.2d
        sub     v6.2d, v6.2d, v11.2d
        shl     v10.2d, v12.2d, #1
        add     v10.2d, v10.2d, v12.2d
        sub     v6.2d, v6.2d, v10.2d
        ldr     q10, [x9, #64]
        ldr     q11, [x10, #64]
        ldr     q12, [x11, #64]
        add     v5.2d, v10.2d, v5.2d
        sub     v5.2d, v5.2d, v11.2d
        shl     v10.2d, v12.2d, #1
        add     v10.2d, v10.2d, v12.2d
        sub     v5.2d, v5.2d, v10.2d
        shl     v10.2d, v31.2d, #3
        shl     v11.2d, v30.2d, #3
        and     v12.16b, v7.16b, v10.16b
        and     v13.16b, v8.16b, v10.16b
        and     v14.16b, v9.16b, v10.16b
        and     v11.16b, v6.16b, v11.16b
        and     v10.16b, v5.16b, v10.16b
        sub     v7.2d, v7.2d, v12.2d
        sub     v8.2d, v8.2d, v13.2d
        sub     v9.2d, v9.2d, v14.2d
        sub     v6.2d, v6.2d, v11.2d
        sub     v5.2d, v5.2d, v10.2d
        usra    v13.2d, v7.2d, #58
        usra    v14.2d, v8.2d, #58
        usra    v11.2d, v9.2d, #58
        ushl    v6.2d, v6.2d, v28.2d
        ushr    v5.2d, v5.2d, #58
        add     v7.2d, v10.2d, v6.2d
        ext     v5.16b, v6.16b, v5.16b, #8
        add     v5.2d, v12.2d, v5.2d
        add     x9, sp, #3424
        stp     q5, q13, [x9, #0]
        stp     q14, q11, [x9, #32]
        str     q7, [x9, #64]
        add     x9, sp, #3184
        add     x10, sp, #2944
        shl     v5.2d, v31.2d, #4
        shl     v6.2d, v30.2d, #4
        ldr     q7, [x9, #0]
        ldr     q8, [x10, #0]
        add     v7.2d, v7.2d, v5.2d
        sub     v7.2d, v7.2d, v8.2d
        ldr     q8, [x9, #16]
        ldr     q9, [x10, #16]
        add     v8.2d, v8.2d, v5.2d
        sub     v8.2d, v8.2d, v9.2d
        ldr     q9, [x9, #32]
        ldr     q10, [x10, #32]
        add     v9.2d, v9.2d, v5.2d
        sub     v9.2d, v9.2d, v10.2d
        ldr     q10, [x9, #48]
        ldr     q11, [x10, #48]
        add     v6.2d, v10.2d, v6.2d
        sub     v6.2d, v6.2d, v11.2d
        ldr     q10, [x9, #64]
        ldr     q11, [x10, #64]
        add     v5.2d, v10.2d, v5.2d
        sub     v5.2d, v5.2d, v11.2d
        shl     v10.2d, v31.2d, #3
        shl     v11.2d, v30.2d, #3
        and     v12.16b, v7.16b, v10.16b
        and     v13.16b, v8.16b, v10.16b
        and     v14.16b, v9.16b, v10.16b
        and     v11.16b, v6.16b, v11.16b
        and     v10.16b, v5.16b, v10.16b
        sub     v7.2d, v7.2d, v12.2d
        sub     v8.2d, v8.2d, v13.2d
        sub     v9.2d, v9.2d, v14.2d
        sub     v6.2d, v6.2d, v11.2d
        sub     v5.2d, v5.2d, v10.2d
        usra    v13.2d, v7.2d, #58
        usra    v14.2d, v8.2d, #58
        usra    v11.2d, v9.2d, #58
        ushl    v6.2d, v6.2d, v28.2d
        ushr    v5.2d, v5.2d, #58
        add     v7.2d, v10.2d, v6.2d
        ext     v5.16b, v6.16b, v5.16b, #8
        add     v5.2d, v12.2d, v5.2d
        add     x9, sp, #3584
        stp     q5, q13, [x9, #0]
        stp     q14, q11, [x9, #32]
        str     q7, [x9, #64]
        add     x9, sp, #3424
        add     x10, sp, #3264
        ldr     q5, [x9, #0]
        ldr     q6, [x10, #0]
        add     v5.2d, v5.2d, v6.2d
        ldr     q6, [x9, #16]
        ldr     q7, [x10, #16]
        add     v6.2d, v6.2d, v7.2d
        ldr     q7, [x9, #32]
        ldr     q8, [x10, #32]
        add     v7.2d, v7.2d, v8.2d
        ldr     q8, [x9, #48]
        ldr     q9, [x10, #48]
        add     v8.2d, v8.2d, v9.2d
        ldr     q9, [x9, #64]
        ldr     q10, [x10, #64]
        add     v9.2d, v9.2d, v10.2d
        shl     v10.2d, v31.2d, #3
        shl     v11.2d, v30.2d, #3
        and     v12.16b, v5.16b, v10.16b
        and     v13.16b, v6.16b, v10.16b
        and     v14.16b, v7.16b, v10.16b
        and     v11.16b, v8.16b, v11.16b
        and     v10.16b, v9.16b, v10.16b
        sub     v5.2d, v5.2d, v12.2d
        sub     v6.2d, v6.2d, v13.2d
        sub     v7.2d, v7.2d, v14.2d
        sub     v8.2d, v8.2d, v11.2d
        sub     v9.2d, v9.2d, v10.2d
        usra    v13.2d, v5.2d, #58
        usra    v14.2d, v6.2d, #58
        usra    v11.2d, v7.2d, #58
        ushl    v5.2d, v8.2d, v28.2d
        ushr    v6.2d, v9.2d, #58
        add     v7.2d, v10.2d, v5.2d
        ext     v5.16b, v5.16b, v6.16b, #8
        add     v5.2d, v12.2d, v5.2d
        add     x9, sp, #1744
        stp     q5, q13, [x9, #0]
        stp     q14, q11, [x9, #32]
        str     q7, [x9, #64]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_alt_kp_linA)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_alt_kp_linB)

        .balign 64
Lp521_jscalarmul_alt_kp_linB:
        CFI_START
        add     x9, sp, #3424
        add     x10, sp, #1904
        shl     v5.2d, v31.2d, #4
        shl     v6.2d, v30.2d, #4
        ldr     q7, [x9, #0]
        ldr     q8, [x10, #0]
        add     v7.2d, v7.2d, v5.2d
        sub     v7.2d, v7.2d, v8.2d
        ldr     q8, [x9, #16]
        ldr     q9, [x10, #16]
        add     v8.2d, v8.2d, v5.2d
        sub     v8.2d, v8.2d, v9.2d
        ldr     q9, [x9, #32]
        ldr     q10, [x10, #32]
        add     v9.2d, v9.2d, v5.2d
        sub     v9.2d, v9.2d, v10.2d
        ldr     q10, [x9, #48]
        ldr     q11, [x10, #48]
        add     v6.2d, v10.2d, v6.2d
        sub     v6.2d, v6.2d, v11.2d
        ldr     q10, [x9, #64]
        ldr     q11, [x10, #64]
        add     v5.2d, v10.2d, v5.2d
        sub     v5.2d, v5.2d, v11.2d
        shl     v10.2d, v31.2d, #3
        shl     v11.2d, v30.2d, #3
        and     v12.16b, v7.16b, v10.16b
        and     v13.16b, v8.16b, v10.16b
        and     v14.16b, v9.16b, v10.16b
        and     v11.16b, v6.16b, v11.16b
        and     v10.16b, v5.16b, v10.16b
        sub     v7.2d, v7.2d, v12.2d
        sub     v8.2d, v8.2d, v13.2d
        sub     v9.2d, v9.2d, v14.2d
        sub     v6.2d, v6.2d, v11.2d
        sub     v5.2d, v5.2d, v10.2d
        usra    v13.2d, v7.2d, #58
        usra    v14.2d, v8.2d, #58
        usra    v11.2d, v9.2d, #58
        ushl    v6.2d, v6.2d, v28.2d
        ushr    v5.2d, v5.2d, #58
        add     v7.2d, v10.2d, v6.2d
        ext     v5.16b, v6.16b, v5.16b, #8
        add     v5.2d, v12.2d, v5.2d
        add     x9, sp, #2064
        stp     q5, q13, [x9, #0]
        stp     q14, q11, [x9, #32]
        str     q7, [x9, #64]
        add     x9, sp, #3424
        add     x10, sp, #1904
        add     x11, sp, #2944
        shl     v5.2d, v31.2d, #4
        shl     v6.2d, v30.2d, #4
        ldr     q7, [x9, #0]
        ldr     q8, [x10, #0]
        ldr     q9, [x11, #0]
        add     v7.2d, v7.2d, v8.2d
        add     v7.2d, v7.2d, v5.2d
        sub     v7.2d, v7.2d, v9.2d
        ldr     q8, [x9, #16]
        ldr     q9, [x10, #16]
        ldr     q10, [x11, #16]
        add     v8.2d, v8.2d, v9.2d
        add     v8.2d, v8.2d, v5.2d
        sub     v8.2d, v8.2d, v10.2d
        ldr     q9, [x9, #32]
        ldr     q10, [x10, #32]
        ldr     q11, [x11, #32]
        add     v9.2d, v9.2d, v10.2d
        add     v9.2d, v9.2d, v5.2d
        sub     v9.2d, v9.2d, v11.2d
        ldr     q10, [x9, #48]
        ldr     q11, [x10, #48]
        ldr     q12, [x11, #48]
        add     v10.2d, v10.2d, v11.2d
        add     v6.2d, v10.2d, v6.2d
        sub     v6.2d, v6.2d, v12.2d
        ldr     q10, [x9, #64]
        ldr     q11, [x10, #64]
        ldr     q12, [x11, #64]
        add     v10.2d, v10.2d, v11.2d
        add     v5.2d, v10.2d, v5.2d
        sub     v5.2d, v5.2d, v12.2d
        shl     v10.2d, v31.2d, #3
        shl     v11.2d, v30.2d, #3
        and     v12.16b, v7.16b, v10.16b
        and     v13.16b, v8.16b, v10.16b
        and     v14.16b, v9.16b, v10.16b
        and     v11.16b, v6.16b, v11.16b
        and     v10.16b, v5.16b, v10.16b
        sub     v7.2d, v7.2d, v12.2d
        sub     v8.2d, v8.2d, v13.2d
        sub     v9.2d, v9.2d, v14.2d
        sub     v6.2d, v6.2d, v11.2d
        sub     v5.2d, v5.2d, v10.2d
        usra    v13.2d, v7.2d, #58
        usra    v14.2d, v8.2d, #58
        usra    v11.2d, v9.2d, #58
        ushl    v6.2d, v6.2d, v28.2d
        ushr    v5.2d, v5.2d, #58
        add     v7.2d, v10.2d, v6.2d
        ext     v5.16b, v6.16b, v5.16b, #8
        add     v5.2d, v12.2d, v5.2d
        add     x9, sp, #2144
        stp     q5, q13, [x9, #0]
        stp     q14, q11, [x9, #32]
        str     q7, [x9, #64]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_alt_kp_linB)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_alt_kp_vlin_sub)

        .balign 64
Lp521_jscalarmul_alt_kp_vlin_sub:
        CFI_START
        shl     v5.2d, v31.2d, #4
        shl     v6.2d, v30.2d, #4
        ldr     q7, [x0, #0]
        ldr     q8, [x1, #0]
        add     v7.2d, v7.2d, v5.2d
        sub     v7.2d, v7.2d, v8.2d
        ldr     q8, [x0, #16]
        ldr     q9, [x1, #16]
        add     v8.2d, v8.2d, v5.2d
        sub     v8.2d, v8.2d, v9.2d
        ldr     q9, [x0, #32]
        ldr     q10, [x1, #32]
        add     v9.2d, v9.2d, v5.2d
        sub     v9.2d, v9.2d, v10.2d
        ldr     q10, [x0, #48]
        ldr     q11, [x1, #48]
        add     v6.2d, v10.2d, v6.2d
        sub     v6.2d, v6.2d, v11.2d
        ldr     q10, [x0, #64]
        ldr     q11, [x1, #64]
        add     v5.2d, v10.2d, v5.2d
        sub     v5.2d, v5.2d, v11.2d
        shl     v10.2d, v31.2d, #3
        shl     v11.2d, v30.2d, #3
        and     v12.16b, v7.16b, v10.16b
        and     v13.16b, v8.16b, v10.16b
        and     v14.16b, v9.16b, v10.16b
        and     v11.16b, v6.16b, v11.16b
        and     v10.16b, v5.16b, v10.16b
        sub     v7.2d, v7.2d, v12.2d
        sub     v8.2d, v8.2d, v13.2d
        sub     v9.2d, v9.2d, v14.2d
        sub     v6.2d, v6.2d, v11.2d
        sub     v5.2d, v5.2d, v10.2d
        usra    v13.2d, v7.2d, #58
        usra    v14.2d, v8.2d, #58
        usra    v11.2d, v9.2d, #58
        ushl    v6.2d, v6.2d, v28.2d
        ushr    v5.2d, v5.2d, #58
        add     v7.2d, v10.2d, v6.2d
        ext     v5.16b, v6.16b, v5.16b, #8
        add     v5.2d, v12.2d, v5.2d
        stp     q5, q13, [x4, #0]
        stp     q14, q11, [x4, #32]
        str     q7, [x4, #64]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_alt_kp_vlin_sub)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_alt_kp_vlin_add)

        .balign 64
Lp521_jscalarmul_alt_kp_vlin_add:
        CFI_START
        ldr     q5, [x0, #0]
        ldr     q6, [x1, #0]
        add     v5.2d, v5.2d, v6.2d
        ldr     q6, [x0, #16]
        ldr     q7, [x1, #16]
        add     v6.2d, v6.2d, v7.2d
        ldr     q7, [x0, #32]
        ldr     q8, [x1, #32]
        add     v7.2d, v7.2d, v8.2d
        ldr     q8, [x0, #48]
        ldr     q9, [x1, #48]
        add     v8.2d, v8.2d, v9.2d
        ldr     q9, [x0, #64]
        ldr     q10, [x1, #64]
        add     v9.2d, v9.2d, v10.2d
        shl     v10.2d, v31.2d, #3
        shl     v11.2d, v30.2d, #3
        and     v12.16b, v5.16b, v10.16b
        and     v13.16b, v6.16b, v10.16b
        and     v14.16b, v7.16b, v10.16b
        and     v11.16b, v8.16b, v11.16b
        and     v10.16b, v9.16b, v10.16b
        sub     v5.2d, v5.2d, v12.2d
        sub     v6.2d, v6.2d, v13.2d
        sub     v7.2d, v7.2d, v14.2d
        sub     v8.2d, v8.2d, v11.2d
        sub     v9.2d, v9.2d, v10.2d
        usra    v13.2d, v5.2d, #58
        usra    v14.2d, v6.2d, #58
        usra    v11.2d, v7.2d, #58
        ushl    v5.2d, v8.2d, v28.2d
        ushr    v6.2d, v9.2d, #58
        add     v7.2d, v10.2d, v5.2d
        ext     v5.16b, v5.16b, v6.16b, #8
        add     v5.2d, v12.2d, v5.2d
        stp     q5, q13, [x4, #0]
        stp     q14, q11, [x4, #32]
        str     q7, [x4, #64]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_alt_kp_vlin_add)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_alt_kp_vlin_uv0)

        .balign 64
Lp521_jscalarmul_alt_kp_vlin_uv0:
        CFI_START
        ldr     q5, [x0, #0]
        ldr     q6, [x1, #0]
        shl     v7.2d, v5.2d, #1
        add     v5.2d, v7.2d, v5.2d
        shl     v7.2d, v6.2d, #1
        add     v6.2d, v7.2d, v6.2d
        add     v5.2d, v5.2d, v6.2d
        ldr     q6, [x0, #16]
        ldr     q7, [x1, #16]
        shl     v8.2d, v6.2d, #1
        add     v6.2d, v8.2d, v6.2d
        shl     v8.2d, v7.2d, #1
        add     v7.2d, v8.2d, v7.2d
        add     v6.2d, v6.2d, v7.2d
        ldr     q7, [x0, #32]
        ldr     q8, [x1, #32]
        shl     v9.2d, v7.2d, #1
        add     v7.2d, v9.2d, v7.2d
        shl     v9.2d, v8.2d, #1
        add     v8.2d, v9.2d, v8.2d
        add     v7.2d, v7.2d, v8.2d
        ldr     q8, [x0, #48]
        ldr     q9, [x1, #48]
        shl     v10.2d, v8.2d, #1
        add     v8.2d, v10.2d, v8.2d
        shl     v10.2d, v9.2d, #1
        add     v9.2d, v10.2d, v9.2d
        add     v8.2d, v8.2d, v9.2d
        ldr     q9, [x0, #64]
        ldr     q10, [x1, #64]
        shl     v11.2d, v9.2d, #1
        add     v9.2d, v11.2d, v9.2d
        shl     v11.2d, v10.2d, #1
        add     v10.2d, v11.2d, v10.2d
        add     v9.2d, v9.2d, v10.2d
        shl     v10.2d, v31.2d, #3
        shl     v11.2d, v30.2d, #3
        and     v12.16b, v5.16b, v10.16b
        and     v13.16b, v6.16b, v10.16b
        and     v14.16b, v7.16b, v10.16b
        and     v11.16b, v8.16b, v11.16b
        and     v10.16b, v9.16b, v10.16b
        sub     v5.2d, v5.2d, v12.2d
        sub     v6.2d, v6.2d, v13.2d
        sub     v7.2d, v7.2d, v14.2d
        sub     v8.2d, v8.2d, v11.2d
        sub     v9.2d, v9.2d, v10.2d
        usra    v13.2d, v5.2d, #58
        usra    v14.2d, v6.2d, #58
        usra    v11.2d, v7.2d, #58
        ushl    v5.2d, v8.2d, v28.2d
        ushr    v6.2d, v9.2d, #58
        add     v7.2d, v10.2d, v5.2d
        ext     v5.16b, v5.16b, v6.16b, #8
        add     v5.2d, v12.2d, v5.2d
        stp     q5, q13, [x4, #0]
        stp     q14, q11, [x4, #32]
        str     q7, [x4, #64]
        shl     v5.2d, v31.2d, #4
        shl     v6.2d, v30.2d, #4
        ldr     q7, [x0, #0]
        ldr     q8, [x1, #0]
        add     v7.2d, v7.2d, v5.2d
        sub     v7.2d, v7.2d, v8.2d
        ldr     q8, [x0, #16]
        ldr     q9, [x1, #16]
        add     v8.2d, v8.2d, v5.2d
        sub     v8.2d, v8.2d, v9.2d
        ldr     q9, [x0, #32]
        ldr     q10, [x1, #32]
        add     v9.2d, v9.2d, v5.2d
        sub     v9.2d, v9.2d, v10.2d
        ldr     q10, [x0, #48]
        ldr     q11, [x1, #48]
        add     v6.2d, v10.2d, v6.2d
        sub     v6.2d, v6.2d, v11.2d
        ldr     q10, [x0, #64]
        ldr     q11, [x1, #64]
        add     v5.2d, v10.2d, v5.2d
        sub     v5.2d, v5.2d, v11.2d
        shl     v10.2d, v31.2d, #3
        shl     v11.2d, v30.2d, #3
        and     v12.16b, v7.16b, v10.16b
        and     v13.16b, v8.16b, v10.16b
        and     v14.16b, v9.16b, v10.16b
        and     v11.16b, v6.16b, v11.16b
        and     v10.16b, v5.16b, v10.16b
        sub     v7.2d, v7.2d, v12.2d
        sub     v8.2d, v8.2d, v13.2d
        sub     v9.2d, v9.2d, v14.2d
        sub     v6.2d, v6.2d, v11.2d
        sub     v5.2d, v5.2d, v10.2d
        usra    v13.2d, v7.2d, #58
        usra    v14.2d, v8.2d, #58
        usra    v11.2d, v9.2d, #58
        ushl    v6.2d, v6.2d, v28.2d
        ushr    v5.2d, v5.2d, #58
        add     v7.2d, v10.2d, v6.2d
        ext     v5.16b, v6.16b, v5.16b, #8
        add     v5.2d, v12.2d, v5.2d
        stp     q5, q13, [x5, #0]
        stp     q14, q11, [x5, #32]
        str     q7, [x5, #64]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_alt_kp_vlin_uv0)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_alt_kp_vlin_24)

        .balign 64
Lp521_jscalarmul_alt_kp_vlin_24:
        CFI_START
        ldr     q5, [x0, #0]
        shl     v5.2d, v5.2d, #1
        ldr     q6, [x0, #16]
        shl     v6.2d, v6.2d, #1
        ldr     q7, [x0, #32]
        shl     v7.2d, v7.2d, #1
        ldr     q8, [x0, #48]
        shl     v8.2d, v8.2d, #1
        ldr     q9, [x0, #64]
        shl     v9.2d, v9.2d, #1
        shl     v10.2d, v31.2d, #3
        shl     v11.2d, v30.2d, #3
        and     v12.16b, v5.16b, v10.16b
        and     v13.16b, v6.16b, v10.16b
        and     v14.16b, v7.16b, v10.16b
        and     v11.16b, v8.16b, v11.16b
        and     v10.16b, v9.16b, v10.16b
        sub     v5.2d, v5.2d, v12.2d
        sub     v6.2d, v6.2d, v13.2d
        sub     v7.2d, v7.2d, v14.2d
        sub     v8.2d, v8.2d, v11.2d
        sub     v9.2d, v9.2d, v10.2d
        usra    v13.2d, v5.2d, #58
        usra    v14.2d, v6.2d, #58
        usra    v11.2d, v7.2d, #58
        ushl    v5.2d, v8.2d, v28.2d
        ushr    v6.2d, v9.2d, #58
        add     v7.2d, v10.2d, v5.2d
        ext     v5.16b, v5.16b, v6.16b, #8
        add     v5.2d, v12.2d, v5.2d
        stp     q5, q13, [x4, #0]
        stp     q14, q11, [x4, #32]
        str     q7, [x4, #64]
        ldr     q5, [x0, #0]
        shl     v5.2d, v5.2d, #2
        ldr     q6, [x0, #16]
        shl     v6.2d, v6.2d, #2
        ldr     q7, [x0, #32]
        shl     v7.2d, v7.2d, #2
        ldr     q8, [x0, #48]
        shl     v8.2d, v8.2d, #2
        ldr     q9, [x0, #64]
        shl     v9.2d, v9.2d, #2
        shl     v10.2d, v31.2d, #3
        shl     v11.2d, v30.2d, #3
        and     v12.16b, v5.16b, v10.16b
        and     v13.16b, v6.16b, v10.16b
        and     v14.16b, v7.16b, v10.16b
        and     v11.16b, v8.16b, v11.16b
        and     v10.16b, v9.16b, v10.16b
        sub     v5.2d, v5.2d, v12.2d
        sub     v6.2d, v6.2d, v13.2d
        sub     v7.2d, v7.2d, v14.2d
        sub     v8.2d, v8.2d, v11.2d
        sub     v9.2d, v9.2d, v10.2d
        usra    v13.2d, v5.2d, #58
        usra    v14.2d, v6.2d, #58
        usra    v11.2d, v7.2d, #58
        ushl    v5.2d, v8.2d, v28.2d
        ushr    v6.2d, v9.2d, #58
        add     v7.2d, v10.2d, v5.2d
        ext     v5.16b, v5.16b, v6.16b, #8
        add     v5.2d, v12.2d, v5.2d
        stp     q5, q13, [x4, #80]
        stp     q14, q11, [x4, #112]
        str     q7, [x4, #144]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_alt_kp_vlin_24)

// ----------------------------------------------------------------------------
// Local subroutine kp_lookup: X9 = the table (32 entries of 320 bytes,
// x and n R-forms at offsets 0 and 80), X12 = index, X13 = 1 to negate
// n; writes x and n (or 2 * p_521 - n, carried) to X14 and X14 + 80,
// reading every entry.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_alt_kp_lookup)

        .balign 64
Lp521_jscalarmul_alt_kp_lookup:
        CFI_START
        dup     v16.2d, x12
        movi    v17.2d, #0
        movi    v18.2d, #0xffffffffffffffff
        movi    v5.2d, #0
        movi    v6.2d, #0
        movi    v7.2d, #0
        movi    v8.2d, #0
        movi    v9.2d, #0
        movi    v10.2d, #0
        movi    v11.2d, #0
        movi    v12.2d, #0
        movi    v13.2d, #0
        movi    v14.2d, #0
        mov     x15, #32
Lp521_jscalarmul_alt_kp_n1_3:
        cmeq    v19.2d, v16.2d, v17.2d
        ldp     q0, q1, [x9]
        ldp     q2, q3, [x9, #32]
        ldr     q4, [x9, #64]
        bit     v5.16b, v0.16b, v19.16b
        bit     v6.16b, v1.16b, v19.16b
        bit     v7.16b, v2.16b, v19.16b
        bit     v8.16b, v3.16b, v19.16b
        bit     v9.16b, v4.16b, v19.16b
        ldp     q0, q1, [x9, #80]
        ldp     q2, q3, [x9, #112]
        ldr     q4, [x9, #144]
        bit     v10.16b, v0.16b, v19.16b
        bit     v11.16b, v1.16b, v19.16b
        bit     v12.16b, v2.16b, v19.16b
        bit     v13.16b, v3.16b, v19.16b
        bit     v14.16b, v4.16b, v19.16b
        sub     v17.2d, v17.2d, v18.2d
        add     x9, x9, #320
        subs    x15, x15, #1
        b.ne    Lp521_jscalarmul_alt_kp_n1_3
        shl     v0.2d, v31.2d, #4
        shl     v1.2d, v30.2d, #4
        sub     v15.2d, v0.2d, v10.2d
        sub     v16.2d, v0.2d, v11.2d
        sub     v17.2d, v0.2d, v12.2d
        sub     v18.2d, v1.2d, v13.2d
        sub     v19.2d, v0.2d, v14.2d
        shl     v20.2d, v31.2d, #3
        shl     v21.2d, v30.2d, #3
        and     v0.16b, v15.16b, v20.16b
        and     v1.16b, v16.16b, v20.16b
        and     v2.16b, v17.16b, v20.16b
        and     v3.16b, v18.16b, v21.16b
        and     v4.16b, v19.16b, v20.16b
        sub     v15.2d, v15.2d, v0.2d
        sub     v16.2d, v16.2d, v1.2d
        sub     v17.2d, v17.2d, v2.2d
        sub     v18.2d, v18.2d, v3.2d
        sub     v19.2d, v19.2d, v4.2d
        usra    v1.2d, v15.2d, #58
        usra    v2.2d, v16.2d, #58
        usra    v3.2d, v17.2d, #58
        ushl    v18.2d, v18.2d, v28.2d
        ushr    v19.2d, v19.2d, #58
        add     v4.2d, v4.2d, v18.2d
        ext     v19.16b, v18.16b, v19.16b, #8
        add     v0.2d, v0.2d, v19.2d
        neg     x13, x13
        dup     v20.2d, x13
        bit     v10.16b, v0.16b, v20.16b
        bit     v11.16b, v1.16b, v20.16b
        bit     v12.16b, v2.16b, v20.16b
        bit     v13.16b, v3.16b, v20.16b
        bit     v14.16b, v4.16b, v20.16b
        stp     q5, q6, [x14]
        stp     q7, q8, [x14, #32]
        str     q9, [x14, #64]
        stp     q10, q11, [x14, #80]
        stp     q12, q13, [x14, #112]
        str     q14, [x14, #144]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_alt_kp_lookup)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmul_alt_main)

        .balign 64
Lp521_jscalarmul_alt_main:
        CFI_START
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
        mov     x29, sp
        .cfi_def_cfa_register x29
        mov     x9, sp
        sub     x10, x9, #4, lsl #12
        sub     x10, x10, #576
        and     sp, x10, #0xfffffffffffff800
        add     x10, sp, #720
        str     x0, [x10]

// The input point as R-forms. The top limb takes only bits 464-520, so
// the R-forms are carried for any input, with values the coordinates
// mod 2^521 (exact for reduced coordinates)

        add     x4, sp, #3904
        ldp     x5, x6, [x2, #0]
        ldp     x7, x8, [x2, #16]
        ldp     x9, x10, [x2, #32]
        ldp     x11, x12, [x2, #48]
        ldr     x13, [x2, #64]
        ubfiz   x14, x5, #3, #58
        extr    x15, x10, x9, #34
        ubfiz   x15, x15, #3, #58
        stp     x14, x15, [x4, #0]
        extr    x14, x6, x5, #58
        ubfiz   x14, x14, #3, #58
        extr    x15, x11, x10, #28
        ubfiz   x15, x15, #3, #58
        stp     x14, x15, [x4, #16]
        extr    x14, x7, x6, #52
        ubfiz   x14, x14, #3, #58
        extr    x15, x12, x11, #22
        ubfiz   x15, x15, #3, #58
        stp     x14, x15, [x4, #32]
        extr    x14, x8, x7, #46
        ubfiz   x14, x14, #3, #58
        extr    x15, x13, x12, #16
        ubfiz   x15, x15, #3, #57
        stp     x14, x15, [x4, #48]
        extr    x14, x9, x8, #40
        ubfiz   x14, x14, #3, #58
        stp     x14, xzr, [x4, #64]
        add     x4, sp, #3984
        ldp     x5, x6, [x2, #72]
        ldp     x7, x8, [x2, #88]
        ldp     x9, x10, [x2, #104]
        ldp     x11, x12, [x2, #120]
        ldr     x13, [x2, #136]
        ubfiz   x14, x5, #3, #58
        extr    x15, x10, x9, #34
        ubfiz   x15, x15, #3, #58
        stp     x14, x15, [x4, #0]
        extr    x14, x6, x5, #58
        ubfiz   x14, x14, #3, #58
        extr    x15, x11, x10, #28
        ubfiz   x15, x15, #3, #58
        stp     x14, x15, [x4, #16]
        extr    x14, x7, x6, #52
        ubfiz   x14, x14, #3, #58
        extr    x15, x12, x11, #22
        ubfiz   x15, x15, #3, #58
        stp     x14, x15, [x4, #32]
        extr    x14, x8, x7, #46
        ubfiz   x14, x14, #3, #58
        extr    x15, x13, x12, #16
        ubfiz   x15, x15, #3, #57
        stp     x14, x15, [x4, #48]
        extr    x14, x9, x8, #40
        ubfiz   x14, x14, #3, #58
        stp     x14, xzr, [x4, #64]
        add     x4, sp, #4064
        ldp     x5, x6, [x2, #144]
        ldp     x7, x8, [x2, #160]
        ldp     x9, x10, [x2, #176]
        ldp     x11, x12, [x2, #192]
        ldr     x13, [x2, #208]
        ubfiz   x14, x5, #3, #58
        extr    x15, x10, x9, #34
        ubfiz   x15, x15, #3, #58
        stp     x14, x15, [x4, #0]
        extr    x14, x6, x5, #58
        ubfiz   x14, x14, #3, #58
        extr    x15, x11, x10, #28
        ubfiz   x15, x15, #3, #58
        stp     x14, x15, [x4, #16]
        extr    x14, x7, x6, #52
        ubfiz   x14, x14, #3, #58
        extr    x15, x12, x11, #22
        ubfiz   x15, x15, #3, #58
        stp     x14, x15, [x4, #32]
        extr    x14, x8, x7, #46
        ubfiz   x14, x14, #3, #58
        extr    x15, x13, x12, #16
        ubfiz   x15, x15, #3, #57
        stp     x14, x15, [x4, #48]
        extr    x14, x9, x8, #40
        ubfiz   x14, x14, #3, #58
        stp     x14, xzr, [x4, #64]

// Recode the scalar: k = scalar mod n_521, K = k or n_521 - k (odd),
// E = K DIV 2 + 2^521 and for each 6-bit digit of E (the top one first)
// the table index and the negation flag (which also accounts for the
// negations by the doublings and additions and for the alternating
// signs of the table entries); the flag for the final negation

        ldr     x14, [x1, #64]
        lsr     x15, x14, #9
        add     x15, x15, #1
        movz    x2, #0x9bf7
        movk    x2, #0x6ec7, lsl #16
        movk    x2, #0x48e1, lsl #32
        movk    x2, #0x4490, lsl #48
        mul     x6, x2, x15
        movz    x3, #0xb851
        movk    x3, #0x7663, lsl #16
        movk    x3, #0x3647, lsl #32
        movk    x3, #0xc44a, lsl #48
        mul     x7, x3, x15
        movz    x4, #0x5a2f
        movk    x4, #0x8f6, lsl #16
        movk    x4, #0xfeb7, lsl #32
        movk    x4, #0x8033, lsl #48
        mul     x8, x4, x15
        movz    x5, #0x6994
        movk    x5, #0x40d0, lsl #16
        movk    x5, #0x787c, lsl #32
        movk    x5, #0xae79, lsl #48
        mul     x9, x5, x15
        lsl     x10, x15, #2
        add     x10, x10, x15
        umulh   x13, x2, x15
        adds    x7, x7, x13
        umulh   x13, x3, x15
        adcs    x8, x8, x13
        umulh   x13, x4, x15
        adcs    x9, x9, x13
        umulh   x13, x5, x15
        adc     x10, x10, x13
        ldp     x12, x13, [x1]
        adds    x6, x6, x12
        adcs    x7, x7, x13
        ldp     x12, x13, [x1, #16]
        adcs    x8, x8, x12
        adcs    x9, x9, x13
        ldp     x13, x11, [x1, #32]
        adcs    x10, x10, x13
        adcs    x11, x11, xzr
        ldp     x12, x13, [x1, #48]
        adcs    x12, x12, xzr
        adcs    x13, x13, xzr
        orr     x14, x14, #0xfffffffffffffe00
        adcs    x14, x14, xzr
        csetm   x15, cc
        and     x2, x2, x15
        subs    x6, x6, x2
        and     x3, x3, x15
        sbcs    x7, x7, x3
        and     x4, x4, x15
        sbcs    x8, x8, x4
        and     x5, x5, x15
        sbcs    x9, x9, x5
        mov     x2, #5
        and     x2, x2, x15
        sbcs    x10, x10, x2
        sbcs    x11, x11, xzr
        sbcs    x12, x12, xzr
        sbcs    x13, x13, xzr
        sbc     x14, x14, xzr
        and     x14, x14, #0x1ff
        movz    x0, #0x6409
        movk    x0, #0x9138, lsl #16
        movk    x0, #0xb71e, lsl #32
        movk    x0, #0xbb6f, lsl #48
        subs    x1, x0, x6
        movz    x0, #0x47ae
        movk    x0, #0x899c, lsl #16
        movk    x0, #0xc9b8, lsl #32
        movk    x0, #0x3bb5, lsl #48
        sbcs    x2, x0, x7
        movz    x0, #0xa5d0
        movk    x0, #0xf709, lsl #16
        movk    x0, #0x148, lsl #32
        movk    x0, #0x7fcc, lsl #48
        sbcs    x3, x0, x8
        movz    x0, #0x966b
        movk    x0, #0xbf2f, lsl #16
        movk    x0, #0x8783, lsl #32
        movk    x0, #0x5186, lsl #48
        sbcs    x4, x0, x9
        mov     x0, #-6
        sbcs    x5, x0, x10
        mov     x0, #-1
        sbcs    x15, x0, x11
        sbcs    x16, x0, x12
        sbcs    x17, x0, x13
        mov     x0, #0x1ff
        sbc     x0, x0, x14
        tst     x6, #1
        csel    x6, x1, x6, eq
        csel    x7, x2, x7, eq
        csel    x8, x3, x8, eq
        csel    x9, x4, x9, eq
        csel    x10, x5, x10, eq
        csel    x11, x15, x11, eq
        csel    x12, x16, x12, eq
        csel    x13, x17, x13, eq
        csel    x14, x0, x14, eq
        csetm   x0, eq
        add     x1, sp, #720
        str     x0, [x1, #40]
        extr    x1, x7, x6, #1
        extr    x2, x8, x7, #1
        extr    x3, x9, x8, #1
        extr    x4, x10, x9, #1
        extr    x5, x11, x10, #1
        extr    x15, x12, x11, #1
        extr    x16, x13, x12, #1
        extr    x17, x14, x13, #1
        lsr     x0, x14, #1
        orr     x0, x0, #0x200
        add     x6, sp, #1, lsl #12
        add     x6, x6, #2368
        stp     x1, x2, [x6]
        stp     x3, x4, [x6, #16]
        stp     x5, x15, [x6, #32]
        stp     x16, x17, [x6, #48]
        stp     x0, xzr, [x6, #64]
        mov     x3, #516
        mov     x15, xzr
        mov     x8, xzr
        add     x5, sp, #1, lsl #12
        add     x5, x5, #2448
Lp521_jscalarmul_alt_kp_ct_rec:
        lsr     x7, x3, #6
        and     x9, x3, #63
        add     x7, x6, x7, lsl #3
        ldp     x10, x11, [x7]
        lsr     x10, x10, x9
        lsl     x11, x11, #1
        mvn     x9, x9
        lsl     x11, x11, x9
        orr     x10, x10, x11
        and     x10, x10, #63
        ubfx    x11, x10, #5, #1
        sub     x12, x11, #1
        eor     x12, x12, x10
        and     x12, x12, #31
        eor     x13, x11, #1
        and     x14, x12, #1
        eor     x13, x13, x14
        eor     x13, x13, x8
        strb    w12, [x5], #1
        strb    w13, [x5], #1
        and     x8, x15, #1
        add     x15, x15, #1
        subs    x3, x3, #6
        b.pl    Lp521_jscalarmul_alt_kp_ct_rec

// The constants of the leaf routines, and 0 and 1 as R-forms

        mov     x9, #-6
        fmov    d23, x9
        mov     x10, #1
        fmov    d24, x10
        movi    v25.2d, #0
        movi    v26.2d, #0
        movz    x11, #0xd800, lsl #48
        mov     v26.d[1], x11
        mov     x9, #-20
        movk    x9, #0x4fff, lsl #48
        dup     v27.2d, x9
        mov     x10, #-58
        fmov    d28, x10
        mov     x11, #-57
        mov     v28.d[1], x11
        movn    x9, #0xfc00, lsl #48
        fmov    d29, x9
        fmov    d30, x9
        movn    x10, #0xfe00, lsl #48
        mov     v30.d[1], x10
        dup     v31.2d, x9
        movi    v5.2d, #0
        mov     x11, #8
        fmov    d6, x11
        add     x10, sp, #816
        stp     q5, q5, [x10]
        stp     q5, q5, [x10, #32]
        str     q5, [x10, #64]
        add     x10, sp, #3824
        stp     q6, q5, [x10]
        stp     q5, q5, [x10, #32]
        str     q5, [x10, #64]
        add     x10, sp, #1, lsl #12
        add     x10, x10, #1008
        stp     q6, q5, [x10]
        stp     q5, q5, [x10, #32]
        str     q5, [x10, #64]
        add     x10, sp, #1, lsl #12
        add     x10, x10, #1088
        stp     q6, q5, [x10]
        stp     q5, q5, [x10, #32]
        str     q5, [x10, #64]
        add     x10, sp, #4, lsl #12
        add     x10, x10, #416
        stp     q6, q5, [x10]
        stp     q5, q5, [x10, #32]
        str     q5, [x10, #64]
        add     x10, sp, #4, lsl #12
        add     x10, x10, #496
        stp     q6, q5, [x10]
        stp     q5, q5, [x10, #32]
        str     q5, [x10, #64]
        add     x2, sp, #368

// The table: a co-Z doubling and 31 co-Z additions give the odd
// multiples, which are then scaled to the common denominator; then the
// entry of the top digit and the start state

        cmp     sp, #1
        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x1, sp, #4064
        add     x4, sp, #896
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_ss)
        add     x1, sp, #3984
        add     x4, sp, #1, lsl #12
        add     x4, x4, #48
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_ss)
        add     x0, sp, #3904
        add     x1, sp, #1, lsl #12
        add     x1, x1, #48
        add     x4, sp, #1, lsl #12
        add     x4, x4, #128
        add     x5, sp, #1, lsl #12
        add     x5, x5, #208
        CFI_BL(Lp521_jscalarmul_alt_kp_vlin_uv0)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #128
        add     x1, sp, #1, lsl #12
        add     x1, x1, #208
        add     x4, sp, #1, lsl #12
        add     x4, x4, #288
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #288
        add     x4, sp, #1, lsl #12
        add     x4, x4, #368
        CFI_BL(Lp521_jscalarmul_alt_kp_vlin_24)
        add     x0, sp, #3984
        add     x4, sp, #1, lsl #12
        add     x4, x4, #1408
        CFI_BL(Lp521_jscalarmul_alt_kp_vlin_24)
        add     x0, sp, #3904
        add     x1, sp, #1, lsl #12
        add     x1, x1, #448
        add     x4, sp, #1, lsl #12
        add     x4, x4, #528
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        add     x1, sp, #1, lsl #12
        add     x1, x1, #528
        add     x4, sp, #1, lsl #12
        add     x4, x4, #2624
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_ss)
        add     x9, sp, #1, lsl #12
        add     x9, x9, #2624
        ldp     q5, q6, [x9]
        ldp     q7, q16, [x9, #32]
        ldr     q17, [x9, #64]
        shl     v5.2d, v5.2d, #1
        neg     v0.2d, v5.2d
        shl     v6.2d, v6.2d, #1
        neg     v1.2d, v6.2d
        shl     v7.2d, v7.2d, #1
        neg     v2.2d, v7.2d
        shl     v16.2d, v16.2d, #1
        neg     v3.2d, v16.2d
        shl     v17.2d, v17.2d, #1
        neg     v4.2d, v17.2d
        add     x0, sp, #1, lsl #12
        add     x0, x0, #368
        add     x1, sp, #1, lsl #12
        add     x1, x1, #448
        add     x4, sp, #1, lsl #12
        add     x4, x4, #608
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x0, sp, #1, lsl #12
        add     x0, x0, #2624
        add     x1, sp, #1, lsl #12
        add     x1, x1, #608
        add     x4, sp, #1, lsl #12
        add     x4, x4, #928
        CFI_BL(Lp521_jscalarmul_alt_kp_vlin_sub)
        add     x1, sp, #1, lsl #12
        add     x1, x1, #928
        add     x4, sp, #1, lsl #12
        add     x4, x4, #2704
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_ss)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #528
        add     x1, sp, #1, lsl #12
        add     x1, x1, #928
        add     x4, sp, #1, lsl #12
        add     x4, x4, #2784
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        add     x9, sp, #1, lsl #12
        add     x9, x9, #2704
        ldp     q5, q6, [x9]
        ldp     q7, q16, [x9, #32]
        ldr     q17, [x9, #64]
        neg     v0.2d, v5.2d
        neg     v1.2d, v6.2d
        neg     v2.2d, v7.2d
        neg     v3.2d, v16.2d
        neg     v4.2d, v17.2d
        add     x0, sp, #1, lsl #12
        add     x0, x0, #608
        add     x1, sp, #1, lsl #12
        add     x1, x1, #2784
        add     x4, sp, #1, lsl #12
        add     x4, x4, #768
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x0, sp, #1, lsl #12
        add     x0, x0, #2704
        add     x1, sp, #1, lsl #12
        add     x1, x1, #768
        add     x4, sp, #1, lsl #12
        add     x4, x4, #848
        CFI_BL(Lp521_jscalarmul_alt_kp_vlin_sub)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #2624
        add     x1, sp, #1, lsl #12
        add     x1, x1, #2784
        add     x4, sp, #1, lsl #12
        add     x4, x4, #608
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        add     x1, sp, #1, lsl #12
        add     x1, x1, #848
        add     x4, sp, #1, lsl #12
        add     x4, x4, #688
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_ss)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #688
        add     x1, sp, #1, lsl #12
        add     x1, x1, #608
        add     x4, sp, #1, lsl #12
        add     x4, x4, #2864
        CFI_BL(Lp521_jscalarmul_alt_kp_vlin_sub)
        add     x9, sp, #1, lsl #12
        add     x9, x9, #608
        ldp     q5, q6, [x9]
        ldp     q7, q16, [x9, #32]
        ldr     q17, [x9, #64]
        neg     v0.2d, v5.2d
        neg     v1.2d, v6.2d
        neg     v2.2d, v7.2d
        neg     v3.2d, v16.2d
        neg     v4.2d, v17.2d
        add     x9, sp, #1, lsl #12
        add     x9, x9, #688
        ldp     q5, q6, [x9]
        ldp     q7, q16, [x9, #32]
        ldr     q17, [x9, #64]
        sub     v0.2d, v0.2d, v5.2d
        sub     v1.2d, v1.2d, v6.2d
        sub     v2.2d, v2.2d, v7.2d
        sub     v3.2d, v3.2d, v16.2d
        sub     v4.2d, v4.2d, v17.2d
        add     x0, sp, #1, lsl #12
        add     x0, x0, #768
        add     x1, sp, #1, lsl #12
        add     x1, x1, #2864
        add     x4, sp, #1, lsl #12
        add     x4, x4, #2944
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x0, sp, #1, lsl #12
        add     x0, x0, #2944
        add     x1, sp, #1, lsl #12
        add     x1, x1, #608
        add     x4, sp, #1, lsl #12
        add     x4, x4, #928
        CFI_BL(Lp521_jscalarmul_alt_kp_vlin_sub)
        add     x28, sp, #1, lsl #12
        add     x28, x28, #2944
        .balign 16
Lp521_jscalarmul_alt_kp_ct_fwd:
        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x1, sp, #1, lsl #12
        add     x1, x1, #928
        add     x4, sp, #1, lsl #12
        add     x4, x4, #768
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_ss)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #848
        add     x1, sp, #1, lsl #12
        add     x1, x1, #928
        add     x4, x28, #160
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        add     x9, sp, #1, lsl #12
        add     x9, x9, #768
        ldp     q5, q6, [x9]
        ldp     q7, q16, [x9, #32]
        ldr     q17, [x9, #64]
        mov     v0.16b, v5.16b
        mov     v1.16b, v6.16b
        mov     v2.16b, v7.16b
        mov     v3.16b, v16.16b
        mov     v4.16b, v17.16b
        add     x0, sp, #1, lsl #12
        add     x0, x0, #608
        add     x1, x28, #160
        add     x4, x28, #80
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x0, x28, #80
        add     x1, sp, #1, lsl #12
        add     x1, x1, #768
        add     x4, sp, #1, lsl #12
        add     x4, x4, #848
        CFI_BL(Lp521_jscalarmul_alt_kp_vlin_add)
        add     x0, x28, #0
        add     x1, x28, #160
        add     x4, sp, #1, lsl #12
        add     x4, x4, #608
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        add     x1, sp, #1, lsl #12
        add     x1, x1, #848
        add     x4, sp, #1, lsl #12
        add     x4, x4, #688
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_ss)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #688
        add     x1, sp, #1, lsl #12
        add     x1, x1, #608
        add     x4, x28, #240
        CFI_BL(Lp521_jscalarmul_alt_kp_vlin_sub)
        add     x9, sp, #1, lsl #12
        add     x9, x9, #608
        ldp     q5, q6, [x9]
        ldp     q7, q16, [x9, #32]
        ldr     q17, [x9, #64]
        neg     v0.2d, v5.2d
        neg     v1.2d, v6.2d
        neg     v2.2d, v7.2d
        neg     v3.2d, v16.2d
        neg     v4.2d, v17.2d
        add     x9, sp, #1, lsl #12
        add     x9, x9, #688
        ldp     q5, q6, [x9]
        ldp     q7, q16, [x9, #32]
        ldr     q17, [x9, #64]
        sub     v0.2d, v0.2d, v5.2d
        sub     v1.2d, v1.2d, v6.2d
        sub     v2.2d, v2.2d, v7.2d
        sub     v3.2d, v3.2d, v16.2d
        sub     v4.2d, v4.2d, v17.2d
        add     x0, sp, #1, lsl #12
        add     x0, x0, #768
        add     x1, x28, #240
        add     x4, x28, #320
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x0, x28, #320
        add     x1, sp, #1, lsl #12
        add     x1, x1, #608
        add     x4, sp, #1, lsl #12
        add     x4, x4, #928
        CFI_BL(Lp521_jscalarmul_alt_kp_vlin_sub)
        add     x28, x28, #320
        add     x1, sp, #1, lsl #12
        add     x1, x1, #928
        add     x4, sp, #1, lsl #12
        add     x4, x4, #768
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_ss)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #848
        add     x1, sp, #1, lsl #12
        add     x1, x1, #928
        add     x4, x28, #160
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        add     x9, sp, #1, lsl #12
        add     x9, x9, #768
        ldp     q5, q6, [x9]
        ldp     q7, q16, [x9, #32]
        ldr     q17, [x9, #64]
        neg     v0.2d, v5.2d
        neg     v1.2d, v6.2d
        neg     v2.2d, v7.2d
        neg     v3.2d, v16.2d
        neg     v4.2d, v17.2d
        add     x0, sp, #1, lsl #12
        add     x0, x0, #608
        add     x1, x28, #160
        add     x4, x28, #80
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x0, x28, #80
        add     x1, sp, #1, lsl #12
        add     x1, x1, #768
        add     x4, sp, #1, lsl #12
        add     x4, x4, #848
        CFI_BL(Lp521_jscalarmul_alt_kp_vlin_sub)
        add     x0, x28, #0
        add     x1, x28, #160
        add     x4, sp, #1, lsl #12
        add     x4, x4, #608
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        add     x1, sp, #1, lsl #12
        add     x1, x1, #848
        add     x4, sp, #1, lsl #12
        add     x4, x4, #688
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_ss)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #688
        add     x1, sp, #1, lsl #12
        add     x1, x1, #608
        add     x4, x28, #240
        CFI_BL(Lp521_jscalarmul_alt_kp_vlin_sub)
        add     x9, sp, #1, lsl #12
        add     x9, x9, #608
        ldp     q5, q6, [x9]
        ldp     q7, q16, [x9, #32]
        ldr     q17, [x9, #64]
        neg     v0.2d, v5.2d
        neg     v1.2d, v6.2d
        neg     v2.2d, v7.2d
        neg     v3.2d, v16.2d
        neg     v4.2d, v17.2d
        add     x9, sp, #1, lsl #12
        add     x9, x9, #688
        ldp     q5, q6, [x9]
        ldp     q7, q16, [x9, #32]
        ldr     q17, [x9, #64]
        sub     v0.2d, v0.2d, v5.2d
        sub     v1.2d, v1.2d, v6.2d
        sub     v2.2d, v2.2d, v7.2d
        sub     v3.2d, v3.2d, v16.2d
        sub     v4.2d, v4.2d, v17.2d
        add     x0, sp, #1, lsl #12
        add     x0, x0, #768
        add     x1, x28, #240
        add     x4, x28, #320
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x0, x28, #320
        add     x1, sp, #1, lsl #12
        add     x1, x1, #608
        add     x4, sp, #1, lsl #12
        add     x4, x4, #928
        CFI_BL(Lp521_jscalarmul_alt_kp_vlin_sub)
        add     x28, x28, #320
        add     x9, sp, #4, lsl #12
        add     x9, x9, #256
        cmp     x28, x9
        b.ne    Lp521_jscalarmul_alt_kp_ct_fwd
        cmp     sp, #1
        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x0, sp, #1, lsl #12
        add     x0, x0, #848
        add     x1, sp, #1, lsl #12
        add     x1, x1, #928
        add     x4, sp, #1, lsl #12
        add     x4, x4, #768
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        add     x9, sp, #1, lsl #12
        add     x9, x9, #768
        ldp     q5, q6, [x9]
        ldp     q7, q16, [x9, #32]
        ldr     q17, [x9, #64]
        mov     v0.16b, v5.16b
        mov     v1.16b, v6.16b
        mov     v2.16b, v7.16b
        mov     v3.16b, v16.16b
        mov     v4.16b, v17.16b
        add     x0, sp, #1, lsl #12
        add     x0, x0, #1008
        add     x1, x28, #160
        add     x4, x28, #80
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        .balign 16
Lp521_jscalarmul_alt_kp_ct_bwd:
        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x0, sp, #1, lsl #12
        add     x0, x0, #1088
        add     x1, x28, #240
        add     x4, sp, #1, lsl #12
        add     x4, x4, #1008
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        add     x27, sp, #816
        tst     xzr, xzr
        add     x0, x28, #0
        add     x1, sp, #1, lsl #12
        add     x1, x1, #1008
        add     x4, sp, #1, lsl #12
        add     x4, x4, #1088
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        cmp     sp, #1
        add     x0, x28, #80
        add     x1, sp, #1, lsl #12
        add     x1, x1, #1168
        add     x4, x28, #0
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #1008
        sub     x1, x28, #160
        add     x4, x28, #80
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        sub     x28, x28, #320
        add     x9, sp, #1, lsl #12
        add     x9, x9, #2304
        cmp     x28, x9
        b.ne    Lp521_jscalarmul_alt_kp_ct_bwd
        cmp     sp, #1
        add     x9, sp, #1, lsl #12
        add     x9, x9, #2624
        add     x11, sp, #1, lsl #12
        add     x11, x11, #2448
        ldrb    w12, [x11]
        ldrb    w13, [x11, #1]
        add     x14, sp, #3664
        CFI_BL(Lp521_jscalarmul_alt_kp_lookup)
        cmp     sp, #1
        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x0, sp, #1, lsl #12
        add     x0, x0, #48
        add     x1, sp, #1, lsl #12
        add     x1, x1, #448
        add     x4, sp, #896
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        add     x0, sp, #4064
        add     x1, sp, #1, lsl #12
        add     x1, x1, #1408
        add     x4, sp, #1, lsl #12
        add     x4, x4, #1248
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #1248
        add     x1, sp, #1, lsl #12
        add     x1, x1, #1008
        add     x4, sp, #1, lsl #12
        add     x4, x4, #1328
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #1328
        add     x1, sp, #1, lsl #12
        add     x1, x1, #1248
        add     x4, sp, #1, lsl #12
        add     x4, x4, #1568
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        add     x0, sp, #3664
        add     x1, sp, #1, lsl #12
        add     x1, x1, #1568
        add     x4, sp, #2064
        add     x5, sp, #2144
        CFI_BL(Lp521_jscalarmul_alt_kp_vlin_uv0)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #1568
        add     x4, sp, #1, lsl #12
        add     x4, x4, #1648
        CFI_BL(Lp521_jscalarmul_alt_kp_vlin_24)
        add     x0, sp, #3744
        mov     x1, x0
        add     x4, sp, #1, lsl #12
        add     x4, x4, #2048
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #2048
        add     x1, sp, #1, lsl #12
        add     x1, x1, #1088
        add     x4, sp, #1824
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        add     x9, sp, #3664
        add     x10, sp, #1744
        ldp     x11, x12, [x9]
        ldp     x13, x14, [x9, #16]
        stp     x11, x12, [x10]
        stp     x13, x14, [x10, #16]
        ldp     x11, x12, [x9, #32]
        ldp     x13, x14, [x9, #48]
        stp     x11, x12, [x10, #32]
        stp     x13, x14, [x10, #48]
        ldp     x11, x12, [x9, #64]
        stp     x11, x12, [x10, #64]
        add     x9, sp, #3744
        add     x10, sp, #1904
        ldp     x11, x12, [x9]
        ldp     x13, x14, [x9, #16]
        stp     x11, x12, [x10]
        stp     x13, x14, [x10, #16]
        ldp     x11, x12, [x9, #32]
        ldp     x13, x14, [x9, #48]
        stp     x11, x12, [x10, #32]
        stp     x13, x14, [x10, #48]
        ldp     x11, x12, [x9, #64]
        stp     x11, x12, [x10, #64]
        add     x9, sp, #3824
        add     x10, sp, #1984
        ldp     x11, x12, [x9]
        ldp     x13, x14, [x9, #16]
        stp     x11, x12, [x10]
        stp     x13, x14, [x10, #16]
        ldp     x11, x12, [x9, #32]
        ldp     x13, x14, [x9, #48]
        stp     x11, x12, [x10, #32]
        stp     x13, x14, [x10, #48]
        ldp     x11, x12, [x9, #64]
        stp     x11, x12, [x10, #64]

// The 86 windows: each one looks up the table entry of its digit,
// and does five doublings and then a doubling and a mixed addition

        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x1, sp, #1904
        add     x4, sp, #1, lsl #12
        add     x4, x4, #1808
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_ss)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #1808
        add     x4, sp, #1, lsl #12
        add     x4, x4, #1888
        CFI_BL(Lp521_jscalarmul_alt_kp_vlin_24)
        add     x10, sp, #720
        add     x11, sp, #1, lsl #12
        add     x11, x11, #2624
        add     x12, sp, #1, lsl #12
        add     x12, x12, #2450
        str     x11, [x10, #16]
        str     x12, [x10, #24]
        mov     x11, #86
        str     x11, [x10, #32]
        .balign 64
Lp521_jscalarmul_alt_kp_win:
        add     x10, sp, #720
        ldr     x9, [x10, #16]
        ldr     x11, [x10, #24]
        ldrb    w12, [x11]
        ldrb    w13, [x11, #1]
        add     x11, x11, #2
        str     x11, [x10, #24]
        add     x14, sp, #3664
        CFI_BL(Lp521_jscalarmul_alt_kp_lookup)
        cmp     sp, #1
        mov     x28, #5
        .balign 16
Lp521_jscalarmul_alt_kp_dbl:
        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x0, sp, #2064
        add     x1, sp, #2144
        add     x4, sp, #2224
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        add     x9, sp, #2224
        ldp     q0, q1, [x9]
        ldp     q2, q3, [x9, #32]
        ldr     q4, [x9, #64]
        add     x9, sp, #1824
        ldp     q18, q19, [x9]
        ldp     q20, q21, [x9, #32]
        ldr     q8, [x9, #64]
        sub     v0.2d, v0.2d, v18.2d
        sub     v1.2d, v1.2d, v19.2d
        sub     v2.2d, v2.2d, v20.2d
        sub     v3.2d, v3.2d, v21.2d
        sub     v4.2d, v4.2d, v8.2d
        add     x0, sp, #1744
        add     x1, sp, #2224
        add     x4, sp, #2304
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x1, sp, #2304
        add     x4, sp, #2384
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_ss)
        add     x9, sp, #2384
        ldp     q5, q6, [x9]
        ldp     q7, q16, [x9, #32]
        ldr     q17, [x9, #64]
        shl     v0.2d, v5.2d, #1
        add     v0.2d, v0.2d, v5.2d
        neg     v0.2d, v0.2d
        shl     v1.2d, v6.2d, #1
        add     v1.2d, v1.2d, v6.2d
        neg     v1.2d, v1.2d
        shl     v2.2d, v7.2d, #1
        add     v2.2d, v2.2d, v7.2d
        neg     v2.2d, v2.2d
        shl     v3.2d, v16.2d, #1
        add     v3.2d, v3.2d, v16.2d
        neg     v3.2d, v3.2d
        shl     v4.2d, v17.2d, #1
        add     v4.2d, v4.2d, v17.2d
        neg     v4.2d, v4.2d
        add     x27, sp, #1744
        tst     xzr, xzr
        add     x1, sp, #2224
        add     x4, sp, #2464
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_ss)
        cmp     sp, #1
        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x0, sp, #2304
        add     x1, sp, #2464
        add     x4, sp, #2544
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        add     x27, sp, #2544
        tst     xzr, xzr
        add     x0, sp, #1904
        add     x1, sp, #1984
        add     x4, sp, #1824
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        cmp     sp, #1
        add     x1, sp, #1904
        add     x4, sp, #1984
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_ss)
        add     x0, sp, #2464
        add     x1, sp, #1904
        add     x3, sp, #2304
        add     x4, sp, #2064
        add     x5, sp, #2144
        CFI_BL(Lp521_jscalarmul_alt_kp_lin_uv)
        subs    x28, x28, #1
        b.ne    Lp521_jscalarmul_alt_kp_dbl
        cmp     sp, #1
        add     x0, sp, #2064
        add     x1, sp, #2144
        add     x4, sp, #2224
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        add     x9, sp, #2224
        ldp     q0, q1, [x9]
        ldp     q2, q3, [x9, #32]
        ldr     q4, [x9, #64]
        add     x9, sp, #1824
        ldp     q18, q19, [x9]
        ldp     q20, q21, [x9, #32]
        ldr     q8, [x9, #64]
        sub     v0.2d, v0.2d, v18.2d
        sub     v1.2d, v1.2d, v19.2d
        sub     v2.2d, v2.2d, v20.2d
        sub     v3.2d, v3.2d, v21.2d
        sub     v4.2d, v4.2d, v8.2d
        add     x0, sp, #1744
        add     x1, sp, #2224
        add     x4, sp, #2304
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x1, sp, #2304
        add     x4, sp, #2384
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_ss)
        add     x9, sp, #2384
        ldp     q5, q6, [x9]
        ldp     q7, q16, [x9, #32]
        ldr     q17, [x9, #64]
        shl     v0.2d, v5.2d, #1
        add     v0.2d, v0.2d, v5.2d
        neg     v0.2d, v0.2d
        shl     v1.2d, v6.2d, #1
        add     v1.2d, v1.2d, v6.2d
        neg     v1.2d, v1.2d
        shl     v2.2d, v7.2d, #1
        add     v2.2d, v2.2d, v7.2d
        neg     v2.2d, v2.2d
        shl     v3.2d, v16.2d, #1
        add     v3.2d, v3.2d, v16.2d
        neg     v3.2d, v3.2d
        shl     v4.2d, v17.2d, #1
        add     v4.2d, v4.2d, v17.2d
        neg     v4.2d, v4.2d
        add     x27, sp, #1744
        tst     xzr, xzr
        add     x1, sp, #2224
        add     x4, sp, #2464
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_ss)
        cmp     sp, #1
        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x0, sp, #1904
        add     x1, sp, #1984
        add     x4, sp, #2544
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        add     x0, sp, #2304
        add     x1, sp, #2464
        add     x4, sp, #1984
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        add     x27, sp, #2544
        tst     xzr, xzr
        add     x0, sp, #1984
        add     x1, sp, #1984
        add     x4, sp, #1824
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        cmp     sp, #1
        add     x0, sp, #3744
        add     x1, sp, #1984
        add     x4, sp, #2624
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        add     x0, sp, #3664
        add     x1, sp, #2624
        add     x4, sp, #2704
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        add     x9, sp, #1744
        ldp     q5, q6, [x9]
        ldp     q7, q16, [x9, #32]
        ldr     q17, [x9, #64]
        neg     v0.2d, v5.2d
        neg     v1.2d, v6.2d
        neg     v2.2d, v7.2d
        neg     v3.2d, v16.2d
        neg     v4.2d, v17.2d
        add     x27, sp, #816
        tst     xzr, xzr
        add     x0, sp, #2704
        add     x1, sp, #2624
        add     x4, sp, #2784
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        cmp     sp, #1
        add     x9, sp, #1904
        ldp     q5, q6, [x9]
        ldp     q7, q16, [x9, #32]
        ldr     q17, [x9, #64]
        neg     v0.2d, v5.2d
        neg     v1.2d, v6.2d
        neg     v2.2d, v7.2d
        neg     v3.2d, v16.2d
        neg     v4.2d, v17.2d
        add     x1, sp, #2864
        add     x4, sp, #2944
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_ss)
        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x1, sp, #2944
        add     x4, sp, #3024
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_ss)
        add     x0, sp, #2784
        add     x1, sp, #3024
        add     x4, sp, #3104
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        add     x0, sp, #1744
        add     x1, sp, #3024
        add     x4, sp, #3184
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        add     x0, sp, #3184
        add     x1, sp, #1904
        add     x4, sp, #3264
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        CFI_BL(Lp521_jscalarmul_alt_kp_linA)
        add     x0, sp, #3424
        add     x1, sp, #2944
        add     x4, sp, #3344
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        add     x9, sp, #3344
        ldp     q0, q1, [x9]
        ldp     q2, q3, [x9, #32]
        ldr     q4, [x9, #64]
        add     x27, sp, #816
        tst     xzr, xzr
        add     x0, sp, #3424
        add     x1, sp, #3584
        add     x4, sp, #1824
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        cmp     sp, #1
        CFI_BL(Lp521_jscalarmul_alt_kp_linB)
        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x0, sp, #1984
        add     x1, sp, #2864
        add     x4, sp, #1824
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        add     x1, sp, #1904
        add     x4, sp, #1984
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_ss)
        add     x10, sp, #720
        ldr     x11, [x10, #32]
        subs    x11, x11, #1
        str     x11, [x10, #32]
        b.ne    Lp521_jscalarmul_alt_kp_win
        cmp     sp, #1

// Map the result back by the inverse scaling, negate it if needed and
// reduce it fully into the output

        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x0, sp, #1744
        add     x1, sp, #1, lsl #12
        add     x1, x1, #1728
        add     x4, sp, #896
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        add     x0, sp, #1904
        add     x1, sp, #1, lsl #12
        add     x1, x1, #1968
        add     x4, sp, #1, lsl #12
        add     x4, x4, #2128
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        add     x0, sp, #1984
        add     x1, sp, #1, lsl #12
        add     x1, x1, #1648
        add     x4, sp, #1, lsl #12
        add     x4, x4, #2208
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        add     x0, sp, #896
        add     x1, sp, #896
        add     x4, sp, #1, lsl #12
        add     x4, x4, #2288
        CFI_BL(Lp521_jscalarmul_alt_kp_leaf_rr)
        add     x10, sp, #720
        ldr     x19, [x10]
        ldr     x21, [x10, #40]
        add     x20, sp, #1, lsl #12
        add     x20, x20, #2128
        ldp     x2, x3, [x20]
        ldp     x4, x5, [x20, #16]
        ldp     x6, x7, [x20, #32]
        ldp     x8, x9, [x20, #48]
        ldr     x10, [x20, #64]
        lsr     x11, x2, #3
        lsl     x12, x6, #49
        lsr     x13, x6, #15
        lsl     x14, x10, #37
        lsr     x15, x10, #27
        lsl     x16, x5, #25
        lsr     x17, x5, #39
        lsl     x1, x9, #13
        lsr     x0, x9, #51
        adds    x11, x11, x4, lsl #55
        lsr     x22, x4, #9
        adcs    x12, x12, x22
        lsl     x22, x8, #43
        adcs    x13, x13, x22
        lsr     x22, x8, #21
        adcs    x14, x14, x22
        lsl     x22, x3, #31
        adcs    x15, x15, x22
        lsr     x22, x3, #33
        adcs    x16, x16, x22
        lsl     x22, x7, #19
        adcs    x17, x17, x22
        lsr     x22, x7, #45
        adcs    x1, x1, x22
        adc     x0, x0, xzr
        lsr     x2, x0, #9
        orr     x0, x0, #0xfffffffffffffe00
        cmp     xzr, xzr
        adcs    x11, x11, x2
        adcs    x12, x12, xzr
        adcs    x13, x13, xzr
        adcs    x14, x14, xzr
        adcs    x15, x15, xzr
        adcs    x16, x16, xzr
        adcs    x17, x17, xzr
        adcs    x1, x1, xzr
        adcs    x0, x0, xzr
        sbcs    x11, x11, xzr
        sbcs    x12, x12, xzr
        sbcs    x13, x13, xzr
        sbcs    x14, x14, xzr
        sbcs    x15, x15, xzr
        sbcs    x16, x16, xzr
        sbcs    x17, x17, xzr
        sbcs    x1, x1, xzr
        sbc     x0, x0, xzr
        and     x0, x0, #0x1ff
        stp     x11, x12, [x19]
        stp     x13, x14, [x19, #16]
        stp     x15, x16, [x19, #32]
        stp     x17, x1, [x19, #48]
        str     x0, [x19, #64]
        add     x20, x20, #80
        add     x19, x19, #72
        ldp     x2, x3, [x20]
        ldp     x4, x5, [x20, #16]
        ldp     x6, x7, [x20, #32]
        ldp     x8, x9, [x20, #48]
        ldr     x10, [x20, #64]
        lsr     x11, x2, #3
        lsl     x12, x6, #49
        lsr     x13, x6, #15
        lsl     x14, x10, #37
        lsr     x15, x10, #27
        lsl     x16, x5, #25
        lsr     x17, x5, #39
        lsl     x1, x9, #13
        lsr     x0, x9, #51
        adds    x11, x11, x4, lsl #55
        lsr     x22, x4, #9
        adcs    x12, x12, x22
        lsl     x22, x8, #43
        adcs    x13, x13, x22
        lsr     x22, x8, #21
        adcs    x14, x14, x22
        lsl     x22, x3, #31
        adcs    x15, x15, x22
        lsr     x22, x3, #33
        adcs    x16, x16, x22
        lsl     x22, x7, #19
        adcs    x17, x17, x22
        lsr     x22, x7, #45
        adcs    x1, x1, x22
        adc     x0, x0, xzr
        lsr     x2, x0, #9
        orr     x0, x0, #0xfffffffffffffe00
        cmp     xzr, xzr
        adcs    x11, x11, x2
        adcs    x12, x12, xzr
        adcs    x13, x13, xzr
        adcs    x14, x14, xzr
        adcs    x15, x15, xzr
        adcs    x16, x16, xzr
        adcs    x17, x17, xzr
        adcs    x1, x1, xzr
        adcs    x0, x0, xzr
        sbcs    x11, x11, xzr
        sbcs    x12, x12, xzr
        sbcs    x13, x13, xzr
        sbcs    x14, x14, xzr
        sbcs    x15, x15, xzr
        sbcs    x16, x16, xzr
        sbcs    x17, x17, xzr
        sbcs    x1, x1, xzr
        sbc     x0, x0, xzr
        and     x0, x0, #0x1ff
        orr     x2, x11, x12
        orr     x3, x13, x14
        orr     x4, x15, x16
        orr     x5, x17, x1
        orr     x2, x2, x3
        orr     x4, x4, x5
        orr     x2, x2, x0
        orr     x2, x2, x4
        cmp     x2, xzr
        csetm   x2, ne
        and     x2, x2, x21
        and     x3, x2, #0x1ff
        eor     x11, x11, x2
        eor     x12, x12, x2
        eor     x13, x13, x2
        eor     x14, x14, x2
        eor     x15, x15, x2
        eor     x16, x16, x2
        eor     x17, x17, x2
        eor     x1, x1, x2
        eor     x0, x0, x3
        stp     x11, x12, [x19]
        stp     x13, x14, [x19, #16]
        stp     x15, x16, [x19, #32]
        stp     x17, x1, [x19, #48]
        str     x0, [x19, #64]
        add     x20, x20, #80
        add     x19, x19, #72
        ldp     x2, x3, [x20]
        ldp     x4, x5, [x20, #16]
        ldp     x6, x7, [x20, #32]
        ldp     x8, x9, [x20, #48]
        ldr     x10, [x20, #64]
        lsr     x11, x2, #3
        lsl     x12, x6, #49
        lsr     x13, x6, #15
        lsl     x14, x10, #37
        lsr     x15, x10, #27
        lsl     x16, x5, #25
        lsr     x17, x5, #39
        lsl     x1, x9, #13
        lsr     x0, x9, #51
        adds    x11, x11, x4, lsl #55
        lsr     x22, x4, #9
        adcs    x12, x12, x22
        lsl     x22, x8, #43
        adcs    x13, x13, x22
        lsr     x22, x8, #21
        adcs    x14, x14, x22
        lsl     x22, x3, #31
        adcs    x15, x15, x22
        lsr     x22, x3, #33
        adcs    x16, x16, x22
        lsl     x22, x7, #19
        adcs    x17, x17, x22
        lsr     x22, x7, #45
        adcs    x1, x1, x22
        adc     x0, x0, xzr
        lsr     x2, x0, #9
        orr     x0, x0, #0xfffffffffffffe00
        cmp     xzr, xzr
        adcs    x11, x11, x2
        adcs    x12, x12, xzr
        adcs    x13, x13, xzr
        adcs    x14, x14, xzr
        adcs    x15, x15, xzr
        adcs    x16, x16, xzr
        adcs    x17, x17, xzr
        adcs    x1, x1, xzr
        adcs    x0, x0, xzr
        sbcs    x11, x11, xzr
        sbcs    x12, x12, xzr
        sbcs    x13, x13, xzr
        sbcs    x14, x14, xzr
        sbcs    x15, x15, xzr
        sbcs    x16, x16, xzr
        sbcs    x17, x17, xzr
        sbcs    x1, x1, xzr
        sbc     x0, x0, xzr
        and     x0, x0, #0x1ff
        stp     x11, x12, [x19]
        stp     x13, x14, [x19, #16]
        stp     x15, x16, [x19, #32]
        stp     x17, x1, [x19, #48]
        str     x0, [x19, #64]

        mov     sp, x29
        .cfi_def_cfa_register sp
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

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmul_alt_main)

S2N_BN_SIZE_DIRECTIVE(p521_jscalarmul_alt)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
