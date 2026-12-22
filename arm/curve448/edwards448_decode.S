// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Decode compressed 456-bit form of edwards448 point
// Input c[57] (bytes); output function return and z[14]
//
//    extern uint64_t edwards448_decode(uint64_t z[static 14],
//                               const uint8_t c[static 57]);
//
// This interprets the input byte string as a little-endian number
// representing a point (x,y) on the edwards448 curve, encoded as
// 2^455 * x_0 + y where x_0 is the least significant bit of x. It
// returns the full pair of coordinates x (at z) and y (at z+7). The
// return code is 0 for success and 1 for failure, which means that
// the input does not correspond to the encoding of any edwards448
// point. This can happen for three reasons, where y = the lowest
// 455 bits of the input:
//
//  * y >= p_448
//    Input y coordinate is not reduced
//  * (y^2 - 1) / (d_448 * y^2 - 1) has no modular square root
//    There is no x such that (x,y) is on the curve
//  * y^2 = 1 and top bit of input is set
//    Cannot be the canonical encoding of (0,1) or (0,-1)
//
// See "https://datatracker.ietf.org/doc/html/rfc8032#section-5.2.3"
//
// Standard ARM ABI: X0 = z, X1 = c
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(edwards448_decode)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(edwards448_decode)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(edwards448_decode)
        .text
        .balign 4

// Stack layout: field elements (7 words each) in slots of 64 bytes:
//
//   sp +   0  y    the input y
//   sp +  64  u    y^2 - 1
//   sp + 128  v    d_448 * y^2 - 1
//   sp + 192  t    temporary
//   sp + 256  b    w^(2^k - 1) for various k, then the result x
//   sp + 320  d    first the constant d_448, then w^(2^24 - 1)
//   sp + 384  x3   u^3 * v
//   sp + 448  a    w = u^5 * v^3, the base of the power tower
//   sp + 512  c    w^(2^6 - 1)
//   sp + 576  e    w^(2^k - 1) for k = 48, ..., 222

#define NSPACE 640

// Other variables, in registers preserved by the local subroutines

#define res x19
#define sgnbit x20
#define badun x21

// Macros wrapping up calls to the local subroutines

#define mulp(dest,src1,src2)                                          \
        add     x0, sp, dest __LF                                     \
        add     x1, sp, src1 __LF                                     \
        add     x2, sp, src2 __LF                                     \
        CFI_BL(Ledwards448_decode_mul_p448)

#define sqrp(dest,src)                                                \
        add     x0, sp, dest __LF                                     \
        add     x1, sp, src __LF                                      \
        CFI_BL(Ledwards448_decode_sqr_p448)

#define nsqr(dest,n,src)                                              \
        add     x0, sp, dest __LF                                     \
        mov     x1, n __LF                                            \
        add     x2, sp, src __LF                                      \
        CFI_BL(Ledwards448_decode_nsqr_p448)

#define y_ #0
#define u_ #64
#define v_ #128
#define t_ #192
#define b_ #256
#define d_ #320
#define x3_ #384
#define a_ #448
#define c_ #512
#define e_ #576

S2N_BN_SYMBOL(edwards448_decode):
        CFI_START

// Save registers and make room for temporaries

        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x30)
        CFI_DEC_SP(NSPACE)

// Save the return pointer for the end so we can overwrite x0 later

        mov     res, x0

// Load the inputs, using byte operations in case of big-endian setting.
// Let y be the lowest 448 bits of the input and sgnbit the top bit.
// If y >= p_448 or any of bits 448..454 of the input is set (so the
// 455-bit y of RFC 8032 is >= p_448), flag the input as invalid
// already (badun = 1).

        ldrb    w0, [x1]
        lsl     x2, x0, #56
        ldrb    w0, [x1, #1]
        extr    x2, x0, x2, #8
        ldrb    w0, [x1, #2]
        extr    x2, x0, x2, #8
        ldrb    w0, [x1, #3]
        extr    x2, x0, x2, #8
        ldrb    w0, [x1, #4]
        extr    x2, x0, x2, #8
        ldrb    w0, [x1, #5]
        extr    x2, x0, x2, #8
        ldrb    w0, [x1, #6]
        extr    x2, x0, x2, #8
        ldrb    w0, [x1, #7]
        extr    x2, x0, x2, #8

        ldrb    w0, [x1, #8]
        lsl     x3, x0, #56
        ldrb    w0, [x1, #9]
        extr    x3, x0, x3, #8
        ldrb    w0, [x1, #10]
        extr    x3, x0, x3, #8
        ldrb    w0, [x1, #11]
        extr    x3, x0, x3, #8
        ldrb    w0, [x1, #12]
        extr    x3, x0, x3, #8
        ldrb    w0, [x1, #13]
        extr    x3, x0, x3, #8
        ldrb    w0, [x1, #14]
        extr    x3, x0, x3, #8
        ldrb    w0, [x1, #15]
        extr    x3, x0, x3, #8

        ldrb    w0, [x1, #16]
        lsl     x4, x0, #56
        ldrb    w0, [x1, #17]
        extr    x4, x0, x4, #8
        ldrb    w0, [x1, #18]
        extr    x4, x0, x4, #8
        ldrb    w0, [x1, #19]
        extr    x4, x0, x4, #8
        ldrb    w0, [x1, #20]
        extr    x4, x0, x4, #8
        ldrb    w0, [x1, #21]
        extr    x4, x0, x4, #8
        ldrb    w0, [x1, #22]
        extr    x4, x0, x4, #8
        ldrb    w0, [x1, #23]
        extr    x4, x0, x4, #8

        ldrb    w0, [x1, #24]
        lsl     x5, x0, #56
        ldrb    w0, [x1, #25]
        extr    x5, x0, x5, #8
        ldrb    w0, [x1, #26]
        extr    x5, x0, x5, #8
        ldrb    w0, [x1, #27]
        extr    x5, x0, x5, #8
        ldrb    w0, [x1, #28]
        extr    x5, x0, x5, #8
        ldrb    w0, [x1, #29]
        extr    x5, x0, x5, #8
        ldrb    w0, [x1, #30]
        extr    x5, x0, x5, #8
        ldrb    w0, [x1, #31]
        extr    x5, x0, x5, #8

        ldrb    w0, [x1, #32]
        lsl     x6, x0, #56
        ldrb    w0, [x1, #33]
        extr    x6, x0, x6, #8
        ldrb    w0, [x1, #34]
        extr    x6, x0, x6, #8
        ldrb    w0, [x1, #35]
        extr    x6, x0, x6, #8
        ldrb    w0, [x1, #36]
        extr    x6, x0, x6, #8
        ldrb    w0, [x1, #37]
        extr    x6, x0, x6, #8
        ldrb    w0, [x1, #38]
        extr    x6, x0, x6, #8
        ldrb    w0, [x1, #39]
        extr    x6, x0, x6, #8

        ldrb    w0, [x1, #40]
        lsl     x7, x0, #56
        ldrb    w0, [x1, #41]
        extr    x7, x0, x7, #8
        ldrb    w0, [x1, #42]
        extr    x7, x0, x7, #8
        ldrb    w0, [x1, #43]
        extr    x7, x0, x7, #8
        ldrb    w0, [x1, #44]
        extr    x7, x0, x7, #8
        ldrb    w0, [x1, #45]
        extr    x7, x0, x7, #8
        ldrb    w0, [x1, #46]
        extr    x7, x0, x7, #8
        ldrb    w0, [x1, #47]
        extr    x7, x0, x7, #8

        ldrb    w0, [x1, #48]
        lsl     x8, x0, #56
        ldrb    w0, [x1, #49]
        extr    x8, x0, x8, #8
        ldrb    w0, [x1, #50]
        extr    x8, x0, x8, #8
        ldrb    w0, [x1, #51]
        extr    x8, x0, x8, #8
        ldrb    w0, [x1, #52]
        extr    x8, x0, x8, #8
        ldrb    w0, [x1, #53]
        extr    x8, x0, x8, #8
        ldrb    w0, [x1, #54]
        extr    x8, x0, x8, #8
        ldrb    w0, [x1, #55]
        extr    x8, x0, x8, #8

        ldrb    w0, [x1, #56]
        lsr     sgnbit, x0, #7
        and     x9, x0, #0x7f

// y >= p_448 <=> y + 2^224 + 1 >= 2^448

        mov     x11, #0x100000000
        adds    x10, x2, #1
        adcs    x10, x3, xzr
        adcs    x10, x4, xzr
        adcs    x10, x5, x11
        adcs    x10, x6, xzr
        adcs    x10, x7, xzr
        adcs    x10, x8, xzr
        cset    badun, cs
        cmp     x9, xzr
        csinc   badun, badun, xzr, eq

        stp     x2, x3, [sp, y_]
        stp     x4, x5, [sp, #16]
        stp     x6, x7, [sp, #32]
        str     x8, [sp, #48]

// t = y^2, then v = d_448 * y^2 - 1 and u = y^2 - 1, both reduced
// modulo p_448 (for a < p_448, a - 1 then, if that borrows, subtract
// 2^224 + 1, i.e. add p_448 modulo 2^448)

        sqrp(t_,y_)

        mov     x2, #-39082
        mov     x3, #-1
        mov     x5, #0xfffffffeffffffff
        stp     x2, x3, [sp, d_]
        stp     x3, x5, [sp, #336]
        stp     x3, x3, [sp, #352]
        str     x3, [sp, #368]
        mulp(v_,d_,t_)

        ldp     x2, x3, [sp, v_]
        ldp     x4, x5, [sp, #144]
        ldp     x6, x7, [sp, #160]
        ldr     x8, [sp, #176]
        mov     x11, #0x100000000
        subs    x2, x2, #1
        sbcs    x3, x3, xzr
        sbcs    x4, x4, xzr
        sbcs    x5, x5, xzr
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbcs    x8, x8, xzr
        csel    x11, x11, xzr, cc
        sbcs    x2, x2, xzr
        sbcs    x3, x3, xzr
        sbcs    x4, x4, xzr
        sbcs    x5, x5, x11
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbc     x8, x8, xzr
        stp     x2, x3, [sp, v_]
        stp     x4, x5, [sp, #144]
        stp     x6, x7, [sp, #160]
        str     x8, [sp, #176]

        ldp     x2, x3, [sp, t_]
        ldp     x4, x5, [sp, #208]
        ldp     x6, x7, [sp, #224]
        ldr     x8, [sp, #240]
        mov     x11, #0x100000000
        subs    x2, x2, #1
        sbcs    x3, x3, xzr
        sbcs    x4, x4, xzr
        sbcs    x5, x5, xzr
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbcs    x8, x8, xzr
        csel    x11, x11, xzr, cc
        sbcs    x2, x2, xzr
        sbcs    x3, x3, xzr
        sbcs    x4, x4, xzr
        sbcs    x5, x5, x11
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbc     x8, x8, xzr
        stp     x2, x3, [sp, u_]
        stp     x4, x5, [sp, #80]
        stp     x6, x7, [sp, #96]
        str     x8, [sp, #112]

// x3 = u^3 * v and a = w = u^5 * v^3

        mulp(t_,u_,v_)
        sqrp(b_,u_)
        mulp(x3_,b_,t_)
        sqrp(b_,t_)
        mulp(a_,x3_,b_)

// b = w^((p_448 - 3) / 4) = w^(2^446 - 2^222 - 1), via w^(2^k - 1)
// for k = 2, 3, 6, 12, 24, 48, 96, 192, 216, 222, 223 (writing w_k)

        sqrp(t_,a_)
        mulp(b_,t_,a_)          // w_2
        sqrp(t_,b_)
        mulp(b_,t_,a_)          // w_3
        nsqr(t_,#3,b_)
        mulp(c_,t_,b_)          // w_6
        nsqr(t_,#6,c_)
        mulp(d_,t_,c_)          // w_12
        nsqr(t_,#12,d_)
        mulp(d_,t_,d_)          // w_24
        nsqr(t_,#24,d_)
        mulp(e_,t_,d_)          // w_48
        nsqr(t_,#48,e_)
        mulp(e_,t_,e_)          // w_96
        nsqr(t_,#96,e_)
        mulp(e_,t_,e_)          // w_192
        nsqr(t_,#24,e_)
        mulp(e_,t_,d_)          // w_216
        nsqr(t_,#6,e_)
        mulp(e_,t_,c_)          // w_222
        sqrp(t_,e_)
        mulp(b_,t_,a_)          // w_223
        nsqr(t_,#223,b_)
        mulp(b_,t_,e_)          // w_223^(2^223) * w_222

// The candidate square root x = u^3 * v * w^((p_448 - 3) / 4), and
// t = v * x^2, which is u iff (u / v) has a square root

        mulp(b_,x3_,b_)
        sqrp(t_,b_)
        mulp(t_,v_,t_)

// If t =/= u then flag as invalid

        ldp     x2, x3, [sp, t_]
        ldp     x4, x5, [sp, #208]
        ldp     x6, x7, [sp, #224]
        ldr     x8, [sp, #240]
        ldp     x9, x10, [sp, u_]
        eor     x2, x2, x9
        eor     x3, x3, x10
        ldp     x9, x10, [sp, #80]
        eor     x4, x4, x9
        eor     x5, x5, x10
        ldp     x9, x10, [sp, #96]
        eor     x6, x6, x9
        eor     x7, x7, x10
        ldr     x9, [sp, #112]
        eor     x8, x8, x9
        orr     x2, x2, x3
        orr     x4, x4, x5
        orr     x6, x6, x7
        orr     x2, x2, x4
        orr     x6, x6, x8
        orr     x2, x2, x6
        cmp     x2, xzr
        csinc   badun, badun, xzr, eq

// Load x; if x = 0 and sgnbit = 1 then flag as invalid

        ldp     x2, x3, [sp, b_]
        ldp     x4, x5, [sp, #272]
        ldp     x6, x7, [sp, #288]
        ldr     x8, [sp, #304]
        orr     x9, x2, x3
        orr     x10, x4, x5
        orr     x11, x6, x7
        orr     x9, x9, x10
        orr     x11, x11, x8
        orr     x9, x9, x11
        cmp     x9, xzr
        csel    x10, sgnbit, xzr, eq
        orr     badun, badun, x10

// If the parity of x is not sgnbit, negate it (x < p_448 here)

        and     x0, x2, #1
        eor     x0, x0, sgnbit
        mov     x13, #-1
        subs    x9, x13, x2
        sbcs    x10, x13, x3
        sbcs    x11, x13, x4
        mov     x12, #0xfffffffeffffffff
        sbcs    x12, x12, x5
        sbcs    x14, x13, x6
        sbcs    x15, x13, x7
        sbc     x16, x13, x8
        cmp     x0, xzr
        csel    x2, x9, x2, ne
        csel    x3, x10, x3, ne
        csel    x4, x11, x4, ne
        csel    x5, x12, x5, ne
        csel    x6, x14, x6, ne
        csel    x7, x15, x7, ne
        csel    x8, x16, x8, ne

// Write back the final results and return the validity flag

        stp     x2, x3, [res]
        stp     x4, x5, [res, #16]
        stp     x6, x7, [res, #32]
        str     x8, [res, #48]
        ldp     x2, x3, [sp, y_]
        ldp     x4, x5, [sp, #16]
        ldp     x6, x7, [sp, #32]
        ldr     x8, [sp, #48]
        stp     x2, x3, [res, #56]
        stp     x4, x5, [res, #72]
        stp     x6, x7, [res, #88]
        str     x8, [res, #104]

        mov     x0, badun

// Restore stack and registers

        CFI_INC_SP(NSPACE)

        CFI_POP2(x21,x30)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(edwards448_decode)

// *************************************************************
// Local z = x * y, a copy of bignum_mul_p448
// *************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_decode_mul_p448)

Ledwards448_decode_mul_p448:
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

S2N_BN_SIZE_DIRECTIVE(Ledwards448_decode_mul_p448)

// *************************************************************
// Local z = x^2, a copy of bignum_sqr_p448
// *************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_decode_sqr_p448)

Ledwards448_decode_sqr_p448:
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

S2N_BN_SIZE_DIRECTIVE(Ledwards448_decode_sqr_p448)

// *************************************************************
// Local z = 2^n-fold square of x (n >= 1)
// *************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_decode_nsqr_p448)

Ledwards448_decode_nsqr_p448:
        CFI_START
        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x30)
        mov     x19, x0
        mov     x20, x1
        mov     x1, x2
Ledwards448_decode_nsqr_loop:
        mov     x0, x19
        CFI_BL(Ledwards448_decode_sqr_p448)
        mov     x1, x19
        subs    x20, x20, #1
        bne     Ledwards448_decode_nsqr_loop
        CFI_POP2(x21,x30)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_decode_nsqr_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
