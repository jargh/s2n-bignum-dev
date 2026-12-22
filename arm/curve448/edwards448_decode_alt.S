// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Decode compressed 456-bit form of edwards448 point
// Input c[57] (bytes); output function return and z[14]
//
//    extern uint64_t edwards448_decode_alt(uint64_t z[static 14],
//                                   const uint8_t c[static 57]);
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

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(edwards448_decode_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(edwards448_decode_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(edwards448_decode_alt)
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
        CFI_BL(Ledwards448_decode_alt_mul_p448)

#define sqrp(dest,src)                                                \
        add     x0, sp, dest __LF                                     \
        add     x1, sp, src __LF                                      \
        CFI_BL(Ledwards448_decode_alt_sqr_p448)

#define nsqr(dest,n,src)                                              \
        add     x0, sp, dest __LF                                     \
        mov     x1, n __LF                                            \
        add     x2, sp, src __LF                                      \
        CFI_BL(Ledwards448_decode_alt_nsqr_p448)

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

S2N_BN_SYMBOL(edwards448_decode_alt):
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

S2N_BN_SIZE_DIRECTIVE(edwards448_decode_alt)

// *************************************************************
// Local z = x * y, a copy of bignum_mul_p448_alt
// *************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_decode_alt_mul_p448)

Ledwards448_decode_alt_mul_p448:
        CFI_START

// Save registers

        CFI_PUSH2N(x19,x20,48)
        CFI_STACKSAVE2X(x21,x22,16,24)
        CFI_STACKSAVE2X(x23,x24,32,40)

// Main computation
//
// The 14-word product of x and y is formed by operand scanning, one row
// x * y[i] at a time.
//
// The product 2^448 * h + l is then reduced using the special form of
// p_448 = 2^448 - 2^224 - 1. With theta = 2^224, 2^448 == theta + 1
// (mod p_448), so writing h = c + theta * d with c, d < 2^224,
// 2^448 * h == h + theta * d + rot(h), where rot(h) = d + theta * c is h
// rotated by 224 bits, formed with extr. Three carry chains compute
// s = l + h + rot(h) + theta * d = 2^448 * e + t with e <= 3. Adding
// (e + 1) * (theta + 1) to t carries out of 448 bits exactly when
// t + e * (theta + 1) >= p_448, and otherwise theta + 1 is subtracted
// again by a masked subtraction, giving the fully reduced result. This
// works for any inputs < 2^448, whether or not they are reduced mod p_448.
//
// The instructions appear in the natural order of this description, with
// the products formed just before they are used, and the register
// allocation is arbitrary.

        ldp     x3, x4, [x1]
        ldp     x5, x6, [x1, #16]
        ldp     x7, x8, [x1, #32]
        ldr     x1, [x1, #48]
        ldr     x9, [x2]
        mul     x10, x3, x9
        umulh   x11, x3, x9
        mul     x12, x4, x9
        adds    x11, x12, x11
        umulh   x12, x4, x9
        mul     x13, x5, x9
        adcs    x12, x13, x12
        umulh   x13, x5, x9
        mul     x14, x6, x9
        adcs    x13, x14, x13
        umulh   x14, x6, x9
        mul     x15, x7, x9
        adcs    x14, x15, x14
        umulh   x15, x7, x9
        mul     x16, x8, x9
        adcs    x15, x16, x15
        umulh   x16, x8, x9
        mul     x17, x1, x9
        adcs    x16, x17, x16
        umulh   x9, x1, x9
        adc     x9, x9, xzr
        ldr     x17, [x2, #8]
        mul     x19, x3, x17
        adds    x11, x11, x19
        mul     x19, x4, x17
        adcs    x12, x12, x19
        mul     x19, x5, x17
        adcs    x13, x13, x19
        mul     x19, x6, x17
        adcs    x14, x14, x19
        mul     x19, x7, x17
        adcs    x15, x15, x19
        mul     x19, x8, x17
        adcs    x16, x16, x19
        mul     x19, x1, x17
        adcs    x9, x9, x19
        adc     x19, xzr, xzr
        umulh   x20, x3, x17
        adds    x12, x12, x20
        umulh   x20, x4, x17
        adcs    x13, x13, x20
        umulh   x20, x5, x17
        adcs    x14, x14, x20
        umulh   x20, x6, x17
        adcs    x15, x15, x20
        umulh   x20, x7, x17
        adcs    x16, x16, x20
        umulh   x20, x8, x17
        adcs    x9, x9, x20
        umulh   x17, x1, x17
        adc     x17, x19, x17
        ldr     x19, [x2, #16]
        mul     x20, x3, x19
        adds    x12, x12, x20
        mul     x20, x4, x19
        adcs    x13, x13, x20
        mul     x20, x5, x19
        adcs    x14, x14, x20
        mul     x20, x6, x19
        adcs    x15, x15, x20
        mul     x20, x7, x19
        adcs    x16, x16, x20
        mul     x20, x8, x19
        adcs    x9, x9, x20
        mul     x20, x1, x19
        adcs    x17, x17, x20
        adc     x20, xzr, xzr
        umulh   x21, x3, x19
        adds    x13, x13, x21
        umulh   x21, x4, x19
        adcs    x14, x14, x21
        umulh   x21, x5, x19
        adcs    x15, x15, x21
        umulh   x21, x6, x19
        adcs    x16, x16, x21
        umulh   x21, x7, x19
        adcs    x9, x9, x21
        umulh   x21, x8, x19
        adcs    x17, x17, x21
        umulh   x19, x1, x19
        adc     x19, x20, x19
        ldr     x20, [x2, #24]
        mul     x21, x3, x20
        adds    x13, x13, x21
        mul     x21, x4, x20
        adcs    x14, x14, x21
        mul     x21, x5, x20
        adcs    x15, x15, x21
        mul     x21, x6, x20
        adcs    x16, x16, x21
        mul     x21, x7, x20
        adcs    x9, x9, x21
        mul     x21, x8, x20
        adcs    x17, x17, x21
        mul     x21, x1, x20
        adcs    x19, x19, x21
        adc     x21, xzr, xzr
        umulh   x22, x3, x20
        adds    x14, x14, x22
        umulh   x22, x4, x20
        adcs    x15, x15, x22
        umulh   x22, x5, x20
        adcs    x16, x16, x22
        umulh   x22, x6, x20
        adcs    x9, x9, x22
        umulh   x22, x7, x20
        adcs    x17, x17, x22
        umulh   x22, x8, x20
        adcs    x19, x19, x22
        umulh   x20, x1, x20
        adc     x20, x21, x20
        ldr     x21, [x2, #32]
        mul     x22, x3, x21
        adds    x14, x14, x22
        mul     x22, x4, x21
        adcs    x15, x15, x22
        mul     x22, x5, x21
        adcs    x16, x16, x22
        mul     x22, x6, x21
        adcs    x9, x9, x22
        mul     x22, x7, x21
        adcs    x17, x17, x22
        mul     x22, x8, x21
        adcs    x19, x19, x22
        mul     x22, x1, x21
        adcs    x20, x20, x22
        adc     x22, xzr, xzr
        umulh   x23, x3, x21
        adds    x15, x15, x23
        umulh   x23, x4, x21
        adcs    x16, x16, x23
        umulh   x23, x5, x21
        adcs    x9, x9, x23
        umulh   x23, x6, x21
        adcs    x17, x17, x23
        umulh   x23, x7, x21
        adcs    x19, x19, x23
        umulh   x23, x8, x21
        adcs    x20, x20, x23
        umulh   x21, x1, x21
        adc     x21, x22, x21
        ldr     x22, [x2, #40]
        mul     x23, x3, x22
        adds    x15, x15, x23
        mul     x23, x4, x22
        adcs    x16, x16, x23
        mul     x23, x5, x22
        adcs    x9, x9, x23
        mul     x23, x6, x22
        adcs    x17, x17, x23
        mul     x23, x7, x22
        adcs    x19, x19, x23
        mul     x23, x8, x22
        adcs    x20, x20, x23
        mul     x23, x1, x22
        adcs    x21, x21, x23
        adc     x23, xzr, xzr
        umulh   x24, x3, x22
        adds    x16, x16, x24
        umulh   x24, x4, x22
        adcs    x9, x9, x24
        umulh   x24, x5, x22
        adcs    x17, x17, x24
        umulh   x24, x6, x22
        adcs    x19, x19, x24
        umulh   x24, x7, x22
        adcs    x20, x20, x24
        umulh   x24, x8, x22
        adcs    x21, x21, x24
        umulh   x22, x1, x22
        adc     x22, x23, x22
        ldr     x2, [x2, #48]
        mul     x23, x3, x2
        adds    x16, x16, x23
        mul     x23, x4, x2
        adcs    x9, x9, x23
        mul     x23, x5, x2
        adcs    x17, x17, x23
        mul     x23, x6, x2
        adcs    x19, x19, x23
        mul     x23, x7, x2
        adcs    x20, x20, x23
        mul     x23, x8, x2
        adcs    x21, x21, x23
        mul     x23, x1, x2
        adcs    x22, x22, x23
        adc     x23, xzr, xzr
        umulh   x3, x3, x2
        adds    x3, x9, x3
        umulh   x4, x4, x2
        adcs    x4, x17, x4
        umulh   x5, x5, x2
        adcs    x5, x19, x5
        umulh   x6, x6, x2
        adcs    x6, x20, x6
        umulh   x7, x7, x2
        adcs    x7, x21, x7
        umulh   x8, x8, x2
        adcs    x8, x22, x8
        umulh   x1, x1, x2
        adc     x1, x23, x1
        extr    x2, x7, x6, #32
        extr    x9, x8, x7, #32
        extr    x17, x1, x8, #32
        extr    x19, x3, x1, #32
        extr    x20, x4, x3, #32
        extr    x21, x5, x4, #32
        extr    x22, x6, x5, #32
        and     x23, x6, #0xffffffff00000000
        adds    x3, x10, x3
        adcs    x4, x11, x4
        adcs    x5, x12, x5
        adcs    x6, x13, x6
        adcs    x10, x14, x7
        adcs    x11, x15, x8
        adcs    x12, x16, x1
        adc     x13, xzr, xzr
        adds    x2, x3, x2
        adcs    x3, x4, x9
        adcs    x4, x5, x17
        adcs    x5, x6, x19
        adcs    x6, x10, x20
        adcs    x9, x11, x21
        adcs    x10, x12, x22
        adc     x11, x13, xzr
        adds    x5, x5, x23
        adcs    x6, x6, x7
        adcs    x7, x9, x8
        adcs    x1, x10, x1
        adc     x8, x11, xzr
        add     x8, x8, #1
        lsl     x9, x8, #32
        adds    x2, x2, x8
        adcs    x3, x3, xzr
        adcs    x4, x4, xzr
        adcs    x5, x5, x9
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adcs    x1, x1, xzr
        csetm   x8, cc
        and     x9, x8, #0x100000000
        and     x8, x8, #0x1
        subs    x2, x2, x8
        sbcs    x3, x3, xzr
        sbcs    x4, x4, xzr
        sbcs    x5, x5, x9
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbc     x1, x1, xzr
        stp     x2, x3, [x0]
        stp     x4, x5, [x0, #16]
        stp     x6, x7, [x0, #32]
        str     x1, [x0, #48]

// Restore registers

        CFI_STACKLOAD2(x23,x24,32)
        CFI_STACKLOAD2(x21,x22,16)
        CFI_POP2N(x19,x20,48)

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_decode_alt_mul_p448)

// *************************************************************
// Local z = x^2, a copy of bignum_sqr_p448_alt
// *************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_decode_alt_sqr_p448)

Ledwards448_decode_alt_sqr_p448:
        CFI_START

// Save registers

        CFI_PUSH2N(x19,x20,48)
        CFI_STACKSAVE2X(x21,x22,16,24)
        CFI_STACKSAVE2X(x23,x24,32,40)

// Main computation
//
// The 14-word square of x is formed from the cross products x[i] * x[j],
// i < j, accumulated row by row, which are then doubled with extr while
// the diagonal products x[i]^2 are added.
//
// The product 2^448 * h + l is then reduced using the special form of
// p_448 = 2^448 - 2^224 - 1. With theta = 2^224, 2^448 == theta + 1
// (mod p_448), so writing h = c + theta * d with c, d < 2^224,
// 2^448 * h == h + theta * d + rot(h), where rot(h) = d + theta * c is h
// rotated by 224 bits, formed with extr. Three carry chains compute
// s = l + h + rot(h) + theta * d = 2^448 * e + t with e <= 3. Adding
// (e + 1) * (theta + 1) to t carries out of 448 bits exactly when
// t + e * (theta + 1) >= p_448, and otherwise theta + 1 is subtracted
// again by a masked subtraction, giving the fully reduced result. This
// works for any inputs < 2^448, whether or not they are reduced mod p_448.
//
// The instructions appear in the natural order of this description, with
// the products formed just before they are used, and the register
// allocation is arbitrary.

        ldp     x3, x4, [x1]
        ldp     x5, x6, [x1, #16]
        ldp     x7, x8, [x1, #32]
        ldr     x1, [x1, #48]
        mul     x9, x4, x3
        umulh   x10, x4, x3
        mul     x11, x5, x3
        adds    x10, x11, x10
        umulh   x11, x5, x3
        mul     x12, x6, x3
        adcs    x11, x12, x11
        umulh   x12, x6, x3
        mul     x13, x7, x3
        adcs    x12, x13, x12
        umulh   x13, x7, x3
        mul     x14, x8, x3
        adcs    x13, x14, x13
        umulh   x14, x8, x3
        mul     x15, x1, x3
        adcs    x14, x15, x14
        umulh   x15, x1, x3
        adc     x15, x15, xzr
        mul     x16, x4, x5
        mul     x17, x4, x6
        mul     x19, x4, x7
        mul     x20, x4, x8
        mul     x21, x4, x1
        adds    x11, x11, x16
        adcs    x12, x12, x17
        adcs    x13, x13, x19
        adcs    x14, x14, x20
        adcs    x15, x15, x21
        adc     x16, xzr, xzr
        umulh   x17, x4, x5
        adds    x12, x12, x17
        umulh   x17, x4, x6
        adcs    x13, x13, x17
        umulh   x17, x4, x7
        adcs    x14, x14, x17
        umulh   x17, x4, x8
        adcs    x15, x15, x17
        umulh   x17, x4, x1
        adc     x16, x16, x17
        mul     x17, x5, x6
        mul     x19, x5, x7
        mul     x20, x5, x8
        mul     x21, x5, x1
        adds    x13, x13, x17
        adcs    x14, x14, x19
        adcs    x15, x15, x20
        adcs    x16, x16, x21
        adc     x17, xzr, xzr
        umulh   x19, x5, x6
        adds    x14, x14, x19
        umulh   x19, x5, x7
        adcs    x15, x15, x19
        umulh   x19, x5, x8
        adcs    x16, x16, x19
        umulh   x19, x5, x1
        adc     x17, x17, x19
        mul     x19, x6, x7
        mul     x20, x6, x8
        mul     x21, x6, x1
        adds    x15, x15, x19
        adcs    x16, x16, x20
        adcs    x17, x17, x21
        adc     x19, xzr, xzr
        umulh   x20, x6, x7
        adds    x16, x16, x20
        umulh   x20, x6, x8
        adcs    x17, x17, x20
        umulh   x20, x6, x1
        adc     x19, x19, x20
        mul     x20, x7, x8
        mul     x21, x7, x1
        adds    x17, x17, x20
        adcs    x19, x19, x21
        adc     x20, xzr, xzr
        umulh   x21, x7, x8
        adds    x19, x19, x21
        umulh   x21, x7, x1
        adc     x20, x20, x21
        mul     x21, x8, x1
        adds    x20, x20, x21
        adc     x21, xzr, xzr
        umulh   x22, x8, x1
        add     x21, x21, x22
        mul     x22, x3, x3
        umulh   x3, x3, x3
        lsl     x23, x9, #1
        adds    x3, x3, x23
        mul     x23, x4, x4
        extr    x9, x10, x9, #63
        adcs    x9, x23, x9
        umulh   x4, x4, x4
        extr    x10, x11, x10, #63
        adcs    x4, x4, x10
        mul     x10, x5, x5
        extr    x11, x12, x11, #63
        adcs    x10, x10, x11
        umulh   x5, x5, x5
        extr    x11, x13, x12, #63
        adcs    x5, x5, x11
        mul     x11, x6, x6
        extr    x12, x14, x13, #63
        adcs    x11, x11, x12
        umulh   x6, x6, x6
        extr    x12, x15, x14, #63
        adcs    x6, x6, x12
        mul     x12, x7, x7
        extr    x13, x16, x15, #63
        adcs    x12, x12, x13
        umulh   x7, x7, x7
        extr    x13, x17, x16, #63
        adcs    x7, x7, x13
        mul     x13, x8, x8
        extr    x14, x19, x17, #63
        adcs    x13, x13, x14
        umulh   x8, x8, x8
        extr    x14, x20, x19, #63
        adcs    x8, x8, x14
        mul     x14, x1, x1
        extr    x15, x21, x20, #63
        adcs    x14, x14, x15
        umulh   x1, x1, x1
        lsr     x15, x21, #63
        adc     x1, x1, x15
        extr    x15, x8, x13, #32
        extr    x16, x14, x8, #32
        extr    x17, x1, x14, #32
        extr    x19, x6, x1, #32
        extr    x20, x12, x6, #32
        extr    x21, x7, x12, #32
        extr    x23, x13, x7, #32
        and     x24, x13, #0xffffffff00000000
        adds    x6, x22, x6
        adcs    x3, x3, x12
        adcs    x7, x9, x7
        adcs    x4, x4, x13
        adcs    x9, x10, x8
        adcs    x5, x5, x14
        adcs    x10, x11, x1
        adc     x11, xzr, xzr
        adds    x6, x6, x15
        adcs    x3, x3, x16
        adcs    x7, x7, x17
        adcs    x4, x4, x19
        adcs    x9, x9, x20
        adcs    x5, x5, x21
        adcs    x10, x10, x23
        adc     x11, x11, xzr
        adds    x4, x4, x24
        adcs    x8, x9, x8
        adcs    x5, x5, x14
        adcs    x1, x10, x1
        adc     x9, x11, xzr
        add     x9, x9, #1
        lsl     x10, x9, #32
        adds    x6, x6, x9
        adcs    x3, x3, xzr
        adcs    x7, x7, xzr
        adcs    x4, x4, x10
        adcs    x8, x8, xzr
        adcs    x5, x5, xzr
        adcs    x1, x1, xzr
        csetm   x9, cc
        and     x10, x9, #0x100000000
        and     x9, x9, #0x1
        subs    x6, x6, x9
        sbcs    x3, x3, xzr
        sbcs    x7, x7, xzr
        sbcs    x4, x4, x10
        sbcs    x8, x8, xzr
        sbcs    x5, x5, xzr
        sbc     x1, x1, xzr
        stp     x6, x3, [x0]
        stp     x7, x4, [x0, #16]
        stp     x8, x5, [x0, #32]
        str     x1, [x0, #48]

// Restore registers

        CFI_STACKLOAD2(x23,x24,32)
        CFI_STACKLOAD2(x21,x22,16)
        CFI_POP2N(x19,x20,48)

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_decode_alt_sqr_p448)

// *************************************************************
// Local z = 2^n-fold square of x (n >= 1)
// *************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_decode_alt_nsqr_p448)

Ledwards448_decode_alt_nsqr_p448:
        CFI_START
        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x30)
        mov     x19, x0
        mov     x20, x1
        mov     x1, x2
Ledwards448_decode_alt_nsqr_loop:
        mov     x0, x19
        CFI_BL(Ledwards448_decode_alt_sqr_p448)
        mov     x1, x19
        subs    x20, x20, #1
        bne     Ledwards448_decode_alt_nsqr_loop
        CFI_POP2(x21,x30)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_decode_alt_nsqr_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
