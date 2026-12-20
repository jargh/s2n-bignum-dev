// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Square modulo p_448, z := (x^2) mod p_448
// Input x[7]; output z[7]
//
//    extern void bignum_sqr_p448_alt(uint64_t z[static 7],
//                                    const uint64_t x[static 7]);
//
// Standard ARM ABI: X0 = z, X1 = x
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_sqr_p448_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_sqr_p448_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_sqr_p448_alt)
        .text
        .balign 4

S2N_BN_SYMBOL(bignum_sqr_p448_alt):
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

S2N_BN_SIZE_DIRECTIVE(bignum_sqr_p448_alt)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
