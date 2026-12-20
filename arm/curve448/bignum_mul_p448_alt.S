// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Multiply modulo p_448, z := (x * y) mod p_448
// Inputs x[7], y[7]; output z[7]
//
//    extern void bignum_mul_p448_alt(uint64_t z[static 7],
//                                    const uint64_t x[static 7],
//                                    const uint64_t y[static 7]);
//
// Standard ARM ABI: X0 = z, X1 = x, X2 = y
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_mul_p448_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_mul_p448_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_mul_p448_alt)
        .text
        .balign 4

S2N_BN_SYMBOL(bignum_mul_p448_alt):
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

S2N_BN_SIZE_DIRECTIVE(bignum_mul_p448_alt)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
