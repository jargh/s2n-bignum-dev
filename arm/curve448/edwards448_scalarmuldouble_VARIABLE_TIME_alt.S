// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Double scalar multiplication for edwards448, fresh and base point
// Input scalar[7], point[14], bscalar[7]; output res[14]
//
// extern void edwards448_scalarmuldouble_VARIABLE_TIME_alt
//   (uint64_t res[static 14],const uint64_t scalar[static 7],
//    const uint64_t point[static 14],const uint64_t bscalar[static 7]);
//
// Given scalar = n, point = P and bscalar = m, returns res = n * P + m * B
// where B is the standard basepoint for the edwards448 (Ed448) curve of
// RFC 8032. NOT CONSTANT-TIME (for public inputs only).
//
// Standard ARM ABI: X0 = res, X1 = scalar, X2 = point, X3 = bscalar
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(edwards448_scalarmuldouble_VARIABLE_TIME_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(edwards448_scalarmuldouble_VARIABLE_TIME_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(edwards448_scalarmuldouble_VARIABLE_TIME_alt)

        .text
        .balign 4

#define NSPACE 4032

S2N_BN_SYMBOL(edwards448_scalarmuldouble_VARIABLE_TIME_alt):
        CFI_START

        CFI_PUSH2N(x19,x20,96)
        CFI_STACKSAVE2X(x21,x22,16,24)
        CFI_STACKSAVE2X(x23,x24,32,40)
        CFI_STACKSAVE2X(x25,x26,48,56)
        CFI_STACKSAVE2X(x27,x28,64,72)
        CFI_STACKSAVE2X(x29,x30,80,88)
        CFI_DEC_SP(NSPACE)

        str     x0, [sp, #4000]
        str     x2, [sp, #4008]
        add     x4, sp, #1024
        ldp     x5, x6, [x1]
        ldp     x7, x8, [x1, #16]
        ldp     x9, x10, [x1, #32]
        ldr     x1, [x1, #48]
        stp     x5, x6, [x4]
        stp     x7, x8, [x4, #16]
        stp     x9, x10, [x4, #32]
        stp     x1, xzr, [x4, #48]
        add     x4, sp, #1088
        ldp     x5, x6, [x3]
        ldp     x7, x8, [x3, #16]
        ldp     x9, x10, [x3, #32]
        ldr     x3, [x3, #48]
        stp     x5, x6, [x4]
        stp     x7, x8, [x4, #16]
        stp     x9, x10, [x4, #32]
        stp     x3, xzr, [x4, #48]
        add     x0, sp, #3072
        add     x1, sp, #1024
        mov     x2, #5
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_recode)
        add     x0, sp, #3536
        add     x1, sp, #1088
        mov     x2, #8
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_recode)
#if defined(__ELF__)
        adrp    x2, S2N_BN_SYMBOL(edwards448_scalarmuldouble_VARIABLE_TIME_alt_table)
        add     x2, x2, :lo12:S2N_BN_SYMBOL(edwards448_scalarmuldouble_VARIABLE_TIME_alt_table)
#else
        adrp    x2, S2N_BN_SYMBOL(edwards448_scalarmuldouble_VARIABLE_TIME_alt_table)@PAGE
        add     x2, x2, S2N_BN_SYMBOL(edwards448_scalarmuldouble_VARIABLE_TIME_alt_table)@PAGEOFF
#endif
        str     x2, [sp, #4016]
        add     x0, sp, #512
        ldr     x4, [sp, #4008]
        ldp     x5, x6, [x4]
        ldp     x7, x8, [x4, #16]
        ldp     x9, x10, [x4, #32]
        ldr     x11, [x4, #48]
        and     x12, x5, #0xffffffffffffff
        extr    x5, x6, x5, #56
        and     x5, x5, #0xffffffffffffff
        extr    x6, x7, x6, #48
        and     x6, x6, #0xffffffffffffff
        extr    x7, x8, x7, #40
        and     x7, x7, #0xffffffffffffff
        extr    x8, x9, x8, #32
        and     x8, x8, #0xffffffffffffff
        extr    x9, x10, x9, #24
        and     x9, x9, #0xffffffffffffff
        extr    x10, x11, x10, #16
        and     x10, x10, #0xffffffffffffff
        lsr     x11, x11, #8
        stp     x12, x5, [x0]
        stp     x6, x7, [x0, #16]
        stp     x8, x9, [x0, #32]
        stp     x10, x11, [x0, #48]
        ldp     x5, x6, [x4, #56]
        ldp     x7, x8, [x4, #72]
        ldp     x9, x10, [x4, #88]
        ldr     x11, [x4, #104]
        and     x12, x5, #0xffffffffffffff
        extr    x5, x6, x5, #56
        and     x5, x5, #0xffffffffffffff
        extr    x6, x7, x6, #48
        and     x6, x6, #0xffffffffffffff
        extr    x7, x8, x7, #40
        and     x7, x7, #0xffffffffffffff
        extr    x8, x9, x8, #32
        and     x8, x8, #0xffffffffffffff
        extr    x9, x10, x9, #24
        and     x9, x9, #0xffffffffffffff
        extr    x10, x11, x10, #16
        and     x10, x10, #0xffffffffffffff
        lsr     x11, x11, #8
        stp     x12, x5, [x0, #64]
        stp     x6, x7, [x0, #80]
        stp     x8, x9, [x0, #96]
        stp     x10, x11, [x0, #112]
        ldp     x5, x6, [x4]
        ldp     x7, x8, [x4, #16]
        ldp     x9, x10, [x4, #32]
        ldr     x11, [x4, #48]
        and     x12, x5, #0xffffffffffffff
        extr    x5, x6, x5, #56
        and     x5, x5, #0xffffffffffffff
        extr    x6, x7, x6, #48
        and     x6, x6, #0xffffffffffffff
        extr    x7, x8, x7, #40
        and     x7, x7, #0xffffffffffffff
        extr    x8, x9, x8, #32
        and     x8, x8, #0xffffffffffffff
        extr    x9, x10, x9, #24
        and     x9, x9, #0xffffffffffffff
        extr    x10, x11, x10, #16
        and     x10, x10, #0xffffffffffffff
        lsr     x11, x11, #8
        stp     x12, x5, [x0, #384]
        stp     x6, x7, [x0, #400]
        stp     x8, x9, [x0, #416]
        stp     x10, x11, [x0, #432]
        ldp     x5, x6, [x4, #56]
        ldp     x7, x8, [x4, #72]
        ldp     x9, x10, [x4, #88]
        ldr     x4, [x4, #104]
        and     x11, x5, #0xffffffffffffff
        extr    x5, x6, x5, #56
        and     x5, x5, #0xffffffffffffff
        extr    x6, x7, x6, #48
        and     x6, x6, #0xffffffffffffff
        extr    x7, x8, x7, #40
        and     x7, x7, #0xffffffffffffff
        extr    x8, x9, x8, #32
        and     x8, x8, #0xffffffffffffff
        extr    x9, x10, x9, #24
        and     x9, x9, #0xffffffffffffff
        extr    x10, x4, x10, #16
        and     x10, x10, #0xffffffffffffff
        lsr     x4, x4, #8
        stp     x11, x5, [x0, #448]
        stp     x6, x7, [x0, #464]
        stp     x8, x9, [x0, #480]
        stp     x10, x4, [x0, #496]
        mov     x4, #1
        stp     x4, xzr, [x0, #128]
        stp     xzr, xzr, [x0, #144]
        stp     xzr, xzr, [x0, #160]
        stp     xzr, xzr, [x0, #176]
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_tmul)
        movz    x4, #0x6756, lsl #0
        movk    x4, #0xffff, lsl #16
        movk    x4, #0xffff, lsl #32
        movk    x4, #0xff, lsl #48
        mov     x5, #0xffffffffffffff
        mov     x6, #0xffffffffffffff
        mov     x7, #0xffffffffffffff
        mov     x8, #0xfffffffffffffe
        mov     x9, #0xffffffffffffff
        mov     x10, #0xffffffffffffff
        mov     x11, #0xffffffffffffff
        stp     x4, x5, [sp, #128]
        stp     x6, x7, [sp, #144]
        stp     x8, x9, [sp, #160]
        stp     x10, x11, [sp, #176]
        ldp     x4, x5, [x0, #192]
        ldp     x6, x7, [x0, #208]
        ldp     x8, x9, [x0, #224]
        ldp     x10, x11, [x0, #240]
        ldp     x12, x13, [sp, #128]
        ldp     x14, x15, [sp, #144]
        ldp     x16, x17, [sp, #160]
        ldp     x19, x20, [sp, #176]
        add     x21, x4, x8
        add     x22, x5, x9
        add     x23, x6, x10
        add     x24, x7, x11
        add     x25, x12, x16
        add     x26, x13, x17
        add     x27, x14, x19
        add     x28, x15, x20
        stp     x21, x22, [sp, #0]
        stp     x23, x24, [sp, #16]
        stp     x25, x26, [sp, #32]
        stp     x27, x28, [sp, #48]
        mul     x29, x4, x12
        umulh   x4, x4, x12
        mul     x12, x5, x15
        umulh   x5, x5, x15
        subs    x12, x29, x12
        sbc     x5, x4, x5
        mul     x15, x6, x14
        umulh   x6, x6, x14
        subs    x12, x12, x15
        sbc     x5, x5, x6
        mul     x6, x7, x13
        umulh   x7, x7, x13
        subs    x6, x12, x6
        sbc     x5, x5, x7
        mul     x7, x22, x28
        umulh   x12, x22, x28
        mul     x13, x23, x27
        umulh   x14, x23, x27
        adds    x7, x7, x13
        adc     x12, x12, x14
        mul     x13, x24, x26
        umulh   x14, x24, x26
        adds    x7, x7, x13
        adc     x12, x12, x14
        adds    x6, x6, x7
        adc     x5, x5, x12
        subs    x7, x7, x29
        sbc     x4, x12, x4
        mul     x12, x21, x25
        umulh   x13, x21, x25
        adds    x7, x7, x12
        adc     x4, x4, x13
        mul     x12, x8, x16
        umulh   x8, x8, x16
        adds    x6, x6, x12
        adc     x5, x5, x8
        mul     x8, x9, x20
        umulh   x9, x9, x20
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x10, x19
        umulh   x9, x10, x19
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x11, x17
        umulh   x9, x11, x17
        adds    x7, x7, x8
        adc     x4, x4, x9
        and     x8, x6, #0xffffffffffffff
        extr    x5, x5, x6, #56
        and     x6, x7, #0xffffffffffffff
        extr    x4, x4, x7, #56
        ldp     x7, x9, [x0, #192]
        ldp     x10, x11, [sp, #128]
        mul     x12, x7, x11
        umulh   x7, x7, x11
        mul     x11, x9, x10
        umulh   x9, x9, x10
        adds    x10, x12, x11
        adc     x7, x7, x9
        ldp     x9, x11, [x0, #208]
        ldp     x12, x13, [sp, #144]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        subs    x13, x10, x14
        sbc     x9, x7, x9
        mul     x14, x11, x12
        umulh   x11, x11, x12
        subs    x12, x13, x14
        sbc     x9, x9, x11
        ldp     x11, x13, [sp, #16]
        ldp     x14, x15, [sp, #48]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x16, x15
        adc     x11, x11, x13
        adds    x12, x12, x14
        adc     x9, x9, x11
        subs    x10, x14, x10
        sbc     x7, x11, x7
        ldp     x11, x13, [sp, #0]
        ldp     x14, x15, [sp, #32]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x10, x10, x16
        adc     x7, x7, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x11
        adc     x7, x7, x13
        ldp     x11, x13, [x0, #224]
        ldp     x14, x15, [sp, #160]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x12, x12, x16
        adc     x9, x9, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x11, x12, x11
        adc     x9, x9, x13
        ldp     x12, x13, [x0, #240]
        ldp     x14, x15, [sp, #176]
        mul     x16, x12, x15
        umulh   x12, x12, x15
        adds    x10, x10, x16
        adc     x7, x7, x12
        mul     x12, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x12
        adc     x7, x7, x13
        adds    x5, x11, x5
        adc     x9, x9, xzr
        and     x11, x5, #0xffffffffffffff
        extr    x5, x9, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x9, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x10, [x0, #192]
        ldp     x12, x13, [sp, #144]
        ldp     x14, x15, [sp, #128]
        ldp     x16, x17, [x0, #208]
        mul     x19, x7, x12
        umulh   x7, x7, x12
        mul     x12, x10, x15
        umulh   x10, x10, x15
        adds    x12, x19, x12
        adc     x7, x7, x10
        mul     x10, x16, x14
        umulh   x14, x16, x14
        adds    x10, x12, x10
        adc     x7, x7, x14
        mul     x12, x17, x13
        umulh   x13, x17, x13
        subs    x12, x10, x12
        sbc     x13, x7, x13
        ldp     x14, x15, [sp, #16]
        ldp     x16, x17, [sp, #48]
        mul     x19, x15, x17
        umulh   x15, x15, x17
        adds    x12, x12, x19
        adc     x13, x13, x15
        subs    x10, x19, x10
        sbc     x7, x15, x7
        ldp     x15, x17, [sp, #0]
        ldp     x19, x20, [sp, #32]
        mul     x21, x15, x16
        umulh   x15, x15, x16
        adds    x10, x10, x21
        adc     x7, x7, x15
        mul     x15, x17, x20
        umulh   x16, x17, x20
        adds    x10, x10, x15
        adc     x7, x7, x16
        mul     x15, x14, x19
        umulh   x14, x14, x19
        adds    x10, x10, x15
        adc     x7, x7, x14
        ldp     x14, x15, [x0, #224]
        ldp     x16, x17, [sp, #176]
        ldp     x19, x20, [sp, #160]
        ldp     x21, x22, [x0, #240]
        mul     x23, x14, x16
        umulh   x14, x14, x16
        adds    x12, x12, x23
        adc     x13, x13, x14
        mul     x14, x15, x20
        umulh   x15, x15, x20
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x21, x19
        umulh   x15, x21, x19
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x22, x17
        umulh   x15, x22, x17
        adds    x10, x10, x14
        adc     x7, x7, x15
        adds    x5, x12, x5
        adc     x12, x13, xzr
        and     x13, x5, #0xffffffffffffff
        extr    x5, x12, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x10, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x12, [x0, #192]
        ldp     x14, x15, [sp, #144]
        ldp     x16, x17, [x0, #208]
        ldp     x19, x20, [sp, #128]
        mul     x21, x7, x15
        umulh   x7, x7, x15
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x14, x21, x15
        adc     x7, x7, x12
        mul     x12, x16, x20
        umulh   x15, x16, x20
        adds    x12, x14, x12
        adc     x7, x7, x15
        mul     x14, x17, x19
        umulh   x15, x17, x19
        adds    x12, x12, x14
        adc     x7, x7, x15
        ldp     x14, x15, [sp, #0]
        ldp     x16, x17, [sp, #48]
        ldp     x19, x20, [sp, #16]
        ldp     x21, x22, [sp, #32]
        mul     x23, x14, x17
        umulh   x14, x14, x17
        mul     x17, x15, x16
        umulh   x15, x15, x16
        adds    x16, x23, x17
        adc     x14, x14, x15
        mul     x15, x19, x22
        umulh   x17, x19, x22
        adds    x15, x16, x15
        adc     x14, x14, x17
        mul     x16, x20, x21
        umulh   x17, x20, x21
        adds    x15, x15, x16
        adc     x14, x14, x17
        subs    x15, x15, x12
        sbc     x14, x14, x7
        ldp     x16, x17, [x0, #224]
        ldp     x19, x20, [sp, #176]
        ldp     x21, x22, [x0, #240]
        ldp     x23, x24, [sp, #160]
        mul     x25, x16, x20
        umulh   x16, x16, x20
        adds    x12, x12, x25
        adc     x7, x7, x16
        mul     x16, x17, x19
        umulh   x17, x17, x19
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x21, x24
        umulh   x17, x21, x24
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x22, x23
        umulh   x17, x22, x23
        adds    x12, x12, x16
        adc     x7, x7, x17
        adds    x5, x12, x5
        adc     x7, x7, xzr
        and     x12, x5, #0xffffffffffffff
        extr    x5, x7, x5, #56
        stp     x13, x12, [sp, #208]
        adds    x4, x15, x4
        adc     x7, x14, xzr
        and     x12, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        stp     x10, x12, [sp, #240]
        add     x5, x6, x5
        add     x5, x5, x4
        add     x4, x8, x4
        and     x6, x5, #0xffffffffffffff
        lsr     x5, x5, #56
        add     x5, x9, x5
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x11, x4
        stp     x7, x4, [sp, #192]
        stp     x6, x5, [sp, #224]
        add     x1, sp, #1024
        ldp     x4, x5, [x0]
        stp     x4, x5, [x1]
        ldp     x4, x5, [x0, #16]
        stp     x4, x5, [x1, #16]
        ldp     x4, x5, [x0, #32]
        stp     x4, x5, [x1, #32]
        ldp     x4, x5, [x0, #48]
        stp     x4, x5, [x1, #48]
        ldp     x4, x5, [x0, #64]
        stp     x4, x5, [x1, #64]
        ldp     x4, x5, [x0, #80]
        stp     x4, x5, [x1, #80]
        ldp     x4, x5, [x0, #96]
        stp     x4, x5, [x1, #96]
        ldp     x4, x5, [x0, #112]
        stp     x4, x5, [x1, #112]
        ldp     x4, x5, [sp, #192]
        stp     x4, x5, [x1, #128]
        ldp     x4, x5, [sp, #208]
        stp     x4, x5, [x1, #144]
        ldp     x4, x5, [sp, #224]
        stp     x4, x5, [x1, #160]
        ldp     x4, x5, [sp, #240]
        stp     x4, x5, [x1, #176]
        ldp     x4, x5, [x0, #128]
        stp     x4, x5, [x1, #192]
        ldp     x4, x5, [x0, #144]
        stp     x4, x5, [x1, #208]
        ldp     x4, x5, [x0, #160]
        stp     x4, x5, [x1, #224]
        ldp     x4, x5, [x0, #176]
        stp     x4, x5, [x1, #240]
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_dbl)
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_tmul)
        movz    x4, #0x6756, lsl #0
        movk    x4, #0xffff, lsl #16
        movk    x4, #0xffff, lsl #32
        movk    x4, #0xff, lsl #48
        mov     x5, #0xffffffffffffff
        mov     x6, #0xffffffffffffff
        mov     x7, #0xffffffffffffff
        mov     x8, #0xfffffffffffffe
        mov     x9, #0xffffffffffffff
        mov     x10, #0xffffffffffffff
        mov     x11, #0xffffffffffffff
        stp     x4, x5, [sp, #128]
        stp     x6, x7, [sp, #144]
        stp     x8, x9, [sp, #160]
        stp     x10, x11, [sp, #176]
        ldp     x4, x5, [x0, #192]
        ldp     x6, x7, [x0, #208]
        ldp     x8, x9, [x0, #224]
        ldp     x10, x11, [x0, #240]
        ldp     x12, x13, [sp, #128]
        ldp     x14, x15, [sp, #144]
        ldp     x16, x17, [sp, #160]
        ldp     x19, x20, [sp, #176]
        add     x21, x4, x8
        add     x22, x5, x9
        add     x23, x6, x10
        add     x24, x7, x11
        add     x25, x12, x16
        add     x26, x13, x17
        add     x27, x14, x19
        add     x28, x15, x20
        stp     x21, x22, [sp, #0]
        stp     x23, x24, [sp, #16]
        stp     x25, x26, [sp, #32]
        stp     x27, x28, [sp, #48]
        mul     x29, x4, x12
        umulh   x4, x4, x12
        mul     x12, x5, x15
        umulh   x5, x5, x15
        subs    x12, x29, x12
        sbc     x5, x4, x5
        mul     x15, x6, x14
        umulh   x6, x6, x14
        subs    x12, x12, x15
        sbc     x5, x5, x6
        mul     x6, x7, x13
        umulh   x7, x7, x13
        subs    x6, x12, x6
        sbc     x5, x5, x7
        mul     x7, x22, x28
        umulh   x12, x22, x28
        mul     x13, x23, x27
        umulh   x14, x23, x27
        adds    x7, x7, x13
        adc     x12, x12, x14
        mul     x13, x24, x26
        umulh   x14, x24, x26
        adds    x7, x7, x13
        adc     x12, x12, x14
        adds    x6, x6, x7
        adc     x5, x5, x12
        subs    x7, x7, x29
        sbc     x4, x12, x4
        mul     x12, x21, x25
        umulh   x13, x21, x25
        adds    x7, x7, x12
        adc     x4, x4, x13
        mul     x12, x8, x16
        umulh   x8, x8, x16
        adds    x6, x6, x12
        adc     x5, x5, x8
        mul     x8, x9, x20
        umulh   x9, x9, x20
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x10, x19
        umulh   x9, x10, x19
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x11, x17
        umulh   x9, x11, x17
        adds    x7, x7, x8
        adc     x4, x4, x9
        and     x8, x6, #0xffffffffffffff
        extr    x5, x5, x6, #56
        and     x6, x7, #0xffffffffffffff
        extr    x4, x4, x7, #56
        ldp     x7, x9, [x0, #192]
        ldp     x10, x11, [sp, #128]
        mul     x12, x7, x11
        umulh   x7, x7, x11
        mul     x11, x9, x10
        umulh   x9, x9, x10
        adds    x10, x12, x11
        adc     x7, x7, x9
        ldp     x9, x11, [x0, #208]
        ldp     x12, x13, [sp, #144]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        subs    x13, x10, x14
        sbc     x9, x7, x9
        mul     x14, x11, x12
        umulh   x11, x11, x12
        subs    x12, x13, x14
        sbc     x9, x9, x11
        ldp     x11, x13, [sp, #16]
        ldp     x14, x15, [sp, #48]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x16, x15
        adc     x11, x11, x13
        adds    x12, x12, x14
        adc     x9, x9, x11
        subs    x10, x14, x10
        sbc     x7, x11, x7
        ldp     x11, x13, [sp, #0]
        ldp     x14, x15, [sp, #32]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x10, x10, x16
        adc     x7, x7, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x11
        adc     x7, x7, x13
        ldp     x11, x13, [x0, #224]
        ldp     x14, x15, [sp, #160]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x12, x12, x16
        adc     x9, x9, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x11, x12, x11
        adc     x9, x9, x13
        ldp     x12, x13, [x0, #240]
        ldp     x14, x15, [sp, #176]
        mul     x16, x12, x15
        umulh   x12, x12, x15
        adds    x10, x10, x16
        adc     x7, x7, x12
        mul     x12, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x12
        adc     x7, x7, x13
        adds    x5, x11, x5
        adc     x9, x9, xzr
        and     x11, x5, #0xffffffffffffff
        extr    x5, x9, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x9, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x10, [x0, #192]
        ldp     x12, x13, [sp, #144]
        ldp     x14, x15, [sp, #128]
        ldp     x16, x17, [x0, #208]
        mul     x19, x7, x12
        umulh   x7, x7, x12
        mul     x12, x10, x15
        umulh   x10, x10, x15
        adds    x12, x19, x12
        adc     x7, x7, x10
        mul     x10, x16, x14
        umulh   x14, x16, x14
        adds    x10, x12, x10
        adc     x7, x7, x14
        mul     x12, x17, x13
        umulh   x13, x17, x13
        subs    x12, x10, x12
        sbc     x13, x7, x13
        ldp     x14, x15, [sp, #16]
        ldp     x16, x17, [sp, #48]
        mul     x19, x15, x17
        umulh   x15, x15, x17
        adds    x12, x12, x19
        adc     x13, x13, x15
        subs    x10, x19, x10
        sbc     x7, x15, x7
        ldp     x15, x17, [sp, #0]
        ldp     x19, x20, [sp, #32]
        mul     x21, x15, x16
        umulh   x15, x15, x16
        adds    x10, x10, x21
        adc     x7, x7, x15
        mul     x15, x17, x20
        umulh   x16, x17, x20
        adds    x10, x10, x15
        adc     x7, x7, x16
        mul     x15, x14, x19
        umulh   x14, x14, x19
        adds    x10, x10, x15
        adc     x7, x7, x14
        ldp     x14, x15, [x0, #224]
        ldp     x16, x17, [sp, #176]
        ldp     x19, x20, [sp, #160]
        ldp     x21, x22, [x0, #240]
        mul     x23, x14, x16
        umulh   x14, x14, x16
        adds    x12, x12, x23
        adc     x13, x13, x14
        mul     x14, x15, x20
        umulh   x15, x15, x20
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x21, x19
        umulh   x15, x21, x19
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x22, x17
        umulh   x15, x22, x17
        adds    x10, x10, x14
        adc     x7, x7, x15
        adds    x5, x12, x5
        adc     x12, x13, xzr
        and     x13, x5, #0xffffffffffffff
        extr    x5, x12, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x10, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x12, [x0, #192]
        ldp     x14, x15, [sp, #144]
        ldp     x16, x17, [x0, #208]
        ldp     x19, x20, [sp, #128]
        mul     x21, x7, x15
        umulh   x7, x7, x15
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x14, x21, x15
        adc     x7, x7, x12
        mul     x12, x16, x20
        umulh   x15, x16, x20
        adds    x12, x14, x12
        adc     x7, x7, x15
        mul     x14, x17, x19
        umulh   x15, x17, x19
        adds    x12, x12, x14
        adc     x7, x7, x15
        ldp     x14, x15, [sp, #0]
        ldp     x16, x17, [sp, #48]
        ldp     x19, x20, [sp, #16]
        ldp     x21, x22, [sp, #32]
        mul     x23, x14, x17
        umulh   x14, x14, x17
        mul     x17, x15, x16
        umulh   x15, x15, x16
        adds    x16, x23, x17
        adc     x14, x14, x15
        mul     x15, x19, x22
        umulh   x17, x19, x22
        adds    x15, x16, x15
        adc     x14, x14, x17
        mul     x16, x20, x21
        umulh   x17, x20, x21
        adds    x15, x15, x16
        adc     x14, x14, x17
        subs    x15, x15, x12
        sbc     x14, x14, x7
        ldp     x16, x17, [x0, #224]
        ldp     x19, x20, [sp, #176]
        ldp     x21, x22, [x0, #240]
        ldp     x23, x24, [sp, #160]
        mul     x25, x16, x20
        umulh   x16, x16, x20
        adds    x12, x12, x25
        adc     x7, x7, x16
        mul     x16, x17, x19
        umulh   x17, x17, x19
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x21, x24
        umulh   x17, x21, x24
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x22, x23
        umulh   x17, x22, x23
        adds    x12, x12, x16
        adc     x7, x7, x17
        adds    x5, x12, x5
        adc     x7, x7, xzr
        and     x12, x5, #0xffffffffffffff
        extr    x5, x7, x5, #56
        stp     x13, x12, [sp, #208]
        adds    x4, x15, x4
        adc     x7, x14, xzr
        and     x12, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        stp     x10, x12, [sp, #240]
        add     x5, x6, x5
        add     x5, x5, x4
        add     x4, x8, x4
        and     x6, x5, #0xffffffffffffff
        lsr     x5, x5, #56
        add     x5, x9, x5
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x11, x4
        stp     x7, x4, [sp, #192]
        stp     x6, x5, [sp, #224]
        add     x1, sp, #2816
        ldp     x4, x5, [x0]
        stp     x4, x5, [x1]
        ldp     x4, x5, [x0, #16]
        stp     x4, x5, [x1, #16]
        ldp     x4, x5, [x0, #32]
        stp     x4, x5, [x1, #32]
        ldp     x4, x5, [x0, #48]
        stp     x4, x5, [x1, #48]
        ldp     x4, x5, [x0, #64]
        stp     x4, x5, [x1, #64]
        ldp     x4, x5, [x0, #80]
        stp     x4, x5, [x1, #80]
        ldp     x4, x5, [x0, #96]
        stp     x4, x5, [x1, #96]
        ldp     x4, x5, [x0, #112]
        stp     x4, x5, [x1, #112]
        ldp     x4, x5, [sp, #192]
        stp     x4, x5, [x1, #128]
        ldp     x4, x5, [sp, #208]
        stp     x4, x5, [x1, #144]
        ldp     x4, x5, [sp, #224]
        stp     x4, x5, [x1, #160]
        ldp     x4, x5, [sp, #240]
        stp     x4, x5, [x1, #176]
        ldp     x4, x5, [x0, #128]
        stp     x4, x5, [x1, #192]
        ldp     x4, x5, [x0, #144]
        stp     x4, x5, [x1, #208]
        ldp     x4, x5, [x0, #160]
        stp     x4, x5, [x1, #224]
        ldp     x4, x5, [x0, #176]
        stp     x4, x5, [x1, #240]
        ldr     x4, [sp, #4008]
        ldp     x5, x6, [x4]
        ldp     x7, x8, [x4, #16]
        ldp     x9, x10, [x4, #32]
        ldr     x11, [x4, #48]
        and     x12, x5, #0xffffffffffffff
        extr    x5, x6, x5, #56
        and     x5, x5, #0xffffffffffffff
        extr    x6, x7, x6, #48
        and     x6, x6, #0xffffffffffffff
        extr    x7, x8, x7, #40
        and     x7, x7, #0xffffffffffffff
        extr    x8, x9, x8, #32
        and     x8, x8, #0xffffffffffffff
        extr    x9, x10, x9, #24
        and     x9, x9, #0xffffffffffffff
        extr    x10, x11, x10, #16
        and     x10, x10, #0xffffffffffffff
        lsr     x11, x11, #8
        stp     x12, x5, [x0]
        stp     x6, x7, [x0, #16]
        stp     x8, x9, [x0, #32]
        stp     x10, x11, [x0, #48]
        ldp     x5, x6, [x4, #56]
        ldp     x7, x8, [x4, #72]
        ldp     x9, x10, [x4, #88]
        ldr     x11, [x4, #104]
        and     x12, x5, #0xffffffffffffff
        extr    x5, x6, x5, #56
        and     x5, x5, #0xffffffffffffff
        extr    x6, x7, x6, #48
        and     x6, x6, #0xffffffffffffff
        extr    x7, x8, x7, #40
        and     x7, x7, #0xffffffffffffff
        extr    x8, x9, x8, #32
        and     x8, x8, #0xffffffffffffff
        extr    x9, x10, x9, #24
        and     x9, x9, #0xffffffffffffff
        extr    x10, x11, x10, #16
        and     x10, x10, #0xffffffffffffff
        lsr     x11, x11, #8
        stp     x12, x5, [x0, #64]
        stp     x6, x7, [x0, #80]
        stp     x8, x9, [x0, #96]
        stp     x10, x11, [x0, #112]
        ldp     x5, x6, [x4]
        ldp     x7, x8, [x4, #16]
        ldp     x9, x10, [x4, #32]
        ldr     x11, [x4, #48]
        and     x12, x5, #0xffffffffffffff
        extr    x5, x6, x5, #56
        and     x5, x5, #0xffffffffffffff
        extr    x6, x7, x6, #48
        and     x6, x6, #0xffffffffffffff
        extr    x7, x8, x7, #40
        and     x7, x7, #0xffffffffffffff
        extr    x8, x9, x8, #32
        and     x8, x8, #0xffffffffffffff
        extr    x9, x10, x9, #24
        and     x9, x9, #0xffffffffffffff
        extr    x10, x11, x10, #16
        and     x10, x10, #0xffffffffffffff
        lsr     x11, x11, #8
        stp     x12, x5, [x0, #384]
        stp     x6, x7, [x0, #400]
        stp     x8, x9, [x0, #416]
        stp     x10, x11, [x0, #432]
        ldp     x5, x6, [x4, #56]
        ldp     x7, x8, [x4, #72]
        ldp     x9, x10, [x4, #88]
        ldr     x4, [x4, #104]
        and     x11, x5, #0xffffffffffffff
        extr    x5, x6, x5, #56
        and     x5, x5, #0xffffffffffffff
        extr    x6, x7, x6, #48
        and     x6, x6, #0xffffffffffffff
        extr    x7, x8, x7, #40
        and     x7, x7, #0xffffffffffffff
        extr    x8, x9, x8, #32
        and     x8, x8, #0xffffffffffffff
        extr    x9, x10, x9, #24
        and     x9, x9, #0xffffffffffffff
        extr    x10, x4, x10, #16
        and     x10, x10, #0xffffffffffffff
        lsr     x4, x4, #8
        stp     x11, x5, [x0, #448]
        stp     x6, x7, [x0, #464]
        stp     x8, x9, [x0, #480]
        stp     x10, x4, [x0, #496]
        mov     x4, #1
        stp     x4, xzr, [x0, #128]
        stp     xzr, xzr, [x0, #144]
        stp     xzr, xzr, [x0, #160]
        stp     xzr, xzr, [x0, #176]
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_tmul)
        add     x1, sp, #2816
        mov     x2, xzr
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_selp)
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_add)
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_tmul)
        movz    x4, #0x6756, lsl #0
        movk    x4, #0xffff, lsl #16
        movk    x4, #0xffff, lsl #32
        movk    x4, #0xff, lsl #48
        mov     x5, #0xffffffffffffff
        mov     x6, #0xffffffffffffff
        mov     x7, #0xffffffffffffff
        mov     x8, #0xfffffffffffffe
        mov     x9, #0xffffffffffffff
        mov     x10, #0xffffffffffffff
        mov     x11, #0xffffffffffffff
        stp     x4, x5, [sp, #128]
        stp     x6, x7, [sp, #144]
        stp     x8, x9, [sp, #160]
        stp     x10, x11, [sp, #176]
        ldp     x4, x5, [x0, #192]
        ldp     x6, x7, [x0, #208]
        ldp     x8, x9, [x0, #224]
        ldp     x10, x11, [x0, #240]
        ldp     x12, x13, [sp, #128]
        ldp     x14, x15, [sp, #144]
        ldp     x16, x17, [sp, #160]
        ldp     x19, x20, [sp, #176]
        add     x21, x4, x8
        add     x22, x5, x9
        add     x23, x6, x10
        add     x24, x7, x11
        add     x25, x12, x16
        add     x26, x13, x17
        add     x27, x14, x19
        add     x28, x15, x20
        stp     x21, x22, [sp, #0]
        stp     x23, x24, [sp, #16]
        stp     x25, x26, [sp, #32]
        stp     x27, x28, [sp, #48]
        mul     x29, x4, x12
        umulh   x4, x4, x12
        mul     x12, x5, x15
        umulh   x5, x5, x15
        subs    x12, x29, x12
        sbc     x5, x4, x5
        mul     x15, x6, x14
        umulh   x6, x6, x14
        subs    x12, x12, x15
        sbc     x5, x5, x6
        mul     x6, x7, x13
        umulh   x7, x7, x13
        subs    x6, x12, x6
        sbc     x5, x5, x7
        mul     x7, x22, x28
        umulh   x12, x22, x28
        mul     x13, x23, x27
        umulh   x14, x23, x27
        adds    x7, x7, x13
        adc     x12, x12, x14
        mul     x13, x24, x26
        umulh   x14, x24, x26
        adds    x7, x7, x13
        adc     x12, x12, x14
        adds    x6, x6, x7
        adc     x5, x5, x12
        subs    x7, x7, x29
        sbc     x4, x12, x4
        mul     x12, x21, x25
        umulh   x13, x21, x25
        adds    x7, x7, x12
        adc     x4, x4, x13
        mul     x12, x8, x16
        umulh   x8, x8, x16
        adds    x6, x6, x12
        adc     x5, x5, x8
        mul     x8, x9, x20
        umulh   x9, x9, x20
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x10, x19
        umulh   x9, x10, x19
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x11, x17
        umulh   x9, x11, x17
        adds    x7, x7, x8
        adc     x4, x4, x9
        and     x8, x6, #0xffffffffffffff
        extr    x5, x5, x6, #56
        and     x6, x7, #0xffffffffffffff
        extr    x4, x4, x7, #56
        ldp     x7, x9, [x0, #192]
        ldp     x10, x11, [sp, #128]
        mul     x12, x7, x11
        umulh   x7, x7, x11
        mul     x11, x9, x10
        umulh   x9, x9, x10
        adds    x10, x12, x11
        adc     x7, x7, x9
        ldp     x9, x11, [x0, #208]
        ldp     x12, x13, [sp, #144]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        subs    x13, x10, x14
        sbc     x9, x7, x9
        mul     x14, x11, x12
        umulh   x11, x11, x12
        subs    x12, x13, x14
        sbc     x9, x9, x11
        ldp     x11, x13, [sp, #16]
        ldp     x14, x15, [sp, #48]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x16, x15
        adc     x11, x11, x13
        adds    x12, x12, x14
        adc     x9, x9, x11
        subs    x10, x14, x10
        sbc     x7, x11, x7
        ldp     x11, x13, [sp, #0]
        ldp     x14, x15, [sp, #32]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x10, x10, x16
        adc     x7, x7, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x11
        adc     x7, x7, x13
        ldp     x11, x13, [x0, #224]
        ldp     x14, x15, [sp, #160]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x12, x12, x16
        adc     x9, x9, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x11, x12, x11
        adc     x9, x9, x13
        ldp     x12, x13, [x0, #240]
        ldp     x14, x15, [sp, #176]
        mul     x16, x12, x15
        umulh   x12, x12, x15
        adds    x10, x10, x16
        adc     x7, x7, x12
        mul     x12, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x12
        adc     x7, x7, x13
        adds    x5, x11, x5
        adc     x9, x9, xzr
        and     x11, x5, #0xffffffffffffff
        extr    x5, x9, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x9, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x10, [x0, #192]
        ldp     x12, x13, [sp, #144]
        ldp     x14, x15, [sp, #128]
        ldp     x16, x17, [x0, #208]
        mul     x19, x7, x12
        umulh   x7, x7, x12
        mul     x12, x10, x15
        umulh   x10, x10, x15
        adds    x12, x19, x12
        adc     x7, x7, x10
        mul     x10, x16, x14
        umulh   x14, x16, x14
        adds    x10, x12, x10
        adc     x7, x7, x14
        mul     x12, x17, x13
        umulh   x13, x17, x13
        subs    x12, x10, x12
        sbc     x13, x7, x13
        ldp     x14, x15, [sp, #16]
        ldp     x16, x17, [sp, #48]
        mul     x19, x15, x17
        umulh   x15, x15, x17
        adds    x12, x12, x19
        adc     x13, x13, x15
        subs    x10, x19, x10
        sbc     x7, x15, x7
        ldp     x15, x17, [sp, #0]
        ldp     x19, x20, [sp, #32]
        mul     x21, x15, x16
        umulh   x15, x15, x16
        adds    x10, x10, x21
        adc     x7, x7, x15
        mul     x15, x17, x20
        umulh   x16, x17, x20
        adds    x10, x10, x15
        adc     x7, x7, x16
        mul     x15, x14, x19
        umulh   x14, x14, x19
        adds    x10, x10, x15
        adc     x7, x7, x14
        ldp     x14, x15, [x0, #224]
        ldp     x16, x17, [sp, #176]
        ldp     x19, x20, [sp, #160]
        ldp     x21, x22, [x0, #240]
        mul     x23, x14, x16
        umulh   x14, x14, x16
        adds    x12, x12, x23
        adc     x13, x13, x14
        mul     x14, x15, x20
        umulh   x15, x15, x20
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x21, x19
        umulh   x15, x21, x19
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x22, x17
        umulh   x15, x22, x17
        adds    x10, x10, x14
        adc     x7, x7, x15
        adds    x5, x12, x5
        adc     x12, x13, xzr
        and     x13, x5, #0xffffffffffffff
        extr    x5, x12, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x10, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x12, [x0, #192]
        ldp     x14, x15, [sp, #144]
        ldp     x16, x17, [x0, #208]
        ldp     x19, x20, [sp, #128]
        mul     x21, x7, x15
        umulh   x7, x7, x15
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x14, x21, x15
        adc     x7, x7, x12
        mul     x12, x16, x20
        umulh   x15, x16, x20
        adds    x12, x14, x12
        adc     x7, x7, x15
        mul     x14, x17, x19
        umulh   x15, x17, x19
        adds    x12, x12, x14
        adc     x7, x7, x15
        ldp     x14, x15, [sp, #0]
        ldp     x16, x17, [sp, #48]
        ldp     x19, x20, [sp, #16]
        ldp     x21, x22, [sp, #32]
        mul     x23, x14, x17
        umulh   x14, x14, x17
        mul     x17, x15, x16
        umulh   x15, x15, x16
        adds    x16, x23, x17
        adc     x14, x14, x15
        mul     x15, x19, x22
        umulh   x17, x19, x22
        adds    x15, x16, x15
        adc     x14, x14, x17
        mul     x16, x20, x21
        umulh   x17, x20, x21
        adds    x15, x15, x16
        adc     x14, x14, x17
        subs    x15, x15, x12
        sbc     x14, x14, x7
        ldp     x16, x17, [x0, #224]
        ldp     x19, x20, [sp, #176]
        ldp     x21, x22, [x0, #240]
        ldp     x23, x24, [sp, #160]
        mul     x25, x16, x20
        umulh   x16, x16, x20
        adds    x12, x12, x25
        adc     x7, x7, x16
        mul     x16, x17, x19
        umulh   x17, x17, x19
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x21, x24
        umulh   x17, x21, x24
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x22, x23
        umulh   x17, x22, x23
        adds    x12, x12, x16
        adc     x7, x7, x17
        adds    x5, x12, x5
        adc     x7, x7, xzr
        and     x12, x5, #0xffffffffffffff
        extr    x5, x7, x5, #56
        stp     x13, x12, [sp, #208]
        adds    x4, x15, x4
        adc     x7, x14, xzr
        and     x12, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        stp     x10, x12, [sp, #240]
        add     x5, x6, x5
        add     x5, x5, x4
        add     x4, x8, x4
        and     x6, x5, #0xffffffffffffff
        lsr     x5, x5, #56
        add     x5, x9, x5
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x11, x4
        stp     x7, x4, [sp, #192]
        stp     x6, x5, [sp, #224]
        add     x1, sp, #1280
        ldp     x4, x5, [x0]
        stp     x4, x5, [x1]
        ldp     x4, x5, [x0, #16]
        stp     x4, x5, [x1, #16]
        ldp     x4, x5, [x0, #32]
        stp     x4, x5, [x1, #32]
        ldp     x4, x5, [x0, #48]
        stp     x4, x5, [x1, #48]
        ldp     x4, x5, [x0, #64]
        stp     x4, x5, [x1, #64]
        ldp     x4, x5, [x0, #80]
        stp     x4, x5, [x1, #80]
        ldp     x4, x5, [x0, #96]
        stp     x4, x5, [x1, #96]
        ldp     x4, x5, [x0, #112]
        stp     x4, x5, [x1, #112]
        ldp     x4, x5, [sp, #192]
        stp     x4, x5, [x1, #128]
        ldp     x4, x5, [sp, #208]
        stp     x4, x5, [x1, #144]
        ldp     x4, x5, [sp, #224]
        stp     x4, x5, [x1, #160]
        ldp     x4, x5, [sp, #240]
        stp     x4, x5, [x1, #176]
        ldp     x4, x5, [x0, #128]
        stp     x4, x5, [x1, #192]
        ldp     x4, x5, [x0, #144]
        stp     x4, x5, [x1, #208]
        ldp     x4, x5, [x0, #160]
        stp     x4, x5, [x1, #224]
        ldp     x4, x5, [x0, #176]
        stp     x4, x5, [x1, #240]
        add     x1, sp, #2816
        mov     x2, xzr
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_selp)
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_add)
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_tmul)
        movz    x4, #0x6756, lsl #0
        movk    x4, #0xffff, lsl #16
        movk    x4, #0xffff, lsl #32
        movk    x4, #0xff, lsl #48
        mov     x5, #0xffffffffffffff
        mov     x6, #0xffffffffffffff
        mov     x7, #0xffffffffffffff
        mov     x8, #0xfffffffffffffe
        mov     x9, #0xffffffffffffff
        mov     x10, #0xffffffffffffff
        mov     x11, #0xffffffffffffff
        stp     x4, x5, [sp, #128]
        stp     x6, x7, [sp, #144]
        stp     x8, x9, [sp, #160]
        stp     x10, x11, [sp, #176]
        ldp     x4, x5, [x0, #192]
        ldp     x6, x7, [x0, #208]
        ldp     x8, x9, [x0, #224]
        ldp     x10, x11, [x0, #240]
        ldp     x12, x13, [sp, #128]
        ldp     x14, x15, [sp, #144]
        ldp     x16, x17, [sp, #160]
        ldp     x19, x20, [sp, #176]
        add     x21, x4, x8
        add     x22, x5, x9
        add     x23, x6, x10
        add     x24, x7, x11
        add     x25, x12, x16
        add     x26, x13, x17
        add     x27, x14, x19
        add     x28, x15, x20
        stp     x21, x22, [sp, #0]
        stp     x23, x24, [sp, #16]
        stp     x25, x26, [sp, #32]
        stp     x27, x28, [sp, #48]
        mul     x29, x4, x12
        umulh   x4, x4, x12
        mul     x12, x5, x15
        umulh   x5, x5, x15
        subs    x12, x29, x12
        sbc     x5, x4, x5
        mul     x15, x6, x14
        umulh   x6, x6, x14
        subs    x12, x12, x15
        sbc     x5, x5, x6
        mul     x6, x7, x13
        umulh   x7, x7, x13
        subs    x6, x12, x6
        sbc     x5, x5, x7
        mul     x7, x22, x28
        umulh   x12, x22, x28
        mul     x13, x23, x27
        umulh   x14, x23, x27
        adds    x7, x7, x13
        adc     x12, x12, x14
        mul     x13, x24, x26
        umulh   x14, x24, x26
        adds    x7, x7, x13
        adc     x12, x12, x14
        adds    x6, x6, x7
        adc     x5, x5, x12
        subs    x7, x7, x29
        sbc     x4, x12, x4
        mul     x12, x21, x25
        umulh   x13, x21, x25
        adds    x7, x7, x12
        adc     x4, x4, x13
        mul     x12, x8, x16
        umulh   x8, x8, x16
        adds    x6, x6, x12
        adc     x5, x5, x8
        mul     x8, x9, x20
        umulh   x9, x9, x20
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x10, x19
        umulh   x9, x10, x19
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x11, x17
        umulh   x9, x11, x17
        adds    x7, x7, x8
        adc     x4, x4, x9
        and     x8, x6, #0xffffffffffffff
        extr    x5, x5, x6, #56
        and     x6, x7, #0xffffffffffffff
        extr    x4, x4, x7, #56
        ldp     x7, x9, [x0, #192]
        ldp     x10, x11, [sp, #128]
        mul     x12, x7, x11
        umulh   x7, x7, x11
        mul     x11, x9, x10
        umulh   x9, x9, x10
        adds    x10, x12, x11
        adc     x7, x7, x9
        ldp     x9, x11, [x0, #208]
        ldp     x12, x13, [sp, #144]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        subs    x13, x10, x14
        sbc     x9, x7, x9
        mul     x14, x11, x12
        umulh   x11, x11, x12
        subs    x12, x13, x14
        sbc     x9, x9, x11
        ldp     x11, x13, [sp, #16]
        ldp     x14, x15, [sp, #48]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x16, x15
        adc     x11, x11, x13
        adds    x12, x12, x14
        adc     x9, x9, x11
        subs    x10, x14, x10
        sbc     x7, x11, x7
        ldp     x11, x13, [sp, #0]
        ldp     x14, x15, [sp, #32]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x10, x10, x16
        adc     x7, x7, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x11
        adc     x7, x7, x13
        ldp     x11, x13, [x0, #224]
        ldp     x14, x15, [sp, #160]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x12, x12, x16
        adc     x9, x9, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x11, x12, x11
        adc     x9, x9, x13
        ldp     x12, x13, [x0, #240]
        ldp     x14, x15, [sp, #176]
        mul     x16, x12, x15
        umulh   x12, x12, x15
        adds    x10, x10, x16
        adc     x7, x7, x12
        mul     x12, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x12
        adc     x7, x7, x13
        adds    x5, x11, x5
        adc     x9, x9, xzr
        and     x11, x5, #0xffffffffffffff
        extr    x5, x9, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x9, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x10, [x0, #192]
        ldp     x12, x13, [sp, #144]
        ldp     x14, x15, [sp, #128]
        ldp     x16, x17, [x0, #208]
        mul     x19, x7, x12
        umulh   x7, x7, x12
        mul     x12, x10, x15
        umulh   x10, x10, x15
        adds    x12, x19, x12
        adc     x7, x7, x10
        mul     x10, x16, x14
        umulh   x14, x16, x14
        adds    x10, x12, x10
        adc     x7, x7, x14
        mul     x12, x17, x13
        umulh   x13, x17, x13
        subs    x12, x10, x12
        sbc     x13, x7, x13
        ldp     x14, x15, [sp, #16]
        ldp     x16, x17, [sp, #48]
        mul     x19, x15, x17
        umulh   x15, x15, x17
        adds    x12, x12, x19
        adc     x13, x13, x15
        subs    x10, x19, x10
        sbc     x7, x15, x7
        ldp     x15, x17, [sp, #0]
        ldp     x19, x20, [sp, #32]
        mul     x21, x15, x16
        umulh   x15, x15, x16
        adds    x10, x10, x21
        adc     x7, x7, x15
        mul     x15, x17, x20
        umulh   x16, x17, x20
        adds    x10, x10, x15
        adc     x7, x7, x16
        mul     x15, x14, x19
        umulh   x14, x14, x19
        adds    x10, x10, x15
        adc     x7, x7, x14
        ldp     x14, x15, [x0, #224]
        ldp     x16, x17, [sp, #176]
        ldp     x19, x20, [sp, #160]
        ldp     x21, x22, [x0, #240]
        mul     x23, x14, x16
        umulh   x14, x14, x16
        adds    x12, x12, x23
        adc     x13, x13, x14
        mul     x14, x15, x20
        umulh   x15, x15, x20
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x21, x19
        umulh   x15, x21, x19
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x22, x17
        umulh   x15, x22, x17
        adds    x10, x10, x14
        adc     x7, x7, x15
        adds    x5, x12, x5
        adc     x12, x13, xzr
        and     x13, x5, #0xffffffffffffff
        extr    x5, x12, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x10, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x12, [x0, #192]
        ldp     x14, x15, [sp, #144]
        ldp     x16, x17, [x0, #208]
        ldp     x19, x20, [sp, #128]
        mul     x21, x7, x15
        umulh   x7, x7, x15
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x14, x21, x15
        adc     x7, x7, x12
        mul     x12, x16, x20
        umulh   x15, x16, x20
        adds    x12, x14, x12
        adc     x7, x7, x15
        mul     x14, x17, x19
        umulh   x15, x17, x19
        adds    x12, x12, x14
        adc     x7, x7, x15
        ldp     x14, x15, [sp, #0]
        ldp     x16, x17, [sp, #48]
        ldp     x19, x20, [sp, #16]
        ldp     x21, x22, [sp, #32]
        mul     x23, x14, x17
        umulh   x14, x14, x17
        mul     x17, x15, x16
        umulh   x15, x15, x16
        adds    x16, x23, x17
        adc     x14, x14, x15
        mul     x15, x19, x22
        umulh   x17, x19, x22
        adds    x15, x16, x15
        adc     x14, x14, x17
        mul     x16, x20, x21
        umulh   x17, x20, x21
        adds    x15, x15, x16
        adc     x14, x14, x17
        subs    x15, x15, x12
        sbc     x14, x14, x7
        ldp     x16, x17, [x0, #224]
        ldp     x19, x20, [sp, #176]
        ldp     x21, x22, [x0, #240]
        ldp     x23, x24, [sp, #160]
        mul     x25, x16, x20
        umulh   x16, x16, x20
        adds    x12, x12, x25
        adc     x7, x7, x16
        mul     x16, x17, x19
        umulh   x17, x17, x19
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x21, x24
        umulh   x17, x21, x24
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x22, x23
        umulh   x17, x22, x23
        adds    x12, x12, x16
        adc     x7, x7, x17
        adds    x5, x12, x5
        adc     x7, x7, xzr
        and     x12, x5, #0xffffffffffffff
        extr    x5, x7, x5, #56
        stp     x13, x12, [sp, #208]
        adds    x4, x15, x4
        adc     x7, x14, xzr
        and     x12, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        stp     x10, x12, [sp, #240]
        add     x5, x6, x5
        add     x5, x5, x4
        add     x4, x8, x4
        and     x6, x5, #0xffffffffffffff
        lsr     x5, x5, #56
        add     x5, x9, x5
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x11, x4
        stp     x7, x4, [sp, #192]
        stp     x6, x5, [sp, #224]
        add     x1, sp, #1536
        ldp     x4, x5, [x0]
        stp     x4, x5, [x1]
        ldp     x4, x5, [x0, #16]
        stp     x4, x5, [x1, #16]
        ldp     x4, x5, [x0, #32]
        stp     x4, x5, [x1, #32]
        ldp     x4, x5, [x0, #48]
        stp     x4, x5, [x1, #48]
        ldp     x4, x5, [x0, #64]
        stp     x4, x5, [x1, #64]
        ldp     x4, x5, [x0, #80]
        stp     x4, x5, [x1, #80]
        ldp     x4, x5, [x0, #96]
        stp     x4, x5, [x1, #96]
        ldp     x4, x5, [x0, #112]
        stp     x4, x5, [x1, #112]
        ldp     x4, x5, [sp, #192]
        stp     x4, x5, [x1, #128]
        ldp     x4, x5, [sp, #208]
        stp     x4, x5, [x1, #144]
        ldp     x4, x5, [sp, #224]
        stp     x4, x5, [x1, #160]
        ldp     x4, x5, [sp, #240]
        stp     x4, x5, [x1, #176]
        ldp     x4, x5, [x0, #128]
        stp     x4, x5, [x1, #192]
        ldp     x4, x5, [x0, #144]
        stp     x4, x5, [x1, #208]
        ldp     x4, x5, [x0, #160]
        stp     x4, x5, [x1, #224]
        ldp     x4, x5, [x0, #176]
        stp     x4, x5, [x1, #240]
        add     x1, sp, #2816
        mov     x2, xzr
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_selp)
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_add)
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_tmul)
        movz    x4, #0x6756, lsl #0
        movk    x4, #0xffff, lsl #16
        movk    x4, #0xffff, lsl #32
        movk    x4, #0xff, lsl #48
        mov     x5, #0xffffffffffffff
        mov     x6, #0xffffffffffffff
        mov     x7, #0xffffffffffffff
        mov     x8, #0xfffffffffffffe
        mov     x9, #0xffffffffffffff
        mov     x10, #0xffffffffffffff
        mov     x11, #0xffffffffffffff
        stp     x4, x5, [sp, #128]
        stp     x6, x7, [sp, #144]
        stp     x8, x9, [sp, #160]
        stp     x10, x11, [sp, #176]
        ldp     x4, x5, [x0, #192]
        ldp     x6, x7, [x0, #208]
        ldp     x8, x9, [x0, #224]
        ldp     x10, x11, [x0, #240]
        ldp     x12, x13, [sp, #128]
        ldp     x14, x15, [sp, #144]
        ldp     x16, x17, [sp, #160]
        ldp     x19, x20, [sp, #176]
        add     x21, x4, x8
        add     x22, x5, x9
        add     x23, x6, x10
        add     x24, x7, x11
        add     x25, x12, x16
        add     x26, x13, x17
        add     x27, x14, x19
        add     x28, x15, x20
        stp     x21, x22, [sp, #0]
        stp     x23, x24, [sp, #16]
        stp     x25, x26, [sp, #32]
        stp     x27, x28, [sp, #48]
        mul     x29, x4, x12
        umulh   x4, x4, x12
        mul     x12, x5, x15
        umulh   x5, x5, x15
        subs    x12, x29, x12
        sbc     x5, x4, x5
        mul     x15, x6, x14
        umulh   x6, x6, x14
        subs    x12, x12, x15
        sbc     x5, x5, x6
        mul     x6, x7, x13
        umulh   x7, x7, x13
        subs    x6, x12, x6
        sbc     x5, x5, x7
        mul     x7, x22, x28
        umulh   x12, x22, x28
        mul     x13, x23, x27
        umulh   x14, x23, x27
        adds    x7, x7, x13
        adc     x12, x12, x14
        mul     x13, x24, x26
        umulh   x14, x24, x26
        adds    x7, x7, x13
        adc     x12, x12, x14
        adds    x6, x6, x7
        adc     x5, x5, x12
        subs    x7, x7, x29
        sbc     x4, x12, x4
        mul     x12, x21, x25
        umulh   x13, x21, x25
        adds    x7, x7, x12
        adc     x4, x4, x13
        mul     x12, x8, x16
        umulh   x8, x8, x16
        adds    x6, x6, x12
        adc     x5, x5, x8
        mul     x8, x9, x20
        umulh   x9, x9, x20
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x10, x19
        umulh   x9, x10, x19
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x11, x17
        umulh   x9, x11, x17
        adds    x7, x7, x8
        adc     x4, x4, x9
        and     x8, x6, #0xffffffffffffff
        extr    x5, x5, x6, #56
        and     x6, x7, #0xffffffffffffff
        extr    x4, x4, x7, #56
        ldp     x7, x9, [x0, #192]
        ldp     x10, x11, [sp, #128]
        mul     x12, x7, x11
        umulh   x7, x7, x11
        mul     x11, x9, x10
        umulh   x9, x9, x10
        adds    x10, x12, x11
        adc     x7, x7, x9
        ldp     x9, x11, [x0, #208]
        ldp     x12, x13, [sp, #144]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        subs    x13, x10, x14
        sbc     x9, x7, x9
        mul     x14, x11, x12
        umulh   x11, x11, x12
        subs    x12, x13, x14
        sbc     x9, x9, x11
        ldp     x11, x13, [sp, #16]
        ldp     x14, x15, [sp, #48]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x16, x15
        adc     x11, x11, x13
        adds    x12, x12, x14
        adc     x9, x9, x11
        subs    x10, x14, x10
        sbc     x7, x11, x7
        ldp     x11, x13, [sp, #0]
        ldp     x14, x15, [sp, #32]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x10, x10, x16
        adc     x7, x7, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x11
        adc     x7, x7, x13
        ldp     x11, x13, [x0, #224]
        ldp     x14, x15, [sp, #160]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x12, x12, x16
        adc     x9, x9, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x11, x12, x11
        adc     x9, x9, x13
        ldp     x12, x13, [x0, #240]
        ldp     x14, x15, [sp, #176]
        mul     x16, x12, x15
        umulh   x12, x12, x15
        adds    x10, x10, x16
        adc     x7, x7, x12
        mul     x12, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x12
        adc     x7, x7, x13
        adds    x5, x11, x5
        adc     x9, x9, xzr
        and     x11, x5, #0xffffffffffffff
        extr    x5, x9, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x9, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x10, [x0, #192]
        ldp     x12, x13, [sp, #144]
        ldp     x14, x15, [sp, #128]
        ldp     x16, x17, [x0, #208]
        mul     x19, x7, x12
        umulh   x7, x7, x12
        mul     x12, x10, x15
        umulh   x10, x10, x15
        adds    x12, x19, x12
        adc     x7, x7, x10
        mul     x10, x16, x14
        umulh   x14, x16, x14
        adds    x10, x12, x10
        adc     x7, x7, x14
        mul     x12, x17, x13
        umulh   x13, x17, x13
        subs    x12, x10, x12
        sbc     x13, x7, x13
        ldp     x14, x15, [sp, #16]
        ldp     x16, x17, [sp, #48]
        mul     x19, x15, x17
        umulh   x15, x15, x17
        adds    x12, x12, x19
        adc     x13, x13, x15
        subs    x10, x19, x10
        sbc     x7, x15, x7
        ldp     x15, x17, [sp, #0]
        ldp     x19, x20, [sp, #32]
        mul     x21, x15, x16
        umulh   x15, x15, x16
        adds    x10, x10, x21
        adc     x7, x7, x15
        mul     x15, x17, x20
        umulh   x16, x17, x20
        adds    x10, x10, x15
        adc     x7, x7, x16
        mul     x15, x14, x19
        umulh   x14, x14, x19
        adds    x10, x10, x15
        adc     x7, x7, x14
        ldp     x14, x15, [x0, #224]
        ldp     x16, x17, [sp, #176]
        ldp     x19, x20, [sp, #160]
        ldp     x21, x22, [x0, #240]
        mul     x23, x14, x16
        umulh   x14, x14, x16
        adds    x12, x12, x23
        adc     x13, x13, x14
        mul     x14, x15, x20
        umulh   x15, x15, x20
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x21, x19
        umulh   x15, x21, x19
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x22, x17
        umulh   x15, x22, x17
        adds    x10, x10, x14
        adc     x7, x7, x15
        adds    x5, x12, x5
        adc     x12, x13, xzr
        and     x13, x5, #0xffffffffffffff
        extr    x5, x12, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x10, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x12, [x0, #192]
        ldp     x14, x15, [sp, #144]
        ldp     x16, x17, [x0, #208]
        ldp     x19, x20, [sp, #128]
        mul     x21, x7, x15
        umulh   x7, x7, x15
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x14, x21, x15
        adc     x7, x7, x12
        mul     x12, x16, x20
        umulh   x15, x16, x20
        adds    x12, x14, x12
        adc     x7, x7, x15
        mul     x14, x17, x19
        umulh   x15, x17, x19
        adds    x12, x12, x14
        adc     x7, x7, x15
        ldp     x14, x15, [sp, #0]
        ldp     x16, x17, [sp, #48]
        ldp     x19, x20, [sp, #16]
        ldp     x21, x22, [sp, #32]
        mul     x23, x14, x17
        umulh   x14, x14, x17
        mul     x17, x15, x16
        umulh   x15, x15, x16
        adds    x16, x23, x17
        adc     x14, x14, x15
        mul     x15, x19, x22
        umulh   x17, x19, x22
        adds    x15, x16, x15
        adc     x14, x14, x17
        mul     x16, x20, x21
        umulh   x17, x20, x21
        adds    x15, x15, x16
        adc     x14, x14, x17
        subs    x15, x15, x12
        sbc     x14, x14, x7
        ldp     x16, x17, [x0, #224]
        ldp     x19, x20, [sp, #176]
        ldp     x21, x22, [x0, #240]
        ldp     x23, x24, [sp, #160]
        mul     x25, x16, x20
        umulh   x16, x16, x20
        adds    x12, x12, x25
        adc     x7, x7, x16
        mul     x16, x17, x19
        umulh   x17, x17, x19
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x21, x24
        umulh   x17, x21, x24
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x22, x23
        umulh   x17, x22, x23
        adds    x12, x12, x16
        adc     x7, x7, x17
        adds    x5, x12, x5
        adc     x7, x7, xzr
        and     x12, x5, #0xffffffffffffff
        extr    x5, x7, x5, #56
        stp     x13, x12, [sp, #208]
        adds    x4, x15, x4
        adc     x7, x14, xzr
        and     x12, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        stp     x10, x12, [sp, #240]
        add     x5, x6, x5
        add     x5, x5, x4
        add     x4, x8, x4
        and     x6, x5, #0xffffffffffffff
        lsr     x5, x5, #56
        add     x5, x9, x5
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x11, x4
        stp     x7, x4, [sp, #192]
        stp     x6, x5, [sp, #224]
        add     x1, sp, #1792
        ldp     x4, x5, [x0]
        stp     x4, x5, [x1]
        ldp     x4, x5, [x0, #16]
        stp     x4, x5, [x1, #16]
        ldp     x4, x5, [x0, #32]
        stp     x4, x5, [x1, #32]
        ldp     x4, x5, [x0, #48]
        stp     x4, x5, [x1, #48]
        ldp     x4, x5, [x0, #64]
        stp     x4, x5, [x1, #64]
        ldp     x4, x5, [x0, #80]
        stp     x4, x5, [x1, #80]
        ldp     x4, x5, [x0, #96]
        stp     x4, x5, [x1, #96]
        ldp     x4, x5, [x0, #112]
        stp     x4, x5, [x1, #112]
        ldp     x4, x5, [sp, #192]
        stp     x4, x5, [x1, #128]
        ldp     x4, x5, [sp, #208]
        stp     x4, x5, [x1, #144]
        ldp     x4, x5, [sp, #224]
        stp     x4, x5, [x1, #160]
        ldp     x4, x5, [sp, #240]
        stp     x4, x5, [x1, #176]
        ldp     x4, x5, [x0, #128]
        stp     x4, x5, [x1, #192]
        ldp     x4, x5, [x0, #144]
        stp     x4, x5, [x1, #208]
        ldp     x4, x5, [x0, #160]
        stp     x4, x5, [x1, #224]
        ldp     x4, x5, [x0, #176]
        stp     x4, x5, [x1, #240]
        add     x1, sp, #2816
        mov     x2, xzr
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_selp)
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_add)
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_tmul)
        movz    x4, #0x6756, lsl #0
        movk    x4, #0xffff, lsl #16
        movk    x4, #0xffff, lsl #32
        movk    x4, #0xff, lsl #48
        mov     x5, #0xffffffffffffff
        mov     x6, #0xffffffffffffff
        mov     x7, #0xffffffffffffff
        mov     x8, #0xfffffffffffffe
        mov     x9, #0xffffffffffffff
        mov     x10, #0xffffffffffffff
        mov     x11, #0xffffffffffffff
        stp     x4, x5, [sp, #128]
        stp     x6, x7, [sp, #144]
        stp     x8, x9, [sp, #160]
        stp     x10, x11, [sp, #176]
        ldp     x4, x5, [x0, #192]
        ldp     x6, x7, [x0, #208]
        ldp     x8, x9, [x0, #224]
        ldp     x10, x11, [x0, #240]
        ldp     x12, x13, [sp, #128]
        ldp     x14, x15, [sp, #144]
        ldp     x16, x17, [sp, #160]
        ldp     x19, x20, [sp, #176]
        add     x21, x4, x8
        add     x22, x5, x9
        add     x23, x6, x10
        add     x24, x7, x11
        add     x25, x12, x16
        add     x26, x13, x17
        add     x27, x14, x19
        add     x28, x15, x20
        stp     x21, x22, [sp, #0]
        stp     x23, x24, [sp, #16]
        stp     x25, x26, [sp, #32]
        stp     x27, x28, [sp, #48]
        mul     x29, x4, x12
        umulh   x4, x4, x12
        mul     x12, x5, x15
        umulh   x5, x5, x15
        subs    x12, x29, x12
        sbc     x5, x4, x5
        mul     x15, x6, x14
        umulh   x6, x6, x14
        subs    x12, x12, x15
        sbc     x5, x5, x6
        mul     x6, x7, x13
        umulh   x7, x7, x13
        subs    x6, x12, x6
        sbc     x5, x5, x7
        mul     x7, x22, x28
        umulh   x12, x22, x28
        mul     x13, x23, x27
        umulh   x14, x23, x27
        adds    x7, x7, x13
        adc     x12, x12, x14
        mul     x13, x24, x26
        umulh   x14, x24, x26
        adds    x7, x7, x13
        adc     x12, x12, x14
        adds    x6, x6, x7
        adc     x5, x5, x12
        subs    x7, x7, x29
        sbc     x4, x12, x4
        mul     x12, x21, x25
        umulh   x13, x21, x25
        adds    x7, x7, x12
        adc     x4, x4, x13
        mul     x12, x8, x16
        umulh   x8, x8, x16
        adds    x6, x6, x12
        adc     x5, x5, x8
        mul     x8, x9, x20
        umulh   x9, x9, x20
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x10, x19
        umulh   x9, x10, x19
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x11, x17
        umulh   x9, x11, x17
        adds    x7, x7, x8
        adc     x4, x4, x9
        and     x8, x6, #0xffffffffffffff
        extr    x5, x5, x6, #56
        and     x6, x7, #0xffffffffffffff
        extr    x4, x4, x7, #56
        ldp     x7, x9, [x0, #192]
        ldp     x10, x11, [sp, #128]
        mul     x12, x7, x11
        umulh   x7, x7, x11
        mul     x11, x9, x10
        umulh   x9, x9, x10
        adds    x10, x12, x11
        adc     x7, x7, x9
        ldp     x9, x11, [x0, #208]
        ldp     x12, x13, [sp, #144]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        subs    x13, x10, x14
        sbc     x9, x7, x9
        mul     x14, x11, x12
        umulh   x11, x11, x12
        subs    x12, x13, x14
        sbc     x9, x9, x11
        ldp     x11, x13, [sp, #16]
        ldp     x14, x15, [sp, #48]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x16, x15
        adc     x11, x11, x13
        adds    x12, x12, x14
        adc     x9, x9, x11
        subs    x10, x14, x10
        sbc     x7, x11, x7
        ldp     x11, x13, [sp, #0]
        ldp     x14, x15, [sp, #32]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x10, x10, x16
        adc     x7, x7, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x11
        adc     x7, x7, x13
        ldp     x11, x13, [x0, #224]
        ldp     x14, x15, [sp, #160]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x12, x12, x16
        adc     x9, x9, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x11, x12, x11
        adc     x9, x9, x13
        ldp     x12, x13, [x0, #240]
        ldp     x14, x15, [sp, #176]
        mul     x16, x12, x15
        umulh   x12, x12, x15
        adds    x10, x10, x16
        adc     x7, x7, x12
        mul     x12, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x12
        adc     x7, x7, x13
        adds    x5, x11, x5
        adc     x9, x9, xzr
        and     x11, x5, #0xffffffffffffff
        extr    x5, x9, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x9, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x10, [x0, #192]
        ldp     x12, x13, [sp, #144]
        ldp     x14, x15, [sp, #128]
        ldp     x16, x17, [x0, #208]
        mul     x19, x7, x12
        umulh   x7, x7, x12
        mul     x12, x10, x15
        umulh   x10, x10, x15
        adds    x12, x19, x12
        adc     x7, x7, x10
        mul     x10, x16, x14
        umulh   x14, x16, x14
        adds    x10, x12, x10
        adc     x7, x7, x14
        mul     x12, x17, x13
        umulh   x13, x17, x13
        subs    x12, x10, x12
        sbc     x13, x7, x13
        ldp     x14, x15, [sp, #16]
        ldp     x16, x17, [sp, #48]
        mul     x19, x15, x17
        umulh   x15, x15, x17
        adds    x12, x12, x19
        adc     x13, x13, x15
        subs    x10, x19, x10
        sbc     x7, x15, x7
        ldp     x15, x17, [sp, #0]
        ldp     x19, x20, [sp, #32]
        mul     x21, x15, x16
        umulh   x15, x15, x16
        adds    x10, x10, x21
        adc     x7, x7, x15
        mul     x15, x17, x20
        umulh   x16, x17, x20
        adds    x10, x10, x15
        adc     x7, x7, x16
        mul     x15, x14, x19
        umulh   x14, x14, x19
        adds    x10, x10, x15
        adc     x7, x7, x14
        ldp     x14, x15, [x0, #224]
        ldp     x16, x17, [sp, #176]
        ldp     x19, x20, [sp, #160]
        ldp     x21, x22, [x0, #240]
        mul     x23, x14, x16
        umulh   x14, x14, x16
        adds    x12, x12, x23
        adc     x13, x13, x14
        mul     x14, x15, x20
        umulh   x15, x15, x20
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x21, x19
        umulh   x15, x21, x19
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x22, x17
        umulh   x15, x22, x17
        adds    x10, x10, x14
        adc     x7, x7, x15
        adds    x5, x12, x5
        adc     x12, x13, xzr
        and     x13, x5, #0xffffffffffffff
        extr    x5, x12, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x10, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x12, [x0, #192]
        ldp     x14, x15, [sp, #144]
        ldp     x16, x17, [x0, #208]
        ldp     x19, x20, [sp, #128]
        mul     x21, x7, x15
        umulh   x7, x7, x15
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x14, x21, x15
        adc     x7, x7, x12
        mul     x12, x16, x20
        umulh   x15, x16, x20
        adds    x12, x14, x12
        adc     x7, x7, x15
        mul     x14, x17, x19
        umulh   x15, x17, x19
        adds    x12, x12, x14
        adc     x7, x7, x15
        ldp     x14, x15, [sp, #0]
        ldp     x16, x17, [sp, #48]
        ldp     x19, x20, [sp, #16]
        ldp     x21, x22, [sp, #32]
        mul     x23, x14, x17
        umulh   x14, x14, x17
        mul     x17, x15, x16
        umulh   x15, x15, x16
        adds    x16, x23, x17
        adc     x14, x14, x15
        mul     x15, x19, x22
        umulh   x17, x19, x22
        adds    x15, x16, x15
        adc     x14, x14, x17
        mul     x16, x20, x21
        umulh   x17, x20, x21
        adds    x15, x15, x16
        adc     x14, x14, x17
        subs    x15, x15, x12
        sbc     x14, x14, x7
        ldp     x16, x17, [x0, #224]
        ldp     x19, x20, [sp, #176]
        ldp     x21, x22, [x0, #240]
        ldp     x23, x24, [sp, #160]
        mul     x25, x16, x20
        umulh   x16, x16, x20
        adds    x12, x12, x25
        adc     x7, x7, x16
        mul     x16, x17, x19
        umulh   x17, x17, x19
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x21, x24
        umulh   x17, x21, x24
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x22, x23
        umulh   x17, x22, x23
        adds    x12, x12, x16
        adc     x7, x7, x17
        adds    x5, x12, x5
        adc     x7, x7, xzr
        and     x12, x5, #0xffffffffffffff
        extr    x5, x7, x5, #56
        stp     x13, x12, [sp, #208]
        adds    x4, x15, x4
        adc     x7, x14, xzr
        and     x12, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        stp     x10, x12, [sp, #240]
        add     x5, x6, x5
        add     x5, x5, x4
        add     x4, x8, x4
        and     x6, x5, #0xffffffffffffff
        lsr     x5, x5, #56
        add     x5, x9, x5
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x11, x4
        stp     x7, x4, [sp, #192]
        stp     x6, x5, [sp, #224]
        add     x1, sp, #2048
        ldp     x4, x5, [x0]
        stp     x4, x5, [x1]
        ldp     x4, x5, [x0, #16]
        stp     x4, x5, [x1, #16]
        ldp     x4, x5, [x0, #32]
        stp     x4, x5, [x1, #32]
        ldp     x4, x5, [x0, #48]
        stp     x4, x5, [x1, #48]
        ldp     x4, x5, [x0, #64]
        stp     x4, x5, [x1, #64]
        ldp     x4, x5, [x0, #80]
        stp     x4, x5, [x1, #80]
        ldp     x4, x5, [x0, #96]
        stp     x4, x5, [x1, #96]
        ldp     x4, x5, [x0, #112]
        stp     x4, x5, [x1, #112]
        ldp     x4, x5, [sp, #192]
        stp     x4, x5, [x1, #128]
        ldp     x4, x5, [sp, #208]
        stp     x4, x5, [x1, #144]
        ldp     x4, x5, [sp, #224]
        stp     x4, x5, [x1, #160]
        ldp     x4, x5, [sp, #240]
        stp     x4, x5, [x1, #176]
        ldp     x4, x5, [x0, #128]
        stp     x4, x5, [x1, #192]
        ldp     x4, x5, [x0, #144]
        stp     x4, x5, [x1, #208]
        ldp     x4, x5, [x0, #160]
        stp     x4, x5, [x1, #224]
        ldp     x4, x5, [x0, #176]
        stp     x4, x5, [x1, #240]
        add     x1, sp, #2816
        mov     x2, xzr
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_selp)
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_add)
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_tmul)
        movz    x4, #0x6756, lsl #0
        movk    x4, #0xffff, lsl #16
        movk    x4, #0xffff, lsl #32
        movk    x4, #0xff, lsl #48
        mov     x5, #0xffffffffffffff
        mov     x6, #0xffffffffffffff
        mov     x7, #0xffffffffffffff
        mov     x8, #0xfffffffffffffe
        mov     x9, #0xffffffffffffff
        mov     x10, #0xffffffffffffff
        mov     x11, #0xffffffffffffff
        stp     x4, x5, [sp, #128]
        stp     x6, x7, [sp, #144]
        stp     x8, x9, [sp, #160]
        stp     x10, x11, [sp, #176]
        ldp     x4, x5, [x0, #192]
        ldp     x6, x7, [x0, #208]
        ldp     x8, x9, [x0, #224]
        ldp     x10, x11, [x0, #240]
        ldp     x12, x13, [sp, #128]
        ldp     x14, x15, [sp, #144]
        ldp     x16, x17, [sp, #160]
        ldp     x19, x20, [sp, #176]
        add     x21, x4, x8
        add     x22, x5, x9
        add     x23, x6, x10
        add     x24, x7, x11
        add     x25, x12, x16
        add     x26, x13, x17
        add     x27, x14, x19
        add     x28, x15, x20
        stp     x21, x22, [sp, #0]
        stp     x23, x24, [sp, #16]
        stp     x25, x26, [sp, #32]
        stp     x27, x28, [sp, #48]
        mul     x29, x4, x12
        umulh   x4, x4, x12
        mul     x12, x5, x15
        umulh   x5, x5, x15
        subs    x12, x29, x12
        sbc     x5, x4, x5
        mul     x15, x6, x14
        umulh   x6, x6, x14
        subs    x12, x12, x15
        sbc     x5, x5, x6
        mul     x6, x7, x13
        umulh   x7, x7, x13
        subs    x6, x12, x6
        sbc     x5, x5, x7
        mul     x7, x22, x28
        umulh   x12, x22, x28
        mul     x13, x23, x27
        umulh   x14, x23, x27
        adds    x7, x7, x13
        adc     x12, x12, x14
        mul     x13, x24, x26
        umulh   x14, x24, x26
        adds    x7, x7, x13
        adc     x12, x12, x14
        adds    x6, x6, x7
        adc     x5, x5, x12
        subs    x7, x7, x29
        sbc     x4, x12, x4
        mul     x12, x21, x25
        umulh   x13, x21, x25
        adds    x7, x7, x12
        adc     x4, x4, x13
        mul     x12, x8, x16
        umulh   x8, x8, x16
        adds    x6, x6, x12
        adc     x5, x5, x8
        mul     x8, x9, x20
        umulh   x9, x9, x20
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x10, x19
        umulh   x9, x10, x19
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x11, x17
        umulh   x9, x11, x17
        adds    x7, x7, x8
        adc     x4, x4, x9
        and     x8, x6, #0xffffffffffffff
        extr    x5, x5, x6, #56
        and     x6, x7, #0xffffffffffffff
        extr    x4, x4, x7, #56
        ldp     x7, x9, [x0, #192]
        ldp     x10, x11, [sp, #128]
        mul     x12, x7, x11
        umulh   x7, x7, x11
        mul     x11, x9, x10
        umulh   x9, x9, x10
        adds    x10, x12, x11
        adc     x7, x7, x9
        ldp     x9, x11, [x0, #208]
        ldp     x12, x13, [sp, #144]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        subs    x13, x10, x14
        sbc     x9, x7, x9
        mul     x14, x11, x12
        umulh   x11, x11, x12
        subs    x12, x13, x14
        sbc     x9, x9, x11
        ldp     x11, x13, [sp, #16]
        ldp     x14, x15, [sp, #48]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x16, x15
        adc     x11, x11, x13
        adds    x12, x12, x14
        adc     x9, x9, x11
        subs    x10, x14, x10
        sbc     x7, x11, x7
        ldp     x11, x13, [sp, #0]
        ldp     x14, x15, [sp, #32]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x10, x10, x16
        adc     x7, x7, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x11
        adc     x7, x7, x13
        ldp     x11, x13, [x0, #224]
        ldp     x14, x15, [sp, #160]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x12, x12, x16
        adc     x9, x9, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x11, x12, x11
        adc     x9, x9, x13
        ldp     x12, x13, [x0, #240]
        ldp     x14, x15, [sp, #176]
        mul     x16, x12, x15
        umulh   x12, x12, x15
        adds    x10, x10, x16
        adc     x7, x7, x12
        mul     x12, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x12
        adc     x7, x7, x13
        adds    x5, x11, x5
        adc     x9, x9, xzr
        and     x11, x5, #0xffffffffffffff
        extr    x5, x9, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x9, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x10, [x0, #192]
        ldp     x12, x13, [sp, #144]
        ldp     x14, x15, [sp, #128]
        ldp     x16, x17, [x0, #208]
        mul     x19, x7, x12
        umulh   x7, x7, x12
        mul     x12, x10, x15
        umulh   x10, x10, x15
        adds    x12, x19, x12
        adc     x7, x7, x10
        mul     x10, x16, x14
        umulh   x14, x16, x14
        adds    x10, x12, x10
        adc     x7, x7, x14
        mul     x12, x17, x13
        umulh   x13, x17, x13
        subs    x12, x10, x12
        sbc     x13, x7, x13
        ldp     x14, x15, [sp, #16]
        ldp     x16, x17, [sp, #48]
        mul     x19, x15, x17
        umulh   x15, x15, x17
        adds    x12, x12, x19
        adc     x13, x13, x15
        subs    x10, x19, x10
        sbc     x7, x15, x7
        ldp     x15, x17, [sp, #0]
        ldp     x19, x20, [sp, #32]
        mul     x21, x15, x16
        umulh   x15, x15, x16
        adds    x10, x10, x21
        adc     x7, x7, x15
        mul     x15, x17, x20
        umulh   x16, x17, x20
        adds    x10, x10, x15
        adc     x7, x7, x16
        mul     x15, x14, x19
        umulh   x14, x14, x19
        adds    x10, x10, x15
        adc     x7, x7, x14
        ldp     x14, x15, [x0, #224]
        ldp     x16, x17, [sp, #176]
        ldp     x19, x20, [sp, #160]
        ldp     x21, x22, [x0, #240]
        mul     x23, x14, x16
        umulh   x14, x14, x16
        adds    x12, x12, x23
        adc     x13, x13, x14
        mul     x14, x15, x20
        umulh   x15, x15, x20
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x21, x19
        umulh   x15, x21, x19
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x22, x17
        umulh   x15, x22, x17
        adds    x10, x10, x14
        adc     x7, x7, x15
        adds    x5, x12, x5
        adc     x12, x13, xzr
        and     x13, x5, #0xffffffffffffff
        extr    x5, x12, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x10, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x12, [x0, #192]
        ldp     x14, x15, [sp, #144]
        ldp     x16, x17, [x0, #208]
        ldp     x19, x20, [sp, #128]
        mul     x21, x7, x15
        umulh   x7, x7, x15
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x14, x21, x15
        adc     x7, x7, x12
        mul     x12, x16, x20
        umulh   x15, x16, x20
        adds    x12, x14, x12
        adc     x7, x7, x15
        mul     x14, x17, x19
        umulh   x15, x17, x19
        adds    x12, x12, x14
        adc     x7, x7, x15
        ldp     x14, x15, [sp, #0]
        ldp     x16, x17, [sp, #48]
        ldp     x19, x20, [sp, #16]
        ldp     x21, x22, [sp, #32]
        mul     x23, x14, x17
        umulh   x14, x14, x17
        mul     x17, x15, x16
        umulh   x15, x15, x16
        adds    x16, x23, x17
        adc     x14, x14, x15
        mul     x15, x19, x22
        umulh   x17, x19, x22
        adds    x15, x16, x15
        adc     x14, x14, x17
        mul     x16, x20, x21
        umulh   x17, x20, x21
        adds    x15, x15, x16
        adc     x14, x14, x17
        subs    x15, x15, x12
        sbc     x14, x14, x7
        ldp     x16, x17, [x0, #224]
        ldp     x19, x20, [sp, #176]
        ldp     x21, x22, [x0, #240]
        ldp     x23, x24, [sp, #160]
        mul     x25, x16, x20
        umulh   x16, x16, x20
        adds    x12, x12, x25
        adc     x7, x7, x16
        mul     x16, x17, x19
        umulh   x17, x17, x19
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x21, x24
        umulh   x17, x21, x24
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x22, x23
        umulh   x17, x22, x23
        adds    x12, x12, x16
        adc     x7, x7, x17
        adds    x5, x12, x5
        adc     x7, x7, xzr
        and     x12, x5, #0xffffffffffffff
        extr    x5, x7, x5, #56
        stp     x13, x12, [sp, #208]
        adds    x4, x15, x4
        adc     x7, x14, xzr
        and     x12, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        stp     x10, x12, [sp, #240]
        add     x5, x6, x5
        add     x5, x5, x4
        add     x4, x8, x4
        and     x6, x5, #0xffffffffffffff
        lsr     x5, x5, #56
        add     x5, x9, x5
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x11, x4
        stp     x7, x4, [sp, #192]
        stp     x6, x5, [sp, #224]
        add     x1, sp, #2304
        ldp     x4, x5, [x0]
        stp     x4, x5, [x1]
        ldp     x4, x5, [x0, #16]
        stp     x4, x5, [x1, #16]
        ldp     x4, x5, [x0, #32]
        stp     x4, x5, [x1, #32]
        ldp     x4, x5, [x0, #48]
        stp     x4, x5, [x1, #48]
        ldp     x4, x5, [x0, #64]
        stp     x4, x5, [x1, #64]
        ldp     x4, x5, [x0, #80]
        stp     x4, x5, [x1, #80]
        ldp     x4, x5, [x0, #96]
        stp     x4, x5, [x1, #96]
        ldp     x4, x5, [x0, #112]
        stp     x4, x5, [x1, #112]
        ldp     x4, x5, [sp, #192]
        stp     x4, x5, [x1, #128]
        ldp     x4, x5, [sp, #208]
        stp     x4, x5, [x1, #144]
        ldp     x4, x5, [sp, #224]
        stp     x4, x5, [x1, #160]
        ldp     x4, x5, [sp, #240]
        stp     x4, x5, [x1, #176]
        ldp     x4, x5, [x0, #128]
        stp     x4, x5, [x1, #192]
        ldp     x4, x5, [x0, #144]
        stp     x4, x5, [x1, #208]
        ldp     x4, x5, [x0, #160]
        stp     x4, x5, [x1, #224]
        ldp     x4, x5, [x0, #176]
        stp     x4, x5, [x1, #240]
        add     x1, sp, #2816
        mov     x2, xzr
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_selp)
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_add)
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_tmul)
        movz    x4, #0x6756, lsl #0
        movk    x4, #0xffff, lsl #16
        movk    x4, #0xffff, lsl #32
        movk    x4, #0xff, lsl #48
        mov     x5, #0xffffffffffffff
        mov     x6, #0xffffffffffffff
        mov     x7, #0xffffffffffffff
        mov     x8, #0xfffffffffffffe
        mov     x9, #0xffffffffffffff
        mov     x10, #0xffffffffffffff
        mov     x11, #0xffffffffffffff
        stp     x4, x5, [sp, #128]
        stp     x6, x7, [sp, #144]
        stp     x8, x9, [sp, #160]
        stp     x10, x11, [sp, #176]
        ldp     x4, x5, [x0, #192]
        ldp     x6, x7, [x0, #208]
        ldp     x8, x9, [x0, #224]
        ldp     x10, x11, [x0, #240]
        ldp     x12, x13, [sp, #128]
        ldp     x14, x15, [sp, #144]
        ldp     x16, x17, [sp, #160]
        ldp     x19, x20, [sp, #176]
        add     x21, x4, x8
        add     x22, x5, x9
        add     x23, x6, x10
        add     x24, x7, x11
        add     x25, x12, x16
        add     x26, x13, x17
        add     x27, x14, x19
        add     x28, x15, x20
        stp     x21, x22, [sp, #0]
        stp     x23, x24, [sp, #16]
        stp     x25, x26, [sp, #32]
        stp     x27, x28, [sp, #48]
        mul     x29, x4, x12
        umulh   x4, x4, x12
        mul     x12, x5, x15
        umulh   x5, x5, x15
        subs    x12, x29, x12
        sbc     x5, x4, x5
        mul     x15, x6, x14
        umulh   x6, x6, x14
        subs    x12, x12, x15
        sbc     x5, x5, x6
        mul     x6, x7, x13
        umulh   x7, x7, x13
        subs    x6, x12, x6
        sbc     x5, x5, x7
        mul     x7, x22, x28
        umulh   x12, x22, x28
        mul     x13, x23, x27
        umulh   x14, x23, x27
        adds    x7, x7, x13
        adc     x12, x12, x14
        mul     x13, x24, x26
        umulh   x14, x24, x26
        adds    x7, x7, x13
        adc     x12, x12, x14
        adds    x6, x6, x7
        adc     x5, x5, x12
        subs    x7, x7, x29
        sbc     x4, x12, x4
        mul     x12, x21, x25
        umulh   x13, x21, x25
        adds    x7, x7, x12
        adc     x4, x4, x13
        mul     x12, x8, x16
        umulh   x8, x8, x16
        adds    x6, x6, x12
        adc     x5, x5, x8
        mul     x8, x9, x20
        umulh   x9, x9, x20
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x10, x19
        umulh   x9, x10, x19
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x11, x17
        umulh   x9, x11, x17
        adds    x7, x7, x8
        adc     x4, x4, x9
        and     x8, x6, #0xffffffffffffff
        extr    x5, x5, x6, #56
        and     x6, x7, #0xffffffffffffff
        extr    x4, x4, x7, #56
        ldp     x7, x9, [x0, #192]
        ldp     x10, x11, [sp, #128]
        mul     x12, x7, x11
        umulh   x7, x7, x11
        mul     x11, x9, x10
        umulh   x9, x9, x10
        adds    x10, x12, x11
        adc     x7, x7, x9
        ldp     x9, x11, [x0, #208]
        ldp     x12, x13, [sp, #144]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        subs    x13, x10, x14
        sbc     x9, x7, x9
        mul     x14, x11, x12
        umulh   x11, x11, x12
        subs    x12, x13, x14
        sbc     x9, x9, x11
        ldp     x11, x13, [sp, #16]
        ldp     x14, x15, [sp, #48]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x16, x15
        adc     x11, x11, x13
        adds    x12, x12, x14
        adc     x9, x9, x11
        subs    x10, x14, x10
        sbc     x7, x11, x7
        ldp     x11, x13, [sp, #0]
        ldp     x14, x15, [sp, #32]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x10, x10, x16
        adc     x7, x7, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x11
        adc     x7, x7, x13
        ldp     x11, x13, [x0, #224]
        ldp     x14, x15, [sp, #160]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x12, x12, x16
        adc     x9, x9, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x11, x12, x11
        adc     x9, x9, x13
        ldp     x12, x13, [x0, #240]
        ldp     x14, x15, [sp, #176]
        mul     x16, x12, x15
        umulh   x12, x12, x15
        adds    x10, x10, x16
        adc     x7, x7, x12
        mul     x12, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x12
        adc     x7, x7, x13
        adds    x5, x11, x5
        adc     x9, x9, xzr
        and     x11, x5, #0xffffffffffffff
        extr    x5, x9, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x9, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x10, [x0, #192]
        ldp     x12, x13, [sp, #144]
        ldp     x14, x15, [sp, #128]
        ldp     x16, x17, [x0, #208]
        mul     x19, x7, x12
        umulh   x7, x7, x12
        mul     x12, x10, x15
        umulh   x10, x10, x15
        adds    x12, x19, x12
        adc     x7, x7, x10
        mul     x10, x16, x14
        umulh   x14, x16, x14
        adds    x10, x12, x10
        adc     x7, x7, x14
        mul     x12, x17, x13
        umulh   x13, x17, x13
        subs    x12, x10, x12
        sbc     x13, x7, x13
        ldp     x14, x15, [sp, #16]
        ldp     x16, x17, [sp, #48]
        mul     x19, x15, x17
        umulh   x15, x15, x17
        adds    x12, x12, x19
        adc     x13, x13, x15
        subs    x10, x19, x10
        sbc     x7, x15, x7
        ldp     x15, x17, [sp, #0]
        ldp     x19, x20, [sp, #32]
        mul     x21, x15, x16
        umulh   x15, x15, x16
        adds    x10, x10, x21
        adc     x7, x7, x15
        mul     x15, x17, x20
        umulh   x16, x17, x20
        adds    x10, x10, x15
        adc     x7, x7, x16
        mul     x15, x14, x19
        umulh   x14, x14, x19
        adds    x10, x10, x15
        adc     x7, x7, x14
        ldp     x14, x15, [x0, #224]
        ldp     x16, x17, [sp, #176]
        ldp     x19, x20, [sp, #160]
        ldp     x21, x22, [x0, #240]
        mul     x23, x14, x16
        umulh   x14, x14, x16
        adds    x12, x12, x23
        adc     x13, x13, x14
        mul     x14, x15, x20
        umulh   x15, x15, x20
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x21, x19
        umulh   x15, x21, x19
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x22, x17
        umulh   x15, x22, x17
        adds    x10, x10, x14
        adc     x7, x7, x15
        adds    x5, x12, x5
        adc     x12, x13, xzr
        and     x13, x5, #0xffffffffffffff
        extr    x5, x12, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x10, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x12, [x0, #192]
        ldp     x14, x15, [sp, #144]
        ldp     x16, x17, [x0, #208]
        ldp     x19, x20, [sp, #128]
        mul     x21, x7, x15
        umulh   x7, x7, x15
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x14, x21, x15
        adc     x7, x7, x12
        mul     x12, x16, x20
        umulh   x15, x16, x20
        adds    x12, x14, x12
        adc     x7, x7, x15
        mul     x14, x17, x19
        umulh   x15, x17, x19
        adds    x12, x12, x14
        adc     x7, x7, x15
        ldp     x14, x15, [sp, #0]
        ldp     x16, x17, [sp, #48]
        ldp     x19, x20, [sp, #16]
        ldp     x21, x22, [sp, #32]
        mul     x23, x14, x17
        umulh   x14, x14, x17
        mul     x17, x15, x16
        umulh   x15, x15, x16
        adds    x16, x23, x17
        adc     x14, x14, x15
        mul     x15, x19, x22
        umulh   x17, x19, x22
        adds    x15, x16, x15
        adc     x14, x14, x17
        mul     x16, x20, x21
        umulh   x17, x20, x21
        adds    x15, x15, x16
        adc     x14, x14, x17
        subs    x15, x15, x12
        sbc     x14, x14, x7
        ldp     x16, x17, [x0, #224]
        ldp     x19, x20, [sp, #176]
        ldp     x21, x22, [x0, #240]
        ldp     x23, x24, [sp, #160]
        mul     x25, x16, x20
        umulh   x16, x16, x20
        adds    x12, x12, x25
        adc     x7, x7, x16
        mul     x16, x17, x19
        umulh   x17, x17, x19
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x21, x24
        umulh   x17, x21, x24
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x22, x23
        umulh   x17, x22, x23
        adds    x12, x12, x16
        adc     x7, x7, x17
        adds    x5, x12, x5
        adc     x7, x7, xzr
        and     x12, x5, #0xffffffffffffff
        extr    x5, x7, x5, #56
        stp     x13, x12, [sp, #208]
        adds    x4, x15, x4
        adc     x7, x14, xzr
        and     x12, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        stp     x10, x12, [sp, #240]
        add     x5, x6, x5
        add     x5, x5, x4
        add     x4, x8, x4
        and     x6, x5, #0xffffffffffffff
        lsr     x5, x5, #56
        add     x5, x9, x5
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x11, x4
        stp     x7, x4, [sp, #192]
        stp     x6, x5, [sp, #224]
        add     x1, sp, #2560
        ldp     x4, x5, [x0]
        stp     x4, x5, [x1]
        ldp     x4, x5, [x0, #16]
        stp     x4, x5, [x1, #16]
        ldp     x4, x5, [x0, #32]
        stp     x4, x5, [x1, #32]
        ldp     x4, x5, [x0, #48]
        stp     x4, x5, [x1, #48]
        ldp     x4, x5, [x0, #64]
        stp     x4, x5, [x1, #64]
        ldp     x4, x5, [x0, #80]
        stp     x4, x5, [x1, #80]
        ldp     x4, x5, [x0, #96]
        stp     x4, x5, [x1, #96]
        ldp     x4, x5, [x0, #112]
        stp     x4, x5, [x1, #112]
        ldp     x4, x5, [sp, #192]
        stp     x4, x5, [x1, #128]
        ldp     x4, x5, [sp, #208]
        stp     x4, x5, [x1, #144]
        ldp     x4, x5, [sp, #224]
        stp     x4, x5, [x1, #160]
        ldp     x4, x5, [sp, #240]
        stp     x4, x5, [x1, #176]
        ldp     x4, x5, [x0, #128]
        stp     x4, x5, [x1, #192]
        ldp     x4, x5, [x0, #144]
        stp     x4, x5, [x1, #208]
        ldp     x4, x5, [x0, #160]
        stp     x4, x5, [x1, #224]
        ldp     x4, x5, [x0, #176]
        stp     x4, x5, [x1, #240]
        add     x1, sp, #2816
        mov     x2, xzr
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_selp)
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_add)
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_tmul)
        movz    x4, #0x6756, lsl #0
        movk    x4, #0xffff, lsl #16
        movk    x4, #0xffff, lsl #32
        movk    x4, #0xff, lsl #48
        mov     x5, #0xffffffffffffff
        mov     x6, #0xffffffffffffff
        mov     x7, #0xffffffffffffff
        mov     x8, #0xfffffffffffffe
        mov     x9, #0xffffffffffffff
        mov     x10, #0xffffffffffffff
        mov     x11, #0xffffffffffffff
        stp     x4, x5, [sp, #128]
        stp     x6, x7, [sp, #144]
        stp     x8, x9, [sp, #160]
        stp     x10, x11, [sp, #176]
        ldp     x4, x5, [x0, #192]
        ldp     x6, x7, [x0, #208]
        ldp     x8, x9, [x0, #224]
        ldp     x10, x11, [x0, #240]
        ldp     x12, x13, [sp, #128]
        ldp     x14, x15, [sp, #144]
        ldp     x16, x17, [sp, #160]
        ldp     x19, x20, [sp, #176]
        add     x21, x4, x8
        add     x22, x5, x9
        add     x23, x6, x10
        add     x24, x7, x11
        add     x25, x12, x16
        add     x26, x13, x17
        add     x27, x14, x19
        add     x28, x15, x20
        stp     x21, x22, [sp, #0]
        stp     x23, x24, [sp, #16]
        stp     x25, x26, [sp, #32]
        stp     x27, x28, [sp, #48]
        mul     x29, x4, x12
        umulh   x4, x4, x12
        mul     x12, x5, x15
        umulh   x5, x5, x15
        subs    x12, x29, x12
        sbc     x5, x4, x5
        mul     x15, x6, x14
        umulh   x6, x6, x14
        subs    x12, x12, x15
        sbc     x5, x5, x6
        mul     x6, x7, x13
        umulh   x7, x7, x13
        subs    x6, x12, x6
        sbc     x5, x5, x7
        mul     x7, x22, x28
        umulh   x12, x22, x28
        mul     x13, x23, x27
        umulh   x14, x23, x27
        adds    x7, x7, x13
        adc     x12, x12, x14
        mul     x13, x24, x26
        umulh   x14, x24, x26
        adds    x7, x7, x13
        adc     x12, x12, x14
        adds    x6, x6, x7
        adc     x5, x5, x12
        subs    x7, x7, x29
        sbc     x4, x12, x4
        mul     x12, x21, x25
        umulh   x13, x21, x25
        adds    x7, x7, x12
        adc     x4, x4, x13
        mul     x12, x8, x16
        umulh   x8, x8, x16
        adds    x6, x6, x12
        adc     x5, x5, x8
        mul     x8, x9, x20
        umulh   x9, x9, x20
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x10, x19
        umulh   x9, x10, x19
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x11, x17
        umulh   x9, x11, x17
        adds    x7, x7, x8
        adc     x4, x4, x9
        and     x8, x6, #0xffffffffffffff
        extr    x5, x5, x6, #56
        and     x6, x7, #0xffffffffffffff
        extr    x4, x4, x7, #56
        ldp     x7, x9, [x0, #192]
        ldp     x10, x11, [sp, #128]
        mul     x12, x7, x11
        umulh   x7, x7, x11
        mul     x11, x9, x10
        umulh   x9, x9, x10
        adds    x10, x12, x11
        adc     x7, x7, x9
        ldp     x9, x11, [x0, #208]
        ldp     x12, x13, [sp, #144]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        subs    x13, x10, x14
        sbc     x9, x7, x9
        mul     x14, x11, x12
        umulh   x11, x11, x12
        subs    x12, x13, x14
        sbc     x9, x9, x11
        ldp     x11, x13, [sp, #16]
        ldp     x14, x15, [sp, #48]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x16, x15
        adc     x11, x11, x13
        adds    x12, x12, x14
        adc     x9, x9, x11
        subs    x10, x14, x10
        sbc     x7, x11, x7
        ldp     x11, x13, [sp, #0]
        ldp     x14, x15, [sp, #32]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x10, x10, x16
        adc     x7, x7, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x11
        adc     x7, x7, x13
        ldp     x11, x13, [x0, #224]
        ldp     x14, x15, [sp, #160]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x12, x12, x16
        adc     x9, x9, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x11, x12, x11
        adc     x9, x9, x13
        ldp     x12, x13, [x0, #240]
        ldp     x14, x15, [sp, #176]
        mul     x16, x12, x15
        umulh   x12, x12, x15
        adds    x10, x10, x16
        adc     x7, x7, x12
        mul     x12, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x12
        adc     x7, x7, x13
        adds    x5, x11, x5
        adc     x9, x9, xzr
        and     x11, x5, #0xffffffffffffff
        extr    x5, x9, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x9, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x10, [x0, #192]
        ldp     x12, x13, [sp, #144]
        ldp     x14, x15, [sp, #128]
        ldp     x16, x17, [x0, #208]
        mul     x19, x7, x12
        umulh   x7, x7, x12
        mul     x12, x10, x15
        umulh   x10, x10, x15
        adds    x12, x19, x12
        adc     x7, x7, x10
        mul     x10, x16, x14
        umulh   x14, x16, x14
        adds    x10, x12, x10
        adc     x7, x7, x14
        mul     x12, x17, x13
        umulh   x13, x17, x13
        subs    x12, x10, x12
        sbc     x13, x7, x13
        ldp     x14, x15, [sp, #16]
        ldp     x16, x17, [sp, #48]
        mul     x19, x15, x17
        umulh   x15, x15, x17
        adds    x12, x12, x19
        adc     x13, x13, x15
        subs    x10, x19, x10
        sbc     x7, x15, x7
        ldp     x15, x17, [sp, #0]
        ldp     x19, x20, [sp, #32]
        mul     x21, x15, x16
        umulh   x15, x15, x16
        adds    x10, x10, x21
        adc     x7, x7, x15
        mul     x15, x17, x20
        umulh   x16, x17, x20
        adds    x10, x10, x15
        adc     x7, x7, x16
        mul     x15, x14, x19
        umulh   x14, x14, x19
        adds    x10, x10, x15
        adc     x7, x7, x14
        ldp     x14, x15, [x0, #224]
        ldp     x16, x17, [sp, #176]
        ldp     x19, x20, [sp, #160]
        ldp     x21, x22, [x0, #240]
        mul     x23, x14, x16
        umulh   x14, x14, x16
        adds    x12, x12, x23
        adc     x13, x13, x14
        mul     x14, x15, x20
        umulh   x15, x15, x20
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x21, x19
        umulh   x15, x21, x19
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x22, x17
        umulh   x15, x22, x17
        adds    x10, x10, x14
        adc     x7, x7, x15
        adds    x5, x12, x5
        adc     x12, x13, xzr
        and     x13, x5, #0xffffffffffffff
        extr    x5, x12, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x10, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x12, [x0, #192]
        ldp     x14, x15, [sp, #144]
        ldp     x16, x17, [x0, #208]
        ldp     x19, x20, [sp, #128]
        mul     x21, x7, x15
        umulh   x7, x7, x15
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x14, x21, x15
        adc     x7, x7, x12
        mul     x12, x16, x20
        umulh   x15, x16, x20
        adds    x12, x14, x12
        adc     x7, x7, x15
        mul     x14, x17, x19
        umulh   x15, x17, x19
        adds    x12, x12, x14
        adc     x7, x7, x15
        ldp     x14, x15, [sp, #0]
        ldp     x16, x17, [sp, #48]
        ldp     x19, x20, [sp, #16]
        ldp     x21, x22, [sp, #32]
        mul     x23, x14, x17
        umulh   x14, x14, x17
        mul     x17, x15, x16
        umulh   x15, x15, x16
        adds    x16, x23, x17
        adc     x14, x14, x15
        mul     x15, x19, x22
        umulh   x17, x19, x22
        adds    x15, x16, x15
        adc     x14, x14, x17
        mul     x16, x20, x21
        umulh   x17, x20, x21
        adds    x15, x15, x16
        adc     x14, x14, x17
        subs    x15, x15, x12
        sbc     x14, x14, x7
        ldp     x16, x17, [x0, #224]
        ldp     x19, x20, [sp, #176]
        ldp     x21, x22, [x0, #240]
        ldp     x23, x24, [sp, #160]
        mul     x25, x16, x20
        umulh   x16, x16, x20
        adds    x12, x12, x25
        adc     x7, x7, x16
        mul     x16, x17, x19
        umulh   x17, x17, x19
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x21, x24
        umulh   x17, x21, x24
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x22, x23
        umulh   x17, x22, x23
        adds    x12, x12, x16
        adc     x7, x7, x17
        adds    x5, x12, x5
        adc     x7, x7, xzr
        and     x12, x5, #0xffffffffffffff
        extr    x5, x7, x5, #56
        stp     x13, x12, [sp, #208]
        adds    x4, x15, x4
        adc     x7, x14, xzr
        and     x12, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        stp     x10, x12, [sp, #240]
        add     x5, x6, x5
        add     x5, x5, x4
        add     x4, x8, x4
        and     x6, x5, #0xffffffffffffff
        lsr     x5, x5, #56
        add     x5, x9, x5
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x11, x4
        stp     x7, x4, [sp, #192]
        stp     x6, x5, [sp, #224]
        add     x1, sp, #2816
        ldp     x4, x5, [x0]
        stp     x4, x5, [x1]
        ldp     x4, x5, [x0, #16]
        stp     x4, x5, [x1, #16]
        ldp     x4, x5, [x0, #32]
        stp     x4, x5, [x1, #32]
        ldp     x4, x5, [x0, #48]
        stp     x4, x5, [x1, #48]
        ldp     x4, x5, [x0, #64]
        stp     x4, x5, [x1, #64]
        ldp     x4, x5, [x0, #80]
        stp     x4, x5, [x1, #80]
        ldp     x4, x5, [x0, #96]
        stp     x4, x5, [x1, #96]
        ldp     x4, x5, [x0, #112]
        stp     x4, x5, [x1, #112]
        ldp     x4, x5, [sp, #192]
        stp     x4, x5, [x1, #128]
        ldp     x4, x5, [sp, #208]
        stp     x4, x5, [x1, #144]
        ldp     x4, x5, [sp, #224]
        stp     x4, x5, [x1, #160]
        ldp     x4, x5, [sp, #240]
        stp     x4, x5, [x1, #176]
        ldp     x4, x5, [x0, #128]
        stp     x4, x5, [x1, #192]
        ldp     x4, x5, [x0, #144]
        stp     x4, x5, [x1, #208]
        ldp     x4, x5, [x0, #160]
        stp     x4, x5, [x1, #224]
        ldp     x4, x5, [x0, #176]
        stp     x4, x5, [x1, #240]
        mov     x4, #1
        stp     xzr, xzr, [x0, #0]
        stp     xzr, xzr, [x0, #16]
        stp     xzr, xzr, [x0, #32]
        stp     xzr, xzr, [x0, #48]
        stp     xzr, xzr, [x0, #192]
        stp     xzr, xzr, [x0, #208]
        stp     xzr, xzr, [x0, #224]
        stp     xzr, xzr, [x0, #240]
        stp     x4, xzr, [x0, #64]
        stp     xzr, xzr, [x0, #80]
        stp     xzr, xzr, [x0, #96]
        stp     xzr, xzr, [x0, #112]
        stp     x4, xzr, [x0, #128]
        stp     xzr, xzr, [x0, #144]
        stp     xzr, xzr, [x0, #160]
        stp     xzr, xzr, [x0, #176]
        mov     x1, #448
        str     x1, [sp, #4024]
Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_loop:
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_dbl)
        ldr     x1, [sp, #4024]
        add     x2, sp, #3072
        ldrsb   x3, [x2, x1]
        cbz     x3, Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_skipp
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_tmul)
        ldr     x1, [sp, #4024]
        add     x2, sp, #3072
        ldrsb   x3, [x2, x1]
        cmp     x3, xzr
        cneg    x4, x3, mi
        csetm   x2, mi
        lsr     x4, x4, #1
        add     x1, sp, #1024
        add     x1, x1, x4, lsl #8
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_selp)
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_add)
Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_skipp:
        ldr     x1, [sp, #4024]
        add     x2, sp, #3536
        ldrsb   x3, [x2, x1]
        cbz     x3, Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_next
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_tmul)
        ldr     x1, [sp, #4024]
        add     x2, sp, #3536
        ldrsb   x3, [x2, x1]
        cmp     x3, xzr
        cneg    x4, x3, mi
        csetm   x2, mi
        lsr     x4, x4, #1
        ldr     x1, [sp, #4016]
        add     x4, x4, x4, lsl #1
        add     x1, x1, x4, lsl #6
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_selb)
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_madd)
Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_next:
        ldr     x1, [sp, #4024]
        subs    x1, x1, #1
        str     x1, [sp, #4024]
        bcs     Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_loop
Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_final:
        ldp     x4, x5, [x0, #128]
        ldp     x6, x7, [x0, #144]
        ldp     x8, x9, [x0, #160]
        ldp     x10, x11, [x0, #176]
        lsr     x12, x11, #56
        mov     x13, #0x100000000
        adds    x4, x4, x5, lsl #56
        lsr     x5, x5, #8
        lsl     x14, x6, #48
        adcs    x5, x5, x14
        lsr     x6, x6, #16
        lsl     x14, x7, #40
        adcs    x6, x6, x14
        lsr     x7, x7, #24
        lsl     x14, x8, #32
        adcs    x7, x7, x14
        lsr     x8, x8, #32
        lsl     x14, x9, #24
        adcs    x8, x8, x14
        lsr     x9, x9, #40
        lsl     x14, x10, #16
        adcs    x9, x9, x14
        lsr     x10, x10, #48
        lsl     x11, x11, #8
        adcs    x10, x10, x11
        adc     x11, x12, xzr
        lsl     x12, x11, #32
        adds    x4, x4, x11
        adcs    x5, x5, xzr
        adcs    x6, x6, xzr
        adcs    x7, x7, x12
        adcs    x8, x8, xzr
        adcs    x9, x9, xzr
        adcs    x10, x10, xzr
        csel    x11, x13, xzr, cs
        adcs    x4, x4, xzr
        adcs    x5, x5, xzr
        adcs    x6, x6, xzr
        adc     x7, x7, x11
        add     x11, sp, #1024
        stp     x4, x5, [x11]
        stp     x6, x7, [x11, #16]
        stp     x8, x9, [x11, #32]
        str     x10, [x11, #48]
        add     x0, sp, #1024
        add     x1, sp, #1024
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_inv_p448)
        add     x0, sp, #512
        add     x4, sp, #1024
        ldp     x5, x6, [x4]
        ldp     x7, x8, [x4, #16]
        ldp     x9, x10, [x4, #32]
        ldr     x4, [x4, #48]
        and     x11, x5, #0xffffffffffffff
        extr    x5, x6, x5, #56
        and     x5, x5, #0xffffffffffffff
        extr    x6, x7, x6, #48
        and     x6, x6, #0xffffffffffffff
        extr    x7, x8, x7, #40
        and     x7, x7, #0xffffffffffffff
        extr    x8, x9, x8, #32
        and     x8, x8, #0xffffffffffffff
        extr    x9, x10, x9, #24
        and     x9, x9, #0xffffffffffffff
        extr    x10, x4, x10, #16
        and     x10, x10, #0xffffffffffffff
        lsr     x4, x4, #8
        stp     x11, x5, [sp, #128]
        stp     x6, x7, [sp, #144]
        stp     x8, x9, [sp, #160]
        stp     x10, x4, [sp, #176]
        ldp     x4, x5, [x0]
        ldp     x6, x7, [x0, #16]
        ldp     x8, x9, [x0, #32]
        ldp     x10, x11, [x0, #48]
        ldp     x12, x13, [sp, #128]
        ldp     x14, x15, [sp, #144]
        ldp     x16, x17, [sp, #160]
        ldp     x19, x20, [sp, #176]
        add     x21, x4, x8
        add     x22, x5, x9
        add     x23, x6, x10
        add     x24, x7, x11
        add     x25, x12, x16
        add     x26, x13, x17
        add     x27, x14, x19
        add     x28, x15, x20
        stp     x21, x22, [sp, #0]
        stp     x23, x24, [sp, #16]
        stp     x25, x26, [sp, #32]
        stp     x27, x28, [sp, #48]
        mul     x29, x4, x12
        umulh   x4, x4, x12
        mul     x12, x5, x15
        umulh   x5, x5, x15
        subs    x12, x29, x12
        sbc     x5, x4, x5
        mul     x15, x6, x14
        umulh   x6, x6, x14
        subs    x12, x12, x15
        sbc     x5, x5, x6
        mul     x6, x7, x13
        umulh   x7, x7, x13
        subs    x6, x12, x6
        sbc     x5, x5, x7
        mul     x7, x22, x28
        umulh   x12, x22, x28
        mul     x13, x23, x27
        umulh   x14, x23, x27
        adds    x7, x7, x13
        adc     x12, x12, x14
        mul     x13, x24, x26
        umulh   x14, x24, x26
        adds    x7, x7, x13
        adc     x12, x12, x14
        adds    x6, x6, x7
        adc     x5, x5, x12
        subs    x7, x7, x29
        sbc     x4, x12, x4
        mul     x12, x21, x25
        umulh   x13, x21, x25
        adds    x7, x7, x12
        adc     x4, x4, x13
        mul     x12, x8, x16
        umulh   x8, x8, x16
        adds    x6, x6, x12
        adc     x5, x5, x8
        mul     x8, x9, x20
        umulh   x9, x9, x20
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x10, x19
        umulh   x9, x10, x19
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x11, x17
        umulh   x9, x11, x17
        adds    x7, x7, x8
        adc     x4, x4, x9
        and     x8, x6, #0xffffffffffffff
        extr    x5, x5, x6, #56
        and     x6, x7, #0xffffffffffffff
        extr    x4, x4, x7, #56
        ldp     x7, x9, [x0]
        ldp     x10, x11, [sp, #128]
        mul     x12, x7, x11
        umulh   x7, x7, x11
        mul     x11, x9, x10
        umulh   x9, x9, x10
        adds    x10, x12, x11
        adc     x7, x7, x9
        ldp     x9, x11, [x0, #16]
        ldp     x12, x13, [sp, #144]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        subs    x13, x10, x14
        sbc     x9, x7, x9
        mul     x14, x11, x12
        umulh   x11, x11, x12
        subs    x12, x13, x14
        sbc     x9, x9, x11
        ldp     x11, x13, [sp, #16]
        ldp     x14, x15, [sp, #48]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x16, x15
        adc     x11, x11, x13
        adds    x12, x12, x14
        adc     x9, x9, x11
        subs    x10, x14, x10
        sbc     x7, x11, x7
        ldp     x11, x13, [sp, #0]
        ldp     x14, x15, [sp, #32]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x10, x10, x16
        adc     x7, x7, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x11
        adc     x7, x7, x13
        ldp     x11, x13, [x0, #32]
        ldp     x14, x15, [sp, #160]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x12, x12, x16
        adc     x9, x9, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x11, x12, x11
        adc     x9, x9, x13
        ldp     x12, x13, [x0, #48]
        ldp     x14, x15, [sp, #176]
        mul     x16, x12, x15
        umulh   x12, x12, x15
        adds    x10, x10, x16
        adc     x7, x7, x12
        mul     x12, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x12
        adc     x7, x7, x13
        adds    x5, x11, x5
        adc     x9, x9, xzr
        and     x11, x5, #0xffffffffffffff
        extr    x5, x9, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x9, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x10, [x0]
        ldp     x12, x13, [sp, #144]
        ldp     x14, x15, [sp, #128]
        ldp     x16, x17, [x0, #16]
        mul     x19, x7, x12
        umulh   x7, x7, x12
        mul     x12, x10, x15
        umulh   x10, x10, x15
        adds    x12, x19, x12
        adc     x7, x7, x10
        mul     x10, x16, x14
        umulh   x14, x16, x14
        adds    x10, x12, x10
        adc     x7, x7, x14
        mul     x12, x17, x13
        umulh   x13, x17, x13
        subs    x12, x10, x12
        sbc     x13, x7, x13
        ldp     x14, x15, [sp, #16]
        ldp     x16, x17, [sp, #48]
        mul     x19, x15, x17
        umulh   x15, x15, x17
        adds    x12, x12, x19
        adc     x13, x13, x15
        subs    x10, x19, x10
        sbc     x7, x15, x7
        ldp     x15, x17, [sp, #0]
        ldp     x19, x20, [sp, #32]
        mul     x21, x15, x16
        umulh   x15, x15, x16
        adds    x10, x10, x21
        adc     x7, x7, x15
        mul     x15, x17, x20
        umulh   x16, x17, x20
        adds    x10, x10, x15
        adc     x7, x7, x16
        mul     x15, x14, x19
        umulh   x14, x14, x19
        adds    x10, x10, x15
        adc     x7, x7, x14
        ldp     x14, x15, [x0, #32]
        ldp     x16, x17, [sp, #176]
        ldp     x19, x20, [sp, #160]
        ldp     x21, x22, [x0, #48]
        mul     x23, x14, x16
        umulh   x14, x14, x16
        adds    x12, x12, x23
        adc     x13, x13, x14
        mul     x14, x15, x20
        umulh   x15, x15, x20
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x21, x19
        umulh   x15, x21, x19
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x22, x17
        umulh   x15, x22, x17
        adds    x10, x10, x14
        adc     x7, x7, x15
        adds    x5, x12, x5
        adc     x12, x13, xzr
        and     x13, x5, #0xffffffffffffff
        extr    x5, x12, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x10, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x12, [x0]
        ldp     x14, x15, [sp, #144]
        ldp     x16, x17, [x0, #16]
        ldp     x19, x20, [sp, #128]
        mul     x21, x7, x15
        umulh   x7, x7, x15
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x14, x21, x15
        adc     x7, x7, x12
        mul     x12, x16, x20
        umulh   x15, x16, x20
        adds    x12, x14, x12
        adc     x7, x7, x15
        mul     x14, x17, x19
        umulh   x15, x17, x19
        adds    x12, x12, x14
        adc     x7, x7, x15
        ldp     x14, x15, [sp, #0]
        ldp     x16, x17, [sp, #48]
        ldp     x19, x20, [sp, #16]
        ldp     x21, x22, [sp, #32]
        mul     x23, x14, x17
        umulh   x14, x14, x17
        mul     x17, x15, x16
        umulh   x15, x15, x16
        adds    x16, x23, x17
        adc     x14, x14, x15
        mul     x15, x19, x22
        umulh   x17, x19, x22
        adds    x15, x16, x15
        adc     x14, x14, x17
        mul     x16, x20, x21
        umulh   x17, x20, x21
        adds    x15, x15, x16
        adc     x14, x14, x17
        subs    x15, x15, x12
        sbc     x14, x14, x7
        ldp     x16, x17, [x0, #32]
        ldp     x19, x20, [sp, #176]
        ldp     x21, x22, [x0, #48]
        ldp     x23, x24, [sp, #160]
        mul     x25, x16, x20
        umulh   x16, x16, x20
        adds    x12, x12, x25
        adc     x7, x7, x16
        mul     x16, x17, x19
        umulh   x17, x17, x19
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x21, x24
        umulh   x17, x21, x24
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x22, x23
        umulh   x17, x22, x23
        adds    x12, x12, x16
        adc     x7, x7, x17
        adds    x5, x12, x5
        adc     x7, x7, xzr
        and     x12, x5, #0xffffffffffffff
        extr    x5, x7, x5, #56
        stp     x13, x12, [sp, #208]
        adds    x4, x15, x4
        adc     x7, x14, xzr
        and     x12, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        stp     x10, x12, [sp, #240]
        add     x5, x6, x5
        add     x5, x5, x4
        add     x4, x8, x4
        and     x6, x5, #0xffffffffffffff
        lsr     x5, x5, #56
        add     x5, x9, x5
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x11, x4
        stp     x7, x4, [sp, #192]
        stp     x6, x5, [sp, #224]
        ldp     x4, x5, [x0, #64]
        ldp     x6, x7, [x0, #80]
        ldp     x8, x9, [x0, #96]
        ldp     x10, x11, [x0, #112]
        ldp     x12, x13, [sp, #128]
        ldp     x14, x15, [sp, #144]
        ldp     x16, x17, [sp, #160]
        ldp     x19, x20, [sp, #176]
        add     x21, x4, x8
        add     x22, x5, x9
        add     x23, x6, x10
        add     x24, x7, x11
        add     x25, x12, x16
        add     x26, x13, x17
        add     x27, x14, x19
        add     x28, x15, x20
        stp     x21, x22, [sp, #0]
        stp     x23, x24, [sp, #16]
        stp     x25, x26, [sp, #32]
        stp     x27, x28, [sp, #48]
        mul     x29, x4, x12
        umulh   x4, x4, x12
        mul     x12, x5, x15
        umulh   x5, x5, x15
        subs    x12, x29, x12
        sbc     x5, x4, x5
        mul     x15, x6, x14
        umulh   x6, x6, x14
        subs    x12, x12, x15
        sbc     x5, x5, x6
        mul     x6, x7, x13
        umulh   x7, x7, x13
        subs    x6, x12, x6
        sbc     x5, x5, x7
        mul     x7, x22, x28
        umulh   x12, x22, x28
        mul     x13, x23, x27
        umulh   x14, x23, x27
        adds    x7, x7, x13
        adc     x12, x12, x14
        mul     x13, x24, x26
        umulh   x14, x24, x26
        adds    x7, x7, x13
        adc     x12, x12, x14
        adds    x6, x6, x7
        adc     x5, x5, x12
        subs    x7, x7, x29
        sbc     x4, x12, x4
        mul     x12, x21, x25
        umulh   x13, x21, x25
        adds    x7, x7, x12
        adc     x4, x4, x13
        mul     x12, x8, x16
        umulh   x8, x8, x16
        adds    x6, x6, x12
        adc     x5, x5, x8
        mul     x8, x9, x20
        umulh   x9, x9, x20
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x10, x19
        umulh   x9, x10, x19
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x11, x17
        umulh   x9, x11, x17
        adds    x7, x7, x8
        adc     x4, x4, x9
        and     x8, x6, #0xffffffffffffff
        extr    x5, x5, x6, #56
        and     x6, x7, #0xffffffffffffff
        extr    x4, x4, x7, #56
        ldp     x7, x9, [x0, #64]
        ldp     x10, x11, [sp, #128]
        mul     x12, x7, x11
        umulh   x7, x7, x11
        mul     x11, x9, x10
        umulh   x9, x9, x10
        adds    x10, x12, x11
        adc     x7, x7, x9
        ldp     x9, x11, [x0, #80]
        ldp     x12, x13, [sp, #144]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        subs    x13, x10, x14
        sbc     x9, x7, x9
        mul     x14, x11, x12
        umulh   x11, x11, x12
        subs    x12, x13, x14
        sbc     x9, x9, x11
        ldp     x11, x13, [sp, #16]
        ldp     x14, x15, [sp, #48]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x16, x15
        adc     x11, x11, x13
        adds    x12, x12, x14
        adc     x9, x9, x11
        subs    x10, x14, x10
        sbc     x7, x11, x7
        ldp     x11, x13, [sp, #0]
        ldp     x14, x15, [sp, #32]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x10, x10, x16
        adc     x7, x7, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x11
        adc     x7, x7, x13
        ldp     x11, x13, [x0, #96]
        ldp     x14, x15, [sp, #160]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x12, x12, x16
        adc     x9, x9, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x11, x12, x11
        adc     x9, x9, x13
        ldp     x12, x13, [x0, #112]
        ldp     x14, x15, [sp, #176]
        mul     x16, x12, x15
        umulh   x12, x12, x15
        adds    x10, x10, x16
        adc     x7, x7, x12
        mul     x12, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x12
        adc     x7, x7, x13
        adds    x5, x11, x5
        adc     x9, x9, xzr
        and     x11, x5, #0xffffffffffffff
        extr    x5, x9, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x9, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x10, [x0, #64]
        ldp     x12, x13, [sp, #144]
        ldp     x14, x15, [sp, #128]
        ldp     x16, x17, [x0, #80]
        mul     x19, x7, x12
        umulh   x7, x7, x12
        mul     x12, x10, x15
        umulh   x10, x10, x15
        adds    x12, x19, x12
        adc     x7, x7, x10
        mul     x10, x16, x14
        umulh   x14, x16, x14
        adds    x10, x12, x10
        adc     x7, x7, x14
        mul     x12, x17, x13
        umulh   x13, x17, x13
        subs    x12, x10, x12
        sbc     x13, x7, x13
        ldp     x14, x15, [sp, #16]
        ldp     x16, x17, [sp, #48]
        mul     x19, x15, x17
        umulh   x15, x15, x17
        adds    x12, x12, x19
        adc     x13, x13, x15
        subs    x10, x19, x10
        sbc     x7, x15, x7
        ldp     x15, x17, [sp, #0]
        ldp     x19, x20, [sp, #32]
        mul     x21, x15, x16
        umulh   x15, x15, x16
        adds    x10, x10, x21
        adc     x7, x7, x15
        mul     x15, x17, x20
        umulh   x16, x17, x20
        adds    x10, x10, x15
        adc     x7, x7, x16
        mul     x15, x14, x19
        umulh   x14, x14, x19
        adds    x10, x10, x15
        adc     x7, x7, x14
        ldp     x14, x15, [x0, #96]
        ldp     x16, x17, [sp, #176]
        ldp     x19, x20, [sp, #160]
        ldp     x21, x22, [x0, #112]
        mul     x23, x14, x16
        umulh   x14, x14, x16
        adds    x12, x12, x23
        adc     x13, x13, x14
        mul     x14, x15, x20
        umulh   x15, x15, x20
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x21, x19
        umulh   x15, x21, x19
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x22, x17
        umulh   x15, x22, x17
        adds    x10, x10, x14
        adc     x7, x7, x15
        adds    x5, x12, x5
        adc     x12, x13, xzr
        and     x13, x5, #0xffffffffffffff
        extr    x5, x12, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x10, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x12, [x0, #64]
        ldp     x14, x15, [sp, #144]
        ldp     x16, x17, [x0, #80]
        ldp     x19, x20, [sp, #128]
        mul     x21, x7, x15
        umulh   x7, x7, x15
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x14, x21, x15
        adc     x7, x7, x12
        mul     x12, x16, x20
        umulh   x15, x16, x20
        adds    x12, x14, x12
        adc     x7, x7, x15
        mul     x14, x17, x19
        umulh   x15, x17, x19
        adds    x12, x12, x14
        adc     x7, x7, x15
        ldp     x14, x15, [sp, #0]
        ldp     x16, x17, [sp, #48]
        ldp     x19, x20, [sp, #16]
        ldp     x21, x22, [sp, #32]
        mul     x23, x14, x17
        umulh   x14, x14, x17
        mul     x17, x15, x16
        umulh   x15, x15, x16
        adds    x16, x23, x17
        adc     x14, x14, x15
        mul     x15, x19, x22
        umulh   x17, x19, x22
        adds    x15, x16, x15
        adc     x14, x14, x17
        mul     x16, x20, x21
        umulh   x17, x20, x21
        adds    x15, x15, x16
        adc     x14, x14, x17
        subs    x15, x15, x12
        sbc     x14, x14, x7
        ldp     x16, x17, [x0, #96]
        ldp     x19, x20, [sp, #176]
        ldp     x21, x22, [x0, #112]
        ldp     x23, x24, [sp, #160]
        mul     x25, x16, x20
        umulh   x16, x16, x20
        adds    x12, x12, x25
        adc     x7, x7, x16
        mul     x16, x17, x19
        umulh   x17, x17, x19
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x21, x24
        umulh   x17, x21, x24
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x22, x23
        umulh   x17, x22, x23
        adds    x12, x12, x16
        adc     x7, x7, x17
        adds    x5, x12, x5
        adc     x7, x7, xzr
        and     x12, x5, #0xffffffffffffff
        extr    x5, x7, x5, #56
        stp     x13, x12, [sp, #272]
        adds    x4, x15, x4
        adc     x7, x14, xzr
        and     x12, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        stp     x10, x12, [sp, #304]
        add     x5, x6, x5
        add     x5, x5, x4
        add     x4, x8, x4
        and     x6, x5, #0xffffffffffffff
        lsr     x5, x5, #56
        add     x5, x9, x5
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x11, x4
        stp     x7, x4, [sp, #256]
        stp     x6, x5, [sp, #288]
        ldr     x4, [sp, #4000]
        ldp     x5, x6, [sp, #192]
        ldp     x7, x8, [sp, #208]
        ldp     x9, x10, [sp, #224]
        ldp     x11, x12, [sp, #240]
        lsr     x13, x12, #56
        mov     x14, #0x100000000
        adds    x5, x5, x6, lsl #56
        lsr     x6, x6, #8
        lsl     x15, x7, #48
        adcs    x6, x6, x15
        lsr     x7, x7, #16
        lsl     x15, x8, #40
        adcs    x7, x7, x15
        lsr     x8, x8, #24
        lsl     x15, x9, #32
        adcs    x8, x8, x15
        lsr     x9, x9, #32
        lsl     x15, x10, #24
        adcs    x9, x9, x15
        lsr     x10, x10, #40
        lsl     x15, x11, #16
        adcs    x10, x10, x15
        lsr     x11, x11, #48
        lsl     x12, x12, #8
        adcs    x11, x11, x12
        adc     x12, x13, xzr
        lsl     x13, x12, #32
        adds    x5, x5, x12
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adcs    x8, x8, x13
        adcs    x9, x9, xzr
        adcs    x10, x10, xzr
        adcs    x11, x11, xzr
        csel    x12, x14, xzr, cs
        adcs    x5, x5, xzr
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adc     x8, x8, x12
        mov     x12, #0xffffffffffffffff
        mov     x13, #0xfffffffeffffffff
        subs    x14, x5, x12
        sbcs    x15, x6, x12
        sbcs    x16, x7, x12
        sbcs    x13, x8, x13
        sbcs    x17, x9, x12
        sbcs    x19, x10, x12
        sbcs    x12, x11, x12
        csel    x5, x5, x14, cc
        csel    x6, x6, x15, cc
        csel    x7, x7, x16, cc
        csel    x8, x8, x13, cc
        csel    x9, x9, x17, cc
        csel    x10, x10, x19, cc
        csel    x11, x11, x12, cc
        stp     x5, x6, [x4]
        stp     x7, x8, [x4, #16]
        stp     x9, x10, [x4, #32]
        str     x11, [x4, #48]
        ldp     x5, x6, [sp, #256]
        ldp     x7, x8, [sp, #272]
        ldp     x9, x10, [sp, #288]
        ldp     x11, x12, [sp, #304]
        lsr     x13, x12, #56
        mov     x14, #0x100000000
        adds    x5, x5, x6, lsl #56
        lsr     x6, x6, #8
        lsl     x15, x7, #48
        adcs    x6, x6, x15
        lsr     x7, x7, #16
        lsl     x15, x8, #40
        adcs    x7, x7, x15
        lsr     x8, x8, #24
        lsl     x15, x9, #32
        adcs    x8, x8, x15
        lsr     x9, x9, #32
        lsl     x15, x10, #24
        adcs    x9, x9, x15
        lsr     x10, x10, #40
        lsl     x15, x11, #16
        adcs    x10, x10, x15
        lsr     x11, x11, #48
        lsl     x12, x12, #8
        adcs    x11, x11, x12
        adc     x12, x13, xzr
        lsl     x13, x12, #32
        adds    x5, x5, x12
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adcs    x8, x8, x13
        adcs    x9, x9, xzr
        adcs    x10, x10, xzr
        adcs    x11, x11, xzr
        csel    x12, x14, xzr, cs
        adcs    x5, x5, xzr
        adcs    x6, x6, xzr
        adcs    x7, x7, xzr
        adc     x8, x8, x12
        mov     x12, #0xffffffffffffffff
        mov     x13, #0xfffffffeffffffff
        subs    x14, x5, x12
        sbcs    x15, x6, x12
        sbcs    x16, x7, x12
        sbcs    x13, x8, x13
        sbcs    x17, x9, x12
        sbcs    x19, x10, x12
        sbcs    x12, x11, x12
        csel    x5, x5, x14, cc
        csel    x6, x6, x15, cc
        csel    x7, x7, x16, cc
        csel    x8, x8, x13, cc
        csel    x9, x9, x17, cc
        csel    x10, x10, x19, cc
        csel    x11, x11, x12, cc
        stp     x5, x6, [x4, #56]
        stp     x7, x8, [x4, #72]
        stp     x9, x10, [x4, #88]
        str     x11, [x4, #104]
        CFI_INC_SP(NSPACE)
        CFI_STACKLOAD2(x29,x30,80)
        CFI_STACKLOAD2(x27,x28,64)
        CFI_STACKLOAD2(x25,x26,48)
        CFI_STACKLOAD2(x23,x24,32)
        CFI_STACKLOAD2(x21,x22,16)
        CFI_POP2N(x19,x20,96)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(edwards448_scalarmuldouble_VARIABLE_TIME_alt)

// Local subroutine: wNAF recoding of a scalar k < 2^448: x0 = output (449
// signed bytes), x1 = k (8 words, the top one zero), x2 = the width w

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_recode)

Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_recode:
        CFI_START
        mov     x3, #1
        lsl     x4, x3, x2
        sub     x5, x2, #1
        lsl     x5, x3, x5
        sub     x6, x4, #1
        ldr     x7, [x1]
        and     x7, x7, x6
        mov     x8, xzr
Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_recode_loop:
        and     x9, x7, x5
        sub     x10, x7, x9, lsl #1
        lsr     x11, x7, #1
        tst     x7, #1
        csel    x10, x10, xzr, ne
        csel    x7, x9, x11, ne
        strb    w10, [x0, x8]
        add     x12, x8, x2
        lsr     x13, x12, #6
        ldr     x14, [x1, x13, lsl #3]
        lsr     x14, x14, x12
        and     x14, x14, #1
        neg     x14, x14
        and     x14, x14, x5
        add     x7, x7, x14
        add     x8, x8, #1
        cmp     x8, #449
        bne     Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_recode_loop
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_recode)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_dbl)

Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_dbl:
        CFI_START
        ldp     x1, x2, [x0]
        ldp     x3, x4, [x0, #64]
        add     x1, x1, x3
        add     x2, x2, x4
        stp     x1, x2, [sp, #320]
        ldp     x1, x2, [x0, #16]
        ldp     x3, x4, [x0, #80]
        add     x1, x1, x3
        add     x2, x2, x4
        stp     x1, x2, [sp, #336]
        ldp     x1, x2, [x0, #32]
        ldp     x3, x4, [x0, #96]
        add     x1, x1, x3
        add     x2, x2, x4
        stp     x1, x2, [sp, #352]
        ldp     x1, x2, [x0, #48]
        ldp     x3, x4, [x0, #112]
        add     x1, x1, x3
        add     x2, x2, x4
        stp     x1, x2, [sp, #368]
        ldp     x1, x2, [x0]
        ldp     x3, x4, [x0, #16]
        ldp     x5, x6, [x0, #32]
        ldp     x7, x8, [x0, #48]
        add     x9, x1, x5
        add     x10, x2, x6
        add     x11, x3, x7
        add     x12, x4, x8
        lsl     x13, x1, #1
        lsl     x14, x2, #1
        lsl     x15, x3, #1
        lsl     x4, x4, #1
        lsl     x16, x5, #1
        lsl     x17, x6, #1
        lsl     x19, x7, #1
        lsl     x8, x8, #1
        lsl     x20, x9, #1
        lsl     x21, x10, #1
        lsl     x22, x11, #1
        lsl     x23, x12, #1
        stp     x9, x10, [sp, #0]
        stp     x11, x12, [sp, #16]
        stp     x20, x21, [sp, #32]
        stp     x22, x23, [sp, #48]
        stp     x13, x14, [sp, #64]
        stp     x15, x4, [sp, #80]
        stp     x16, x17, [sp, #96]
        stp     x19, x8, [sp, #112]
        mul     x12, x1, x1
        umulh   x1, x1, x1
        mul     x13, x2, x4
        umulh   x2, x2, x4
        subs    x4, x12, x13
        sbc     x2, x1, x2
        mul     x13, x3, x3
        umulh   x3, x3, x3
        subs    x4, x4, x13
        sbc     x2, x2, x3
        mul     x3, x10, x23
        umulh   x10, x10, x23
        mul     x13, x11, x11
        umulh   x11, x11, x11
        adds    x3, x3, x13
        adc     x10, x10, x11
        adds    x4, x4, x3
        adc     x2, x2, x10
        subs    x3, x3, x12
        sbc     x1, x10, x1
        mul     x10, x9, x9
        umulh   x9, x9, x9
        adds    x3, x3, x10
        adc     x1, x1, x9
        mul     x9, x5, x5
        umulh   x5, x5, x5
        adds    x4, x4, x9
        adc     x2, x2, x5
        mul     x5, x6, x8
        umulh   x6, x6, x8
        adds    x3, x3, x5
        adc     x1, x1, x6
        mul     x5, x7, x7
        umulh   x6, x7, x7
        adds    x3, x3, x5
        adc     x1, x1, x6
        and     x5, x4, #0xffffffffffffff
        extr    x2, x2, x4, #56
        and     x4, x3, #0xffffffffffffff
        extr    x1, x1, x3, #56
        ldp     x3, x6, [x0]
        ldp     x6, x7, [sp, #64]
        mul     x6, x3, x7
        umulh   x3, x3, x7
        ldp     x7, x8, [x0, #16]
        ldp     x8, x9, [sp, #80]
        mul     x8, x7, x9
        umulh   x7, x7, x9
        subs    x8, x6, x8
        sbc     x7, x3, x7
        ldp     x9, x10, [sp, #16]
        ldp     x10, x11, [sp, #48]
        mul     x10, x9, x11
        umulh   x9, x9, x11
        adds    x8, x8, x10
        adc     x7, x7, x9
        subs    x6, x10, x6
        sbc     x3, x9, x3
        ldp     x9, x10, [sp, #0]
        ldp     x10, x11, [sp, #32]
        mul     x10, x9, x11
        umulh   x9, x9, x11
        adds    x6, x6, x10
        adc     x3, x3, x9
        ldp     x9, x10, [x0, #32]
        ldp     x10, x11, [sp, #96]
        mul     x10, x9, x11
        umulh   x9, x9, x11
        adds    x8, x8, x10
        adc     x7, x7, x9
        ldp     x9, x10, [x0, #48]
        ldp     x10, x11, [sp, #112]
        mul     x10, x9, x11
        umulh   x9, x9, x11
        adds    x6, x6, x10
        adc     x3, x3, x9
        adds    x2, x8, x2
        adc     x7, x7, xzr
        and     x8, x2, #0xffffffffffffff
        extr    x2, x7, x2, #56
        adds    x1, x6, x1
        adc     x3, x3, xzr
        and     x6, x1, #0xffffffffffffff
        extr    x1, x3, x1, #56
        ldp     x3, x7, [x0]
        ldp     x9, x10, [sp, #80]
        mul     x10, x3, x9
        umulh   x3, x3, x9
        mul     x9, x7, x7
        umulh   x7, x7, x7
        adds    x9, x10, x9
        adc     x3, x3, x7
        ldp     x7, x10, [x0, #16]
        mul     x7, x10, x10
        umulh   x10, x10, x10
        subs    x7, x9, x7
        sbc     x10, x3, x10
        ldp     x11, x12, [sp, #16]
        mul     x11, x12, x12
        umulh   x12, x12, x12
        adds    x7, x7, x11
        adc     x10, x10, x12
        subs    x9, x11, x9
        sbc     x3, x12, x3
        ldp     x11, x12, [sp, #0]
        ldp     x13, x14, [sp, #48]
        mul     x14, x11, x13
        umulh   x11, x11, x13
        adds    x9, x9, x14
        adc     x3, x3, x11
        mul     x11, x12, x12
        umulh   x12, x12, x12
        adds    x9, x9, x11
        adc     x3, x3, x12
        ldp     x11, x12, [x0, #32]
        ldp     x13, x14, [sp, #112]
        mul     x14, x11, x13
        umulh   x11, x11, x13
        adds    x7, x7, x14
        adc     x10, x10, x11
        mul     x11, x12, x12
        umulh   x12, x12, x12
        adds    x7, x7, x11
        adc     x10, x10, x12
        ldp     x11, x12, [x0, #48]
        mul     x11, x12, x12
        umulh   x12, x12, x12
        adds    x9, x9, x11
        adc     x3, x3, x12
        adds    x2, x7, x2
        adc     x7, x10, xzr
        and     x10, x2, #0xffffffffffffff
        extr    x2, x7, x2, #56
        adds    x1, x9, x1
        adc     x3, x3, xzr
        and     x7, x1, #0xffffffffffffff
        extr    x1, x3, x1, #56
        ldp     x3, x9, [x0]
        ldp     x11, x12, [sp, #80]
        mul     x13, x3, x12
        umulh   x3, x3, x12
        mul     x12, x9, x11
        umulh   x9, x9, x11
        adds    x11, x13, x12
        adc     x3, x3, x9
        ldp     x9, x12, [sp, #0]
        ldp     x13, x14, [sp, #48]
        mul     x15, x9, x14
        umulh   x9, x9, x14
        mul     x14, x12, x13
        umulh   x12, x12, x13
        adds    x13, x15, x14
        adc     x9, x9, x12
        subs    x12, x13, x11
        sbc     x9, x9, x3
        ldp     x13, x14, [x0, #32]
        ldp     x15, x16, [sp, #112]
        mul     x17, x13, x16
        umulh   x13, x13, x16
        adds    x11, x11, x17
        adc     x3, x3, x13
        mul     x13, x14, x15
        umulh   x14, x14, x15
        adds    x11, x11, x13
        adc     x3, x3, x14
        adds    x2, x11, x2
        adc     x3, x3, xzr
        and     x11, x2, #0xffffffffffffff
        extr    x2, x3, x2, #56
        stp     x10, x11, [sp, #144]
        adds    x1, x12, x1
        adc     x3, x9, xzr
        and     x9, x1, #0xffffffffffffff
        extr    x1, x3, x1, #56
        stp     x7, x9, [sp, #176]
        add     x2, x4, x2
        add     x2, x2, x1
        add     x1, x5, x1
        and     x3, x2, #0xffffffffffffff
        lsr     x2, x2, #56
        add     x2, x6, x2
        and     x4, x1, #0xffffffffffffff
        lsr     x1, x1, #56
        add     x1, x8, x1
        stp     x4, x1, [sp, #128]
        stp     x3, x2, [sp, #160]
        ldp     x1, x2, [x0, #64]
        ldp     x3, x4, [x0, #80]
        ldp     x5, x6, [x0, #96]
        ldp     x7, x8, [x0, #112]
        add     x9, x1, x5
        add     x10, x2, x6
        add     x11, x3, x7
        add     x12, x4, x8
        lsl     x13, x1, #1
        lsl     x14, x2, #1
        lsl     x15, x3, #1
        lsl     x4, x4, #1
        lsl     x16, x5, #1
        lsl     x17, x6, #1
        lsl     x19, x7, #1
        lsl     x8, x8, #1
        lsl     x20, x9, #1
        lsl     x21, x10, #1
        lsl     x22, x11, #1
        lsl     x23, x12, #1
        stp     x9, x10, [sp, #0]
        stp     x11, x12, [sp, #16]
        stp     x20, x21, [sp, #32]
        stp     x22, x23, [sp, #48]
        stp     x13, x14, [sp, #64]
        stp     x15, x4, [sp, #80]
        stp     x16, x17, [sp, #96]
        stp     x19, x8, [sp, #112]
        mul     x12, x1, x1
        umulh   x1, x1, x1
        mul     x13, x2, x4
        umulh   x2, x2, x4
        subs    x4, x12, x13
        sbc     x2, x1, x2
        mul     x13, x3, x3
        umulh   x3, x3, x3
        subs    x4, x4, x13
        sbc     x2, x2, x3
        mul     x3, x10, x23
        umulh   x10, x10, x23
        mul     x13, x11, x11
        umulh   x11, x11, x11
        adds    x3, x3, x13
        adc     x10, x10, x11
        adds    x4, x4, x3
        adc     x2, x2, x10
        subs    x3, x3, x12
        sbc     x1, x10, x1
        mul     x10, x9, x9
        umulh   x9, x9, x9
        adds    x3, x3, x10
        adc     x1, x1, x9
        mul     x9, x5, x5
        umulh   x5, x5, x5
        adds    x4, x4, x9
        adc     x2, x2, x5
        mul     x5, x6, x8
        umulh   x6, x6, x8
        adds    x3, x3, x5
        adc     x1, x1, x6
        mul     x5, x7, x7
        umulh   x6, x7, x7
        adds    x3, x3, x5
        adc     x1, x1, x6
        and     x5, x4, #0xffffffffffffff
        extr    x2, x2, x4, #56
        and     x4, x3, #0xffffffffffffff
        extr    x1, x1, x3, #56
        ldp     x3, x6, [x0, #64]
        ldp     x6, x7, [sp, #64]
        mul     x6, x3, x7
        umulh   x3, x3, x7
        ldp     x7, x8, [x0, #80]
        ldp     x8, x9, [sp, #80]
        mul     x8, x7, x9
        umulh   x7, x7, x9
        subs    x8, x6, x8
        sbc     x7, x3, x7
        ldp     x9, x10, [sp, #16]
        ldp     x10, x11, [sp, #48]
        mul     x10, x9, x11
        umulh   x9, x9, x11
        adds    x8, x8, x10
        adc     x7, x7, x9
        subs    x6, x10, x6
        sbc     x3, x9, x3
        ldp     x9, x10, [sp, #0]
        ldp     x10, x11, [sp, #32]
        mul     x10, x9, x11
        umulh   x9, x9, x11
        adds    x6, x6, x10
        adc     x3, x3, x9
        ldp     x9, x10, [x0, #96]
        ldp     x10, x11, [sp, #96]
        mul     x10, x9, x11
        umulh   x9, x9, x11
        adds    x8, x8, x10
        adc     x7, x7, x9
        ldp     x9, x10, [x0, #112]
        ldp     x10, x11, [sp, #112]
        mul     x10, x9, x11
        umulh   x9, x9, x11
        adds    x6, x6, x10
        adc     x3, x3, x9
        adds    x2, x8, x2
        adc     x7, x7, xzr
        and     x8, x2, #0xffffffffffffff
        extr    x2, x7, x2, #56
        adds    x1, x6, x1
        adc     x3, x3, xzr
        and     x6, x1, #0xffffffffffffff
        extr    x1, x3, x1, #56
        ldp     x3, x7, [x0, #64]
        ldp     x9, x10, [sp, #80]
        mul     x10, x3, x9
        umulh   x3, x3, x9
        mul     x9, x7, x7
        umulh   x7, x7, x7
        adds    x9, x10, x9
        adc     x3, x3, x7
        ldp     x7, x10, [x0, #80]
        mul     x7, x10, x10
        umulh   x10, x10, x10
        subs    x7, x9, x7
        sbc     x10, x3, x10
        ldp     x11, x12, [sp, #16]
        mul     x11, x12, x12
        umulh   x12, x12, x12
        adds    x7, x7, x11
        adc     x10, x10, x12
        subs    x9, x11, x9
        sbc     x3, x12, x3
        ldp     x11, x12, [sp, #0]
        ldp     x13, x14, [sp, #48]
        mul     x14, x11, x13
        umulh   x11, x11, x13
        adds    x9, x9, x14
        adc     x3, x3, x11
        mul     x11, x12, x12
        umulh   x12, x12, x12
        adds    x9, x9, x11
        adc     x3, x3, x12
        ldp     x11, x12, [x0, #96]
        ldp     x13, x14, [sp, #112]
        mul     x14, x11, x13
        umulh   x11, x11, x13
        adds    x7, x7, x14
        adc     x10, x10, x11
        mul     x11, x12, x12
        umulh   x12, x12, x12
        adds    x7, x7, x11
        adc     x10, x10, x12
        ldp     x11, x12, [x0, #112]
        mul     x11, x12, x12
        umulh   x12, x12, x12
        adds    x9, x9, x11
        adc     x3, x3, x12
        adds    x2, x7, x2
        adc     x7, x10, xzr
        and     x10, x2, #0xffffffffffffff
        extr    x2, x7, x2, #56
        adds    x1, x9, x1
        adc     x3, x3, xzr
        and     x7, x1, #0xffffffffffffff
        extr    x1, x3, x1, #56
        ldp     x3, x9, [x0, #64]
        ldp     x11, x12, [sp, #80]
        mul     x13, x3, x12
        umulh   x3, x3, x12
        mul     x12, x9, x11
        umulh   x9, x9, x11
        adds    x11, x13, x12
        adc     x3, x3, x9
        ldp     x9, x12, [sp, #0]
        ldp     x13, x14, [sp, #48]
        mul     x15, x9, x14
        umulh   x9, x9, x14
        mul     x14, x12, x13
        umulh   x12, x12, x13
        adds    x13, x15, x14
        adc     x9, x9, x12
        subs    x12, x13, x11
        sbc     x9, x9, x3
        ldp     x13, x14, [x0, #96]
        ldp     x15, x16, [sp, #112]
        mul     x17, x13, x16
        umulh   x13, x13, x16
        adds    x11, x11, x17
        adc     x3, x3, x13
        mul     x13, x14, x15
        umulh   x14, x14, x15
        adds    x11, x11, x13
        adc     x3, x3, x14
        adds    x2, x11, x2
        adc     x3, x3, xzr
        and     x11, x2, #0xffffffffffffff
        extr    x2, x3, x2, #56
        stp     x10, x11, [sp, #208]
        adds    x1, x12, x1
        adc     x3, x9, xzr
        and     x9, x1, #0xffffffffffffff
        extr    x1, x3, x1, #56
        stp     x7, x9, [sp, #240]
        add     x2, x4, x2
        add     x2, x2, x1
        add     x1, x5, x1
        and     x3, x2, #0xffffffffffffff
        lsr     x2, x2, #56
        add     x2, x6, x2
        and     x4, x1, #0xffffffffffffff
        lsr     x1, x1, #56
        add     x1, x8, x1
        stp     x4, x1, [sp, #192]
        stp     x3, x2, [sp, #224]
        ldp     x1, x2, [x0, #128]
        ldp     x3, x4, [x0, #144]
        ldp     x5, x6, [x0, #160]
        ldp     x7, x8, [x0, #176]
        add     x9, x1, x5
        add     x10, x2, x6
        add     x11, x3, x7
        add     x12, x4, x8
        lsl     x13, x1, #1
        lsl     x14, x2, #1
        lsl     x15, x3, #1
        lsl     x4, x4, #1
        lsl     x16, x5, #1
        lsl     x17, x6, #1
        lsl     x19, x7, #1
        lsl     x8, x8, #1
        lsl     x20, x9, #1
        lsl     x21, x10, #1
        lsl     x22, x11, #1
        lsl     x23, x12, #1
        stp     x9, x10, [sp, #0]
        stp     x11, x12, [sp, #16]
        stp     x20, x21, [sp, #32]
        stp     x22, x23, [sp, #48]
        stp     x13, x14, [sp, #64]
        stp     x15, x4, [sp, #80]
        stp     x16, x17, [sp, #96]
        stp     x19, x8, [sp, #112]
        mul     x12, x1, x1
        umulh   x1, x1, x1
        mul     x13, x2, x4
        umulh   x2, x2, x4
        subs    x4, x12, x13
        sbc     x2, x1, x2
        mul     x13, x3, x3
        umulh   x3, x3, x3
        subs    x4, x4, x13
        sbc     x2, x2, x3
        mul     x3, x10, x23
        umulh   x10, x10, x23
        mul     x13, x11, x11
        umulh   x11, x11, x11
        adds    x3, x3, x13
        adc     x10, x10, x11
        adds    x4, x4, x3
        adc     x2, x2, x10
        subs    x3, x3, x12
        sbc     x1, x10, x1
        mul     x10, x9, x9
        umulh   x9, x9, x9
        adds    x3, x3, x10
        adc     x1, x1, x9
        mul     x9, x5, x5
        umulh   x5, x5, x5
        adds    x4, x4, x9
        adc     x2, x2, x5
        mul     x5, x6, x8
        umulh   x6, x6, x8
        adds    x3, x3, x5
        adc     x1, x1, x6
        mul     x5, x7, x7
        umulh   x6, x7, x7
        adds    x3, x3, x5
        adc     x1, x1, x6
        and     x5, x4, #0xffffffffffffff
        extr    x2, x2, x4, #56
        and     x4, x3, #0xffffffffffffff
        extr    x1, x1, x3, #56
        ldp     x3, x6, [x0, #128]
        ldp     x6, x7, [sp, #64]
        mul     x6, x3, x7
        umulh   x3, x3, x7
        ldp     x7, x8, [x0, #144]
        ldp     x8, x9, [sp, #80]
        mul     x8, x7, x9
        umulh   x7, x7, x9
        subs    x8, x6, x8
        sbc     x7, x3, x7
        ldp     x9, x10, [sp, #16]
        ldp     x10, x11, [sp, #48]
        mul     x10, x9, x11
        umulh   x9, x9, x11
        adds    x8, x8, x10
        adc     x7, x7, x9
        subs    x6, x10, x6
        sbc     x3, x9, x3
        ldp     x9, x10, [sp, #0]
        ldp     x10, x11, [sp, #32]
        mul     x10, x9, x11
        umulh   x9, x9, x11
        adds    x6, x6, x10
        adc     x3, x3, x9
        ldp     x9, x10, [x0, #160]
        ldp     x10, x11, [sp, #96]
        mul     x10, x9, x11
        umulh   x9, x9, x11
        adds    x8, x8, x10
        adc     x7, x7, x9
        ldp     x9, x10, [x0, #176]
        ldp     x10, x11, [sp, #112]
        mul     x10, x9, x11
        umulh   x9, x9, x11
        adds    x6, x6, x10
        adc     x3, x3, x9
        adds    x2, x8, x2
        adc     x7, x7, xzr
        and     x8, x2, #0xffffffffffffff
        extr    x2, x7, x2, #56
        adds    x1, x6, x1
        adc     x3, x3, xzr
        and     x6, x1, #0xffffffffffffff
        extr    x1, x3, x1, #56
        ldp     x3, x7, [x0, #128]
        ldp     x9, x10, [sp, #80]
        mul     x10, x3, x9
        umulh   x3, x3, x9
        mul     x9, x7, x7
        umulh   x7, x7, x7
        adds    x9, x10, x9
        adc     x3, x3, x7
        ldp     x7, x10, [x0, #144]
        mul     x7, x10, x10
        umulh   x10, x10, x10
        subs    x7, x9, x7
        sbc     x10, x3, x10
        ldp     x11, x12, [sp, #16]
        mul     x11, x12, x12
        umulh   x12, x12, x12
        adds    x7, x7, x11
        adc     x10, x10, x12
        subs    x9, x11, x9
        sbc     x3, x12, x3
        ldp     x11, x12, [sp, #0]
        ldp     x13, x14, [sp, #48]
        mul     x14, x11, x13
        umulh   x11, x11, x13
        adds    x9, x9, x14
        adc     x3, x3, x11
        mul     x11, x12, x12
        umulh   x12, x12, x12
        adds    x9, x9, x11
        adc     x3, x3, x12
        ldp     x11, x12, [x0, #160]
        ldp     x13, x14, [sp, #112]
        mul     x14, x11, x13
        umulh   x11, x11, x13
        adds    x7, x7, x14
        adc     x10, x10, x11
        mul     x11, x12, x12
        umulh   x12, x12, x12
        adds    x7, x7, x11
        adc     x10, x10, x12
        ldp     x11, x12, [x0, #176]
        mul     x11, x12, x12
        umulh   x12, x12, x12
        adds    x9, x9, x11
        adc     x3, x3, x12
        adds    x2, x7, x2
        adc     x7, x10, xzr
        and     x10, x2, #0xffffffffffffff
        extr    x2, x7, x2, #56
        adds    x1, x9, x1
        adc     x3, x3, xzr
        and     x7, x1, #0xffffffffffffff
        extr    x1, x3, x1, #56
        ldp     x3, x9, [x0, #128]
        ldp     x11, x12, [sp, #80]
        mul     x13, x3, x12
        umulh   x3, x3, x12
        mul     x12, x9, x11
        umulh   x9, x9, x11
        adds    x11, x13, x12
        adc     x3, x3, x9
        ldp     x9, x12, [sp, #0]
        ldp     x13, x14, [sp, #48]
        mul     x15, x9, x14
        umulh   x9, x9, x14
        mul     x14, x12, x13
        umulh   x12, x12, x13
        adds    x13, x15, x14
        adc     x9, x9, x12
        subs    x12, x13, x11
        sbc     x9, x9, x3
        ldp     x13, x14, [x0, #160]
        ldp     x15, x16, [sp, #112]
        mul     x17, x13, x16
        umulh   x13, x13, x16
        adds    x11, x11, x17
        adc     x3, x3, x13
        mul     x13, x14, x15
        umulh   x14, x14, x15
        adds    x11, x11, x13
        adc     x3, x3, x14
        adds    x2, x11, x2
        adc     x3, x3, xzr
        and     x11, x2, #0xffffffffffffff
        extr    x2, x3, x2, #56
        stp     x10, x11, [sp, #272]
        adds    x1, x12, x1
        adc     x3, x9, xzr
        and     x9, x1, #0xffffffffffffff
        extr    x1, x3, x1, #56
        stp     x7, x9, [sp, #304]
        add     x2, x4, x2
        add     x2, x2, x1
        add     x1, x5, x1
        and     x3, x2, #0xffffffffffffff
        lsr     x2, x2, #56
        add     x2, x6, x2
        and     x4, x1, #0xffffffffffffff
        lsr     x1, x1, #56
        add     x1, x8, x1
        stp     x4, x1, [sp, #256]
        stp     x3, x2, [sp, #288]
        ldp     x1, x2, [sp, #320]
        ldp     x3, x4, [sp, #336]
        ldp     x5, x6, [sp, #352]
        ldp     x7, x8, [sp, #368]
        add     x9, x1, x5
        add     x10, x2, x6
        add     x11, x3, x7
        add     x12, x4, x8
        lsl     x13, x1, #1
        lsl     x14, x2, #1
        lsl     x15, x3, #1
        lsl     x4, x4, #1
        lsl     x16, x5, #1
        lsl     x17, x6, #1
        lsl     x19, x7, #1
        lsl     x8, x8, #1
        lsl     x20, x9, #1
        lsl     x21, x10, #1
        lsl     x22, x11, #1
        lsl     x23, x12, #1
        stp     x9, x10, [sp, #0]
        stp     x11, x12, [sp, #16]
        stp     x20, x21, [sp, #32]
        stp     x22, x23, [sp, #48]
        stp     x13, x14, [sp, #64]
        stp     x15, x4, [sp, #80]
        stp     x16, x17, [sp, #96]
        stp     x19, x8, [sp, #112]
        mul     x12, x1, x1
        umulh   x1, x1, x1
        mul     x13, x2, x4
        umulh   x2, x2, x4
        subs    x4, x12, x13
        sbc     x2, x1, x2
        mul     x13, x3, x3
        umulh   x3, x3, x3
        subs    x4, x4, x13
        sbc     x2, x2, x3
        mul     x3, x10, x23
        umulh   x10, x10, x23
        mul     x13, x11, x11
        umulh   x11, x11, x11
        adds    x3, x3, x13
        adc     x10, x10, x11
        adds    x4, x4, x3
        adc     x2, x2, x10
        subs    x3, x3, x12
        sbc     x1, x10, x1
        mul     x10, x9, x9
        umulh   x9, x9, x9
        adds    x3, x3, x10
        adc     x1, x1, x9
        mul     x9, x5, x5
        umulh   x5, x5, x5
        adds    x4, x4, x9
        adc     x2, x2, x5
        mul     x5, x6, x8
        umulh   x6, x6, x8
        adds    x3, x3, x5
        adc     x1, x1, x6
        mul     x5, x7, x7
        umulh   x6, x7, x7
        adds    x3, x3, x5
        adc     x1, x1, x6
        and     x5, x4, #0xffffffffffffff
        extr    x2, x2, x4, #56
        and     x4, x3, #0xffffffffffffff
        extr    x1, x1, x3, #56
        ldp     x3, x6, [sp, #320]
        ldp     x6, x7, [sp, #64]
        mul     x6, x3, x7
        umulh   x3, x3, x7
        ldp     x7, x8, [sp, #336]
        ldp     x8, x9, [sp, #80]
        mul     x8, x7, x9
        umulh   x7, x7, x9
        subs    x8, x6, x8
        sbc     x7, x3, x7
        ldp     x9, x10, [sp, #16]
        ldp     x10, x11, [sp, #48]
        mul     x10, x9, x11
        umulh   x9, x9, x11
        adds    x8, x8, x10
        adc     x7, x7, x9
        subs    x6, x10, x6
        sbc     x3, x9, x3
        ldp     x9, x10, [sp, #0]
        ldp     x10, x11, [sp, #32]
        mul     x10, x9, x11
        umulh   x9, x9, x11
        adds    x6, x6, x10
        adc     x3, x3, x9
        ldp     x9, x10, [sp, #352]
        ldp     x10, x11, [sp, #96]
        mul     x10, x9, x11
        umulh   x9, x9, x11
        adds    x8, x8, x10
        adc     x7, x7, x9
        ldp     x9, x10, [sp, #368]
        ldp     x10, x11, [sp, #112]
        mul     x10, x9, x11
        umulh   x9, x9, x11
        adds    x6, x6, x10
        adc     x3, x3, x9
        adds    x2, x8, x2
        adc     x7, x7, xzr
        and     x8, x2, #0xffffffffffffff
        extr    x2, x7, x2, #56
        adds    x1, x6, x1
        adc     x3, x3, xzr
        and     x6, x1, #0xffffffffffffff
        extr    x1, x3, x1, #56
        ldp     x3, x7, [sp, #320]
        ldp     x9, x10, [sp, #80]
        mul     x10, x3, x9
        umulh   x3, x3, x9
        mul     x9, x7, x7
        umulh   x7, x7, x7
        adds    x9, x10, x9
        adc     x3, x3, x7
        ldp     x7, x10, [sp, #336]
        mul     x7, x10, x10
        umulh   x10, x10, x10
        subs    x7, x9, x7
        sbc     x10, x3, x10
        ldp     x11, x12, [sp, #16]
        mul     x11, x12, x12
        umulh   x12, x12, x12
        adds    x7, x7, x11
        adc     x10, x10, x12
        subs    x9, x11, x9
        sbc     x3, x12, x3
        ldp     x11, x12, [sp, #0]
        ldp     x13, x14, [sp, #48]
        mul     x14, x11, x13
        umulh   x11, x11, x13
        adds    x9, x9, x14
        adc     x3, x3, x11
        mul     x11, x12, x12
        umulh   x12, x12, x12
        adds    x9, x9, x11
        adc     x3, x3, x12
        ldp     x11, x12, [sp, #352]
        ldp     x13, x14, [sp, #112]
        mul     x14, x11, x13
        umulh   x11, x11, x13
        adds    x7, x7, x14
        adc     x10, x10, x11
        mul     x11, x12, x12
        umulh   x12, x12, x12
        adds    x7, x7, x11
        adc     x10, x10, x12
        ldp     x11, x12, [sp, #368]
        mul     x11, x12, x12
        umulh   x12, x12, x12
        adds    x9, x9, x11
        adc     x3, x3, x12
        adds    x2, x7, x2
        adc     x7, x10, xzr
        and     x10, x2, #0xffffffffffffff
        extr    x2, x7, x2, #56
        adds    x1, x9, x1
        adc     x3, x3, xzr
        and     x7, x1, #0xffffffffffffff
        extr    x1, x3, x1, #56
        ldp     x3, x9, [sp, #320]
        ldp     x11, x12, [sp, #80]
        mul     x13, x3, x12
        umulh   x3, x3, x12
        mul     x12, x9, x11
        umulh   x9, x9, x11
        adds    x11, x13, x12
        adc     x3, x3, x9
        ldp     x9, x12, [sp, #0]
        ldp     x13, x14, [sp, #48]
        mul     x15, x9, x14
        umulh   x9, x9, x14
        mul     x14, x12, x13
        umulh   x12, x12, x13
        adds    x13, x15, x14
        adc     x9, x9, x12
        subs    x12, x13, x11
        sbc     x9, x9, x3
        ldp     x13, x14, [sp, #352]
        ldp     x15, x16, [sp, #112]
        mul     x17, x13, x16
        umulh   x13, x13, x16
        adds    x11, x11, x17
        adc     x3, x3, x13
        mul     x13, x14, x15
        umulh   x14, x14, x15
        adds    x11, x11, x13
        adc     x3, x3, x14
        adds    x2, x11, x2
        adc     x3, x3, xzr
        and     x11, x2, #0xffffffffffffff
        extr    x2, x3, x2, #56
        stp     x10, x11, [sp, #400]
        adds    x1, x12, x1
        adc     x3, x9, xzr
        and     x9, x1, #0xffffffffffffff
        extr    x1, x3, x1, #56
        stp     x7, x9, [sp, #432]
        add     x2, x4, x2
        add     x2, x2, x1
        add     x1, x5, x1
        and     x3, x2, #0xffffffffffffff
        lsr     x2, x2, #56
        add     x2, x6, x2
        and     x4, x1, #0xffffffffffffff
        lsr     x1, x1, #56
        add     x1, x8, x1
        stp     x4, x1, [sp, #384]
        stp     x3, x2, [sp, #416]
        mov     x1, #0x1fffffffffffffe
        mov     x2, #0x1fffffffffffffc
        ldp     x3, x4, [sp, #128]
        ldp     x5, x6, [sp, #192]
        add     x7, x3, x5
        add     x5, x5, x1
        sub     x3, x5, x3
        add     x5, x4, x6
        add     x6, x6, x1
        sub     x4, x6, x4
        stp     x7, x5, [sp, #320]
        stp     x3, x4, [x0, #448]
        ldp     x3, x4, [sp, #144]
        ldp     x5, x6, [sp, #208]
        add     x7, x3, x5
        add     x5, x5, x1
        sub     x3, x5, x3
        add     x5, x4, x6
        add     x6, x6, x1
        sub     x4, x6, x4
        stp     x7, x5, [sp, #336]
        stp     x3, x4, [x0, #464]
        ldp     x3, x4, [sp, #160]
        ldp     x5, x6, [sp, #224]
        add     x7, x3, x5
        add     x2, x5, x2
        sub     x2, x2, x3
        add     x3, x4, x6
        add     x5, x6, x1
        sub     x4, x5, x4
        stp     x7, x3, [sp, #352]
        stp     x2, x4, [x0, #480]
        ldp     x2, x3, [sp, #176]
        ldp     x4, x5, [sp, #240]
        add     x6, x2, x4
        add     x4, x4, x1
        sub     x2, x4, x2
        add     x4, x3, x5
        add     x1, x5, x1
        sub     x1, x1, x3
        stp     x6, x4, [sp, #368]
        stp     x2, x1, [x0, #496]
        movz    x1, #0xfffd, lsl #0
        movk    x1, #0xffff, lsl #16
        movk    x1, #0xffff, lsl #32
        movk    x1, #0x2ff, lsl #48
        movz    x2, #0xfffa, lsl #0
        movk    x2, #0xffff, lsl #16
        movk    x2, #0xffff, lsl #32
        movk    x2, #0x2ff, lsl #48
        ldp     x3, x4, [sp, #384]
        ldp     x5, x6, [sp, #128]
        ldp     x7, x8, [sp, #192]
        add     x3, x3, x1
        sub     x3, x3, x5
        sub     x3, x3, x7
        and     x5, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        add     x4, x4, x1
        sub     x4, x4, x6
        sub     x4, x4, x8
        add     x3, x4, x3
        and     x4, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        ldp     x6, x7, [sp, #400]
        ldp     x8, x9, [sp, #144]
        ldp     x10, x11, [sp, #208]
        add     x6, x6, x1
        sub     x6, x6, x8
        sub     x6, x6, x10
        add     x3, x6, x3
        and     x6, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        add     x7, x7, x1
        sub     x7, x7, x9
        sub     x7, x7, x11
        add     x3, x7, x3
        and     x7, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        stp     x6, x7, [x0, #400]
        ldp     x6, x7, [sp, #416]
        ldp     x8, x9, [sp, #160]
        ldp     x10, x11, [sp, #224]
        add     x6, x6, x2
        sub     x6, x6, x8
        sub     x6, x6, x10
        add     x3, x6, x3
        and     x6, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        add     x7, x7, x1
        sub     x7, x7, x9
        sub     x7, x7, x11
        add     x3, x7, x3
        and     x7, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        ldp     x8, x9, [sp, #432]
        ldp     x10, x11, [sp, #176]
        ldp     x12, x13, [sp, #240]
        add     x8, x8, x1
        sub     x8, x8, x10
        sub     x8, x8, x12
        add     x3, x8, x3
        and     x8, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        add     x9, x9, x1
        sub     x9, x9, x11
        sub     x9, x9, x13
        add     x3, x9, x3
        and     x9, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        stp     x8, x9, [x0, #432]
        add     x5, x5, x3
        stp     x5, x4, [x0, #384]
        add     x3, x6, x3
        stp     x3, x7, [x0, #416]
        ldp     x3, x4, [sp, #256]
        ldp     x5, x6, [sp, #128]
        ldp     x7, x8, [sp, #192]
        add     x3, x3, x3
        add     x3, x3, x1
        sub     x3, x3, x5
        sub     x3, x3, x7
        and     x5, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        add     x4, x4, x4
        add     x4, x4, x1
        sub     x4, x4, x6
        sub     x4, x4, x8
        add     x3, x4, x3
        and     x4, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        ldp     x6, x7, [sp, #272]
        ldp     x8, x9, [sp, #144]
        ldp     x10, x11, [sp, #208]
        add     x6, x6, x6
        add     x6, x6, x1
        sub     x6, x6, x8
        sub     x6, x6, x10
        add     x3, x6, x3
        and     x6, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        add     x7, x7, x7
        add     x7, x7, x1
        sub     x7, x7, x9
        sub     x7, x7, x11
        add     x3, x7, x3
        and     x7, x3, #0xffffffffffffff
        lsr     x3, x3, #56
        stp     x6, x7, [sp, #400]
        ldp     x6, x7, [sp, #288]
        ldp     x8, x9, [sp, #160]
        ldp     x10, x11, [sp, #224]
        add     x6, x6, x6
        add     x2, x6, x2
        sub     x2, x2, x8
        sub     x2, x2, x10
        add     x2, x2, x3
        and     x3, x2, #0xffffffffffffff
        lsr     x2, x2, #56
        add     x6, x7, x7
        add     x6, x6, x1
        sub     x6, x6, x9
        sub     x6, x6, x11
        add     x2, x6, x2
        and     x6, x2, #0xffffffffffffff
        lsr     x2, x2, #56
        ldp     x7, x8, [sp, #304]
        ldp     x9, x10, [sp, #176]
        ldp     x11, x12, [sp, #240]
        add     x7, x7, x7
        add     x7, x7, x1
        sub     x7, x7, x9
        sub     x7, x7, x11
        add     x2, x7, x2
        and     x7, x2, #0xffffffffffffff
        lsr     x2, x2, #56
        add     x8, x8, x8
        add     x1, x8, x1
        sub     x1, x1, x10
        sub     x1, x1, x12
        add     x1, x1, x2
        and     x2, x1, #0xffffffffffffff
        lsr     x1, x1, #56
        stp     x7, x2, [sp, #432]
        add     x2, x5, x1
        stp     x2, x4, [sp, #384]
        add     x1, x3, x1
        stp     x1, x6, [sp, #416]
        ldp     x1, x2, [x0, #384]
        ldp     x3, x4, [x0, #400]
        ldp     x5, x6, [x0, #416]
        ldp     x7, x8, [x0, #432]
        ldp     x9, x10, [sp, #384]
        ldp     x11, x12, [sp, #400]
        ldp     x13, x14, [sp, #416]
        ldp     x15, x16, [sp, #432]
        add     x17, x1, x5
        add     x19, x2, x6
        add     x20, x3, x7
        add     x21, x4, x8
        add     x22, x9, x13
        add     x23, x10, x14
        add     x24, x11, x15
        add     x25, x12, x16
        stp     x17, x19, [sp, #0]
        stp     x20, x21, [sp, #16]
        stp     x22, x23, [sp, #32]
        stp     x24, x25, [sp, #48]
        mul     x26, x1, x9
        umulh   x1, x1, x9
        mul     x9, x2, x12
        umulh   x2, x2, x12
        subs    x9, x26, x9
        sbc     x2, x1, x2
        mul     x12, x3, x11
        umulh   x3, x3, x11
        subs    x9, x9, x12
        sbc     x2, x2, x3
        mul     x3, x4, x10
        umulh   x4, x4, x10
        subs    x3, x9, x3
        sbc     x2, x2, x4
        mul     x4, x19, x25
        umulh   x9, x19, x25
        mul     x10, x20, x24
        umulh   x11, x20, x24
        adds    x4, x4, x10
        adc     x9, x9, x11
        mul     x10, x21, x23
        umulh   x11, x21, x23
        adds    x4, x4, x10
        adc     x9, x9, x11
        adds    x3, x3, x4
        adc     x2, x2, x9
        subs    x4, x4, x26
        sbc     x1, x9, x1
        mul     x9, x17, x22
        umulh   x10, x17, x22
        adds    x4, x4, x9
        adc     x1, x1, x10
        mul     x9, x5, x13
        umulh   x5, x5, x13
        adds    x3, x3, x9
        adc     x2, x2, x5
        mul     x5, x6, x16
        umulh   x6, x6, x16
        adds    x4, x4, x5
        adc     x1, x1, x6
        mul     x5, x7, x15
        umulh   x6, x7, x15
        adds    x4, x4, x5
        adc     x1, x1, x6
        mul     x5, x8, x14
        umulh   x6, x8, x14
        adds    x4, x4, x5
        adc     x1, x1, x6
        and     x5, x3, #0xffffffffffffff
        extr    x2, x2, x3, #56
        and     x3, x4, #0xffffffffffffff
        extr    x1, x1, x4, #56
        ldp     x4, x6, [x0, #384]
        ldp     x7, x8, [sp, #384]
        mul     x9, x4, x8
        umulh   x4, x4, x8
        mul     x8, x6, x7
        umulh   x6, x6, x7
        adds    x7, x9, x8
        adc     x4, x4, x6
        ldp     x6, x8, [x0, #400]
        ldp     x9, x10, [sp, #400]
        mul     x11, x6, x10
        umulh   x6, x6, x10
        subs    x10, x7, x11
        sbc     x6, x4, x6
        mul     x11, x8, x9
        umulh   x8, x8, x9
        subs    x9, x10, x11
        sbc     x6, x6, x8
        ldp     x8, x10, [sp, #16]
        ldp     x11, x12, [sp, #48]
        mul     x13, x8, x12
        umulh   x8, x8, x12
        mul     x12, x10, x11
        umulh   x10, x10, x11
        adds    x11, x13, x12
        adc     x8, x8, x10
        adds    x9, x9, x11
        adc     x6, x6, x8
        subs    x7, x11, x7
        sbc     x4, x8, x4
        ldp     x8, x10, [sp, #0]
        ldp     x11, x12, [sp, #32]
        mul     x13, x8, x12
        umulh   x8, x8, x12
        adds    x7, x7, x13
        adc     x4, x4, x8
        mul     x8, x10, x11
        umulh   x10, x10, x11
        adds    x7, x7, x8
        adc     x4, x4, x10
        ldp     x8, x10, [x0, #416]
        ldp     x11, x12, [sp, #416]
        mul     x13, x8, x12
        umulh   x8, x8, x12
        adds    x9, x9, x13
        adc     x6, x6, x8
        mul     x8, x10, x11
        umulh   x10, x10, x11
        adds    x8, x9, x8
        adc     x6, x6, x10
        ldp     x9, x10, [x0, #432]
        ldp     x11, x12, [sp, #432]
        mul     x13, x9, x12
        umulh   x9, x9, x12
        adds    x7, x7, x13
        adc     x4, x4, x9
        mul     x9, x10, x11
        umulh   x10, x10, x11
        adds    x7, x7, x9
        adc     x4, x4, x10
        adds    x2, x8, x2
        adc     x6, x6, xzr
        and     x8, x2, #0xffffffffffffff
        extr    x2, x6, x2, #56
        adds    x1, x7, x1
        adc     x4, x4, xzr
        and     x6, x1, #0xffffffffffffff
        extr    x1, x4, x1, #56
        ldp     x4, x7, [x0, #384]
        ldp     x9, x10, [sp, #400]
        ldp     x11, x12, [sp, #384]
        ldp     x13, x14, [x0, #400]
        mul     x15, x4, x9
        umulh   x4, x4, x9
        mul     x9, x7, x12
        umulh   x7, x7, x12
        adds    x9, x15, x9
        adc     x4, x4, x7
        mul     x7, x13, x11
        umulh   x11, x13, x11
        adds    x7, x9, x7
        adc     x4, x4, x11
        mul     x9, x14, x10
        umulh   x10, x14, x10
        subs    x9, x7, x9
        sbc     x10, x4, x10
        ldp     x11, x12, [sp, #16]
        ldp     x13, x14, [sp, #48]
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x9, x9, x15
        adc     x10, x10, x12
        subs    x7, x15, x7
        sbc     x4, x12, x4
        ldp     x12, x14, [sp, #0]
        ldp     x15, x16, [sp, #32]
        mul     x17, x12, x13
        umulh   x12, x12, x13
        adds    x7, x7, x17
        adc     x4, x4, x12
        mul     x12, x14, x16
        umulh   x13, x14, x16
        adds    x7, x7, x12
        adc     x4, x4, x13
        mul     x12, x11, x15
        umulh   x11, x11, x15
        adds    x7, x7, x12
        adc     x4, x4, x11
        ldp     x11, x12, [x0, #416]
        ldp     x13, x14, [sp, #432]
        ldp     x15, x16, [sp, #416]
        ldp     x17, x19, [x0, #432]
        mul     x20, x11, x13
        umulh   x11, x11, x13
        adds    x9, x9, x20
        adc     x10, x10, x11
        mul     x11, x12, x16
        umulh   x12, x12, x16
        adds    x9, x9, x11
        adc     x10, x10, x12
        mul     x11, x17, x15
        umulh   x12, x17, x15
        adds    x9, x9, x11
        adc     x10, x10, x12
        mul     x11, x19, x14
        umulh   x12, x19, x14
        adds    x7, x7, x11
        adc     x4, x4, x12
        adds    x2, x9, x2
        adc     x9, x10, xzr
        and     x10, x2, #0xffffffffffffff
        extr    x2, x9, x2, #56
        adds    x1, x7, x1
        adc     x4, x4, xzr
        and     x7, x1, #0xffffffffffffff
        extr    x1, x4, x1, #56
        ldp     x4, x9, [x0, #384]
        ldp     x11, x12, [sp, #400]
        ldp     x13, x14, [x0, #400]
        ldp     x15, x16, [sp, #384]
        mul     x17, x4, x12
        umulh   x4, x4, x12
        mul     x12, x9, x11
        umulh   x9, x9, x11
        adds    x11, x17, x12
        adc     x4, x4, x9
        mul     x9, x13, x16
        umulh   x12, x13, x16
        adds    x9, x11, x9
        adc     x4, x4, x12
        mul     x11, x14, x15
        umulh   x12, x14, x15
        adds    x9, x9, x11
        adc     x4, x4, x12
        ldp     x11, x12, [sp, #0]
        ldp     x13, x14, [sp, #48]
        ldp     x15, x16, [sp, #16]
        ldp     x17, x19, [sp, #32]
        mul     x20, x11, x14
        umulh   x11, x11, x14
        mul     x14, x12, x13
        umulh   x12, x12, x13
        adds    x13, x20, x14
        adc     x11, x11, x12
        mul     x12, x15, x19
        umulh   x14, x15, x19
        adds    x12, x13, x12
        adc     x11, x11, x14
        mul     x13, x16, x17
        umulh   x14, x16, x17
        adds    x12, x12, x13
        adc     x11, x11, x14
        subs    x12, x12, x9
        sbc     x11, x11, x4
        ldp     x13, x14, [x0, #416]
        ldp     x15, x16, [sp, #432]
        ldp     x17, x19, [x0, #432]
        ldp     x20, x21, [sp, #416]
        mul     x22, x13, x16
        umulh   x13, x13, x16
        adds    x9, x9, x22
        adc     x4, x4, x13
        mul     x13, x14, x15
        umulh   x14, x14, x15
        adds    x9, x9, x13
        adc     x4, x4, x14
        mul     x13, x17, x21
        umulh   x14, x17, x21
        adds    x9, x9, x13
        adc     x4, x4, x14
        mul     x13, x19, x20
        umulh   x14, x19, x20
        adds    x9, x9, x13
        adc     x4, x4, x14
        adds    x2, x9, x2
        adc     x4, x4, xzr
        and     x9, x2, #0xffffffffffffff
        extr    x2, x4, x2, #56
        stp     x10, x9, [x0, #16]
        adds    x1, x12, x1
        adc     x4, x11, xzr
        and     x9, x1, #0xffffffffffffff
        extr    x1, x4, x1, #56
        stp     x7, x9, [x0, #48]
        add     x2, x3, x2
        add     x2, x2, x1
        add     x1, x5, x1
        and     x3, x2, #0xffffffffffffff
        lsr     x2, x2, #56
        add     x2, x6, x2
        and     x4, x1, #0xffffffffffffff
        lsr     x1, x1, #56
        add     x1, x8, x1
        stp     x4, x1, [x0]
        stp     x3, x2, [x0, #32]
        ldp     x1, x2, [sp, #320]
        ldp     x3, x4, [sp, #336]
        ldp     x5, x6, [sp, #352]
        ldp     x7, x8, [sp, #368]
        ldp     x9, x10, [x0, #448]
        ldp     x11, x12, [x0, #464]
        ldp     x13, x14, [x0, #480]
        ldp     x15, x16, [x0, #496]
        add     x17, x1, x5
        add     x19, x2, x6
        add     x20, x3, x7
        add     x21, x4, x8
        add     x22, x9, x13
        add     x23, x10, x14
        add     x24, x11, x15
        add     x25, x12, x16
        stp     x17, x19, [sp, #0]
        stp     x20, x21, [sp, #16]
        stp     x22, x23, [sp, #32]
        stp     x24, x25, [sp, #48]
        mul     x26, x1, x9
        umulh   x1, x1, x9
        mul     x9, x2, x12
        umulh   x2, x2, x12
        subs    x9, x26, x9
        sbc     x2, x1, x2
        mul     x12, x3, x11
        umulh   x3, x3, x11
        subs    x9, x9, x12
        sbc     x2, x2, x3
        mul     x3, x4, x10
        umulh   x4, x4, x10
        subs    x3, x9, x3
        sbc     x2, x2, x4
        mul     x4, x19, x25
        umulh   x9, x19, x25
        mul     x10, x20, x24
        umulh   x11, x20, x24
        adds    x4, x4, x10
        adc     x9, x9, x11
        mul     x10, x21, x23
        umulh   x11, x21, x23
        adds    x4, x4, x10
        adc     x9, x9, x11
        adds    x3, x3, x4
        adc     x2, x2, x9
        subs    x4, x4, x26
        sbc     x1, x9, x1
        mul     x9, x17, x22
        umulh   x10, x17, x22
        adds    x4, x4, x9
        adc     x1, x1, x10
        mul     x9, x5, x13
        umulh   x5, x5, x13
        adds    x3, x3, x9
        adc     x2, x2, x5
        mul     x5, x6, x16
        umulh   x6, x6, x16
        adds    x4, x4, x5
        adc     x1, x1, x6
        mul     x5, x7, x15
        umulh   x6, x7, x15
        adds    x4, x4, x5
        adc     x1, x1, x6
        mul     x5, x8, x14
        umulh   x6, x8, x14
        adds    x4, x4, x5
        adc     x1, x1, x6
        and     x5, x3, #0xffffffffffffff
        extr    x2, x2, x3, #56
        and     x3, x4, #0xffffffffffffff
        extr    x1, x1, x4, #56
        ldp     x4, x6, [sp, #320]
        ldp     x7, x8, [x0, #448]
        mul     x9, x4, x8
        umulh   x4, x4, x8
        mul     x8, x6, x7
        umulh   x6, x6, x7
        adds    x7, x9, x8
        adc     x4, x4, x6
        ldp     x6, x8, [sp, #336]
        ldp     x9, x10, [x0, #464]
        mul     x11, x6, x10
        umulh   x6, x6, x10
        subs    x10, x7, x11
        sbc     x6, x4, x6
        mul     x11, x8, x9
        umulh   x8, x8, x9
        subs    x9, x10, x11
        sbc     x6, x6, x8
        ldp     x8, x10, [sp, #16]
        ldp     x11, x12, [sp, #48]
        mul     x13, x8, x12
        umulh   x8, x8, x12
        mul     x12, x10, x11
        umulh   x10, x10, x11
        adds    x11, x13, x12
        adc     x8, x8, x10
        adds    x9, x9, x11
        adc     x6, x6, x8
        subs    x7, x11, x7
        sbc     x4, x8, x4
        ldp     x8, x10, [sp, #0]
        ldp     x11, x12, [sp, #32]
        mul     x13, x8, x12
        umulh   x8, x8, x12
        adds    x7, x7, x13
        adc     x4, x4, x8
        mul     x8, x10, x11
        umulh   x10, x10, x11
        adds    x7, x7, x8
        adc     x4, x4, x10
        ldp     x8, x10, [sp, #352]
        ldp     x11, x12, [x0, #480]
        mul     x13, x8, x12
        umulh   x8, x8, x12
        adds    x9, x9, x13
        adc     x6, x6, x8
        mul     x8, x10, x11
        umulh   x10, x10, x11
        adds    x8, x9, x8
        adc     x6, x6, x10
        ldp     x9, x10, [sp, #368]
        ldp     x11, x12, [x0, #496]
        mul     x13, x9, x12
        umulh   x9, x9, x12
        adds    x7, x7, x13
        adc     x4, x4, x9
        mul     x9, x10, x11
        umulh   x10, x10, x11
        adds    x7, x7, x9
        adc     x4, x4, x10
        adds    x2, x8, x2
        adc     x6, x6, xzr
        and     x8, x2, #0xffffffffffffff
        extr    x2, x6, x2, #56
        adds    x1, x7, x1
        adc     x4, x4, xzr
        and     x6, x1, #0xffffffffffffff
        extr    x1, x4, x1, #56
        ldp     x4, x7, [sp, #320]
        ldp     x9, x10, [x0, #464]
        ldp     x11, x12, [x0, #448]
        ldp     x13, x14, [sp, #336]
        mul     x15, x4, x9
        umulh   x4, x4, x9
        mul     x9, x7, x12
        umulh   x7, x7, x12
        adds    x9, x15, x9
        adc     x4, x4, x7
        mul     x7, x13, x11
        umulh   x11, x13, x11
        adds    x7, x9, x7
        adc     x4, x4, x11
        mul     x9, x14, x10
        umulh   x10, x14, x10
        subs    x9, x7, x9
        sbc     x10, x4, x10
        ldp     x11, x12, [sp, #16]
        ldp     x13, x14, [sp, #48]
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x9, x9, x15
        adc     x10, x10, x12
        subs    x7, x15, x7
        sbc     x4, x12, x4
        ldp     x12, x14, [sp, #0]
        ldp     x15, x16, [sp, #32]
        mul     x17, x12, x13
        umulh   x12, x12, x13
        adds    x7, x7, x17
        adc     x4, x4, x12
        mul     x12, x14, x16
        umulh   x13, x14, x16
        adds    x7, x7, x12
        adc     x4, x4, x13
        mul     x12, x11, x15
        umulh   x11, x11, x15
        adds    x7, x7, x12
        adc     x4, x4, x11
        ldp     x11, x12, [sp, #352]
        ldp     x13, x14, [x0, #496]
        ldp     x15, x16, [x0, #480]
        ldp     x17, x19, [sp, #368]
        mul     x20, x11, x13
        umulh   x11, x11, x13
        adds    x9, x9, x20
        adc     x10, x10, x11
        mul     x11, x12, x16
        umulh   x12, x12, x16
        adds    x9, x9, x11
        adc     x10, x10, x12
        mul     x11, x17, x15
        umulh   x12, x17, x15
        adds    x9, x9, x11
        adc     x10, x10, x12
        mul     x11, x19, x14
        umulh   x12, x19, x14
        adds    x7, x7, x11
        adc     x4, x4, x12
        adds    x2, x9, x2
        adc     x9, x10, xzr
        and     x10, x2, #0xffffffffffffff
        extr    x2, x9, x2, #56
        adds    x1, x7, x1
        adc     x4, x4, xzr
        and     x7, x1, #0xffffffffffffff
        extr    x1, x4, x1, #56
        ldp     x4, x9, [sp, #320]
        ldp     x11, x12, [x0, #464]
        ldp     x13, x14, [sp, #336]
        ldp     x15, x16, [x0, #448]
        mul     x17, x4, x12
        umulh   x4, x4, x12
        mul     x12, x9, x11
        umulh   x9, x9, x11
        adds    x11, x17, x12
        adc     x4, x4, x9
        mul     x9, x13, x16
        umulh   x12, x13, x16
        adds    x9, x11, x9
        adc     x4, x4, x12
        mul     x11, x14, x15
        umulh   x12, x14, x15
        adds    x9, x9, x11
        adc     x4, x4, x12
        ldp     x11, x12, [sp, #0]
        ldp     x13, x14, [sp, #48]
        ldp     x15, x16, [sp, #16]
        ldp     x17, x19, [sp, #32]
        mul     x20, x11, x14
        umulh   x11, x11, x14
        mul     x14, x12, x13
        umulh   x12, x12, x13
        adds    x13, x20, x14
        adc     x11, x11, x12
        mul     x12, x15, x19
        umulh   x14, x15, x19
        adds    x12, x13, x12
        adc     x11, x11, x14
        mul     x13, x16, x17
        umulh   x14, x16, x17
        adds    x12, x12, x13
        adc     x11, x11, x14
        subs    x12, x12, x9
        sbc     x11, x11, x4
        ldp     x13, x14, [sp, #352]
        ldp     x15, x16, [x0, #496]
        ldp     x17, x19, [sp, #368]
        ldp     x20, x21, [x0, #480]
        mul     x22, x13, x16
        umulh   x13, x13, x16
        adds    x9, x9, x22
        adc     x4, x4, x13
        mul     x13, x14, x15
        umulh   x14, x14, x15
        adds    x9, x9, x13
        adc     x4, x4, x14
        mul     x13, x17, x21
        umulh   x14, x17, x21
        adds    x9, x9, x13
        adc     x4, x4, x14
        mul     x13, x19, x20
        umulh   x14, x19, x20
        adds    x9, x9, x13
        adc     x4, x4, x14
        adds    x2, x9, x2
        adc     x4, x4, xzr
        and     x9, x2, #0xffffffffffffff
        extr    x2, x4, x2, #56
        stp     x10, x9, [x0, #80]
        adds    x1, x12, x1
        adc     x4, x11, xzr
        and     x9, x1, #0xffffffffffffff
        extr    x1, x4, x1, #56
        stp     x7, x9, [x0, #112]
        add     x2, x3, x2
        add     x2, x2, x1
        add     x1, x5, x1
        and     x3, x2, #0xffffffffffffff
        lsr     x2, x2, #56
        add     x2, x6, x2
        and     x4, x1, #0xffffffffffffff
        lsr     x1, x1, #56
        add     x1, x8, x1
        stp     x4, x1, [x0, #64]
        stp     x3, x2, [x0, #96]
        ldp     x1, x2, [sp, #320]
        ldp     x3, x4, [sp, #336]
        ldp     x5, x6, [sp, #352]
        ldp     x7, x8, [sp, #368]
        ldp     x9, x10, [sp, #384]
        ldp     x11, x12, [sp, #400]
        ldp     x13, x14, [sp, #416]
        ldp     x15, x16, [sp, #432]
        add     x17, x1, x5
        add     x19, x2, x6
        add     x20, x3, x7
        add     x21, x4, x8
        add     x22, x9, x13
        add     x23, x10, x14
        add     x24, x11, x15
        add     x25, x12, x16
        stp     x17, x19, [sp, #0]
        stp     x20, x21, [sp, #16]
        stp     x22, x23, [sp, #32]
        stp     x24, x25, [sp, #48]
        mul     x26, x1, x9
        umulh   x1, x1, x9
        mul     x9, x2, x12
        umulh   x2, x2, x12
        subs    x9, x26, x9
        sbc     x2, x1, x2
        mul     x12, x3, x11
        umulh   x3, x3, x11
        subs    x9, x9, x12
        sbc     x2, x2, x3
        mul     x3, x4, x10
        umulh   x4, x4, x10
        subs    x3, x9, x3
        sbc     x2, x2, x4
        mul     x4, x19, x25
        umulh   x9, x19, x25
        mul     x10, x20, x24
        umulh   x11, x20, x24
        adds    x4, x4, x10
        adc     x9, x9, x11
        mul     x10, x21, x23
        umulh   x11, x21, x23
        adds    x4, x4, x10
        adc     x9, x9, x11
        adds    x3, x3, x4
        adc     x2, x2, x9
        subs    x4, x4, x26
        sbc     x1, x9, x1
        mul     x9, x17, x22
        umulh   x10, x17, x22
        adds    x4, x4, x9
        adc     x1, x1, x10
        mul     x9, x5, x13
        umulh   x5, x5, x13
        adds    x3, x3, x9
        adc     x2, x2, x5
        mul     x5, x6, x16
        umulh   x6, x6, x16
        adds    x4, x4, x5
        adc     x1, x1, x6
        mul     x5, x7, x15
        umulh   x6, x7, x15
        adds    x4, x4, x5
        adc     x1, x1, x6
        mul     x5, x8, x14
        umulh   x6, x8, x14
        adds    x4, x4, x5
        adc     x1, x1, x6
        and     x5, x3, #0xffffffffffffff
        extr    x2, x2, x3, #56
        and     x3, x4, #0xffffffffffffff
        extr    x1, x1, x4, #56
        ldp     x4, x6, [sp, #320]
        ldp     x7, x8, [sp, #384]
        mul     x9, x4, x8
        umulh   x4, x4, x8
        mul     x8, x6, x7
        umulh   x6, x6, x7
        adds    x7, x9, x8
        adc     x4, x4, x6
        ldp     x6, x8, [sp, #336]
        ldp     x9, x10, [sp, #400]
        mul     x11, x6, x10
        umulh   x6, x6, x10
        subs    x10, x7, x11
        sbc     x6, x4, x6
        mul     x11, x8, x9
        umulh   x8, x8, x9
        subs    x9, x10, x11
        sbc     x6, x6, x8
        ldp     x8, x10, [sp, #16]
        ldp     x11, x12, [sp, #48]
        mul     x13, x8, x12
        umulh   x8, x8, x12
        mul     x12, x10, x11
        umulh   x10, x10, x11
        adds    x11, x13, x12
        adc     x8, x8, x10
        adds    x9, x9, x11
        adc     x6, x6, x8
        subs    x7, x11, x7
        sbc     x4, x8, x4
        ldp     x8, x10, [sp, #0]
        ldp     x11, x12, [sp, #32]
        mul     x13, x8, x12
        umulh   x8, x8, x12
        adds    x7, x7, x13
        adc     x4, x4, x8
        mul     x8, x10, x11
        umulh   x10, x10, x11
        adds    x7, x7, x8
        adc     x4, x4, x10
        ldp     x8, x10, [sp, #352]
        ldp     x11, x12, [sp, #416]
        mul     x13, x8, x12
        umulh   x8, x8, x12
        adds    x9, x9, x13
        adc     x6, x6, x8
        mul     x8, x10, x11
        umulh   x10, x10, x11
        adds    x8, x9, x8
        adc     x6, x6, x10
        ldp     x9, x10, [sp, #368]
        ldp     x11, x12, [sp, #432]
        mul     x13, x9, x12
        umulh   x9, x9, x12
        adds    x7, x7, x13
        adc     x4, x4, x9
        mul     x9, x10, x11
        umulh   x10, x10, x11
        adds    x7, x7, x9
        adc     x4, x4, x10
        adds    x2, x8, x2
        adc     x6, x6, xzr
        and     x8, x2, #0xffffffffffffff
        extr    x2, x6, x2, #56
        adds    x1, x7, x1
        adc     x4, x4, xzr
        and     x6, x1, #0xffffffffffffff
        extr    x1, x4, x1, #56
        ldp     x4, x7, [sp, #320]
        ldp     x9, x10, [sp, #400]
        ldp     x11, x12, [sp, #384]
        ldp     x13, x14, [sp, #336]
        mul     x15, x4, x9
        umulh   x4, x4, x9
        mul     x9, x7, x12
        umulh   x7, x7, x12
        adds    x9, x15, x9
        adc     x4, x4, x7
        mul     x7, x13, x11
        umulh   x11, x13, x11
        adds    x7, x9, x7
        adc     x4, x4, x11
        mul     x9, x14, x10
        umulh   x10, x14, x10
        subs    x9, x7, x9
        sbc     x10, x4, x10
        ldp     x11, x12, [sp, #16]
        ldp     x13, x14, [sp, #48]
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x9, x9, x15
        adc     x10, x10, x12
        subs    x7, x15, x7
        sbc     x4, x12, x4
        ldp     x12, x14, [sp, #0]
        ldp     x15, x16, [sp, #32]
        mul     x17, x12, x13
        umulh   x12, x12, x13
        adds    x7, x7, x17
        adc     x4, x4, x12
        mul     x12, x14, x16
        umulh   x13, x14, x16
        adds    x7, x7, x12
        adc     x4, x4, x13
        mul     x12, x11, x15
        umulh   x11, x11, x15
        adds    x7, x7, x12
        adc     x4, x4, x11
        ldp     x11, x12, [sp, #352]
        ldp     x13, x14, [sp, #432]
        ldp     x15, x16, [sp, #416]
        ldp     x17, x19, [sp, #368]
        mul     x20, x11, x13
        umulh   x11, x11, x13
        adds    x9, x9, x20
        adc     x10, x10, x11
        mul     x11, x12, x16
        umulh   x12, x12, x16
        adds    x9, x9, x11
        adc     x10, x10, x12
        mul     x11, x17, x15
        umulh   x12, x17, x15
        adds    x9, x9, x11
        adc     x10, x10, x12
        mul     x11, x19, x14
        umulh   x12, x19, x14
        adds    x7, x7, x11
        adc     x4, x4, x12
        adds    x2, x9, x2
        adc     x9, x10, xzr
        and     x10, x2, #0xffffffffffffff
        extr    x2, x9, x2, #56
        adds    x1, x7, x1
        adc     x4, x4, xzr
        and     x7, x1, #0xffffffffffffff
        extr    x1, x4, x1, #56
        ldp     x4, x9, [sp, #320]
        ldp     x11, x12, [sp, #400]
        ldp     x13, x14, [sp, #336]
        ldp     x15, x16, [sp, #384]
        mul     x17, x4, x12
        umulh   x4, x4, x12
        mul     x12, x9, x11
        umulh   x9, x9, x11
        adds    x11, x17, x12
        adc     x4, x4, x9
        mul     x9, x13, x16
        umulh   x12, x13, x16
        adds    x9, x11, x9
        adc     x4, x4, x12
        mul     x11, x14, x15
        umulh   x12, x14, x15
        adds    x9, x9, x11
        adc     x4, x4, x12
        ldp     x11, x12, [sp, #0]
        ldp     x13, x14, [sp, #48]
        ldp     x15, x16, [sp, #16]
        ldp     x17, x19, [sp, #32]
        mul     x20, x11, x14
        umulh   x11, x11, x14
        mul     x14, x12, x13
        umulh   x12, x12, x13
        adds    x13, x20, x14
        adc     x11, x11, x12
        mul     x12, x15, x19
        umulh   x14, x15, x19
        adds    x12, x13, x12
        adc     x11, x11, x14
        mul     x13, x16, x17
        umulh   x14, x16, x17
        adds    x12, x12, x13
        adc     x11, x11, x14
        subs    x12, x12, x9
        sbc     x11, x11, x4
        ldp     x13, x14, [sp, #352]
        ldp     x15, x16, [sp, #432]
        ldp     x17, x19, [sp, #368]
        ldp     x20, x21, [sp, #416]
        mul     x22, x13, x16
        umulh   x13, x13, x16
        adds    x9, x9, x22
        adc     x4, x4, x13
        mul     x13, x14, x15
        umulh   x14, x14, x15
        adds    x9, x9, x13
        adc     x4, x4, x14
        mul     x13, x17, x21
        umulh   x14, x17, x21
        adds    x9, x9, x13
        adc     x4, x4, x14
        mul     x13, x19, x20
        umulh   x14, x19, x20
        adds    x9, x9, x13
        adc     x4, x4, x14
        adds    x2, x9, x2
        adc     x4, x4, xzr
        and     x9, x2, #0xffffffffffffff
        extr    x2, x4, x2, #56
        stp     x10, x9, [x0, #144]
        adds    x1, x12, x1
        adc     x4, x11, xzr
        and     x9, x1, #0xffffffffffffff
        extr    x1, x4, x1, #56
        stp     x7, x9, [x0, #176]
        add     x2, x3, x2
        add     x2, x2, x1
        add     x1, x5, x1
        and     x3, x2, #0xffffffffffffff
        lsr     x2, x2, #56
        add     x2, x6, x2
        and     x4, x1, #0xffffffffffffff
        lsr     x1, x1, #56
        add     x1, x8, x1
        stp     x4, x1, [x0, #128]
        stp     x3, x2, [x0, #160]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_dbl)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_tmul)

Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_tmul:
        CFI_START
        ldp     x4, x5, [x0, #384]
        ldp     x6, x7, [x0, #400]
        ldp     x8, x9, [x0, #416]
        ldp     x10, x11, [x0, #432]
        ldp     x12, x13, [x0, #448]
        ldp     x14, x15, [x0, #464]
        ldp     x16, x17, [x0, #480]
        ldp     x19, x20, [x0, #496]
        add     x21, x4, x8
        add     x22, x5, x9
        add     x23, x6, x10
        add     x24, x7, x11
        add     x25, x12, x16
        add     x26, x13, x17
        add     x27, x14, x19
        add     x28, x15, x20
        stp     x21, x22, [sp, #0]
        stp     x23, x24, [sp, #16]
        stp     x25, x26, [sp, #32]
        stp     x27, x28, [sp, #48]
        mul     x29, x4, x12
        umulh   x4, x4, x12
        mul     x12, x5, x15
        umulh   x5, x5, x15
        subs    x12, x29, x12
        sbc     x5, x4, x5
        mul     x15, x6, x14
        umulh   x6, x6, x14
        subs    x12, x12, x15
        sbc     x5, x5, x6
        mul     x6, x7, x13
        umulh   x7, x7, x13
        subs    x6, x12, x6
        sbc     x5, x5, x7
        mul     x7, x22, x28
        umulh   x12, x22, x28
        mul     x13, x23, x27
        umulh   x14, x23, x27
        adds    x7, x7, x13
        adc     x12, x12, x14
        mul     x13, x24, x26
        umulh   x14, x24, x26
        adds    x7, x7, x13
        adc     x12, x12, x14
        adds    x6, x6, x7
        adc     x5, x5, x12
        subs    x7, x7, x29
        sbc     x4, x12, x4
        mul     x12, x21, x25
        umulh   x13, x21, x25
        adds    x7, x7, x12
        adc     x4, x4, x13
        mul     x12, x8, x16
        umulh   x8, x8, x16
        adds    x6, x6, x12
        adc     x5, x5, x8
        mul     x8, x9, x20
        umulh   x9, x9, x20
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x10, x19
        umulh   x9, x10, x19
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x11, x17
        umulh   x9, x11, x17
        adds    x7, x7, x8
        adc     x4, x4, x9
        and     x8, x6, #0xffffffffffffff
        extr    x5, x5, x6, #56
        and     x6, x7, #0xffffffffffffff
        extr    x4, x4, x7, #56
        ldp     x7, x9, [x0, #384]
        ldp     x10, x11, [x0, #448]
        mul     x12, x7, x11
        umulh   x7, x7, x11
        mul     x11, x9, x10
        umulh   x9, x9, x10
        adds    x10, x12, x11
        adc     x7, x7, x9
        ldp     x9, x11, [x0, #400]
        ldp     x12, x13, [x0, #464]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        subs    x13, x10, x14
        sbc     x9, x7, x9
        mul     x14, x11, x12
        umulh   x11, x11, x12
        subs    x12, x13, x14
        sbc     x9, x9, x11
        ldp     x11, x13, [sp, #16]
        ldp     x14, x15, [sp, #48]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x16, x15
        adc     x11, x11, x13
        adds    x12, x12, x14
        adc     x9, x9, x11
        subs    x10, x14, x10
        sbc     x7, x11, x7
        ldp     x11, x13, [sp, #0]
        ldp     x14, x15, [sp, #32]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x10, x10, x16
        adc     x7, x7, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x11
        adc     x7, x7, x13
        ldp     x11, x13, [x0, #416]
        ldp     x14, x15, [x0, #480]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x12, x12, x16
        adc     x9, x9, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x11, x12, x11
        adc     x9, x9, x13
        ldp     x12, x13, [x0, #432]
        ldp     x14, x15, [x0, #496]
        mul     x16, x12, x15
        umulh   x12, x12, x15
        adds    x10, x10, x16
        adc     x7, x7, x12
        mul     x12, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x12
        adc     x7, x7, x13
        adds    x5, x11, x5
        adc     x9, x9, xzr
        and     x11, x5, #0xffffffffffffff
        extr    x5, x9, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x9, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x10, [x0, #384]
        ldp     x12, x13, [x0, #464]
        ldp     x14, x15, [x0, #448]
        ldp     x16, x17, [x0, #400]
        mul     x19, x7, x12
        umulh   x7, x7, x12
        mul     x12, x10, x15
        umulh   x10, x10, x15
        adds    x12, x19, x12
        adc     x7, x7, x10
        mul     x10, x16, x14
        umulh   x14, x16, x14
        adds    x10, x12, x10
        adc     x7, x7, x14
        mul     x12, x17, x13
        umulh   x13, x17, x13
        subs    x12, x10, x12
        sbc     x13, x7, x13
        ldp     x14, x15, [sp, #16]
        ldp     x16, x17, [sp, #48]
        mul     x19, x15, x17
        umulh   x15, x15, x17
        adds    x12, x12, x19
        adc     x13, x13, x15
        subs    x10, x19, x10
        sbc     x7, x15, x7
        ldp     x15, x17, [sp, #0]
        ldp     x19, x20, [sp, #32]
        mul     x21, x15, x16
        umulh   x15, x15, x16
        adds    x10, x10, x21
        adc     x7, x7, x15
        mul     x15, x17, x20
        umulh   x16, x17, x20
        adds    x10, x10, x15
        adc     x7, x7, x16
        mul     x15, x14, x19
        umulh   x14, x14, x19
        adds    x10, x10, x15
        adc     x7, x7, x14
        ldp     x14, x15, [x0, #416]
        ldp     x16, x17, [x0, #496]
        ldp     x19, x20, [x0, #480]
        ldp     x21, x22, [x0, #432]
        mul     x23, x14, x16
        umulh   x14, x14, x16
        adds    x12, x12, x23
        adc     x13, x13, x14
        mul     x14, x15, x20
        umulh   x15, x15, x20
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x21, x19
        umulh   x15, x21, x19
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x22, x17
        umulh   x15, x22, x17
        adds    x10, x10, x14
        adc     x7, x7, x15
        adds    x5, x12, x5
        adc     x12, x13, xzr
        and     x13, x5, #0xffffffffffffff
        extr    x5, x12, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x10, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x12, [x0, #384]
        ldp     x14, x15, [x0, #464]
        ldp     x16, x17, [x0, #400]
        ldp     x19, x20, [x0, #448]
        mul     x21, x7, x15
        umulh   x7, x7, x15
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x14, x21, x15
        adc     x7, x7, x12
        mul     x12, x16, x20
        umulh   x15, x16, x20
        adds    x12, x14, x12
        adc     x7, x7, x15
        mul     x14, x17, x19
        umulh   x15, x17, x19
        adds    x12, x12, x14
        adc     x7, x7, x15
        ldp     x14, x15, [sp, #0]
        ldp     x16, x17, [sp, #48]
        ldp     x19, x20, [sp, #16]
        ldp     x21, x22, [sp, #32]
        mul     x23, x14, x17
        umulh   x14, x14, x17
        mul     x17, x15, x16
        umulh   x15, x15, x16
        adds    x16, x23, x17
        adc     x14, x14, x15
        mul     x15, x19, x22
        umulh   x17, x19, x22
        adds    x15, x16, x15
        adc     x14, x14, x17
        mul     x16, x20, x21
        umulh   x17, x20, x21
        adds    x15, x15, x16
        adc     x14, x14, x17
        subs    x15, x15, x12
        sbc     x14, x14, x7
        ldp     x16, x17, [x0, #416]
        ldp     x19, x20, [x0, #496]
        ldp     x21, x22, [x0, #432]
        ldp     x23, x24, [x0, #480]
        mul     x25, x16, x20
        umulh   x16, x16, x20
        adds    x12, x12, x25
        adc     x7, x7, x16
        mul     x16, x17, x19
        umulh   x17, x17, x19
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x21, x24
        umulh   x17, x21, x24
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x22, x23
        umulh   x17, x22, x23
        adds    x12, x12, x16
        adc     x7, x7, x17
        adds    x5, x12, x5
        adc     x7, x7, xzr
        and     x12, x5, #0xffffffffffffff
        extr    x5, x7, x5, #56
        stp     x13, x12, [x0, #208]
        adds    x4, x15, x4
        adc     x7, x14, xzr
        and     x12, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        stp     x10, x12, [x0, #240]
        add     x5, x6, x5
        add     x5, x5, x4
        add     x4, x8, x4
        and     x6, x5, #0xffffffffffffff
        lsr     x5, x5, #56
        add     x5, x9, x5
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x11, x4
        stp     x7, x4, [x0, #192]
        stp     x6, x5, [x0, #224]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_tmul)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_add)

Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_add:
        CFI_START
        ldp     x4, x5, [x0]
        ldp     x6, x7, [x0, #64]
        add     x4, x4, x6
        add     x5, x5, x7
        stp     x4, x5, [sp, #320]
        ldp     x4, x5, [x0, #16]
        ldp     x6, x7, [x0, #80]
        add     x4, x4, x6
        add     x5, x5, x7
        stp     x4, x5, [sp, #336]
        ldp     x4, x5, [x0, #32]
        ldp     x6, x7, [x0, #96]
        add     x4, x4, x6
        add     x5, x5, x7
        stp     x4, x5, [sp, #352]
        ldp     x4, x5, [x0, #48]
        ldp     x6, x7, [x0, #112]
        add     x4, x4, x6
        add     x5, x5, x7
        stp     x4, x5, [sp, #368]
        ldp     x4, x5, [x0, #256]
        ldp     x6, x7, [x0, #320]
        add     x4, x4, x6
        add     x5, x5, x7
        stp     x4, x5, [sp, #384]
        ldp     x4, x5, [x0, #272]
        ldp     x6, x7, [x0, #336]
        add     x4, x4, x6
        add     x5, x5, x7
        stp     x4, x5, [sp, #400]
        ldp     x4, x5, [x0, #288]
        ldp     x6, x7, [x0, #352]
        add     x4, x4, x6
        add     x5, x5, x7
        stp     x4, x5, [sp, #416]
        ldp     x4, x5, [x0, #304]
        ldp     x6, x7, [x0, #368]
        add     x4, x4, x6
        add     x5, x5, x7
        stp     x4, x5, [sp, #432]
        ldp     x4, x5, [x0]
        ldp     x6, x7, [x0, #16]
        ldp     x8, x9, [x0, #32]
        ldp     x10, x11, [x0, #48]
        ldp     x12, x13, [x0, #256]
        ldp     x14, x15, [x0, #272]
        ldp     x16, x17, [x0, #288]
        ldp     x19, x20, [x0, #304]
        add     x21, x4, x8
        add     x22, x5, x9
        add     x23, x6, x10
        add     x24, x7, x11
        add     x25, x12, x16
        add     x26, x13, x17
        add     x27, x14, x19
        add     x28, x15, x20
        stp     x21, x22, [sp, #0]
        stp     x23, x24, [sp, #16]
        stp     x25, x26, [sp, #32]
        stp     x27, x28, [sp, #48]
        mul     x29, x4, x12
        umulh   x4, x4, x12
        mul     x12, x5, x15
        umulh   x5, x5, x15
        subs    x12, x29, x12
        sbc     x5, x4, x5
        mul     x15, x6, x14
        umulh   x6, x6, x14
        subs    x12, x12, x15
        sbc     x5, x5, x6
        mul     x6, x7, x13
        umulh   x7, x7, x13
        subs    x6, x12, x6
        sbc     x5, x5, x7
        mul     x7, x22, x28
        umulh   x12, x22, x28
        mul     x13, x23, x27
        umulh   x14, x23, x27
        adds    x7, x7, x13
        adc     x12, x12, x14
        mul     x13, x24, x26
        umulh   x14, x24, x26
        adds    x7, x7, x13
        adc     x12, x12, x14
        adds    x6, x6, x7
        adc     x5, x5, x12
        subs    x7, x7, x29
        sbc     x4, x12, x4
        mul     x12, x21, x25
        umulh   x13, x21, x25
        adds    x7, x7, x12
        adc     x4, x4, x13
        mul     x12, x8, x16
        umulh   x8, x8, x16
        adds    x6, x6, x12
        adc     x5, x5, x8
        mul     x8, x9, x20
        umulh   x9, x9, x20
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x10, x19
        umulh   x9, x10, x19
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x11, x17
        umulh   x9, x11, x17
        adds    x7, x7, x8
        adc     x4, x4, x9
        and     x8, x6, #0xffffffffffffff
        extr    x5, x5, x6, #56
        and     x6, x7, #0xffffffffffffff
        extr    x4, x4, x7, #56
        ldp     x7, x9, [x0]
        ldp     x10, x11, [x0, #256]
        mul     x12, x7, x11
        umulh   x7, x7, x11
        mul     x11, x9, x10
        umulh   x9, x9, x10
        adds    x10, x12, x11
        adc     x7, x7, x9
        ldp     x9, x11, [x0, #16]
        ldp     x12, x13, [x0, #272]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        subs    x13, x10, x14
        sbc     x9, x7, x9
        mul     x14, x11, x12
        umulh   x11, x11, x12
        subs    x12, x13, x14
        sbc     x9, x9, x11
        ldp     x11, x13, [sp, #16]
        ldp     x14, x15, [sp, #48]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x16, x15
        adc     x11, x11, x13
        adds    x12, x12, x14
        adc     x9, x9, x11
        subs    x10, x14, x10
        sbc     x7, x11, x7
        ldp     x11, x13, [sp, #0]
        ldp     x14, x15, [sp, #32]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x10, x10, x16
        adc     x7, x7, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x11
        adc     x7, x7, x13
        ldp     x11, x13, [x0, #32]
        ldp     x14, x15, [x0, #288]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x12, x12, x16
        adc     x9, x9, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x11, x12, x11
        adc     x9, x9, x13
        ldp     x12, x13, [x0, #48]
        ldp     x14, x15, [x0, #304]
        mul     x16, x12, x15
        umulh   x12, x12, x15
        adds    x10, x10, x16
        adc     x7, x7, x12
        mul     x12, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x12
        adc     x7, x7, x13
        adds    x5, x11, x5
        adc     x9, x9, xzr
        and     x11, x5, #0xffffffffffffff
        extr    x5, x9, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x9, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x10, [x0]
        ldp     x12, x13, [x0, #272]
        ldp     x14, x15, [x0, #256]
        ldp     x16, x17, [x0, #16]
        mul     x19, x7, x12
        umulh   x7, x7, x12
        mul     x12, x10, x15
        umulh   x10, x10, x15
        adds    x12, x19, x12
        adc     x7, x7, x10
        mul     x10, x16, x14
        umulh   x14, x16, x14
        adds    x10, x12, x10
        adc     x7, x7, x14
        mul     x12, x17, x13
        umulh   x13, x17, x13
        subs    x12, x10, x12
        sbc     x13, x7, x13
        ldp     x14, x15, [sp, #16]
        ldp     x16, x17, [sp, #48]
        mul     x19, x15, x17
        umulh   x15, x15, x17
        adds    x12, x12, x19
        adc     x13, x13, x15
        subs    x10, x19, x10
        sbc     x7, x15, x7
        ldp     x15, x17, [sp, #0]
        ldp     x19, x20, [sp, #32]
        mul     x21, x15, x16
        umulh   x15, x15, x16
        adds    x10, x10, x21
        adc     x7, x7, x15
        mul     x15, x17, x20
        umulh   x16, x17, x20
        adds    x10, x10, x15
        adc     x7, x7, x16
        mul     x15, x14, x19
        umulh   x14, x14, x19
        adds    x10, x10, x15
        adc     x7, x7, x14
        ldp     x14, x15, [x0, #32]
        ldp     x16, x17, [x0, #304]
        ldp     x19, x20, [x0, #288]
        ldp     x21, x22, [x0, #48]
        mul     x23, x14, x16
        umulh   x14, x14, x16
        adds    x12, x12, x23
        adc     x13, x13, x14
        mul     x14, x15, x20
        umulh   x15, x15, x20
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x21, x19
        umulh   x15, x21, x19
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x22, x17
        umulh   x15, x22, x17
        adds    x10, x10, x14
        adc     x7, x7, x15
        adds    x5, x12, x5
        adc     x12, x13, xzr
        and     x13, x5, #0xffffffffffffff
        extr    x5, x12, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x10, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x12, [x0]
        ldp     x14, x15, [x0, #272]
        ldp     x16, x17, [x0, #16]
        ldp     x19, x20, [x0, #256]
        mul     x21, x7, x15
        umulh   x7, x7, x15
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x14, x21, x15
        adc     x7, x7, x12
        mul     x12, x16, x20
        umulh   x15, x16, x20
        adds    x12, x14, x12
        adc     x7, x7, x15
        mul     x14, x17, x19
        umulh   x15, x17, x19
        adds    x12, x12, x14
        adc     x7, x7, x15
        ldp     x14, x15, [sp, #0]
        ldp     x16, x17, [sp, #48]
        ldp     x19, x20, [sp, #16]
        ldp     x21, x22, [sp, #32]
        mul     x23, x14, x17
        umulh   x14, x14, x17
        mul     x17, x15, x16
        umulh   x15, x15, x16
        adds    x16, x23, x17
        adc     x14, x14, x15
        mul     x15, x19, x22
        umulh   x17, x19, x22
        adds    x15, x16, x15
        adc     x14, x14, x17
        mul     x16, x20, x21
        umulh   x17, x20, x21
        adds    x15, x15, x16
        adc     x14, x14, x17
        subs    x15, x15, x12
        sbc     x14, x14, x7
        ldp     x16, x17, [x0, #32]
        ldp     x19, x20, [x0, #304]
        ldp     x21, x22, [x0, #48]
        ldp     x23, x24, [x0, #288]
        mul     x25, x16, x20
        umulh   x16, x16, x20
        adds    x12, x12, x25
        adc     x7, x7, x16
        mul     x16, x17, x19
        umulh   x17, x17, x19
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x21, x24
        umulh   x17, x21, x24
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x22, x23
        umulh   x17, x22, x23
        adds    x12, x12, x16
        adc     x7, x7, x17
        adds    x5, x12, x5
        adc     x7, x7, xzr
        and     x12, x5, #0xffffffffffffff
        extr    x5, x7, x5, #56
        stp     x13, x12, [sp, #144]
        adds    x4, x15, x4
        adc     x7, x14, xzr
        and     x12, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        stp     x10, x12, [sp, #176]
        add     x5, x6, x5
        add     x5, x5, x4
        add     x4, x8, x4
        and     x6, x5, #0xffffffffffffff
        lsr     x5, x5, #56
        add     x5, x9, x5
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x11, x4
        stp     x7, x4, [sp, #128]
        stp     x6, x5, [sp, #160]
        ldp     x4, x5, [x0, #64]
        ldp     x6, x7, [x0, #80]
        ldp     x8, x9, [x0, #96]
        ldp     x10, x11, [x0, #112]
        ldp     x12, x13, [x0, #320]
        ldp     x14, x15, [x0, #336]
        ldp     x16, x17, [x0, #352]
        ldp     x19, x20, [x0, #368]
        add     x21, x4, x8
        add     x22, x5, x9
        add     x23, x6, x10
        add     x24, x7, x11
        add     x25, x12, x16
        add     x26, x13, x17
        add     x27, x14, x19
        add     x28, x15, x20
        stp     x21, x22, [sp, #0]
        stp     x23, x24, [sp, #16]
        stp     x25, x26, [sp, #32]
        stp     x27, x28, [sp, #48]
        mul     x29, x4, x12
        umulh   x4, x4, x12
        mul     x12, x5, x15
        umulh   x5, x5, x15
        subs    x12, x29, x12
        sbc     x5, x4, x5
        mul     x15, x6, x14
        umulh   x6, x6, x14
        subs    x12, x12, x15
        sbc     x5, x5, x6
        mul     x6, x7, x13
        umulh   x7, x7, x13
        subs    x6, x12, x6
        sbc     x5, x5, x7
        mul     x7, x22, x28
        umulh   x12, x22, x28
        mul     x13, x23, x27
        umulh   x14, x23, x27
        adds    x7, x7, x13
        adc     x12, x12, x14
        mul     x13, x24, x26
        umulh   x14, x24, x26
        adds    x7, x7, x13
        adc     x12, x12, x14
        adds    x6, x6, x7
        adc     x5, x5, x12
        subs    x7, x7, x29
        sbc     x4, x12, x4
        mul     x12, x21, x25
        umulh   x13, x21, x25
        adds    x7, x7, x12
        adc     x4, x4, x13
        mul     x12, x8, x16
        umulh   x8, x8, x16
        adds    x6, x6, x12
        adc     x5, x5, x8
        mul     x8, x9, x20
        umulh   x9, x9, x20
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x10, x19
        umulh   x9, x10, x19
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x11, x17
        umulh   x9, x11, x17
        adds    x7, x7, x8
        adc     x4, x4, x9
        and     x8, x6, #0xffffffffffffff
        extr    x5, x5, x6, #56
        and     x6, x7, #0xffffffffffffff
        extr    x4, x4, x7, #56
        ldp     x7, x9, [x0, #64]
        ldp     x10, x11, [x0, #320]
        mul     x12, x7, x11
        umulh   x7, x7, x11
        mul     x11, x9, x10
        umulh   x9, x9, x10
        adds    x10, x12, x11
        adc     x7, x7, x9
        ldp     x9, x11, [x0, #80]
        ldp     x12, x13, [x0, #336]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        subs    x13, x10, x14
        sbc     x9, x7, x9
        mul     x14, x11, x12
        umulh   x11, x11, x12
        subs    x12, x13, x14
        sbc     x9, x9, x11
        ldp     x11, x13, [sp, #16]
        ldp     x14, x15, [sp, #48]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x16, x15
        adc     x11, x11, x13
        adds    x12, x12, x14
        adc     x9, x9, x11
        subs    x10, x14, x10
        sbc     x7, x11, x7
        ldp     x11, x13, [sp, #0]
        ldp     x14, x15, [sp, #32]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x10, x10, x16
        adc     x7, x7, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x11
        adc     x7, x7, x13
        ldp     x11, x13, [x0, #96]
        ldp     x14, x15, [x0, #352]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x12, x12, x16
        adc     x9, x9, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x11, x12, x11
        adc     x9, x9, x13
        ldp     x12, x13, [x0, #112]
        ldp     x14, x15, [x0, #368]
        mul     x16, x12, x15
        umulh   x12, x12, x15
        adds    x10, x10, x16
        adc     x7, x7, x12
        mul     x12, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x12
        adc     x7, x7, x13
        adds    x5, x11, x5
        adc     x9, x9, xzr
        and     x11, x5, #0xffffffffffffff
        extr    x5, x9, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x9, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x10, [x0, #64]
        ldp     x12, x13, [x0, #336]
        ldp     x14, x15, [x0, #320]
        ldp     x16, x17, [x0, #80]
        mul     x19, x7, x12
        umulh   x7, x7, x12
        mul     x12, x10, x15
        umulh   x10, x10, x15
        adds    x12, x19, x12
        adc     x7, x7, x10
        mul     x10, x16, x14
        umulh   x14, x16, x14
        adds    x10, x12, x10
        adc     x7, x7, x14
        mul     x12, x17, x13
        umulh   x13, x17, x13
        subs    x12, x10, x12
        sbc     x13, x7, x13
        ldp     x14, x15, [sp, #16]
        ldp     x16, x17, [sp, #48]
        mul     x19, x15, x17
        umulh   x15, x15, x17
        adds    x12, x12, x19
        adc     x13, x13, x15
        subs    x10, x19, x10
        sbc     x7, x15, x7
        ldp     x15, x17, [sp, #0]
        ldp     x19, x20, [sp, #32]
        mul     x21, x15, x16
        umulh   x15, x15, x16
        adds    x10, x10, x21
        adc     x7, x7, x15
        mul     x15, x17, x20
        umulh   x16, x17, x20
        adds    x10, x10, x15
        adc     x7, x7, x16
        mul     x15, x14, x19
        umulh   x14, x14, x19
        adds    x10, x10, x15
        adc     x7, x7, x14
        ldp     x14, x15, [x0, #96]
        ldp     x16, x17, [x0, #368]
        ldp     x19, x20, [x0, #352]
        ldp     x21, x22, [x0, #112]
        mul     x23, x14, x16
        umulh   x14, x14, x16
        adds    x12, x12, x23
        adc     x13, x13, x14
        mul     x14, x15, x20
        umulh   x15, x15, x20
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x21, x19
        umulh   x15, x21, x19
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x22, x17
        umulh   x15, x22, x17
        adds    x10, x10, x14
        adc     x7, x7, x15
        adds    x5, x12, x5
        adc     x12, x13, xzr
        and     x13, x5, #0xffffffffffffff
        extr    x5, x12, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x10, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x12, [x0, #64]
        ldp     x14, x15, [x0, #336]
        ldp     x16, x17, [x0, #80]
        ldp     x19, x20, [x0, #320]
        mul     x21, x7, x15
        umulh   x7, x7, x15
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x14, x21, x15
        adc     x7, x7, x12
        mul     x12, x16, x20
        umulh   x15, x16, x20
        adds    x12, x14, x12
        adc     x7, x7, x15
        mul     x14, x17, x19
        umulh   x15, x17, x19
        adds    x12, x12, x14
        adc     x7, x7, x15
        ldp     x14, x15, [sp, #0]
        ldp     x16, x17, [sp, #48]
        ldp     x19, x20, [sp, #16]
        ldp     x21, x22, [sp, #32]
        mul     x23, x14, x17
        umulh   x14, x14, x17
        mul     x17, x15, x16
        umulh   x15, x15, x16
        adds    x16, x23, x17
        adc     x14, x14, x15
        mul     x15, x19, x22
        umulh   x17, x19, x22
        adds    x15, x16, x15
        adc     x14, x14, x17
        mul     x16, x20, x21
        umulh   x17, x20, x21
        adds    x15, x15, x16
        adc     x14, x14, x17
        subs    x15, x15, x12
        sbc     x14, x14, x7
        ldp     x16, x17, [x0, #96]
        ldp     x19, x20, [x0, #368]
        ldp     x21, x22, [x0, #112]
        ldp     x23, x24, [x0, #352]
        mul     x25, x16, x20
        umulh   x16, x16, x20
        adds    x12, x12, x25
        adc     x7, x7, x16
        mul     x16, x17, x19
        umulh   x17, x17, x19
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x21, x24
        umulh   x17, x21, x24
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x22, x23
        umulh   x17, x22, x23
        adds    x12, x12, x16
        adc     x7, x7, x17
        adds    x5, x12, x5
        adc     x7, x7, xzr
        and     x12, x5, #0xffffffffffffff
        extr    x5, x7, x5, #56
        stp     x13, x12, [sp, #208]
        adds    x4, x15, x4
        adc     x7, x14, xzr
        and     x12, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        stp     x10, x12, [sp, #240]
        add     x5, x6, x5
        add     x5, x5, x4
        add     x4, x8, x4
        and     x6, x5, #0xffffffffffffff
        lsr     x5, x5, #56
        add     x5, x9, x5
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x11, x4
        stp     x7, x4, [sp, #192]
        stp     x6, x5, [sp, #224]
        ldp     x4, x5, [x0, #192]
        ldp     x6, x7, [x0, #208]
        ldp     x8, x9, [x0, #224]
        ldp     x10, x11, [x0, #240]
        ldp     x12, x13, [x0, #384]
        ldp     x14, x15, [x0, #400]
        ldp     x16, x17, [x0, #416]
        ldp     x19, x20, [x0, #432]
        add     x21, x4, x8
        add     x22, x5, x9
        add     x23, x6, x10
        add     x24, x7, x11
        add     x25, x12, x16
        add     x26, x13, x17
        add     x27, x14, x19
        add     x28, x15, x20
        stp     x21, x22, [sp, #0]
        stp     x23, x24, [sp, #16]
        stp     x25, x26, [sp, #32]
        stp     x27, x28, [sp, #48]
        mul     x29, x4, x12
        umulh   x4, x4, x12
        mul     x12, x5, x15
        umulh   x5, x5, x15
        subs    x12, x29, x12
        sbc     x5, x4, x5
        mul     x15, x6, x14
        umulh   x6, x6, x14
        subs    x12, x12, x15
        sbc     x5, x5, x6
        mul     x6, x7, x13
        umulh   x7, x7, x13
        subs    x6, x12, x6
        sbc     x5, x5, x7
        mul     x7, x22, x28
        umulh   x12, x22, x28
        mul     x13, x23, x27
        umulh   x14, x23, x27
        adds    x7, x7, x13
        adc     x12, x12, x14
        mul     x13, x24, x26
        umulh   x14, x24, x26
        adds    x7, x7, x13
        adc     x12, x12, x14
        adds    x6, x6, x7
        adc     x5, x5, x12
        subs    x7, x7, x29
        sbc     x4, x12, x4
        mul     x12, x21, x25
        umulh   x13, x21, x25
        adds    x7, x7, x12
        adc     x4, x4, x13
        mul     x12, x8, x16
        umulh   x8, x8, x16
        adds    x6, x6, x12
        adc     x5, x5, x8
        mul     x8, x9, x20
        umulh   x9, x9, x20
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x10, x19
        umulh   x9, x10, x19
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x11, x17
        umulh   x9, x11, x17
        adds    x7, x7, x8
        adc     x4, x4, x9
        and     x8, x6, #0xffffffffffffff
        extr    x5, x5, x6, #56
        and     x6, x7, #0xffffffffffffff
        extr    x4, x4, x7, #56
        ldp     x7, x9, [x0, #192]
        ldp     x10, x11, [x0, #384]
        mul     x12, x7, x11
        umulh   x7, x7, x11
        mul     x11, x9, x10
        umulh   x9, x9, x10
        adds    x10, x12, x11
        adc     x7, x7, x9
        ldp     x9, x11, [x0, #208]
        ldp     x12, x13, [x0, #400]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        subs    x13, x10, x14
        sbc     x9, x7, x9
        mul     x14, x11, x12
        umulh   x11, x11, x12
        subs    x12, x13, x14
        sbc     x9, x9, x11
        ldp     x11, x13, [sp, #16]
        ldp     x14, x15, [sp, #48]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x16, x15
        adc     x11, x11, x13
        adds    x12, x12, x14
        adc     x9, x9, x11
        subs    x10, x14, x10
        sbc     x7, x11, x7
        ldp     x11, x13, [sp, #0]
        ldp     x14, x15, [sp, #32]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x10, x10, x16
        adc     x7, x7, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x11
        adc     x7, x7, x13
        ldp     x11, x13, [x0, #224]
        ldp     x14, x15, [x0, #416]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x12, x12, x16
        adc     x9, x9, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x11, x12, x11
        adc     x9, x9, x13
        ldp     x12, x13, [x0, #240]
        ldp     x14, x15, [x0, #432]
        mul     x16, x12, x15
        umulh   x12, x12, x15
        adds    x10, x10, x16
        adc     x7, x7, x12
        mul     x12, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x12
        adc     x7, x7, x13
        adds    x5, x11, x5
        adc     x9, x9, xzr
        and     x11, x5, #0xffffffffffffff
        extr    x5, x9, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x9, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x10, [x0, #192]
        ldp     x12, x13, [x0, #400]
        ldp     x14, x15, [x0, #384]
        ldp     x16, x17, [x0, #208]
        mul     x19, x7, x12
        umulh   x7, x7, x12
        mul     x12, x10, x15
        umulh   x10, x10, x15
        adds    x12, x19, x12
        adc     x7, x7, x10
        mul     x10, x16, x14
        umulh   x14, x16, x14
        adds    x10, x12, x10
        adc     x7, x7, x14
        mul     x12, x17, x13
        umulh   x13, x17, x13
        subs    x12, x10, x12
        sbc     x13, x7, x13
        ldp     x14, x15, [sp, #16]
        ldp     x16, x17, [sp, #48]
        mul     x19, x15, x17
        umulh   x15, x15, x17
        adds    x12, x12, x19
        adc     x13, x13, x15
        subs    x10, x19, x10
        sbc     x7, x15, x7
        ldp     x15, x17, [sp, #0]
        ldp     x19, x20, [sp, #32]
        mul     x21, x15, x16
        umulh   x15, x15, x16
        adds    x10, x10, x21
        adc     x7, x7, x15
        mul     x15, x17, x20
        umulh   x16, x17, x20
        adds    x10, x10, x15
        adc     x7, x7, x16
        mul     x15, x14, x19
        umulh   x14, x14, x19
        adds    x10, x10, x15
        adc     x7, x7, x14
        ldp     x14, x15, [x0, #224]
        ldp     x16, x17, [x0, #432]
        ldp     x19, x20, [x0, #416]
        ldp     x21, x22, [x0, #240]
        mul     x23, x14, x16
        umulh   x14, x14, x16
        adds    x12, x12, x23
        adc     x13, x13, x14
        mul     x14, x15, x20
        umulh   x15, x15, x20
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x21, x19
        umulh   x15, x21, x19
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x22, x17
        umulh   x15, x22, x17
        adds    x10, x10, x14
        adc     x7, x7, x15
        adds    x5, x12, x5
        adc     x12, x13, xzr
        and     x13, x5, #0xffffffffffffff
        extr    x5, x12, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x10, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x12, [x0, #192]
        ldp     x14, x15, [x0, #400]
        ldp     x16, x17, [x0, #208]
        ldp     x19, x20, [x0, #384]
        mul     x21, x7, x15
        umulh   x7, x7, x15
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x14, x21, x15
        adc     x7, x7, x12
        mul     x12, x16, x20
        umulh   x15, x16, x20
        adds    x12, x14, x12
        adc     x7, x7, x15
        mul     x14, x17, x19
        umulh   x15, x17, x19
        adds    x12, x12, x14
        adc     x7, x7, x15
        ldp     x14, x15, [sp, #0]
        ldp     x16, x17, [sp, #48]
        ldp     x19, x20, [sp, #16]
        ldp     x21, x22, [sp, #32]
        mul     x23, x14, x17
        umulh   x14, x14, x17
        mul     x17, x15, x16
        umulh   x15, x15, x16
        adds    x16, x23, x17
        adc     x14, x14, x15
        mul     x15, x19, x22
        umulh   x17, x19, x22
        adds    x15, x16, x15
        adc     x14, x14, x17
        mul     x16, x20, x21
        umulh   x17, x20, x21
        adds    x15, x15, x16
        adc     x14, x14, x17
        subs    x15, x15, x12
        sbc     x14, x14, x7
        ldp     x16, x17, [x0, #224]
        ldp     x19, x20, [x0, #432]
        ldp     x21, x22, [x0, #240]
        ldp     x23, x24, [x0, #416]
        mul     x25, x16, x20
        umulh   x16, x16, x20
        adds    x12, x12, x25
        adc     x7, x7, x16
        mul     x16, x17, x19
        umulh   x17, x17, x19
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x21, x24
        umulh   x17, x21, x24
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x22, x23
        umulh   x17, x22, x23
        adds    x12, x12, x16
        adc     x7, x7, x17
        adds    x5, x12, x5
        adc     x7, x7, xzr
        and     x12, x5, #0xffffffffffffff
        extr    x5, x7, x5, #56
        stp     x13, x12, [sp, #272]
        adds    x4, x15, x4
        adc     x7, x14, xzr
        and     x12, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        stp     x10, x12, [sp, #304]
        add     x5, x6, x5
        add     x5, x5, x4
        add     x4, x8, x4
        and     x6, x5, #0xffffffffffffff
        lsr     x5, x5, #56
        add     x5, x9, x5
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x11, x4
        stp     x7, x4, [sp, #256]
        stp     x6, x5, [sp, #288]
        ldp     x4, x5, [sp, #320]
        ldp     x6, x7, [sp, #336]
        ldp     x8, x9, [sp, #352]
        ldp     x10, x11, [sp, #368]
        ldp     x12, x13, [sp, #384]
        ldp     x14, x15, [sp, #400]
        ldp     x16, x17, [sp, #416]
        ldp     x19, x20, [sp, #432]
        add     x21, x4, x8
        add     x22, x5, x9
        add     x23, x6, x10
        add     x24, x7, x11
        add     x25, x12, x16
        add     x26, x13, x17
        add     x27, x14, x19
        add     x28, x15, x20
        stp     x21, x22, [sp, #0]
        stp     x23, x24, [sp, #16]
        stp     x25, x26, [sp, #32]
        stp     x27, x28, [sp, #48]
        mul     x29, x4, x12
        umulh   x4, x4, x12
        mul     x12, x5, x15
        umulh   x5, x5, x15
        subs    x12, x29, x12
        sbc     x5, x4, x5
        mul     x15, x6, x14
        umulh   x6, x6, x14
        subs    x12, x12, x15
        sbc     x5, x5, x6
        mul     x6, x7, x13
        umulh   x7, x7, x13
        subs    x6, x12, x6
        sbc     x5, x5, x7
        mul     x7, x22, x28
        umulh   x12, x22, x28
        mul     x13, x23, x27
        umulh   x14, x23, x27
        adds    x7, x7, x13
        adc     x12, x12, x14
        mul     x13, x24, x26
        umulh   x14, x24, x26
        adds    x7, x7, x13
        adc     x12, x12, x14
        adds    x6, x6, x7
        adc     x5, x5, x12
        subs    x7, x7, x29
        sbc     x4, x12, x4
        mul     x12, x21, x25
        umulh   x13, x21, x25
        adds    x7, x7, x12
        adc     x4, x4, x13
        mul     x12, x8, x16
        umulh   x8, x8, x16
        adds    x6, x6, x12
        adc     x5, x5, x8
        mul     x8, x9, x20
        umulh   x9, x9, x20
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x10, x19
        umulh   x9, x10, x19
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x11, x17
        umulh   x9, x11, x17
        adds    x7, x7, x8
        adc     x4, x4, x9
        and     x8, x6, #0xffffffffffffff
        extr    x5, x5, x6, #56
        and     x6, x7, #0xffffffffffffff
        extr    x4, x4, x7, #56
        ldp     x7, x9, [sp, #320]
        ldp     x10, x11, [sp, #384]
        mul     x12, x7, x11
        umulh   x7, x7, x11
        mul     x11, x9, x10
        umulh   x9, x9, x10
        adds    x10, x12, x11
        adc     x7, x7, x9
        ldp     x9, x11, [sp, #336]
        ldp     x12, x13, [sp, #400]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        subs    x13, x10, x14
        sbc     x9, x7, x9
        mul     x14, x11, x12
        umulh   x11, x11, x12
        subs    x12, x13, x14
        sbc     x9, x9, x11
        ldp     x11, x13, [sp, #16]
        ldp     x14, x15, [sp, #48]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x16, x15
        adc     x11, x11, x13
        adds    x12, x12, x14
        adc     x9, x9, x11
        subs    x10, x14, x10
        sbc     x7, x11, x7
        ldp     x11, x13, [sp, #0]
        ldp     x14, x15, [sp, #32]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x10, x10, x16
        adc     x7, x7, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x11
        adc     x7, x7, x13
        ldp     x11, x13, [sp, #352]
        ldp     x14, x15, [sp, #416]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x12, x12, x16
        adc     x9, x9, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x11, x12, x11
        adc     x9, x9, x13
        ldp     x12, x13, [sp, #368]
        ldp     x14, x15, [sp, #432]
        mul     x16, x12, x15
        umulh   x12, x12, x15
        adds    x10, x10, x16
        adc     x7, x7, x12
        mul     x12, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x12
        adc     x7, x7, x13
        adds    x5, x11, x5
        adc     x9, x9, xzr
        and     x11, x5, #0xffffffffffffff
        extr    x5, x9, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x9, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x10, [sp, #320]
        ldp     x12, x13, [sp, #400]
        ldp     x14, x15, [sp, #384]
        ldp     x16, x17, [sp, #336]
        mul     x19, x7, x12
        umulh   x7, x7, x12
        mul     x12, x10, x15
        umulh   x10, x10, x15
        adds    x12, x19, x12
        adc     x7, x7, x10
        mul     x10, x16, x14
        umulh   x14, x16, x14
        adds    x10, x12, x10
        adc     x7, x7, x14
        mul     x12, x17, x13
        umulh   x13, x17, x13
        subs    x12, x10, x12
        sbc     x13, x7, x13
        ldp     x14, x15, [sp, #16]
        ldp     x16, x17, [sp, #48]
        mul     x19, x15, x17
        umulh   x15, x15, x17
        adds    x12, x12, x19
        adc     x13, x13, x15
        subs    x10, x19, x10
        sbc     x7, x15, x7
        ldp     x15, x17, [sp, #0]
        ldp     x19, x20, [sp, #32]
        mul     x21, x15, x16
        umulh   x15, x15, x16
        adds    x10, x10, x21
        adc     x7, x7, x15
        mul     x15, x17, x20
        umulh   x16, x17, x20
        adds    x10, x10, x15
        adc     x7, x7, x16
        mul     x15, x14, x19
        umulh   x14, x14, x19
        adds    x10, x10, x15
        adc     x7, x7, x14
        ldp     x14, x15, [sp, #352]
        ldp     x16, x17, [sp, #432]
        ldp     x19, x20, [sp, #416]
        ldp     x21, x22, [sp, #368]
        mul     x23, x14, x16
        umulh   x14, x14, x16
        adds    x12, x12, x23
        adc     x13, x13, x14
        mul     x14, x15, x20
        umulh   x15, x15, x20
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x21, x19
        umulh   x15, x21, x19
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x22, x17
        umulh   x15, x22, x17
        adds    x10, x10, x14
        adc     x7, x7, x15
        adds    x5, x12, x5
        adc     x12, x13, xzr
        and     x13, x5, #0xffffffffffffff
        extr    x5, x12, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x10, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x12, [sp, #320]
        ldp     x14, x15, [sp, #400]
        ldp     x16, x17, [sp, #336]
        ldp     x19, x20, [sp, #384]
        mul     x21, x7, x15
        umulh   x7, x7, x15
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x14, x21, x15
        adc     x7, x7, x12
        mul     x12, x16, x20
        umulh   x15, x16, x20
        adds    x12, x14, x12
        adc     x7, x7, x15
        mul     x14, x17, x19
        umulh   x15, x17, x19
        adds    x12, x12, x14
        adc     x7, x7, x15
        ldp     x14, x15, [sp, #0]
        ldp     x16, x17, [sp, #48]
        ldp     x19, x20, [sp, #16]
        ldp     x21, x22, [sp, #32]
        mul     x23, x14, x17
        umulh   x14, x14, x17
        mul     x17, x15, x16
        umulh   x15, x15, x16
        adds    x16, x23, x17
        adc     x14, x14, x15
        mul     x15, x19, x22
        umulh   x17, x19, x22
        adds    x15, x16, x15
        adc     x14, x14, x17
        mul     x16, x20, x21
        umulh   x17, x20, x21
        adds    x15, x15, x16
        adc     x14, x14, x17
        subs    x15, x15, x12
        sbc     x14, x14, x7
        ldp     x16, x17, [sp, #352]
        ldp     x19, x20, [sp, #432]
        ldp     x21, x22, [sp, #368]
        ldp     x23, x24, [sp, #416]
        mul     x25, x16, x20
        umulh   x16, x16, x20
        adds    x12, x12, x25
        adc     x7, x7, x16
        mul     x16, x17, x19
        umulh   x17, x17, x19
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x21, x24
        umulh   x17, x21, x24
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x22, x23
        umulh   x17, x22, x23
        adds    x12, x12, x16
        adc     x7, x7, x17
        adds    x5, x12, x5
        adc     x7, x7, xzr
        and     x12, x5, #0xffffffffffffff
        extr    x5, x7, x5, #56
        stp     x13, x12, [sp, #464]
        adds    x4, x15, x4
        adc     x7, x14, xzr
        and     x12, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        stp     x10, x12, [sp, #496]
        add     x5, x6, x5
        add     x5, x5, x4
        add     x4, x8, x4
        and     x6, x5, #0xffffffffffffff
        lsr     x5, x5, #56
        add     x5, x9, x5
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x11, x4
        stp     x7, x4, [sp, #448]
        stp     x6, x5, [sp, #480]
        ldp     x4, x5, [x0, #128]
        ldp     x6, x7, [x0, #144]
        ldp     x8, x9, [x0, #160]
        ldp     x10, x11, [x0, #176]
        ldp     x12, x13, [x0, #448]
        ldp     x14, x15, [x0, #464]
        ldp     x16, x17, [x0, #480]
        ldp     x19, x20, [x0, #496]
        add     x21, x4, x8
        add     x22, x5, x9
        add     x23, x6, x10
        add     x24, x7, x11
        add     x25, x12, x16
        add     x26, x13, x17
        add     x27, x14, x19
        add     x28, x15, x20
        stp     x21, x22, [sp, #0]
        stp     x23, x24, [sp, #16]
        stp     x25, x26, [sp, #32]
        stp     x27, x28, [sp, #48]
        mul     x29, x4, x12
        umulh   x4, x4, x12
        mul     x12, x5, x15
        umulh   x5, x5, x15
        subs    x12, x29, x12
        sbc     x5, x4, x5
        mul     x15, x6, x14
        umulh   x6, x6, x14
        subs    x12, x12, x15
        sbc     x5, x5, x6
        mul     x6, x7, x13
        umulh   x7, x7, x13
        subs    x6, x12, x6
        sbc     x5, x5, x7
        mul     x7, x22, x28
        umulh   x12, x22, x28
        mul     x13, x23, x27
        umulh   x14, x23, x27
        adds    x7, x7, x13
        adc     x12, x12, x14
        mul     x13, x24, x26
        umulh   x14, x24, x26
        adds    x7, x7, x13
        adc     x12, x12, x14
        adds    x6, x6, x7
        adc     x5, x5, x12
        subs    x7, x7, x29
        sbc     x4, x12, x4
        mul     x12, x21, x25
        umulh   x13, x21, x25
        adds    x7, x7, x12
        adc     x4, x4, x13
        mul     x12, x8, x16
        umulh   x8, x8, x16
        adds    x6, x6, x12
        adc     x5, x5, x8
        mul     x8, x9, x20
        umulh   x9, x9, x20
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x10, x19
        umulh   x9, x10, x19
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x11, x17
        umulh   x9, x11, x17
        adds    x7, x7, x8
        adc     x4, x4, x9
        and     x8, x6, #0xffffffffffffff
        extr    x5, x5, x6, #56
        and     x6, x7, #0xffffffffffffff
        extr    x4, x4, x7, #56
        ldp     x7, x9, [x0, #128]
        ldp     x10, x11, [x0, #448]
        mul     x12, x7, x11
        umulh   x7, x7, x11
        mul     x11, x9, x10
        umulh   x9, x9, x10
        adds    x10, x12, x11
        adc     x7, x7, x9
        ldp     x9, x11, [x0, #144]
        ldp     x12, x13, [x0, #464]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        subs    x13, x10, x14
        sbc     x9, x7, x9
        mul     x14, x11, x12
        umulh   x11, x11, x12
        subs    x12, x13, x14
        sbc     x9, x9, x11
        ldp     x11, x13, [sp, #16]
        ldp     x14, x15, [sp, #48]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x16, x15
        adc     x11, x11, x13
        adds    x12, x12, x14
        adc     x9, x9, x11
        subs    x10, x14, x10
        sbc     x7, x11, x7
        ldp     x11, x13, [sp, #0]
        ldp     x14, x15, [sp, #32]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x10, x10, x16
        adc     x7, x7, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x11
        adc     x7, x7, x13
        ldp     x11, x13, [x0, #160]
        ldp     x14, x15, [x0, #480]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x12, x12, x16
        adc     x9, x9, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x11, x12, x11
        adc     x9, x9, x13
        ldp     x12, x13, [x0, #176]
        ldp     x14, x15, [x0, #496]
        mul     x16, x12, x15
        umulh   x12, x12, x15
        adds    x10, x10, x16
        adc     x7, x7, x12
        mul     x12, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x12
        adc     x7, x7, x13
        adds    x5, x11, x5
        adc     x9, x9, xzr
        and     x11, x5, #0xffffffffffffff
        extr    x5, x9, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x9, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x10, [x0, #128]
        ldp     x12, x13, [x0, #464]
        ldp     x14, x15, [x0, #448]
        ldp     x16, x17, [x0, #144]
        mul     x19, x7, x12
        umulh   x7, x7, x12
        mul     x12, x10, x15
        umulh   x10, x10, x15
        adds    x12, x19, x12
        adc     x7, x7, x10
        mul     x10, x16, x14
        umulh   x14, x16, x14
        adds    x10, x12, x10
        adc     x7, x7, x14
        mul     x12, x17, x13
        umulh   x13, x17, x13
        subs    x12, x10, x12
        sbc     x13, x7, x13
        ldp     x14, x15, [sp, #16]
        ldp     x16, x17, [sp, #48]
        mul     x19, x15, x17
        umulh   x15, x15, x17
        adds    x12, x12, x19
        adc     x13, x13, x15
        subs    x10, x19, x10
        sbc     x7, x15, x7
        ldp     x15, x17, [sp, #0]
        ldp     x19, x20, [sp, #32]
        mul     x21, x15, x16
        umulh   x15, x15, x16
        adds    x10, x10, x21
        adc     x7, x7, x15
        mul     x15, x17, x20
        umulh   x16, x17, x20
        adds    x10, x10, x15
        adc     x7, x7, x16
        mul     x15, x14, x19
        umulh   x14, x14, x19
        adds    x10, x10, x15
        adc     x7, x7, x14
        ldp     x14, x15, [x0, #160]
        ldp     x16, x17, [x0, #496]
        ldp     x19, x20, [x0, #480]
        ldp     x21, x22, [x0, #176]
        mul     x23, x14, x16
        umulh   x14, x14, x16
        adds    x12, x12, x23
        adc     x13, x13, x14
        mul     x14, x15, x20
        umulh   x15, x15, x20
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x21, x19
        umulh   x15, x21, x19
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x22, x17
        umulh   x15, x22, x17
        adds    x10, x10, x14
        adc     x7, x7, x15
        adds    x5, x12, x5
        adc     x12, x13, xzr
        and     x13, x5, #0xffffffffffffff
        extr    x5, x12, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x10, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x12, [x0, #128]
        ldp     x14, x15, [x0, #464]
        ldp     x16, x17, [x0, #144]
        ldp     x19, x20, [x0, #448]
        mul     x21, x7, x15
        umulh   x7, x7, x15
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x14, x21, x15
        adc     x7, x7, x12
        mul     x12, x16, x20
        umulh   x15, x16, x20
        adds    x12, x14, x12
        adc     x7, x7, x15
        mul     x14, x17, x19
        umulh   x15, x17, x19
        adds    x12, x12, x14
        adc     x7, x7, x15
        ldp     x14, x15, [sp, #0]
        ldp     x16, x17, [sp, #48]
        ldp     x19, x20, [sp, #16]
        ldp     x21, x22, [sp, #32]
        mul     x23, x14, x17
        umulh   x14, x14, x17
        mul     x17, x15, x16
        umulh   x15, x15, x16
        adds    x16, x23, x17
        adc     x14, x14, x15
        mul     x15, x19, x22
        umulh   x17, x19, x22
        adds    x15, x16, x15
        adc     x14, x14, x17
        mul     x16, x20, x21
        umulh   x17, x20, x21
        adds    x15, x15, x16
        adc     x14, x14, x17
        subs    x15, x15, x12
        sbc     x14, x14, x7
        ldp     x16, x17, [x0, #160]
        ldp     x19, x20, [x0, #496]
        ldp     x21, x22, [x0, #176]
        ldp     x23, x24, [x0, #480]
        mul     x25, x16, x20
        umulh   x16, x16, x20
        adds    x12, x12, x25
        adc     x7, x7, x16
        mul     x16, x17, x19
        umulh   x17, x17, x19
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x21, x24
        umulh   x17, x21, x24
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x22, x23
        umulh   x17, x22, x23
        adds    x12, x12, x16
        adc     x7, x7, x17
        adds    x5, x12, x5
        adc     x7, x7, xzr
        and     x12, x5, #0xffffffffffffff
        extr    x5, x7, x5, #56
        stp     x13, x12, [sp, #336]
        adds    x4, x15, x4
        adc     x7, x14, xzr
        and     x12, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        stp     x10, x12, [sp, #368]
        add     x5, x6, x5
        add     x5, x5, x4
        add     x4, x8, x4
        and     x6, x5, #0xffffffffffffff
        lsr     x5, x5, #56
        add     x5, x9, x5
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x11, x4
        stp     x7, x4, [sp, #320]
        stp     x6, x5, [sp, #352]
        mov     x4, #0x1fffffffffffffe
        mov     x5, #0x1fffffffffffffc
        ldp     x6, x7, [sp, #320]
        ldp     x8, x9, [sp, #256]
        add     x10, x6, x4
        sub     x10, x10, x8
        add     x6, x6, x8
        add     x8, x7, x4
        sub     x8, x8, x9
        add     x7, x7, x9
        stp     x10, x8, [sp, #384]
        stp     x6, x7, [sp, #320]
        ldp     x6, x7, [sp, #336]
        ldp     x8, x9, [sp, #272]
        add     x10, x6, x4
        sub     x10, x10, x8
        add     x6, x6, x8
        add     x8, x7, x4
        sub     x8, x8, x9
        add     x7, x7, x9
        stp     x10, x8, [sp, #400]
        stp     x6, x7, [sp, #336]
        ldp     x6, x7, [sp, #352]
        ldp     x8, x9, [sp, #288]
        add     x10, x6, x5
        sub     x10, x10, x8
        add     x6, x6, x8
        add     x8, x7, x4
        sub     x8, x8, x9
        add     x7, x7, x9
        stp     x10, x8, [sp, #416]
        stp     x6, x7, [sp, #352]
        ldp     x6, x7, [sp, #368]
        ldp     x8, x9, [sp, #304]
        add     x10, x6, x4
        sub     x10, x10, x8
        add     x6, x6, x8
        add     x8, x7, x4
        sub     x8, x8, x9
        add     x7, x7, x9
        stp     x10, x8, [sp, #432]
        stp     x6, x7, [sp, #368]
        ldp     x6, x7, [sp, #192]
        ldp     x8, x9, [sp, #128]
        add     x6, x6, x4
        sub     x6, x6, x8
        add     x7, x7, x4
        sub     x7, x7, x9
        stp     x6, x7, [x0, #448]
        ldp     x6, x7, [sp, #208]
        ldp     x8, x9, [sp, #144]
        add     x6, x6, x4
        sub     x6, x6, x8
        add     x7, x7, x4
        sub     x7, x7, x9
        stp     x6, x7, [x0, #464]
        ldp     x6, x7, [sp, #224]
        ldp     x8, x9, [sp, #160]
        add     x5, x6, x5
        sub     x5, x5, x8
        add     x6, x7, x4
        sub     x6, x6, x9
        stp     x5, x6, [x0, #480]
        ldp     x5, x6, [sp, #240]
        ldp     x7, x8, [sp, #176]
        add     x5, x5, x4
        sub     x5, x5, x7
        add     x4, x6, x4
        sub     x4, x4, x8
        stp     x5, x4, [x0, #496]
        movz    x4, #0xfffd, lsl #0
        movk    x4, #0xffff, lsl #16
        movk    x4, #0xffff, lsl #32
        movk    x4, #0x2ff, lsl #48
        movz    x5, #0xfffa, lsl #0
        movk    x5, #0xffff, lsl #16
        movk    x5, #0xffff, lsl #32
        movk    x5, #0x2ff, lsl #48
        ldp     x6, x7, [sp, #448]
        ldp     x8, x9, [sp, #128]
        ldp     x10, x11, [sp, #192]
        add     x6, x6, x4
        sub     x6, x6, x8
        sub     x6, x6, x10
        and     x8, x6, #0xffffffffffffff
        lsr     x6, x6, #56
        add     x7, x7, x4
        sub     x7, x7, x9
        sub     x7, x7, x11
        add     x6, x7, x6
        and     x7, x6, #0xffffffffffffff
        lsr     x6, x6, #56
        ldp     x9, x10, [sp, #464]
        ldp     x11, x12, [sp, #144]
        ldp     x13, x14, [sp, #208]
        add     x9, x9, x4
        sub     x9, x9, x11
        sub     x9, x9, x13
        add     x6, x9, x6
        and     x9, x6, #0xffffffffffffff
        lsr     x6, x6, #56
        add     x10, x10, x4
        sub     x10, x10, x12
        sub     x10, x10, x14
        add     x6, x10, x6
        and     x10, x6, #0xffffffffffffff
        lsr     x6, x6, #56
        stp     x9, x10, [x0, #400]
        ldp     x9, x10, [sp, #480]
        ldp     x11, x12, [sp, #160]
        ldp     x13, x14, [sp, #224]
        add     x5, x9, x5
        sub     x5, x5, x11
        sub     x5, x5, x13
        add     x5, x5, x6
        and     x6, x5, #0xffffffffffffff
        lsr     x5, x5, #56
        add     x9, x10, x4
        sub     x9, x9, x12
        sub     x9, x9, x14
        add     x5, x9, x5
        and     x9, x5, #0xffffffffffffff
        lsr     x5, x5, #56
        ldp     x10, x11, [sp, #496]
        ldp     x12, x13, [sp, #176]
        ldp     x14, x15, [sp, #240]
        add     x10, x10, x4
        sub     x10, x10, x12
        sub     x10, x10, x14
        add     x5, x10, x5
        and     x10, x5, #0xffffffffffffff
        lsr     x5, x5, #56
        add     x4, x11, x4
        sub     x4, x4, x13
        sub     x4, x4, x15
        add     x4, x4, x5
        and     x5, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        stp     x10, x5, [x0, #432]
        add     x5, x8, x4
        stp     x5, x7, [x0, #384]
        add     x4, x6, x4
        stp     x4, x9, [x0, #416]
        ldp     x4, x5, [x0, #384]
        ldp     x6, x7, [x0, #400]
        ldp     x8, x9, [x0, #416]
        ldp     x10, x11, [x0, #432]
        ldp     x12, x13, [sp, #384]
        ldp     x14, x15, [sp, #400]
        ldp     x16, x17, [sp, #416]
        ldp     x19, x20, [sp, #432]
        add     x21, x4, x8
        add     x22, x5, x9
        add     x23, x6, x10
        add     x24, x7, x11
        add     x25, x12, x16
        add     x26, x13, x17
        add     x27, x14, x19
        add     x28, x15, x20
        stp     x21, x22, [sp, #0]
        stp     x23, x24, [sp, #16]
        stp     x25, x26, [sp, #32]
        stp     x27, x28, [sp, #48]
        mul     x29, x4, x12
        umulh   x4, x4, x12
        mul     x12, x5, x15
        umulh   x5, x5, x15
        subs    x12, x29, x12
        sbc     x5, x4, x5
        mul     x15, x6, x14
        umulh   x6, x6, x14
        subs    x12, x12, x15
        sbc     x5, x5, x6
        mul     x6, x7, x13
        umulh   x7, x7, x13
        subs    x6, x12, x6
        sbc     x5, x5, x7
        mul     x7, x22, x28
        umulh   x12, x22, x28
        mul     x13, x23, x27
        umulh   x14, x23, x27
        adds    x7, x7, x13
        adc     x12, x12, x14
        mul     x13, x24, x26
        umulh   x14, x24, x26
        adds    x7, x7, x13
        adc     x12, x12, x14
        adds    x6, x6, x7
        adc     x5, x5, x12
        subs    x7, x7, x29
        sbc     x4, x12, x4
        mul     x12, x21, x25
        umulh   x13, x21, x25
        adds    x7, x7, x12
        adc     x4, x4, x13
        mul     x12, x8, x16
        umulh   x8, x8, x16
        adds    x6, x6, x12
        adc     x5, x5, x8
        mul     x8, x9, x20
        umulh   x9, x9, x20
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x10, x19
        umulh   x9, x10, x19
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x11, x17
        umulh   x9, x11, x17
        adds    x7, x7, x8
        adc     x4, x4, x9
        and     x8, x6, #0xffffffffffffff
        extr    x5, x5, x6, #56
        and     x6, x7, #0xffffffffffffff
        extr    x4, x4, x7, #56
        ldp     x7, x9, [x0, #384]
        ldp     x10, x11, [sp, #384]
        mul     x12, x7, x11
        umulh   x7, x7, x11
        mul     x11, x9, x10
        umulh   x9, x9, x10
        adds    x10, x12, x11
        adc     x7, x7, x9
        ldp     x9, x11, [x0, #400]
        ldp     x12, x13, [sp, #400]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        subs    x13, x10, x14
        sbc     x9, x7, x9
        mul     x14, x11, x12
        umulh   x11, x11, x12
        subs    x12, x13, x14
        sbc     x9, x9, x11
        ldp     x11, x13, [sp, #16]
        ldp     x14, x15, [sp, #48]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x16, x15
        adc     x11, x11, x13
        adds    x12, x12, x14
        adc     x9, x9, x11
        subs    x10, x14, x10
        sbc     x7, x11, x7
        ldp     x11, x13, [sp, #0]
        ldp     x14, x15, [sp, #32]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x10, x10, x16
        adc     x7, x7, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x11
        adc     x7, x7, x13
        ldp     x11, x13, [x0, #416]
        ldp     x14, x15, [sp, #416]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x12, x12, x16
        adc     x9, x9, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x11, x12, x11
        adc     x9, x9, x13
        ldp     x12, x13, [x0, #432]
        ldp     x14, x15, [sp, #432]
        mul     x16, x12, x15
        umulh   x12, x12, x15
        adds    x10, x10, x16
        adc     x7, x7, x12
        mul     x12, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x12
        adc     x7, x7, x13
        adds    x5, x11, x5
        adc     x9, x9, xzr
        and     x11, x5, #0xffffffffffffff
        extr    x5, x9, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x9, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x10, [x0, #384]
        ldp     x12, x13, [sp, #400]
        ldp     x14, x15, [sp, #384]
        ldp     x16, x17, [x0, #400]
        mul     x19, x7, x12
        umulh   x7, x7, x12
        mul     x12, x10, x15
        umulh   x10, x10, x15
        adds    x12, x19, x12
        adc     x7, x7, x10
        mul     x10, x16, x14
        umulh   x14, x16, x14
        adds    x10, x12, x10
        adc     x7, x7, x14
        mul     x12, x17, x13
        umulh   x13, x17, x13
        subs    x12, x10, x12
        sbc     x13, x7, x13
        ldp     x14, x15, [sp, #16]
        ldp     x16, x17, [sp, #48]
        mul     x19, x15, x17
        umulh   x15, x15, x17
        adds    x12, x12, x19
        adc     x13, x13, x15
        subs    x10, x19, x10
        sbc     x7, x15, x7
        ldp     x15, x17, [sp, #0]
        ldp     x19, x20, [sp, #32]
        mul     x21, x15, x16
        umulh   x15, x15, x16
        adds    x10, x10, x21
        adc     x7, x7, x15
        mul     x15, x17, x20
        umulh   x16, x17, x20
        adds    x10, x10, x15
        adc     x7, x7, x16
        mul     x15, x14, x19
        umulh   x14, x14, x19
        adds    x10, x10, x15
        adc     x7, x7, x14
        ldp     x14, x15, [x0, #416]
        ldp     x16, x17, [sp, #432]
        ldp     x19, x20, [sp, #416]
        ldp     x21, x22, [x0, #432]
        mul     x23, x14, x16
        umulh   x14, x14, x16
        adds    x12, x12, x23
        adc     x13, x13, x14
        mul     x14, x15, x20
        umulh   x15, x15, x20
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x21, x19
        umulh   x15, x21, x19
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x22, x17
        umulh   x15, x22, x17
        adds    x10, x10, x14
        adc     x7, x7, x15
        adds    x5, x12, x5
        adc     x12, x13, xzr
        and     x13, x5, #0xffffffffffffff
        extr    x5, x12, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x10, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x12, [x0, #384]
        ldp     x14, x15, [sp, #400]
        ldp     x16, x17, [x0, #400]
        ldp     x19, x20, [sp, #384]
        mul     x21, x7, x15
        umulh   x7, x7, x15
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x14, x21, x15
        adc     x7, x7, x12
        mul     x12, x16, x20
        umulh   x15, x16, x20
        adds    x12, x14, x12
        adc     x7, x7, x15
        mul     x14, x17, x19
        umulh   x15, x17, x19
        adds    x12, x12, x14
        adc     x7, x7, x15
        ldp     x14, x15, [sp, #0]
        ldp     x16, x17, [sp, #48]
        ldp     x19, x20, [sp, #16]
        ldp     x21, x22, [sp, #32]
        mul     x23, x14, x17
        umulh   x14, x14, x17
        mul     x17, x15, x16
        umulh   x15, x15, x16
        adds    x16, x23, x17
        adc     x14, x14, x15
        mul     x15, x19, x22
        umulh   x17, x19, x22
        adds    x15, x16, x15
        adc     x14, x14, x17
        mul     x16, x20, x21
        umulh   x17, x20, x21
        adds    x15, x15, x16
        adc     x14, x14, x17
        subs    x15, x15, x12
        sbc     x14, x14, x7
        ldp     x16, x17, [x0, #416]
        ldp     x19, x20, [sp, #432]
        ldp     x21, x22, [x0, #432]
        ldp     x23, x24, [sp, #416]
        mul     x25, x16, x20
        umulh   x16, x16, x20
        adds    x12, x12, x25
        adc     x7, x7, x16
        mul     x16, x17, x19
        umulh   x17, x17, x19
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x21, x24
        umulh   x17, x21, x24
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x22, x23
        umulh   x17, x22, x23
        adds    x12, x12, x16
        adc     x7, x7, x17
        adds    x5, x12, x5
        adc     x7, x7, xzr
        and     x12, x5, #0xffffffffffffff
        extr    x5, x7, x5, #56
        stp     x13, x12, [x0, #16]
        adds    x4, x15, x4
        adc     x7, x14, xzr
        and     x12, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        stp     x10, x12, [x0, #48]
        add     x5, x6, x5
        add     x5, x5, x4
        add     x4, x8, x4
        and     x6, x5, #0xffffffffffffff
        lsr     x5, x5, #56
        add     x5, x9, x5
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x11, x4
        stp     x7, x4, [x0]
        stp     x6, x5, [x0, #32]
        ldp     x4, x5, [sp, #320]
        ldp     x6, x7, [sp, #336]
        ldp     x8, x9, [sp, #352]
        ldp     x10, x11, [sp, #368]
        ldp     x12, x13, [x0, #448]
        ldp     x14, x15, [x0, #464]
        ldp     x16, x17, [x0, #480]
        ldp     x19, x20, [x0, #496]
        add     x21, x4, x8
        add     x22, x5, x9
        add     x23, x6, x10
        add     x24, x7, x11
        add     x25, x12, x16
        add     x26, x13, x17
        add     x27, x14, x19
        add     x28, x15, x20
        stp     x21, x22, [sp, #0]
        stp     x23, x24, [sp, #16]
        stp     x25, x26, [sp, #32]
        stp     x27, x28, [sp, #48]
        mul     x29, x4, x12
        umulh   x4, x4, x12
        mul     x12, x5, x15
        umulh   x5, x5, x15
        subs    x12, x29, x12
        sbc     x5, x4, x5
        mul     x15, x6, x14
        umulh   x6, x6, x14
        subs    x12, x12, x15
        sbc     x5, x5, x6
        mul     x6, x7, x13
        umulh   x7, x7, x13
        subs    x6, x12, x6
        sbc     x5, x5, x7
        mul     x7, x22, x28
        umulh   x12, x22, x28
        mul     x13, x23, x27
        umulh   x14, x23, x27
        adds    x7, x7, x13
        adc     x12, x12, x14
        mul     x13, x24, x26
        umulh   x14, x24, x26
        adds    x7, x7, x13
        adc     x12, x12, x14
        adds    x6, x6, x7
        adc     x5, x5, x12
        subs    x7, x7, x29
        sbc     x4, x12, x4
        mul     x12, x21, x25
        umulh   x13, x21, x25
        adds    x7, x7, x12
        adc     x4, x4, x13
        mul     x12, x8, x16
        umulh   x8, x8, x16
        adds    x6, x6, x12
        adc     x5, x5, x8
        mul     x8, x9, x20
        umulh   x9, x9, x20
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x10, x19
        umulh   x9, x10, x19
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x11, x17
        umulh   x9, x11, x17
        adds    x7, x7, x8
        adc     x4, x4, x9
        and     x8, x6, #0xffffffffffffff
        extr    x5, x5, x6, #56
        and     x6, x7, #0xffffffffffffff
        extr    x4, x4, x7, #56
        ldp     x7, x9, [sp, #320]
        ldp     x10, x11, [x0, #448]
        mul     x12, x7, x11
        umulh   x7, x7, x11
        mul     x11, x9, x10
        umulh   x9, x9, x10
        adds    x10, x12, x11
        adc     x7, x7, x9
        ldp     x9, x11, [sp, #336]
        ldp     x12, x13, [x0, #464]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        subs    x13, x10, x14
        sbc     x9, x7, x9
        mul     x14, x11, x12
        umulh   x11, x11, x12
        subs    x12, x13, x14
        sbc     x9, x9, x11
        ldp     x11, x13, [sp, #16]
        ldp     x14, x15, [sp, #48]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x16, x15
        adc     x11, x11, x13
        adds    x12, x12, x14
        adc     x9, x9, x11
        subs    x10, x14, x10
        sbc     x7, x11, x7
        ldp     x11, x13, [sp, #0]
        ldp     x14, x15, [sp, #32]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x10, x10, x16
        adc     x7, x7, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x11
        adc     x7, x7, x13
        ldp     x11, x13, [sp, #352]
        ldp     x14, x15, [x0, #480]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x12, x12, x16
        adc     x9, x9, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x11, x12, x11
        adc     x9, x9, x13
        ldp     x12, x13, [sp, #368]
        ldp     x14, x15, [x0, #496]
        mul     x16, x12, x15
        umulh   x12, x12, x15
        adds    x10, x10, x16
        adc     x7, x7, x12
        mul     x12, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x12
        adc     x7, x7, x13
        adds    x5, x11, x5
        adc     x9, x9, xzr
        and     x11, x5, #0xffffffffffffff
        extr    x5, x9, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x9, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x10, [sp, #320]
        ldp     x12, x13, [x0, #464]
        ldp     x14, x15, [x0, #448]
        ldp     x16, x17, [sp, #336]
        mul     x19, x7, x12
        umulh   x7, x7, x12
        mul     x12, x10, x15
        umulh   x10, x10, x15
        adds    x12, x19, x12
        adc     x7, x7, x10
        mul     x10, x16, x14
        umulh   x14, x16, x14
        adds    x10, x12, x10
        adc     x7, x7, x14
        mul     x12, x17, x13
        umulh   x13, x17, x13
        subs    x12, x10, x12
        sbc     x13, x7, x13
        ldp     x14, x15, [sp, #16]
        ldp     x16, x17, [sp, #48]
        mul     x19, x15, x17
        umulh   x15, x15, x17
        adds    x12, x12, x19
        adc     x13, x13, x15
        subs    x10, x19, x10
        sbc     x7, x15, x7
        ldp     x15, x17, [sp, #0]
        ldp     x19, x20, [sp, #32]
        mul     x21, x15, x16
        umulh   x15, x15, x16
        adds    x10, x10, x21
        adc     x7, x7, x15
        mul     x15, x17, x20
        umulh   x16, x17, x20
        adds    x10, x10, x15
        adc     x7, x7, x16
        mul     x15, x14, x19
        umulh   x14, x14, x19
        adds    x10, x10, x15
        adc     x7, x7, x14
        ldp     x14, x15, [sp, #352]
        ldp     x16, x17, [x0, #496]
        ldp     x19, x20, [x0, #480]
        ldp     x21, x22, [sp, #368]
        mul     x23, x14, x16
        umulh   x14, x14, x16
        adds    x12, x12, x23
        adc     x13, x13, x14
        mul     x14, x15, x20
        umulh   x15, x15, x20
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x21, x19
        umulh   x15, x21, x19
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x22, x17
        umulh   x15, x22, x17
        adds    x10, x10, x14
        adc     x7, x7, x15
        adds    x5, x12, x5
        adc     x12, x13, xzr
        and     x13, x5, #0xffffffffffffff
        extr    x5, x12, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x10, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x12, [sp, #320]
        ldp     x14, x15, [x0, #464]
        ldp     x16, x17, [sp, #336]
        ldp     x19, x20, [x0, #448]
        mul     x21, x7, x15
        umulh   x7, x7, x15
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x14, x21, x15
        adc     x7, x7, x12
        mul     x12, x16, x20
        umulh   x15, x16, x20
        adds    x12, x14, x12
        adc     x7, x7, x15
        mul     x14, x17, x19
        umulh   x15, x17, x19
        adds    x12, x12, x14
        adc     x7, x7, x15
        ldp     x14, x15, [sp, #0]
        ldp     x16, x17, [sp, #48]
        ldp     x19, x20, [sp, #16]
        ldp     x21, x22, [sp, #32]
        mul     x23, x14, x17
        umulh   x14, x14, x17
        mul     x17, x15, x16
        umulh   x15, x15, x16
        adds    x16, x23, x17
        adc     x14, x14, x15
        mul     x15, x19, x22
        umulh   x17, x19, x22
        adds    x15, x16, x15
        adc     x14, x14, x17
        mul     x16, x20, x21
        umulh   x17, x20, x21
        adds    x15, x15, x16
        adc     x14, x14, x17
        subs    x15, x15, x12
        sbc     x14, x14, x7
        ldp     x16, x17, [sp, #352]
        ldp     x19, x20, [x0, #496]
        ldp     x21, x22, [sp, #368]
        ldp     x23, x24, [x0, #480]
        mul     x25, x16, x20
        umulh   x16, x16, x20
        adds    x12, x12, x25
        adc     x7, x7, x16
        mul     x16, x17, x19
        umulh   x17, x17, x19
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x21, x24
        umulh   x17, x21, x24
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x22, x23
        umulh   x17, x22, x23
        adds    x12, x12, x16
        adc     x7, x7, x17
        adds    x5, x12, x5
        adc     x7, x7, xzr
        and     x12, x5, #0xffffffffffffff
        extr    x5, x7, x5, #56
        stp     x13, x12, [x0, #80]
        adds    x4, x15, x4
        adc     x7, x14, xzr
        and     x12, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        stp     x10, x12, [x0, #112]
        add     x5, x6, x5
        add     x5, x5, x4
        add     x4, x8, x4
        and     x6, x5, #0xffffffffffffff
        lsr     x5, x5, #56
        add     x5, x9, x5
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x11, x4
        stp     x7, x4, [x0, #64]
        stp     x6, x5, [x0, #96]
        ldp     x4, x5, [sp, #384]
        ldp     x6, x7, [sp, #400]
        ldp     x8, x9, [sp, #416]
        ldp     x10, x11, [sp, #432]
        ldp     x12, x13, [sp, #320]
        ldp     x14, x15, [sp, #336]
        ldp     x16, x17, [sp, #352]
        ldp     x19, x20, [sp, #368]
        add     x21, x4, x8
        add     x22, x5, x9
        add     x23, x6, x10
        add     x24, x7, x11
        add     x25, x12, x16
        add     x26, x13, x17
        add     x27, x14, x19
        add     x28, x15, x20
        stp     x21, x22, [sp, #0]
        stp     x23, x24, [sp, #16]
        stp     x25, x26, [sp, #32]
        stp     x27, x28, [sp, #48]
        mul     x29, x4, x12
        umulh   x4, x4, x12
        mul     x12, x5, x15
        umulh   x5, x5, x15
        subs    x12, x29, x12
        sbc     x5, x4, x5
        mul     x15, x6, x14
        umulh   x6, x6, x14
        subs    x12, x12, x15
        sbc     x5, x5, x6
        mul     x6, x7, x13
        umulh   x7, x7, x13
        subs    x6, x12, x6
        sbc     x5, x5, x7
        mul     x7, x22, x28
        umulh   x12, x22, x28
        mul     x13, x23, x27
        umulh   x14, x23, x27
        adds    x7, x7, x13
        adc     x12, x12, x14
        mul     x13, x24, x26
        umulh   x14, x24, x26
        adds    x7, x7, x13
        adc     x12, x12, x14
        adds    x6, x6, x7
        adc     x5, x5, x12
        subs    x7, x7, x29
        sbc     x4, x12, x4
        mul     x12, x21, x25
        umulh   x13, x21, x25
        adds    x7, x7, x12
        adc     x4, x4, x13
        mul     x12, x8, x16
        umulh   x8, x8, x16
        adds    x6, x6, x12
        adc     x5, x5, x8
        mul     x8, x9, x20
        umulh   x9, x9, x20
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x10, x19
        umulh   x9, x10, x19
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x11, x17
        umulh   x9, x11, x17
        adds    x7, x7, x8
        adc     x4, x4, x9
        and     x8, x6, #0xffffffffffffff
        extr    x5, x5, x6, #56
        and     x6, x7, #0xffffffffffffff
        extr    x4, x4, x7, #56
        ldp     x7, x9, [sp, #384]
        ldp     x10, x11, [sp, #320]
        mul     x12, x7, x11
        umulh   x7, x7, x11
        mul     x11, x9, x10
        umulh   x9, x9, x10
        adds    x10, x12, x11
        adc     x7, x7, x9
        ldp     x9, x11, [sp, #400]
        ldp     x12, x13, [sp, #336]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        subs    x13, x10, x14
        sbc     x9, x7, x9
        mul     x14, x11, x12
        umulh   x11, x11, x12
        subs    x12, x13, x14
        sbc     x9, x9, x11
        ldp     x11, x13, [sp, #16]
        ldp     x14, x15, [sp, #48]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x16, x15
        adc     x11, x11, x13
        adds    x12, x12, x14
        adc     x9, x9, x11
        subs    x10, x14, x10
        sbc     x7, x11, x7
        ldp     x11, x13, [sp, #0]
        ldp     x14, x15, [sp, #32]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x10, x10, x16
        adc     x7, x7, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x11
        adc     x7, x7, x13
        ldp     x11, x13, [sp, #416]
        ldp     x14, x15, [sp, #352]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x12, x12, x16
        adc     x9, x9, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x11, x12, x11
        adc     x9, x9, x13
        ldp     x12, x13, [sp, #432]
        ldp     x14, x15, [sp, #368]
        mul     x16, x12, x15
        umulh   x12, x12, x15
        adds    x10, x10, x16
        adc     x7, x7, x12
        mul     x12, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x12
        adc     x7, x7, x13
        adds    x5, x11, x5
        adc     x9, x9, xzr
        and     x11, x5, #0xffffffffffffff
        extr    x5, x9, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x9, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x10, [sp, #384]
        ldp     x12, x13, [sp, #336]
        ldp     x14, x15, [sp, #320]
        ldp     x16, x17, [sp, #400]
        mul     x19, x7, x12
        umulh   x7, x7, x12
        mul     x12, x10, x15
        umulh   x10, x10, x15
        adds    x12, x19, x12
        adc     x7, x7, x10
        mul     x10, x16, x14
        umulh   x14, x16, x14
        adds    x10, x12, x10
        adc     x7, x7, x14
        mul     x12, x17, x13
        umulh   x13, x17, x13
        subs    x12, x10, x12
        sbc     x13, x7, x13
        ldp     x14, x15, [sp, #16]
        ldp     x16, x17, [sp, #48]
        mul     x19, x15, x17
        umulh   x15, x15, x17
        adds    x12, x12, x19
        adc     x13, x13, x15
        subs    x10, x19, x10
        sbc     x7, x15, x7
        ldp     x15, x17, [sp, #0]
        ldp     x19, x20, [sp, #32]
        mul     x21, x15, x16
        umulh   x15, x15, x16
        adds    x10, x10, x21
        adc     x7, x7, x15
        mul     x15, x17, x20
        umulh   x16, x17, x20
        adds    x10, x10, x15
        adc     x7, x7, x16
        mul     x15, x14, x19
        umulh   x14, x14, x19
        adds    x10, x10, x15
        adc     x7, x7, x14
        ldp     x14, x15, [sp, #416]
        ldp     x16, x17, [sp, #368]
        ldp     x19, x20, [sp, #352]
        ldp     x21, x22, [sp, #432]
        mul     x23, x14, x16
        umulh   x14, x14, x16
        adds    x12, x12, x23
        adc     x13, x13, x14
        mul     x14, x15, x20
        umulh   x15, x15, x20
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x21, x19
        umulh   x15, x21, x19
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x22, x17
        umulh   x15, x22, x17
        adds    x10, x10, x14
        adc     x7, x7, x15
        adds    x5, x12, x5
        adc     x12, x13, xzr
        and     x13, x5, #0xffffffffffffff
        extr    x5, x12, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x10, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x12, [sp, #384]
        ldp     x14, x15, [sp, #336]
        ldp     x16, x17, [sp, #400]
        ldp     x19, x20, [sp, #320]
        mul     x21, x7, x15
        umulh   x7, x7, x15
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x14, x21, x15
        adc     x7, x7, x12
        mul     x12, x16, x20
        umulh   x15, x16, x20
        adds    x12, x14, x12
        adc     x7, x7, x15
        mul     x14, x17, x19
        umulh   x15, x17, x19
        adds    x12, x12, x14
        adc     x7, x7, x15
        ldp     x14, x15, [sp, #0]
        ldp     x16, x17, [sp, #48]
        ldp     x19, x20, [sp, #16]
        ldp     x21, x22, [sp, #32]
        mul     x23, x14, x17
        umulh   x14, x14, x17
        mul     x17, x15, x16
        umulh   x15, x15, x16
        adds    x16, x23, x17
        adc     x14, x14, x15
        mul     x15, x19, x22
        umulh   x17, x19, x22
        adds    x15, x16, x15
        adc     x14, x14, x17
        mul     x16, x20, x21
        umulh   x17, x20, x21
        adds    x15, x15, x16
        adc     x14, x14, x17
        subs    x15, x15, x12
        sbc     x14, x14, x7
        ldp     x16, x17, [sp, #416]
        ldp     x19, x20, [sp, #368]
        ldp     x21, x22, [sp, #432]
        ldp     x23, x24, [sp, #352]
        mul     x25, x16, x20
        umulh   x16, x16, x20
        adds    x12, x12, x25
        adc     x7, x7, x16
        mul     x16, x17, x19
        umulh   x17, x17, x19
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x21, x24
        umulh   x17, x21, x24
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x22, x23
        umulh   x17, x22, x23
        adds    x12, x12, x16
        adc     x7, x7, x17
        adds    x5, x12, x5
        adc     x7, x7, xzr
        and     x12, x5, #0xffffffffffffff
        extr    x5, x7, x5, #56
        stp     x13, x12, [x0, #144]
        adds    x4, x15, x4
        adc     x7, x14, xzr
        and     x12, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        stp     x10, x12, [x0, #176]
        add     x5, x6, x5
        add     x5, x5, x4
        add     x4, x8, x4
        and     x6, x5, #0xffffffffffffff
        lsr     x5, x5, #56
        add     x5, x9, x5
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x11, x4
        stp     x7, x4, [x0, #128]
        stp     x6, x5, [x0, #160]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_add)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_madd)

Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_madd:
        CFI_START
        ldp     x4, x5, [x0]
        ldp     x6, x7, [x0, #64]
        add     x4, x4, x6
        add     x5, x5, x7
        stp     x4, x5, [sp, #320]
        ldp     x4, x5, [x0, #16]
        ldp     x6, x7, [x0, #80]
        add     x4, x4, x6
        add     x5, x5, x7
        stp     x4, x5, [sp, #336]
        ldp     x4, x5, [x0, #32]
        ldp     x6, x7, [x0, #96]
        add     x4, x4, x6
        add     x5, x5, x7
        stp     x4, x5, [sp, #352]
        ldp     x4, x5, [x0, #48]
        ldp     x6, x7, [x0, #112]
        add     x4, x4, x6
        add     x5, x5, x7
        stp     x4, x5, [sp, #368]
        ldp     x4, x5, [x0, #256]
        ldp     x6, x7, [x0, #320]
        add     x4, x4, x6
        add     x5, x5, x7
        stp     x4, x5, [sp, #384]
        ldp     x4, x5, [x0, #272]
        ldp     x6, x7, [x0, #336]
        add     x4, x4, x6
        add     x5, x5, x7
        stp     x4, x5, [sp, #400]
        ldp     x4, x5, [x0, #288]
        ldp     x6, x7, [x0, #352]
        add     x4, x4, x6
        add     x5, x5, x7
        stp     x4, x5, [sp, #416]
        ldp     x4, x5, [x0, #304]
        ldp     x6, x7, [x0, #368]
        add     x4, x4, x6
        add     x5, x5, x7
        stp     x4, x5, [sp, #432]
        ldp     x4, x5, [x0]
        ldp     x6, x7, [x0, #16]
        ldp     x8, x9, [x0, #32]
        ldp     x10, x11, [x0, #48]
        ldp     x12, x13, [x0, #256]
        ldp     x14, x15, [x0, #272]
        ldp     x16, x17, [x0, #288]
        ldp     x19, x20, [x0, #304]
        add     x21, x4, x8
        add     x22, x5, x9
        add     x23, x6, x10
        add     x24, x7, x11
        add     x25, x12, x16
        add     x26, x13, x17
        add     x27, x14, x19
        add     x28, x15, x20
        stp     x21, x22, [sp, #0]
        stp     x23, x24, [sp, #16]
        stp     x25, x26, [sp, #32]
        stp     x27, x28, [sp, #48]
        mul     x29, x4, x12
        umulh   x4, x4, x12
        mul     x12, x5, x15
        umulh   x5, x5, x15
        subs    x12, x29, x12
        sbc     x5, x4, x5
        mul     x15, x6, x14
        umulh   x6, x6, x14
        subs    x12, x12, x15
        sbc     x5, x5, x6
        mul     x6, x7, x13
        umulh   x7, x7, x13
        subs    x6, x12, x6
        sbc     x5, x5, x7
        mul     x7, x22, x28
        umulh   x12, x22, x28
        mul     x13, x23, x27
        umulh   x14, x23, x27
        adds    x7, x7, x13
        adc     x12, x12, x14
        mul     x13, x24, x26
        umulh   x14, x24, x26
        adds    x7, x7, x13
        adc     x12, x12, x14
        adds    x6, x6, x7
        adc     x5, x5, x12
        subs    x7, x7, x29
        sbc     x4, x12, x4
        mul     x12, x21, x25
        umulh   x13, x21, x25
        adds    x7, x7, x12
        adc     x4, x4, x13
        mul     x12, x8, x16
        umulh   x8, x8, x16
        adds    x6, x6, x12
        adc     x5, x5, x8
        mul     x8, x9, x20
        umulh   x9, x9, x20
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x10, x19
        umulh   x9, x10, x19
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x11, x17
        umulh   x9, x11, x17
        adds    x7, x7, x8
        adc     x4, x4, x9
        and     x8, x6, #0xffffffffffffff
        extr    x5, x5, x6, #56
        and     x6, x7, #0xffffffffffffff
        extr    x4, x4, x7, #56
        ldp     x7, x9, [x0]
        ldp     x10, x11, [x0, #256]
        mul     x12, x7, x11
        umulh   x7, x7, x11
        mul     x11, x9, x10
        umulh   x9, x9, x10
        adds    x10, x12, x11
        adc     x7, x7, x9
        ldp     x9, x11, [x0, #16]
        ldp     x12, x13, [x0, #272]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        subs    x13, x10, x14
        sbc     x9, x7, x9
        mul     x14, x11, x12
        umulh   x11, x11, x12
        subs    x12, x13, x14
        sbc     x9, x9, x11
        ldp     x11, x13, [sp, #16]
        ldp     x14, x15, [sp, #48]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x16, x15
        adc     x11, x11, x13
        adds    x12, x12, x14
        adc     x9, x9, x11
        subs    x10, x14, x10
        sbc     x7, x11, x7
        ldp     x11, x13, [sp, #0]
        ldp     x14, x15, [sp, #32]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x10, x10, x16
        adc     x7, x7, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x11
        adc     x7, x7, x13
        ldp     x11, x13, [x0, #32]
        ldp     x14, x15, [x0, #288]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x12, x12, x16
        adc     x9, x9, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x11, x12, x11
        adc     x9, x9, x13
        ldp     x12, x13, [x0, #48]
        ldp     x14, x15, [x0, #304]
        mul     x16, x12, x15
        umulh   x12, x12, x15
        adds    x10, x10, x16
        adc     x7, x7, x12
        mul     x12, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x12
        adc     x7, x7, x13
        adds    x5, x11, x5
        adc     x9, x9, xzr
        and     x11, x5, #0xffffffffffffff
        extr    x5, x9, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x9, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x10, [x0]
        ldp     x12, x13, [x0, #272]
        ldp     x14, x15, [x0, #256]
        ldp     x16, x17, [x0, #16]
        mul     x19, x7, x12
        umulh   x7, x7, x12
        mul     x12, x10, x15
        umulh   x10, x10, x15
        adds    x12, x19, x12
        adc     x7, x7, x10
        mul     x10, x16, x14
        umulh   x14, x16, x14
        adds    x10, x12, x10
        adc     x7, x7, x14
        mul     x12, x17, x13
        umulh   x13, x17, x13
        subs    x12, x10, x12
        sbc     x13, x7, x13
        ldp     x14, x15, [sp, #16]
        ldp     x16, x17, [sp, #48]
        mul     x19, x15, x17
        umulh   x15, x15, x17
        adds    x12, x12, x19
        adc     x13, x13, x15
        subs    x10, x19, x10
        sbc     x7, x15, x7
        ldp     x15, x17, [sp, #0]
        ldp     x19, x20, [sp, #32]
        mul     x21, x15, x16
        umulh   x15, x15, x16
        adds    x10, x10, x21
        adc     x7, x7, x15
        mul     x15, x17, x20
        umulh   x16, x17, x20
        adds    x10, x10, x15
        adc     x7, x7, x16
        mul     x15, x14, x19
        umulh   x14, x14, x19
        adds    x10, x10, x15
        adc     x7, x7, x14
        ldp     x14, x15, [x0, #32]
        ldp     x16, x17, [x0, #304]
        ldp     x19, x20, [x0, #288]
        ldp     x21, x22, [x0, #48]
        mul     x23, x14, x16
        umulh   x14, x14, x16
        adds    x12, x12, x23
        adc     x13, x13, x14
        mul     x14, x15, x20
        umulh   x15, x15, x20
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x21, x19
        umulh   x15, x21, x19
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x22, x17
        umulh   x15, x22, x17
        adds    x10, x10, x14
        adc     x7, x7, x15
        adds    x5, x12, x5
        adc     x12, x13, xzr
        and     x13, x5, #0xffffffffffffff
        extr    x5, x12, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x10, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x12, [x0]
        ldp     x14, x15, [x0, #272]
        ldp     x16, x17, [x0, #16]
        ldp     x19, x20, [x0, #256]
        mul     x21, x7, x15
        umulh   x7, x7, x15
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x14, x21, x15
        adc     x7, x7, x12
        mul     x12, x16, x20
        umulh   x15, x16, x20
        adds    x12, x14, x12
        adc     x7, x7, x15
        mul     x14, x17, x19
        umulh   x15, x17, x19
        adds    x12, x12, x14
        adc     x7, x7, x15
        ldp     x14, x15, [sp, #0]
        ldp     x16, x17, [sp, #48]
        ldp     x19, x20, [sp, #16]
        ldp     x21, x22, [sp, #32]
        mul     x23, x14, x17
        umulh   x14, x14, x17
        mul     x17, x15, x16
        umulh   x15, x15, x16
        adds    x16, x23, x17
        adc     x14, x14, x15
        mul     x15, x19, x22
        umulh   x17, x19, x22
        adds    x15, x16, x15
        adc     x14, x14, x17
        mul     x16, x20, x21
        umulh   x17, x20, x21
        adds    x15, x15, x16
        adc     x14, x14, x17
        subs    x15, x15, x12
        sbc     x14, x14, x7
        ldp     x16, x17, [x0, #32]
        ldp     x19, x20, [x0, #304]
        ldp     x21, x22, [x0, #48]
        ldp     x23, x24, [x0, #288]
        mul     x25, x16, x20
        umulh   x16, x16, x20
        adds    x12, x12, x25
        adc     x7, x7, x16
        mul     x16, x17, x19
        umulh   x17, x17, x19
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x21, x24
        umulh   x17, x21, x24
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x22, x23
        umulh   x17, x22, x23
        adds    x12, x12, x16
        adc     x7, x7, x17
        adds    x5, x12, x5
        adc     x7, x7, xzr
        and     x12, x5, #0xffffffffffffff
        extr    x5, x7, x5, #56
        stp     x13, x12, [sp, #144]
        adds    x4, x15, x4
        adc     x7, x14, xzr
        and     x12, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        stp     x10, x12, [sp, #176]
        add     x5, x6, x5
        add     x5, x5, x4
        add     x4, x8, x4
        and     x6, x5, #0xffffffffffffff
        lsr     x5, x5, #56
        add     x5, x9, x5
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x11, x4
        stp     x7, x4, [sp, #128]
        stp     x6, x5, [sp, #160]
        ldp     x4, x5, [x0, #64]
        ldp     x6, x7, [x0, #80]
        ldp     x8, x9, [x0, #96]
        ldp     x10, x11, [x0, #112]
        ldp     x12, x13, [x0, #320]
        ldp     x14, x15, [x0, #336]
        ldp     x16, x17, [x0, #352]
        ldp     x19, x20, [x0, #368]
        add     x21, x4, x8
        add     x22, x5, x9
        add     x23, x6, x10
        add     x24, x7, x11
        add     x25, x12, x16
        add     x26, x13, x17
        add     x27, x14, x19
        add     x28, x15, x20
        stp     x21, x22, [sp, #0]
        stp     x23, x24, [sp, #16]
        stp     x25, x26, [sp, #32]
        stp     x27, x28, [sp, #48]
        mul     x29, x4, x12
        umulh   x4, x4, x12
        mul     x12, x5, x15
        umulh   x5, x5, x15
        subs    x12, x29, x12
        sbc     x5, x4, x5
        mul     x15, x6, x14
        umulh   x6, x6, x14
        subs    x12, x12, x15
        sbc     x5, x5, x6
        mul     x6, x7, x13
        umulh   x7, x7, x13
        subs    x6, x12, x6
        sbc     x5, x5, x7
        mul     x7, x22, x28
        umulh   x12, x22, x28
        mul     x13, x23, x27
        umulh   x14, x23, x27
        adds    x7, x7, x13
        adc     x12, x12, x14
        mul     x13, x24, x26
        umulh   x14, x24, x26
        adds    x7, x7, x13
        adc     x12, x12, x14
        adds    x6, x6, x7
        adc     x5, x5, x12
        subs    x7, x7, x29
        sbc     x4, x12, x4
        mul     x12, x21, x25
        umulh   x13, x21, x25
        adds    x7, x7, x12
        adc     x4, x4, x13
        mul     x12, x8, x16
        umulh   x8, x8, x16
        adds    x6, x6, x12
        adc     x5, x5, x8
        mul     x8, x9, x20
        umulh   x9, x9, x20
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x10, x19
        umulh   x9, x10, x19
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x11, x17
        umulh   x9, x11, x17
        adds    x7, x7, x8
        adc     x4, x4, x9
        and     x8, x6, #0xffffffffffffff
        extr    x5, x5, x6, #56
        and     x6, x7, #0xffffffffffffff
        extr    x4, x4, x7, #56
        ldp     x7, x9, [x0, #64]
        ldp     x10, x11, [x0, #320]
        mul     x12, x7, x11
        umulh   x7, x7, x11
        mul     x11, x9, x10
        umulh   x9, x9, x10
        adds    x10, x12, x11
        adc     x7, x7, x9
        ldp     x9, x11, [x0, #80]
        ldp     x12, x13, [x0, #336]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        subs    x13, x10, x14
        sbc     x9, x7, x9
        mul     x14, x11, x12
        umulh   x11, x11, x12
        subs    x12, x13, x14
        sbc     x9, x9, x11
        ldp     x11, x13, [sp, #16]
        ldp     x14, x15, [sp, #48]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x16, x15
        adc     x11, x11, x13
        adds    x12, x12, x14
        adc     x9, x9, x11
        subs    x10, x14, x10
        sbc     x7, x11, x7
        ldp     x11, x13, [sp, #0]
        ldp     x14, x15, [sp, #32]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x10, x10, x16
        adc     x7, x7, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x11
        adc     x7, x7, x13
        ldp     x11, x13, [x0, #96]
        ldp     x14, x15, [x0, #352]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x12, x12, x16
        adc     x9, x9, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x11, x12, x11
        adc     x9, x9, x13
        ldp     x12, x13, [x0, #112]
        ldp     x14, x15, [x0, #368]
        mul     x16, x12, x15
        umulh   x12, x12, x15
        adds    x10, x10, x16
        adc     x7, x7, x12
        mul     x12, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x12
        adc     x7, x7, x13
        adds    x5, x11, x5
        adc     x9, x9, xzr
        and     x11, x5, #0xffffffffffffff
        extr    x5, x9, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x9, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x10, [x0, #64]
        ldp     x12, x13, [x0, #336]
        ldp     x14, x15, [x0, #320]
        ldp     x16, x17, [x0, #80]
        mul     x19, x7, x12
        umulh   x7, x7, x12
        mul     x12, x10, x15
        umulh   x10, x10, x15
        adds    x12, x19, x12
        adc     x7, x7, x10
        mul     x10, x16, x14
        umulh   x14, x16, x14
        adds    x10, x12, x10
        adc     x7, x7, x14
        mul     x12, x17, x13
        umulh   x13, x17, x13
        subs    x12, x10, x12
        sbc     x13, x7, x13
        ldp     x14, x15, [sp, #16]
        ldp     x16, x17, [sp, #48]
        mul     x19, x15, x17
        umulh   x15, x15, x17
        adds    x12, x12, x19
        adc     x13, x13, x15
        subs    x10, x19, x10
        sbc     x7, x15, x7
        ldp     x15, x17, [sp, #0]
        ldp     x19, x20, [sp, #32]
        mul     x21, x15, x16
        umulh   x15, x15, x16
        adds    x10, x10, x21
        adc     x7, x7, x15
        mul     x15, x17, x20
        umulh   x16, x17, x20
        adds    x10, x10, x15
        adc     x7, x7, x16
        mul     x15, x14, x19
        umulh   x14, x14, x19
        adds    x10, x10, x15
        adc     x7, x7, x14
        ldp     x14, x15, [x0, #96]
        ldp     x16, x17, [x0, #368]
        ldp     x19, x20, [x0, #352]
        ldp     x21, x22, [x0, #112]
        mul     x23, x14, x16
        umulh   x14, x14, x16
        adds    x12, x12, x23
        adc     x13, x13, x14
        mul     x14, x15, x20
        umulh   x15, x15, x20
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x21, x19
        umulh   x15, x21, x19
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x22, x17
        umulh   x15, x22, x17
        adds    x10, x10, x14
        adc     x7, x7, x15
        adds    x5, x12, x5
        adc     x12, x13, xzr
        and     x13, x5, #0xffffffffffffff
        extr    x5, x12, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x10, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x12, [x0, #64]
        ldp     x14, x15, [x0, #336]
        ldp     x16, x17, [x0, #80]
        ldp     x19, x20, [x0, #320]
        mul     x21, x7, x15
        umulh   x7, x7, x15
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x14, x21, x15
        adc     x7, x7, x12
        mul     x12, x16, x20
        umulh   x15, x16, x20
        adds    x12, x14, x12
        adc     x7, x7, x15
        mul     x14, x17, x19
        umulh   x15, x17, x19
        adds    x12, x12, x14
        adc     x7, x7, x15
        ldp     x14, x15, [sp, #0]
        ldp     x16, x17, [sp, #48]
        ldp     x19, x20, [sp, #16]
        ldp     x21, x22, [sp, #32]
        mul     x23, x14, x17
        umulh   x14, x14, x17
        mul     x17, x15, x16
        umulh   x15, x15, x16
        adds    x16, x23, x17
        adc     x14, x14, x15
        mul     x15, x19, x22
        umulh   x17, x19, x22
        adds    x15, x16, x15
        adc     x14, x14, x17
        mul     x16, x20, x21
        umulh   x17, x20, x21
        adds    x15, x15, x16
        adc     x14, x14, x17
        subs    x15, x15, x12
        sbc     x14, x14, x7
        ldp     x16, x17, [x0, #96]
        ldp     x19, x20, [x0, #368]
        ldp     x21, x22, [x0, #112]
        ldp     x23, x24, [x0, #352]
        mul     x25, x16, x20
        umulh   x16, x16, x20
        adds    x12, x12, x25
        adc     x7, x7, x16
        mul     x16, x17, x19
        umulh   x17, x17, x19
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x21, x24
        umulh   x17, x21, x24
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x22, x23
        umulh   x17, x22, x23
        adds    x12, x12, x16
        adc     x7, x7, x17
        adds    x5, x12, x5
        adc     x7, x7, xzr
        and     x12, x5, #0xffffffffffffff
        extr    x5, x7, x5, #56
        stp     x13, x12, [sp, #208]
        adds    x4, x15, x4
        adc     x7, x14, xzr
        and     x12, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        stp     x10, x12, [sp, #240]
        add     x5, x6, x5
        add     x5, x5, x4
        add     x4, x8, x4
        and     x6, x5, #0xffffffffffffff
        lsr     x5, x5, #56
        add     x5, x9, x5
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x11, x4
        stp     x7, x4, [sp, #192]
        stp     x6, x5, [sp, #224]
        ldp     x4, x5, [x0, #192]
        ldp     x6, x7, [x0, #208]
        ldp     x8, x9, [x0, #224]
        ldp     x10, x11, [x0, #240]
        ldp     x12, x13, [x0, #384]
        ldp     x14, x15, [x0, #400]
        ldp     x16, x17, [x0, #416]
        ldp     x19, x20, [x0, #432]
        add     x21, x4, x8
        add     x22, x5, x9
        add     x23, x6, x10
        add     x24, x7, x11
        add     x25, x12, x16
        add     x26, x13, x17
        add     x27, x14, x19
        add     x28, x15, x20
        stp     x21, x22, [sp, #0]
        stp     x23, x24, [sp, #16]
        stp     x25, x26, [sp, #32]
        stp     x27, x28, [sp, #48]
        mul     x29, x4, x12
        umulh   x4, x4, x12
        mul     x12, x5, x15
        umulh   x5, x5, x15
        subs    x12, x29, x12
        sbc     x5, x4, x5
        mul     x15, x6, x14
        umulh   x6, x6, x14
        subs    x12, x12, x15
        sbc     x5, x5, x6
        mul     x6, x7, x13
        umulh   x7, x7, x13
        subs    x6, x12, x6
        sbc     x5, x5, x7
        mul     x7, x22, x28
        umulh   x12, x22, x28
        mul     x13, x23, x27
        umulh   x14, x23, x27
        adds    x7, x7, x13
        adc     x12, x12, x14
        mul     x13, x24, x26
        umulh   x14, x24, x26
        adds    x7, x7, x13
        adc     x12, x12, x14
        adds    x6, x6, x7
        adc     x5, x5, x12
        subs    x7, x7, x29
        sbc     x4, x12, x4
        mul     x12, x21, x25
        umulh   x13, x21, x25
        adds    x7, x7, x12
        adc     x4, x4, x13
        mul     x12, x8, x16
        umulh   x8, x8, x16
        adds    x6, x6, x12
        adc     x5, x5, x8
        mul     x8, x9, x20
        umulh   x9, x9, x20
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x10, x19
        umulh   x9, x10, x19
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x11, x17
        umulh   x9, x11, x17
        adds    x7, x7, x8
        adc     x4, x4, x9
        and     x8, x6, #0xffffffffffffff
        extr    x5, x5, x6, #56
        and     x6, x7, #0xffffffffffffff
        extr    x4, x4, x7, #56
        ldp     x7, x9, [x0, #192]
        ldp     x10, x11, [x0, #384]
        mul     x12, x7, x11
        umulh   x7, x7, x11
        mul     x11, x9, x10
        umulh   x9, x9, x10
        adds    x10, x12, x11
        adc     x7, x7, x9
        ldp     x9, x11, [x0, #208]
        ldp     x12, x13, [x0, #400]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        subs    x13, x10, x14
        sbc     x9, x7, x9
        mul     x14, x11, x12
        umulh   x11, x11, x12
        subs    x12, x13, x14
        sbc     x9, x9, x11
        ldp     x11, x13, [sp, #16]
        ldp     x14, x15, [sp, #48]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x16, x15
        adc     x11, x11, x13
        adds    x12, x12, x14
        adc     x9, x9, x11
        subs    x10, x14, x10
        sbc     x7, x11, x7
        ldp     x11, x13, [sp, #0]
        ldp     x14, x15, [sp, #32]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x10, x10, x16
        adc     x7, x7, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x11
        adc     x7, x7, x13
        ldp     x11, x13, [x0, #224]
        ldp     x14, x15, [x0, #416]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x12, x12, x16
        adc     x9, x9, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x11, x12, x11
        adc     x9, x9, x13
        ldp     x12, x13, [x0, #240]
        ldp     x14, x15, [x0, #432]
        mul     x16, x12, x15
        umulh   x12, x12, x15
        adds    x10, x10, x16
        adc     x7, x7, x12
        mul     x12, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x12
        adc     x7, x7, x13
        adds    x5, x11, x5
        adc     x9, x9, xzr
        and     x11, x5, #0xffffffffffffff
        extr    x5, x9, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x9, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x10, [x0, #192]
        ldp     x12, x13, [x0, #400]
        ldp     x14, x15, [x0, #384]
        ldp     x16, x17, [x0, #208]
        mul     x19, x7, x12
        umulh   x7, x7, x12
        mul     x12, x10, x15
        umulh   x10, x10, x15
        adds    x12, x19, x12
        adc     x7, x7, x10
        mul     x10, x16, x14
        umulh   x14, x16, x14
        adds    x10, x12, x10
        adc     x7, x7, x14
        mul     x12, x17, x13
        umulh   x13, x17, x13
        subs    x12, x10, x12
        sbc     x13, x7, x13
        ldp     x14, x15, [sp, #16]
        ldp     x16, x17, [sp, #48]
        mul     x19, x15, x17
        umulh   x15, x15, x17
        adds    x12, x12, x19
        adc     x13, x13, x15
        subs    x10, x19, x10
        sbc     x7, x15, x7
        ldp     x15, x17, [sp, #0]
        ldp     x19, x20, [sp, #32]
        mul     x21, x15, x16
        umulh   x15, x15, x16
        adds    x10, x10, x21
        adc     x7, x7, x15
        mul     x15, x17, x20
        umulh   x16, x17, x20
        adds    x10, x10, x15
        adc     x7, x7, x16
        mul     x15, x14, x19
        umulh   x14, x14, x19
        adds    x10, x10, x15
        adc     x7, x7, x14
        ldp     x14, x15, [x0, #224]
        ldp     x16, x17, [x0, #432]
        ldp     x19, x20, [x0, #416]
        ldp     x21, x22, [x0, #240]
        mul     x23, x14, x16
        umulh   x14, x14, x16
        adds    x12, x12, x23
        adc     x13, x13, x14
        mul     x14, x15, x20
        umulh   x15, x15, x20
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x21, x19
        umulh   x15, x21, x19
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x22, x17
        umulh   x15, x22, x17
        adds    x10, x10, x14
        adc     x7, x7, x15
        adds    x5, x12, x5
        adc     x12, x13, xzr
        and     x13, x5, #0xffffffffffffff
        extr    x5, x12, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x10, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x12, [x0, #192]
        ldp     x14, x15, [x0, #400]
        ldp     x16, x17, [x0, #208]
        ldp     x19, x20, [x0, #384]
        mul     x21, x7, x15
        umulh   x7, x7, x15
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x14, x21, x15
        adc     x7, x7, x12
        mul     x12, x16, x20
        umulh   x15, x16, x20
        adds    x12, x14, x12
        adc     x7, x7, x15
        mul     x14, x17, x19
        umulh   x15, x17, x19
        adds    x12, x12, x14
        adc     x7, x7, x15
        ldp     x14, x15, [sp, #0]
        ldp     x16, x17, [sp, #48]
        ldp     x19, x20, [sp, #16]
        ldp     x21, x22, [sp, #32]
        mul     x23, x14, x17
        umulh   x14, x14, x17
        mul     x17, x15, x16
        umulh   x15, x15, x16
        adds    x16, x23, x17
        adc     x14, x14, x15
        mul     x15, x19, x22
        umulh   x17, x19, x22
        adds    x15, x16, x15
        adc     x14, x14, x17
        mul     x16, x20, x21
        umulh   x17, x20, x21
        adds    x15, x15, x16
        adc     x14, x14, x17
        subs    x15, x15, x12
        sbc     x14, x14, x7
        ldp     x16, x17, [x0, #224]
        ldp     x19, x20, [x0, #432]
        ldp     x21, x22, [x0, #240]
        ldp     x23, x24, [x0, #416]
        mul     x25, x16, x20
        umulh   x16, x16, x20
        adds    x12, x12, x25
        adc     x7, x7, x16
        mul     x16, x17, x19
        umulh   x17, x17, x19
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x21, x24
        umulh   x17, x21, x24
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x22, x23
        umulh   x17, x22, x23
        adds    x12, x12, x16
        adc     x7, x7, x17
        adds    x5, x12, x5
        adc     x7, x7, xzr
        and     x12, x5, #0xffffffffffffff
        extr    x5, x7, x5, #56
        stp     x13, x12, [sp, #272]
        adds    x4, x15, x4
        adc     x7, x14, xzr
        and     x12, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        stp     x10, x12, [sp, #304]
        add     x5, x6, x5
        add     x5, x5, x4
        add     x4, x8, x4
        and     x6, x5, #0xffffffffffffff
        lsr     x5, x5, #56
        add     x5, x9, x5
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x11, x4
        stp     x7, x4, [sp, #256]
        stp     x6, x5, [sp, #288]
        ldp     x4, x5, [sp, #320]
        ldp     x6, x7, [sp, #336]
        ldp     x8, x9, [sp, #352]
        ldp     x10, x11, [sp, #368]
        ldp     x12, x13, [sp, #384]
        ldp     x14, x15, [sp, #400]
        ldp     x16, x17, [sp, #416]
        ldp     x19, x20, [sp, #432]
        add     x21, x4, x8
        add     x22, x5, x9
        add     x23, x6, x10
        add     x24, x7, x11
        add     x25, x12, x16
        add     x26, x13, x17
        add     x27, x14, x19
        add     x28, x15, x20
        stp     x21, x22, [sp, #0]
        stp     x23, x24, [sp, #16]
        stp     x25, x26, [sp, #32]
        stp     x27, x28, [sp, #48]
        mul     x29, x4, x12
        umulh   x4, x4, x12
        mul     x12, x5, x15
        umulh   x5, x5, x15
        subs    x12, x29, x12
        sbc     x5, x4, x5
        mul     x15, x6, x14
        umulh   x6, x6, x14
        subs    x12, x12, x15
        sbc     x5, x5, x6
        mul     x6, x7, x13
        umulh   x7, x7, x13
        subs    x6, x12, x6
        sbc     x5, x5, x7
        mul     x7, x22, x28
        umulh   x12, x22, x28
        mul     x13, x23, x27
        umulh   x14, x23, x27
        adds    x7, x7, x13
        adc     x12, x12, x14
        mul     x13, x24, x26
        umulh   x14, x24, x26
        adds    x7, x7, x13
        adc     x12, x12, x14
        adds    x6, x6, x7
        adc     x5, x5, x12
        subs    x7, x7, x29
        sbc     x4, x12, x4
        mul     x12, x21, x25
        umulh   x13, x21, x25
        adds    x7, x7, x12
        adc     x4, x4, x13
        mul     x12, x8, x16
        umulh   x8, x8, x16
        adds    x6, x6, x12
        adc     x5, x5, x8
        mul     x8, x9, x20
        umulh   x9, x9, x20
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x10, x19
        umulh   x9, x10, x19
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x11, x17
        umulh   x9, x11, x17
        adds    x7, x7, x8
        adc     x4, x4, x9
        and     x8, x6, #0xffffffffffffff
        extr    x5, x5, x6, #56
        and     x6, x7, #0xffffffffffffff
        extr    x4, x4, x7, #56
        ldp     x7, x9, [sp, #320]
        ldp     x10, x11, [sp, #384]
        mul     x12, x7, x11
        umulh   x7, x7, x11
        mul     x11, x9, x10
        umulh   x9, x9, x10
        adds    x10, x12, x11
        adc     x7, x7, x9
        ldp     x9, x11, [sp, #336]
        ldp     x12, x13, [sp, #400]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        subs    x13, x10, x14
        sbc     x9, x7, x9
        mul     x14, x11, x12
        umulh   x11, x11, x12
        subs    x12, x13, x14
        sbc     x9, x9, x11
        ldp     x11, x13, [sp, #16]
        ldp     x14, x15, [sp, #48]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x16, x15
        adc     x11, x11, x13
        adds    x12, x12, x14
        adc     x9, x9, x11
        subs    x10, x14, x10
        sbc     x7, x11, x7
        ldp     x11, x13, [sp, #0]
        ldp     x14, x15, [sp, #32]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x10, x10, x16
        adc     x7, x7, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x11
        adc     x7, x7, x13
        ldp     x11, x13, [sp, #352]
        ldp     x14, x15, [sp, #416]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x12, x12, x16
        adc     x9, x9, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x11, x12, x11
        adc     x9, x9, x13
        ldp     x12, x13, [sp, #368]
        ldp     x14, x15, [sp, #432]
        mul     x16, x12, x15
        umulh   x12, x12, x15
        adds    x10, x10, x16
        adc     x7, x7, x12
        mul     x12, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x12
        adc     x7, x7, x13
        adds    x5, x11, x5
        adc     x9, x9, xzr
        and     x11, x5, #0xffffffffffffff
        extr    x5, x9, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x9, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x10, [sp, #320]
        ldp     x12, x13, [sp, #400]
        ldp     x14, x15, [sp, #384]
        ldp     x16, x17, [sp, #336]
        mul     x19, x7, x12
        umulh   x7, x7, x12
        mul     x12, x10, x15
        umulh   x10, x10, x15
        adds    x12, x19, x12
        adc     x7, x7, x10
        mul     x10, x16, x14
        umulh   x14, x16, x14
        adds    x10, x12, x10
        adc     x7, x7, x14
        mul     x12, x17, x13
        umulh   x13, x17, x13
        subs    x12, x10, x12
        sbc     x13, x7, x13
        ldp     x14, x15, [sp, #16]
        ldp     x16, x17, [sp, #48]
        mul     x19, x15, x17
        umulh   x15, x15, x17
        adds    x12, x12, x19
        adc     x13, x13, x15
        subs    x10, x19, x10
        sbc     x7, x15, x7
        ldp     x15, x17, [sp, #0]
        ldp     x19, x20, [sp, #32]
        mul     x21, x15, x16
        umulh   x15, x15, x16
        adds    x10, x10, x21
        adc     x7, x7, x15
        mul     x15, x17, x20
        umulh   x16, x17, x20
        adds    x10, x10, x15
        adc     x7, x7, x16
        mul     x15, x14, x19
        umulh   x14, x14, x19
        adds    x10, x10, x15
        adc     x7, x7, x14
        ldp     x14, x15, [sp, #352]
        ldp     x16, x17, [sp, #432]
        ldp     x19, x20, [sp, #416]
        ldp     x21, x22, [sp, #368]
        mul     x23, x14, x16
        umulh   x14, x14, x16
        adds    x12, x12, x23
        adc     x13, x13, x14
        mul     x14, x15, x20
        umulh   x15, x15, x20
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x21, x19
        umulh   x15, x21, x19
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x22, x17
        umulh   x15, x22, x17
        adds    x10, x10, x14
        adc     x7, x7, x15
        adds    x5, x12, x5
        adc     x12, x13, xzr
        and     x13, x5, #0xffffffffffffff
        extr    x5, x12, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x10, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x12, [sp, #320]
        ldp     x14, x15, [sp, #400]
        ldp     x16, x17, [sp, #336]
        ldp     x19, x20, [sp, #384]
        mul     x21, x7, x15
        umulh   x7, x7, x15
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x14, x21, x15
        adc     x7, x7, x12
        mul     x12, x16, x20
        umulh   x15, x16, x20
        adds    x12, x14, x12
        adc     x7, x7, x15
        mul     x14, x17, x19
        umulh   x15, x17, x19
        adds    x12, x12, x14
        adc     x7, x7, x15
        ldp     x14, x15, [sp, #0]
        ldp     x16, x17, [sp, #48]
        ldp     x19, x20, [sp, #16]
        ldp     x21, x22, [sp, #32]
        mul     x23, x14, x17
        umulh   x14, x14, x17
        mul     x17, x15, x16
        umulh   x15, x15, x16
        adds    x16, x23, x17
        adc     x14, x14, x15
        mul     x15, x19, x22
        umulh   x17, x19, x22
        adds    x15, x16, x15
        adc     x14, x14, x17
        mul     x16, x20, x21
        umulh   x17, x20, x21
        adds    x15, x15, x16
        adc     x14, x14, x17
        subs    x15, x15, x12
        sbc     x14, x14, x7
        ldp     x16, x17, [sp, #352]
        ldp     x19, x20, [sp, #432]
        ldp     x21, x22, [sp, #368]
        ldp     x23, x24, [sp, #416]
        mul     x25, x16, x20
        umulh   x16, x16, x20
        adds    x12, x12, x25
        adc     x7, x7, x16
        mul     x16, x17, x19
        umulh   x17, x17, x19
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x21, x24
        umulh   x17, x21, x24
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x22, x23
        umulh   x17, x22, x23
        adds    x12, x12, x16
        adc     x7, x7, x17
        adds    x5, x12, x5
        adc     x7, x7, xzr
        and     x12, x5, #0xffffffffffffff
        extr    x5, x7, x5, #56
        stp     x13, x12, [sp, #464]
        adds    x4, x15, x4
        adc     x7, x14, xzr
        and     x12, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        stp     x10, x12, [sp, #496]
        add     x5, x6, x5
        add     x5, x5, x4
        add     x4, x8, x4
        and     x6, x5, #0xffffffffffffff
        lsr     x5, x5, #56
        add     x5, x9, x5
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x11, x4
        stp     x7, x4, [sp, #448]
        stp     x6, x5, [sp, #480]
        mov     x4, #0x1fffffffffffffe
        mov     x5, #0x1fffffffffffffc
        ldp     x6, x7, [x0, #128]
        ldp     x8, x9, [sp, #256]
        add     x10, x6, x4
        sub     x10, x10, x8
        add     x6, x6, x8
        add     x8, x7, x4
        sub     x8, x8, x9
        add     x7, x7, x9
        stp     x10, x8, [sp, #320]
        stp     x6, x7, [sp, #384]
        ldp     x6, x7, [x0, #144]
        ldp     x8, x9, [sp, #272]
        add     x10, x6, x4
        sub     x10, x10, x8
        add     x6, x6, x8
        add     x8, x7, x4
        sub     x8, x8, x9
        add     x7, x7, x9
        stp     x10, x8, [sp, #336]
        stp     x6, x7, [sp, #400]
        ldp     x6, x7, [x0, #160]
        ldp     x8, x9, [sp, #288]
        add     x10, x6, x5
        sub     x10, x10, x8
        add     x6, x6, x8
        add     x8, x7, x4
        sub     x8, x8, x9
        add     x7, x7, x9
        stp     x10, x8, [sp, #352]
        stp     x6, x7, [sp, #416]
        ldp     x6, x7, [x0, #176]
        ldp     x8, x9, [sp, #304]
        add     x10, x6, x4
        sub     x10, x10, x8
        add     x6, x6, x8
        add     x8, x7, x4
        sub     x8, x8, x9
        add     x7, x7, x9
        stp     x10, x8, [sp, #368]
        stp     x6, x7, [sp, #432]
        ldp     x6, x7, [sp, #192]
        ldp     x8, x9, [sp, #128]
        add     x6, x6, x4
        sub     x6, x6, x8
        add     x7, x7, x4
        sub     x7, x7, x9
        stp     x6, x7, [x0, #448]
        ldp     x6, x7, [sp, #208]
        ldp     x8, x9, [sp, #144]
        add     x6, x6, x4
        sub     x6, x6, x8
        add     x7, x7, x4
        sub     x7, x7, x9
        stp     x6, x7, [x0, #464]
        ldp     x6, x7, [sp, #224]
        ldp     x8, x9, [sp, #160]
        add     x5, x6, x5
        sub     x5, x5, x8
        add     x6, x7, x4
        sub     x6, x6, x9
        stp     x5, x6, [x0, #480]
        ldp     x5, x6, [sp, #240]
        ldp     x7, x8, [sp, #176]
        add     x5, x5, x4
        sub     x5, x5, x7
        add     x4, x6, x4
        sub     x4, x4, x8
        stp     x5, x4, [x0, #496]
        movz    x4, #0xfffd, lsl #0
        movk    x4, #0xffff, lsl #16
        movk    x4, #0xffff, lsl #32
        movk    x4, #0x2ff, lsl #48
        movz    x5, #0xfffa, lsl #0
        movk    x5, #0xffff, lsl #16
        movk    x5, #0xffff, lsl #32
        movk    x5, #0x2ff, lsl #48
        ldp     x6, x7, [sp, #448]
        ldp     x8, x9, [sp, #128]
        ldp     x10, x11, [sp, #192]
        add     x6, x6, x4
        sub     x6, x6, x8
        sub     x6, x6, x10
        and     x8, x6, #0xffffffffffffff
        lsr     x6, x6, #56
        add     x7, x7, x4
        sub     x7, x7, x9
        sub     x7, x7, x11
        add     x6, x7, x6
        and     x7, x6, #0xffffffffffffff
        lsr     x6, x6, #56
        ldp     x9, x10, [sp, #464]
        ldp     x11, x12, [sp, #144]
        ldp     x13, x14, [sp, #208]
        add     x9, x9, x4
        sub     x9, x9, x11
        sub     x9, x9, x13
        add     x6, x9, x6
        and     x9, x6, #0xffffffffffffff
        lsr     x6, x6, #56
        add     x10, x10, x4
        sub     x10, x10, x12
        sub     x10, x10, x14
        add     x6, x10, x6
        and     x10, x6, #0xffffffffffffff
        lsr     x6, x6, #56
        stp     x9, x10, [x0, #400]
        ldp     x9, x10, [sp, #480]
        ldp     x11, x12, [sp, #160]
        ldp     x13, x14, [sp, #224]
        add     x5, x9, x5
        sub     x5, x5, x11
        sub     x5, x5, x13
        add     x5, x5, x6
        and     x6, x5, #0xffffffffffffff
        lsr     x5, x5, #56
        add     x9, x10, x4
        sub     x9, x9, x12
        sub     x9, x9, x14
        add     x5, x9, x5
        and     x9, x5, #0xffffffffffffff
        lsr     x5, x5, #56
        ldp     x10, x11, [sp, #496]
        ldp     x12, x13, [sp, #176]
        ldp     x14, x15, [sp, #240]
        add     x10, x10, x4
        sub     x10, x10, x12
        sub     x10, x10, x14
        add     x5, x10, x5
        and     x10, x5, #0xffffffffffffff
        lsr     x5, x5, #56
        add     x4, x11, x4
        sub     x4, x4, x13
        sub     x4, x4, x15
        add     x4, x4, x5
        and     x5, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        stp     x10, x5, [x0, #432]
        add     x5, x8, x4
        stp     x5, x7, [x0, #384]
        add     x4, x6, x4
        stp     x4, x9, [x0, #416]
        ldp     x4, x5, [x0, #384]
        ldp     x6, x7, [x0, #400]
        ldp     x8, x9, [x0, #416]
        ldp     x10, x11, [x0, #432]
        ldp     x12, x13, [sp, #320]
        ldp     x14, x15, [sp, #336]
        ldp     x16, x17, [sp, #352]
        ldp     x19, x20, [sp, #368]
        add     x21, x4, x8
        add     x22, x5, x9
        add     x23, x6, x10
        add     x24, x7, x11
        add     x25, x12, x16
        add     x26, x13, x17
        add     x27, x14, x19
        add     x28, x15, x20
        stp     x21, x22, [sp, #0]
        stp     x23, x24, [sp, #16]
        stp     x25, x26, [sp, #32]
        stp     x27, x28, [sp, #48]
        mul     x29, x4, x12
        umulh   x4, x4, x12
        mul     x12, x5, x15
        umulh   x5, x5, x15
        subs    x12, x29, x12
        sbc     x5, x4, x5
        mul     x15, x6, x14
        umulh   x6, x6, x14
        subs    x12, x12, x15
        sbc     x5, x5, x6
        mul     x6, x7, x13
        umulh   x7, x7, x13
        subs    x6, x12, x6
        sbc     x5, x5, x7
        mul     x7, x22, x28
        umulh   x12, x22, x28
        mul     x13, x23, x27
        umulh   x14, x23, x27
        adds    x7, x7, x13
        adc     x12, x12, x14
        mul     x13, x24, x26
        umulh   x14, x24, x26
        adds    x7, x7, x13
        adc     x12, x12, x14
        adds    x6, x6, x7
        adc     x5, x5, x12
        subs    x7, x7, x29
        sbc     x4, x12, x4
        mul     x12, x21, x25
        umulh   x13, x21, x25
        adds    x7, x7, x12
        adc     x4, x4, x13
        mul     x12, x8, x16
        umulh   x8, x8, x16
        adds    x6, x6, x12
        adc     x5, x5, x8
        mul     x8, x9, x20
        umulh   x9, x9, x20
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x10, x19
        umulh   x9, x10, x19
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x11, x17
        umulh   x9, x11, x17
        adds    x7, x7, x8
        adc     x4, x4, x9
        and     x8, x6, #0xffffffffffffff
        extr    x5, x5, x6, #56
        and     x6, x7, #0xffffffffffffff
        extr    x4, x4, x7, #56
        ldp     x7, x9, [x0, #384]
        ldp     x10, x11, [sp, #320]
        mul     x12, x7, x11
        umulh   x7, x7, x11
        mul     x11, x9, x10
        umulh   x9, x9, x10
        adds    x10, x12, x11
        adc     x7, x7, x9
        ldp     x9, x11, [x0, #400]
        ldp     x12, x13, [sp, #336]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        subs    x13, x10, x14
        sbc     x9, x7, x9
        mul     x14, x11, x12
        umulh   x11, x11, x12
        subs    x12, x13, x14
        sbc     x9, x9, x11
        ldp     x11, x13, [sp, #16]
        ldp     x14, x15, [sp, #48]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x16, x15
        adc     x11, x11, x13
        adds    x12, x12, x14
        adc     x9, x9, x11
        subs    x10, x14, x10
        sbc     x7, x11, x7
        ldp     x11, x13, [sp, #0]
        ldp     x14, x15, [sp, #32]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x10, x10, x16
        adc     x7, x7, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x11
        adc     x7, x7, x13
        ldp     x11, x13, [x0, #416]
        ldp     x14, x15, [sp, #352]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x12, x12, x16
        adc     x9, x9, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x11, x12, x11
        adc     x9, x9, x13
        ldp     x12, x13, [x0, #432]
        ldp     x14, x15, [sp, #368]
        mul     x16, x12, x15
        umulh   x12, x12, x15
        adds    x10, x10, x16
        adc     x7, x7, x12
        mul     x12, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x12
        adc     x7, x7, x13
        adds    x5, x11, x5
        adc     x9, x9, xzr
        and     x11, x5, #0xffffffffffffff
        extr    x5, x9, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x9, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x10, [x0, #384]
        ldp     x12, x13, [sp, #336]
        ldp     x14, x15, [sp, #320]
        ldp     x16, x17, [x0, #400]
        mul     x19, x7, x12
        umulh   x7, x7, x12
        mul     x12, x10, x15
        umulh   x10, x10, x15
        adds    x12, x19, x12
        adc     x7, x7, x10
        mul     x10, x16, x14
        umulh   x14, x16, x14
        adds    x10, x12, x10
        adc     x7, x7, x14
        mul     x12, x17, x13
        umulh   x13, x17, x13
        subs    x12, x10, x12
        sbc     x13, x7, x13
        ldp     x14, x15, [sp, #16]
        ldp     x16, x17, [sp, #48]
        mul     x19, x15, x17
        umulh   x15, x15, x17
        adds    x12, x12, x19
        adc     x13, x13, x15
        subs    x10, x19, x10
        sbc     x7, x15, x7
        ldp     x15, x17, [sp, #0]
        ldp     x19, x20, [sp, #32]
        mul     x21, x15, x16
        umulh   x15, x15, x16
        adds    x10, x10, x21
        adc     x7, x7, x15
        mul     x15, x17, x20
        umulh   x16, x17, x20
        adds    x10, x10, x15
        adc     x7, x7, x16
        mul     x15, x14, x19
        umulh   x14, x14, x19
        adds    x10, x10, x15
        adc     x7, x7, x14
        ldp     x14, x15, [x0, #416]
        ldp     x16, x17, [sp, #368]
        ldp     x19, x20, [sp, #352]
        ldp     x21, x22, [x0, #432]
        mul     x23, x14, x16
        umulh   x14, x14, x16
        adds    x12, x12, x23
        adc     x13, x13, x14
        mul     x14, x15, x20
        umulh   x15, x15, x20
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x21, x19
        umulh   x15, x21, x19
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x22, x17
        umulh   x15, x22, x17
        adds    x10, x10, x14
        adc     x7, x7, x15
        adds    x5, x12, x5
        adc     x12, x13, xzr
        and     x13, x5, #0xffffffffffffff
        extr    x5, x12, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x10, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x12, [x0, #384]
        ldp     x14, x15, [sp, #336]
        ldp     x16, x17, [x0, #400]
        ldp     x19, x20, [sp, #320]
        mul     x21, x7, x15
        umulh   x7, x7, x15
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x14, x21, x15
        adc     x7, x7, x12
        mul     x12, x16, x20
        umulh   x15, x16, x20
        adds    x12, x14, x12
        adc     x7, x7, x15
        mul     x14, x17, x19
        umulh   x15, x17, x19
        adds    x12, x12, x14
        adc     x7, x7, x15
        ldp     x14, x15, [sp, #0]
        ldp     x16, x17, [sp, #48]
        ldp     x19, x20, [sp, #16]
        ldp     x21, x22, [sp, #32]
        mul     x23, x14, x17
        umulh   x14, x14, x17
        mul     x17, x15, x16
        umulh   x15, x15, x16
        adds    x16, x23, x17
        adc     x14, x14, x15
        mul     x15, x19, x22
        umulh   x17, x19, x22
        adds    x15, x16, x15
        adc     x14, x14, x17
        mul     x16, x20, x21
        umulh   x17, x20, x21
        adds    x15, x15, x16
        adc     x14, x14, x17
        subs    x15, x15, x12
        sbc     x14, x14, x7
        ldp     x16, x17, [x0, #416]
        ldp     x19, x20, [sp, #368]
        ldp     x21, x22, [x0, #432]
        ldp     x23, x24, [sp, #352]
        mul     x25, x16, x20
        umulh   x16, x16, x20
        adds    x12, x12, x25
        adc     x7, x7, x16
        mul     x16, x17, x19
        umulh   x17, x17, x19
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x21, x24
        umulh   x17, x21, x24
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x22, x23
        umulh   x17, x22, x23
        adds    x12, x12, x16
        adc     x7, x7, x17
        adds    x5, x12, x5
        adc     x7, x7, xzr
        and     x12, x5, #0xffffffffffffff
        extr    x5, x7, x5, #56
        stp     x13, x12, [x0, #16]
        adds    x4, x15, x4
        adc     x7, x14, xzr
        and     x12, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        stp     x10, x12, [x0, #48]
        add     x5, x6, x5
        add     x5, x5, x4
        add     x4, x8, x4
        and     x6, x5, #0xffffffffffffff
        lsr     x5, x5, #56
        add     x5, x9, x5
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x11, x4
        stp     x7, x4, [x0]
        stp     x6, x5, [x0, #32]
        ldp     x4, x5, [sp, #384]
        ldp     x6, x7, [sp, #400]
        ldp     x8, x9, [sp, #416]
        ldp     x10, x11, [sp, #432]
        ldp     x12, x13, [x0, #448]
        ldp     x14, x15, [x0, #464]
        ldp     x16, x17, [x0, #480]
        ldp     x19, x20, [x0, #496]
        add     x21, x4, x8
        add     x22, x5, x9
        add     x23, x6, x10
        add     x24, x7, x11
        add     x25, x12, x16
        add     x26, x13, x17
        add     x27, x14, x19
        add     x28, x15, x20
        stp     x21, x22, [sp, #0]
        stp     x23, x24, [sp, #16]
        stp     x25, x26, [sp, #32]
        stp     x27, x28, [sp, #48]
        mul     x29, x4, x12
        umulh   x4, x4, x12
        mul     x12, x5, x15
        umulh   x5, x5, x15
        subs    x12, x29, x12
        sbc     x5, x4, x5
        mul     x15, x6, x14
        umulh   x6, x6, x14
        subs    x12, x12, x15
        sbc     x5, x5, x6
        mul     x6, x7, x13
        umulh   x7, x7, x13
        subs    x6, x12, x6
        sbc     x5, x5, x7
        mul     x7, x22, x28
        umulh   x12, x22, x28
        mul     x13, x23, x27
        umulh   x14, x23, x27
        adds    x7, x7, x13
        adc     x12, x12, x14
        mul     x13, x24, x26
        umulh   x14, x24, x26
        adds    x7, x7, x13
        adc     x12, x12, x14
        adds    x6, x6, x7
        adc     x5, x5, x12
        subs    x7, x7, x29
        sbc     x4, x12, x4
        mul     x12, x21, x25
        umulh   x13, x21, x25
        adds    x7, x7, x12
        adc     x4, x4, x13
        mul     x12, x8, x16
        umulh   x8, x8, x16
        adds    x6, x6, x12
        adc     x5, x5, x8
        mul     x8, x9, x20
        umulh   x9, x9, x20
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x10, x19
        umulh   x9, x10, x19
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x11, x17
        umulh   x9, x11, x17
        adds    x7, x7, x8
        adc     x4, x4, x9
        and     x8, x6, #0xffffffffffffff
        extr    x5, x5, x6, #56
        and     x6, x7, #0xffffffffffffff
        extr    x4, x4, x7, #56
        ldp     x7, x9, [sp, #384]
        ldp     x10, x11, [x0, #448]
        mul     x12, x7, x11
        umulh   x7, x7, x11
        mul     x11, x9, x10
        umulh   x9, x9, x10
        adds    x10, x12, x11
        adc     x7, x7, x9
        ldp     x9, x11, [sp, #400]
        ldp     x12, x13, [x0, #464]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        subs    x13, x10, x14
        sbc     x9, x7, x9
        mul     x14, x11, x12
        umulh   x11, x11, x12
        subs    x12, x13, x14
        sbc     x9, x9, x11
        ldp     x11, x13, [sp, #16]
        ldp     x14, x15, [sp, #48]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x16, x15
        adc     x11, x11, x13
        adds    x12, x12, x14
        adc     x9, x9, x11
        subs    x10, x14, x10
        sbc     x7, x11, x7
        ldp     x11, x13, [sp, #0]
        ldp     x14, x15, [sp, #32]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x10, x10, x16
        adc     x7, x7, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x11
        adc     x7, x7, x13
        ldp     x11, x13, [sp, #416]
        ldp     x14, x15, [x0, #480]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x12, x12, x16
        adc     x9, x9, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x11, x12, x11
        adc     x9, x9, x13
        ldp     x12, x13, [sp, #432]
        ldp     x14, x15, [x0, #496]
        mul     x16, x12, x15
        umulh   x12, x12, x15
        adds    x10, x10, x16
        adc     x7, x7, x12
        mul     x12, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x12
        adc     x7, x7, x13
        adds    x5, x11, x5
        adc     x9, x9, xzr
        and     x11, x5, #0xffffffffffffff
        extr    x5, x9, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x9, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x10, [sp, #384]
        ldp     x12, x13, [x0, #464]
        ldp     x14, x15, [x0, #448]
        ldp     x16, x17, [sp, #400]
        mul     x19, x7, x12
        umulh   x7, x7, x12
        mul     x12, x10, x15
        umulh   x10, x10, x15
        adds    x12, x19, x12
        adc     x7, x7, x10
        mul     x10, x16, x14
        umulh   x14, x16, x14
        adds    x10, x12, x10
        adc     x7, x7, x14
        mul     x12, x17, x13
        umulh   x13, x17, x13
        subs    x12, x10, x12
        sbc     x13, x7, x13
        ldp     x14, x15, [sp, #16]
        ldp     x16, x17, [sp, #48]
        mul     x19, x15, x17
        umulh   x15, x15, x17
        adds    x12, x12, x19
        adc     x13, x13, x15
        subs    x10, x19, x10
        sbc     x7, x15, x7
        ldp     x15, x17, [sp, #0]
        ldp     x19, x20, [sp, #32]
        mul     x21, x15, x16
        umulh   x15, x15, x16
        adds    x10, x10, x21
        adc     x7, x7, x15
        mul     x15, x17, x20
        umulh   x16, x17, x20
        adds    x10, x10, x15
        adc     x7, x7, x16
        mul     x15, x14, x19
        umulh   x14, x14, x19
        adds    x10, x10, x15
        adc     x7, x7, x14
        ldp     x14, x15, [sp, #416]
        ldp     x16, x17, [x0, #496]
        ldp     x19, x20, [x0, #480]
        ldp     x21, x22, [sp, #432]
        mul     x23, x14, x16
        umulh   x14, x14, x16
        adds    x12, x12, x23
        adc     x13, x13, x14
        mul     x14, x15, x20
        umulh   x15, x15, x20
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x21, x19
        umulh   x15, x21, x19
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x22, x17
        umulh   x15, x22, x17
        adds    x10, x10, x14
        adc     x7, x7, x15
        adds    x5, x12, x5
        adc     x12, x13, xzr
        and     x13, x5, #0xffffffffffffff
        extr    x5, x12, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x10, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x12, [sp, #384]
        ldp     x14, x15, [x0, #464]
        ldp     x16, x17, [sp, #400]
        ldp     x19, x20, [x0, #448]
        mul     x21, x7, x15
        umulh   x7, x7, x15
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x14, x21, x15
        adc     x7, x7, x12
        mul     x12, x16, x20
        umulh   x15, x16, x20
        adds    x12, x14, x12
        adc     x7, x7, x15
        mul     x14, x17, x19
        umulh   x15, x17, x19
        adds    x12, x12, x14
        adc     x7, x7, x15
        ldp     x14, x15, [sp, #0]
        ldp     x16, x17, [sp, #48]
        ldp     x19, x20, [sp, #16]
        ldp     x21, x22, [sp, #32]
        mul     x23, x14, x17
        umulh   x14, x14, x17
        mul     x17, x15, x16
        umulh   x15, x15, x16
        adds    x16, x23, x17
        adc     x14, x14, x15
        mul     x15, x19, x22
        umulh   x17, x19, x22
        adds    x15, x16, x15
        adc     x14, x14, x17
        mul     x16, x20, x21
        umulh   x17, x20, x21
        adds    x15, x15, x16
        adc     x14, x14, x17
        subs    x15, x15, x12
        sbc     x14, x14, x7
        ldp     x16, x17, [sp, #416]
        ldp     x19, x20, [x0, #496]
        ldp     x21, x22, [sp, #432]
        ldp     x23, x24, [x0, #480]
        mul     x25, x16, x20
        umulh   x16, x16, x20
        adds    x12, x12, x25
        adc     x7, x7, x16
        mul     x16, x17, x19
        umulh   x17, x17, x19
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x21, x24
        umulh   x17, x21, x24
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x22, x23
        umulh   x17, x22, x23
        adds    x12, x12, x16
        adc     x7, x7, x17
        adds    x5, x12, x5
        adc     x7, x7, xzr
        and     x12, x5, #0xffffffffffffff
        extr    x5, x7, x5, #56
        stp     x13, x12, [x0, #80]
        adds    x4, x15, x4
        adc     x7, x14, xzr
        and     x12, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        stp     x10, x12, [x0, #112]
        add     x5, x6, x5
        add     x5, x5, x4
        add     x4, x8, x4
        and     x6, x5, #0xffffffffffffff
        lsr     x5, x5, #56
        add     x5, x9, x5
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x11, x4
        stp     x7, x4, [x0, #64]
        stp     x6, x5, [x0, #96]
        ldp     x4, x5, [sp, #320]
        ldp     x6, x7, [sp, #336]
        ldp     x8, x9, [sp, #352]
        ldp     x10, x11, [sp, #368]
        ldp     x12, x13, [sp, #384]
        ldp     x14, x15, [sp, #400]
        ldp     x16, x17, [sp, #416]
        ldp     x19, x20, [sp, #432]
        add     x21, x4, x8
        add     x22, x5, x9
        add     x23, x6, x10
        add     x24, x7, x11
        add     x25, x12, x16
        add     x26, x13, x17
        add     x27, x14, x19
        add     x28, x15, x20
        stp     x21, x22, [sp, #0]
        stp     x23, x24, [sp, #16]
        stp     x25, x26, [sp, #32]
        stp     x27, x28, [sp, #48]
        mul     x29, x4, x12
        umulh   x4, x4, x12
        mul     x12, x5, x15
        umulh   x5, x5, x15
        subs    x12, x29, x12
        sbc     x5, x4, x5
        mul     x15, x6, x14
        umulh   x6, x6, x14
        subs    x12, x12, x15
        sbc     x5, x5, x6
        mul     x6, x7, x13
        umulh   x7, x7, x13
        subs    x6, x12, x6
        sbc     x5, x5, x7
        mul     x7, x22, x28
        umulh   x12, x22, x28
        mul     x13, x23, x27
        umulh   x14, x23, x27
        adds    x7, x7, x13
        adc     x12, x12, x14
        mul     x13, x24, x26
        umulh   x14, x24, x26
        adds    x7, x7, x13
        adc     x12, x12, x14
        adds    x6, x6, x7
        adc     x5, x5, x12
        subs    x7, x7, x29
        sbc     x4, x12, x4
        mul     x12, x21, x25
        umulh   x13, x21, x25
        adds    x7, x7, x12
        adc     x4, x4, x13
        mul     x12, x8, x16
        umulh   x8, x8, x16
        adds    x6, x6, x12
        adc     x5, x5, x8
        mul     x8, x9, x20
        umulh   x9, x9, x20
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x10, x19
        umulh   x9, x10, x19
        adds    x7, x7, x8
        adc     x4, x4, x9
        mul     x8, x11, x17
        umulh   x9, x11, x17
        adds    x7, x7, x8
        adc     x4, x4, x9
        and     x8, x6, #0xffffffffffffff
        extr    x5, x5, x6, #56
        and     x6, x7, #0xffffffffffffff
        extr    x4, x4, x7, #56
        ldp     x7, x9, [sp, #320]
        ldp     x10, x11, [sp, #384]
        mul     x12, x7, x11
        umulh   x7, x7, x11
        mul     x11, x9, x10
        umulh   x9, x9, x10
        adds    x10, x12, x11
        adc     x7, x7, x9
        ldp     x9, x11, [sp, #336]
        ldp     x12, x13, [sp, #400]
        mul     x14, x9, x13
        umulh   x9, x9, x13
        subs    x13, x10, x14
        sbc     x9, x7, x9
        mul     x14, x11, x12
        umulh   x11, x11, x12
        subs    x12, x13, x14
        sbc     x9, x9, x11
        ldp     x11, x13, [sp, #16]
        ldp     x14, x15, [sp, #48]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        mul     x15, x13, x14
        umulh   x13, x13, x14
        adds    x14, x16, x15
        adc     x11, x11, x13
        adds    x12, x12, x14
        adc     x9, x9, x11
        subs    x10, x14, x10
        sbc     x7, x11, x7
        ldp     x11, x13, [sp, #0]
        ldp     x14, x15, [sp, #32]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x10, x10, x16
        adc     x7, x7, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x11
        adc     x7, x7, x13
        ldp     x11, x13, [sp, #352]
        ldp     x14, x15, [sp, #416]
        mul     x16, x11, x15
        umulh   x11, x11, x15
        adds    x12, x12, x16
        adc     x9, x9, x11
        mul     x11, x13, x14
        umulh   x13, x13, x14
        adds    x11, x12, x11
        adc     x9, x9, x13
        ldp     x12, x13, [sp, #368]
        ldp     x14, x15, [sp, #432]
        mul     x16, x12, x15
        umulh   x12, x12, x15
        adds    x10, x10, x16
        adc     x7, x7, x12
        mul     x12, x13, x14
        umulh   x13, x13, x14
        adds    x10, x10, x12
        adc     x7, x7, x13
        adds    x5, x11, x5
        adc     x9, x9, xzr
        and     x11, x5, #0xffffffffffffff
        extr    x5, x9, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x9, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x10, [sp, #320]
        ldp     x12, x13, [sp, #400]
        ldp     x14, x15, [sp, #384]
        ldp     x16, x17, [sp, #336]
        mul     x19, x7, x12
        umulh   x7, x7, x12
        mul     x12, x10, x15
        umulh   x10, x10, x15
        adds    x12, x19, x12
        adc     x7, x7, x10
        mul     x10, x16, x14
        umulh   x14, x16, x14
        adds    x10, x12, x10
        adc     x7, x7, x14
        mul     x12, x17, x13
        umulh   x13, x17, x13
        subs    x12, x10, x12
        sbc     x13, x7, x13
        ldp     x14, x15, [sp, #16]
        ldp     x16, x17, [sp, #48]
        mul     x19, x15, x17
        umulh   x15, x15, x17
        adds    x12, x12, x19
        adc     x13, x13, x15
        subs    x10, x19, x10
        sbc     x7, x15, x7
        ldp     x15, x17, [sp, #0]
        ldp     x19, x20, [sp, #32]
        mul     x21, x15, x16
        umulh   x15, x15, x16
        adds    x10, x10, x21
        adc     x7, x7, x15
        mul     x15, x17, x20
        umulh   x16, x17, x20
        adds    x10, x10, x15
        adc     x7, x7, x16
        mul     x15, x14, x19
        umulh   x14, x14, x19
        adds    x10, x10, x15
        adc     x7, x7, x14
        ldp     x14, x15, [sp, #352]
        ldp     x16, x17, [sp, #432]
        ldp     x19, x20, [sp, #416]
        ldp     x21, x22, [sp, #368]
        mul     x23, x14, x16
        umulh   x14, x14, x16
        adds    x12, x12, x23
        adc     x13, x13, x14
        mul     x14, x15, x20
        umulh   x15, x15, x20
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x21, x19
        umulh   x15, x21, x19
        adds    x12, x12, x14
        adc     x13, x13, x15
        mul     x14, x22, x17
        umulh   x15, x22, x17
        adds    x10, x10, x14
        adc     x7, x7, x15
        adds    x5, x12, x5
        adc     x12, x13, xzr
        and     x13, x5, #0xffffffffffffff
        extr    x5, x12, x5, #56
        adds    x4, x10, x4
        adc     x7, x7, xzr
        and     x10, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        ldp     x7, x12, [sp, #320]
        ldp     x14, x15, [sp, #400]
        ldp     x16, x17, [sp, #336]
        ldp     x19, x20, [sp, #384]
        mul     x21, x7, x15
        umulh   x7, x7, x15
        mul     x15, x12, x14
        umulh   x12, x12, x14
        adds    x14, x21, x15
        adc     x7, x7, x12
        mul     x12, x16, x20
        umulh   x15, x16, x20
        adds    x12, x14, x12
        adc     x7, x7, x15
        mul     x14, x17, x19
        umulh   x15, x17, x19
        adds    x12, x12, x14
        adc     x7, x7, x15
        ldp     x14, x15, [sp, #0]
        ldp     x16, x17, [sp, #48]
        ldp     x19, x20, [sp, #16]
        ldp     x21, x22, [sp, #32]
        mul     x23, x14, x17
        umulh   x14, x14, x17
        mul     x17, x15, x16
        umulh   x15, x15, x16
        adds    x16, x23, x17
        adc     x14, x14, x15
        mul     x15, x19, x22
        umulh   x17, x19, x22
        adds    x15, x16, x15
        adc     x14, x14, x17
        mul     x16, x20, x21
        umulh   x17, x20, x21
        adds    x15, x15, x16
        adc     x14, x14, x17
        subs    x15, x15, x12
        sbc     x14, x14, x7
        ldp     x16, x17, [sp, #352]
        ldp     x19, x20, [sp, #432]
        ldp     x21, x22, [sp, #368]
        ldp     x23, x24, [sp, #416]
        mul     x25, x16, x20
        umulh   x16, x16, x20
        adds    x12, x12, x25
        adc     x7, x7, x16
        mul     x16, x17, x19
        umulh   x17, x17, x19
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x21, x24
        umulh   x17, x21, x24
        adds    x12, x12, x16
        adc     x7, x7, x17
        mul     x16, x22, x23
        umulh   x17, x22, x23
        adds    x12, x12, x16
        adc     x7, x7, x17
        adds    x5, x12, x5
        adc     x7, x7, xzr
        and     x12, x5, #0xffffffffffffff
        extr    x5, x7, x5, #56
        stp     x13, x12, [x0, #144]
        adds    x4, x15, x4
        adc     x7, x14, xzr
        and     x12, x4, #0xffffffffffffff
        extr    x4, x7, x4, #56
        stp     x10, x12, [x0, #176]
        add     x5, x6, x5
        add     x5, x5, x4
        add     x4, x8, x4
        and     x6, x5, #0xffffffffffffff
        lsr     x5, x5, #56
        add     x5, x9, x5
        and     x7, x4, #0xffffffffffffff
        lsr     x4, x4, #56
        add     x4, x11, x4
        stp     x7, x4, [x0, #128]
        stp     x6, x5, [x0, #160]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_madd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_selp)

Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_selp:
        CFI_START
        mov     x4, #0x1fffffffffffffe
        mov     x5, #0x1fffffffffffffc
        cmp     x2, xzr
        ldp     x2, x6, [x1]
        sub     x7, x4, x2
        csel    x2, x7, x2, ne
        sub     x7, x4, x6
        csel    x6, x7, x6, ne
        stp     x2, x6, [x0, #256]
        ldp     x2, x6, [x1, #16]
        sub     x7, x4, x2
        csel    x2, x7, x2, ne
        sub     x7, x4, x6
        csel    x6, x7, x6, ne
        stp     x2, x6, [x0, #272]
        ldp     x2, x6, [x1, #32]
        sub     x7, x5, x2
        csel    x2, x7, x2, ne
        sub     x7, x4, x6
        csel    x6, x7, x6, ne
        stp     x2, x6, [x0, #288]
        ldp     x2, x6, [x1, #48]
        sub     x7, x4, x2
        csel    x2, x7, x2, ne
        sub     x7, x4, x6
        csel    x6, x7, x6, ne
        stp     x2, x6, [x0, #304]
        ldp     x2, x6, [x1, #64]
        stp     x2, x6, [x0, #320]
        ldp     x2, x6, [x1, #80]
        stp     x2, x6, [x0, #336]
        ldp     x2, x6, [x1, #96]
        stp     x2, x6, [x0, #352]
        ldp     x2, x6, [x1, #112]
        stp     x2, x6, [x0, #368]
        ldp     x2, x6, [x1, #128]
        sub     x7, x4, x2
        csel    x2, x7, x2, ne
        sub     x7, x4, x6
        csel    x6, x7, x6, ne
        stp     x2, x6, [x0, #384]
        ldp     x2, x6, [x1, #144]
        sub     x7, x4, x2
        csel    x2, x7, x2, ne
        sub     x7, x4, x6
        csel    x6, x7, x6, ne
        stp     x2, x6, [x0, #400]
        ldp     x2, x6, [x1, #160]
        sub     x5, x5, x2
        csel    x2, x5, x2, ne
        sub     x5, x4, x6
        csel    x5, x5, x6, ne
        stp     x2, x5, [x0, #416]
        ldp     x2, x5, [x1, #176]
        sub     x6, x4, x2
        csel    x2, x6, x2, ne
        sub     x4, x4, x5
        csel    x4, x4, x5, ne
        stp     x2, x4, [x0, #432]
        ldp     x2, x4, [x1, #192]
        stp     x2, x4, [x0, #448]
        ldp     x2, x4, [x1, #208]
        stp     x2, x4, [x0, #464]
        ldp     x2, x4, [x1, #224]
        stp     x2, x4, [x0, #480]
        ldp     x1, x2, [x1, #240]
        stp     x1, x2, [x0, #496]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_selp)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_selb)

Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_selb:
        CFI_START
        mov     x4, #0x1fffffffffffffe
        mov     x5, #0x1fffffffffffffc
        cmp     x2, xzr
        ldp     x2, x6, [x1]
        sub     x7, x4, x2
        csel    x2, x7, x2, ne
        sub     x7, x4, x6
        csel    x6, x7, x6, ne
        stp     x2, x6, [x0, #256]
        ldp     x2, x6, [x1, #16]
        sub     x7, x4, x2
        csel    x2, x7, x2, ne
        sub     x7, x4, x6
        csel    x6, x7, x6, ne
        stp     x2, x6, [x0, #272]
        ldp     x2, x6, [x1, #32]
        sub     x7, x5, x2
        csel    x2, x7, x2, ne
        sub     x7, x4, x6
        csel    x6, x7, x6, ne
        stp     x2, x6, [x0, #288]
        ldp     x2, x6, [x1, #48]
        sub     x7, x4, x2
        csel    x2, x7, x2, ne
        sub     x7, x4, x6
        csel    x6, x7, x6, ne
        stp     x2, x6, [x0, #304]
        ldp     x2, x6, [x1, #64]
        stp     x2, x6, [x0, #320]
        ldp     x2, x6, [x1, #80]
        stp     x2, x6, [x0, #336]
        ldp     x2, x6, [x1, #96]
        stp     x2, x6, [x0, #352]
        ldp     x2, x6, [x1, #112]
        stp     x2, x6, [x0, #368]
        ldp     x2, x6, [x1, #128]
        sub     x7, x4, x2
        csel    x2, x7, x2, ne
        sub     x7, x4, x6
        csel    x6, x7, x6, ne
        stp     x2, x6, [x0, #384]
        ldp     x2, x6, [x1, #144]
        sub     x7, x4, x2
        csel    x2, x7, x2, ne
        sub     x7, x4, x6
        csel    x6, x7, x6, ne
        stp     x2, x6, [x0, #400]
        ldp     x2, x6, [x1, #160]
        sub     x5, x5, x2
        csel    x2, x5, x2, ne
        sub     x5, x4, x6
        csel    x5, x5, x6, ne
        stp     x2, x5, [x0, #416]
        ldp     x1, x2, [x1, #176]
        sub     x5, x4, x1
        csel    x1, x5, x1, ne
        sub     x4, x4, x2
        csel    x2, x4, x2, ne
        stp     x1, x2, [x0, #432]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_selb)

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

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_inv_p448)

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

Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_inv_p448:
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
        b       Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_inv_midloop

Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_inv_loop:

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

Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_inv_midloop:

        mov     x1, d
        ldr     x2, [f]
        ldr     x3, [g]
        divstep59()
        mov     d, x1

// Next iteration

        subs    i, i, #1
        bne     Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_inv_loop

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

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_alt_bignum_inv_p448)

#if defined(__ELF__)
.section .rodata
.type S2N_BN_SYMBOL(edwards448_scalarmuldouble_VARIABLE_TIME_alt_table), %object
.size S2N_BN_SYMBOL(edwards448_scalarmuldouble_VARIABLE_TIME_alt_table), 12288
#elif defined(__APPLE__)
.const_data
#endif

        .balign 64
S2N_BN_SYMBOL(edwards448_scalarmuldouble_VARIABLE_TIME_alt_table):
        .quad   0x0026a82bc70cc05e, 0x0080e18b00938e26, 0x00f72ab66511433b, 0x00a3d3a46412ae1a
        .quad   0x000f1767ea6de324, 0x0036da9e14657047, 0x00ed221d15a622bf, 0x004f1970c66bed0d
        .quad   0x0008795bf230fa14, 0x00132c4ed7c8ad98, 0x001ce67c39c4fdbd, 0x0005a0c2d73ad3ff
        .quad   0x00a3984087789c1e, 0x00c7624bea73736c, 0x00248876203756c9, 0x00693f46716eb6bc
        .quad   0x006a7c93790d43b1, 0x0085ee44c273b40e, 0x00961292e5164ae4, 0x00f1ce00e83a6626
        .quad   0x0011129e5cb41037, 0x00f4d1b86e904781, 0x00675b8a5541c3fa, 0x0026afa9e48a9aa1
        .quad   0x0028173286ff2f8f, 0x00b769465da85757, 0x00f7f6271fd6e862, 0x004a3fcfe8daa9cb
        .quad   0x00da82c7e2ba077a, 0x00943332241b8b8c, 0x006455bd64316cb6, 0x000865886b9108af
        .quad   0x0022ac13588ed6fc, 0x009a68fed02dafb8, 0x001bdb6767f0bffa, 0x00ec4e1d58bb3a33
        .quad   0x0056c3b9fce43c82, 0x00a6449a4a8d9523, 0x00f706cbda7ad43a, 0x00e005a8dbd5125c
        .quad   0x00cd3a416e267a3a, 0x00884610e5c7d816, 0x007e3e42f4031129, 0x000d31d305649240
        .quad   0x00acf4198379c2b4, 0x00c41bda309ec353, 0x0010037a60e8dfc2, 0x004f44d997609bbb
        .quad   0x00a99d1092030034, 0x002d8cefc6f950d0, 0x007a920c3c96f07b, 0x00958812808bc0d5
        .quad   0x0062ada756d761e8, 0x000def80cbcf7285, 0x000e2ba7601eedb5, 0x007a9f9335a48dcb
        .quad   0x00b4731472f435eb, 0x005512881f225443, 0x00ee59d2b33c5840, 0x00b698017127d7a4
        .quad   0x00b18fced86551f7, 0x000ade260ca1823a, 0x00d3b9109ce4fd58, 0x00adfd751a2517ed
        .quad   0x006c3e8e1f5bb305, 0x007034f02b36b2e0, 0x002d67133823c705, 0x003ae3e790f84b33
        .quad   0x00e6491f542ca451, 0x004b251a66a8a9db, 0x007aae0cf80dce8e, 0x0067fe268fc13b32
        .quad   0x00df9567ceb5eaf7, 0x00110a6b478ac7d7, 0x002d335014706e0b, 0x000df9c7b0b5a209
        .quad   0x00ba4223d568e684, 0x00d78af2d8c3719b, 0x0077467b9a5291b6, 0x00079748e5c89bef
        .quad   0x00e20d3fadac377f, 0x0034e866972b5c09, 0x00d8687a3c40bbb7, 0x007b3946fd2f84c9
        .quad   0x00d00e40ca78f50e, 0x00b87594417e7179, 0x009c7373bcb23583, 0x007ddeda3c90fd69
        .quad   0x00fae64438edf0d0, 0x0025186aa89f8084, 0x00b4bbc907a54de8, 0x00e1e5f106f60ee2
        .quad   0x00dae6ce2338fdd5, 0x00340f5f4bcf6588, 0x00796abe2815418a, 0x006b8be3ae56f3ca
        .quad   0x003d0def76ab686b, 0x001a467ec49f7c79, 0x003e53f4fc8989ed, 0x00101e344430a0d9
        .quad   0x00a3ae7318ad44ee, 0x00aefa6cdae1d134, 0x00aa8cd7d824ad4d, 0x00ef1650ced584fc
        .quad   0x00a74df674f4754f, 0x00f52cea8ef3fb8b, 0x0047c32d42971140, 0x00391c15da256fbb
        .quad   0x00c165faba605671, 0x00f2518c687993b9, 0x002daf7acbd5a84d, 0x001560b6298f12ae
        .quad   0x00b1f14701b36165, 0x00221c7d6637dd60, 0x0041228a0d3d6770, 0x00e7afa4b2c05d30
        .quad   0x007a3dac09c3da0e, 0x0038174ec8dff1a7, 0x00febc126c03f1fe, 0x0025e7aaa8ab328f
        .quad   0x00ef4da0254dc10a, 0x0063118655940db8, 0x00e20b14982f2948, 0x0067b93775581dba
        .quad   0x00422ee7104f5029, 0x005d440db5122d34, 0x00b1e56d71a4c640, 0x00bf12abbc2408ee
        .quad   0x000cc9f86016af01, 0x0088366abf3d8cab, 0x0085dda13a2efe12, 0x00390df605d00674
        .quad   0x00f18f5806d187f7, 0x0028c900ff0c5d20, 0x00ad308123e01733, 0x0042d35b554bf2fd
        .quad   0x003d0b9089f16d84, 0x0086a8fcd5d6631b, 0x0066d095f43e566d, 0x006a227455a5e307
        .quad   0x005be52de8d4c06d, 0x007fba0112453f9c, 0x00d34b8d0c0726d9, 0x00bf233049e130fc
        .quad   0x00009135f2ffb1f1, 0x00099fc7e8f9c605, 0x00cc67da626bfa5a, 0x00c186d12344552b
        .quad   0x00b5232501b339e1, 0x0070a544fc9708c5, 0x0006baaec1e928e7, 0x000baedd2ef0f50f
        .quad   0x00535d6d8bf479e5, 0x00156e536e4ec3e9, 0x003165741ddb9be2, 0x00988af7159fd736
        .quad   0x0013d8a782e33ddd, 0x0054604214e69002, 0x0034d56e0804a268, 0x00c59b84f0e52a4c
        .quad   0x002589550573fa9f, 0x000ca8f32a4e2d3c, 0x0094668cded1429f, 0x0064da4a881285b4
        .quad   0x00472f79ff2c3830, 0x009ec7af724a1439, 0x00ab3e221cfde20d, 0x005a5aa306a43ff3
        .quad   0x00525d45f24729d9, 0x005768aba8712327, 0x00a25e43b43035db, 0x0015a1ee8927ef21
        .quad   0x00a785d216056112, 0x0045e2fbfd508af9, 0x00b6f721a37ba969, 0x0030d6d8c216d8d3
        .quad   0x003065e0852074c3, 0x00fa40b4a2a0684e, 0x00851325a763f955, 0x00d4ef19c9f25900
        .quad   0x00799c869f665756, 0x007b052223312990, 0x00c986c2b28db802, 0x00f48fb8f28ade0a
        .quad   0x005f3c04dcf5e88e, 0x00914d896e4eb0ea, 0x006a53e17ac9ef1e, 0x00fc9849c2f49da0
        .quad   0x00eafc74b5b564c6, 0x0047422705f183f3, 0x0015c3619c2a76fb, 0x0030ffa3268750bb
        .quad   0x001e461731649b68, 0x00a96e5d65beb9dc, 0x00765ddff481935d, 0x006cf132c9f3bf2a
        .quad   0x009f6c5c97c35658, 0x0099cd1394696e60, 0x0099fa9249c0d5e4, 0x001acd0638845a95
        .quad   0x000b065413636087, 0x00ea20e78ea17b7f, 0x0020afc5f6161967, 0x00fd6c8a2dc81028
        .quad   0x004ef1357e32c8fd, 0x008aa400400e4a88, 0x00d6fcaef48cb82f, 0x007ba7c6db3cd4fa
        .quad   0x0022e32644f7ab67, 0x00d46236a6e7892a, 0x002317a18055d318, 0x002c7e77deb6f9a4
        .quad   0x00670503362f5ad4, 0x00b084e681980175, 0x0060311f518227bc, 0x008301487e64f361
        .quad   0x00f843473d19c7ab, 0x00968e76dc655c4d, 0x0052c87d9c4b9c2f, 0x0065f641ae4aa082
        .quad   0x00491a39733c3603, 0x00a606ffe5810098, 0x0009920e68bf8ad4, 0x00691a0c86db7882
        .quad   0x005205883a4d3ef5, 0x00ee839b7acf2efe, 0x004b78e2ac00ca66, 0x00be3f071f9fcb91
        .quad   0x0061e66c9bf6943a, 0x00e9b4e57061b79d, 0x008d1b01b56c06bd, 0x000dfa315df76ae5
        .quad   0x00859854d74126a2, 0x006ffaac6e5b9176, 0x00cfd26c8d65bf6c, 0x00bda60569230bf3
        .quad   0x001bb15f503565dd, 0x00d3d9b86412da57, 0x00c9d8fcd1768b5a, 0x002b8a6b978e2866
        .quad   0x00803df65f1fd093, 0x001cd6523489b77e, 0x002cd2e15c20e295, 0x00cd490be9b912d1
        .quad   0x00dd9a2ff2e886d2, 0x00a3c836dfe9d72a, 0x00fcad5f2298e0c1, 0x00ed126e24bcf067
        .quad   0x001e339533dc81bc, 0x00bea4d76ece6a08, 0x001d15de3991b252, 0x0074cc5cfe6daf97
        .quad   0x005ad343f0826493, 0x002d38a471064049, 0x00f7f47b9ffcfa4d, 0x00ef14490418066c
        .quad   0x00224ac48e9604d6, 0x00fa9cd56fefd1b1, 0x0005068f5acc111f, 0x001fcfd0f80f5887
        .quad   0x0096253f72e8f81a, 0x00c078e6092bd63a, 0x009a0fde6afbd73c, 0x003287d217218a51
        .quad   0x004e7f86b9bb55ab, 0x00310d7853f496a3, 0x00bd682fc0dec42c, 0x00bde047a411d32a
        .quad   0x00ea639b4c5a5ea2, 0x005052078ba08fa1, 0x00c968b2307729f2, 0x00567b5a623d3e28
        .quad   0x00171e825977fbf7, 0x000319c70be990aa, 0x008f65023e12cd69, 0x001fb9b19f5015e6
        .quad   0x000083f603568a7c, 0x00ba3d30b1f3c5ac, 0x00e7b509d3d7a988, 0x002318b99cd0f6b6
        .quad   0x00bc458864775926, 0x00b8d5aa373c17d1, 0x00642859a3656660, 0x002e39e16f0e09f9
        .quad   0x008be000b69fac69, 0x000d3bdcea0da5c7, 0x00cec468f21b6ac0, 0x00b2323ae35fe3b8
        .quad   0x0054d3b8793ab2cf, 0x00366abead2d8306, 0x0066e8eb6d7a4977, 0x00a61888cae0072e
        .quad   0x009eeeef5dbc3315, 0x0093f09db163e7f5, 0x00ee9095959ade9a, 0x00af7f578ce59be0
        .quad   0x0024bfd8d5ece59e, 0x008aa698b3689523, 0x00a9a65de2de92cf, 0x00ec11dbca6ad300
        .quad   0x00217f3fa09f88ca, 0x00f6c33e3b4d6af7, 0x00cd3bfa21d86d2d, 0x001497f835f13f25
        .quad   0x004d6d5b5d82a175, 0x00a3df933803b017, 0x006a7ea028b677bc, 0x00b85b73558f1039
        .quad   0x005018b68653933e, 0x00513d8bfd43533f, 0x00e7ef245f92f57c, 0x0042a88d0089c768
        .quad   0x00a579568cd03d1d, 0x00d717cdae158af6, 0x0059eda97389a19f, 0x00b32c370099e99c
        .quad   0x00a2dba91dabb591, 0x006d697d577c2c97, 0x005423fc2d43fa6d, 0x0056ea8a50b382bf
        .quad   0x004a987bad80c11a, 0x00e4cde217d590a5, 0x003dd8860f97e559, 0x00ff45e2543b593c
        .quad   0x0000eb4535343cb5, 0x0006b9b997bbfbdd, 0x004da36b716aea24, 0x00247651757a624e
        .quad   0x006041be82e08b08, 0x00e615965b274181, 0x009030c446c78f1a, 0x0067e3ae5166db35
        .quad   0x00ac4f1732ab7922, 0x00638b00f37f1b00, 0x007d743f9391411d, 0x0032301a15159b6f
        .quad   0x0032207d03474e0d, 0x003ffbf04b41cc73, 0x005c4dc45319eb39, 0x00fee29be758b463
        .quad   0x00cc8a381c30c7a7, 0x00147f4e49fe0e53, 0x0005b2e26e35a2de, 0x004362f0292f3666
        .quad   0x000476d0c8474b85, 0x009d8c65fccaf108, 0x00f58d4041d54b6a, 0x003ee6862f38e4b0
        .quad   0x007c7c9d53b44f54, 0x0036a3fd80fb0db5, 0x00fcd94ba18a8ac8, 0x00c1b1d568f35c05
        .quad   0x00ff2fa41b3c9465, 0x00ba99725e890c94, 0x00cfc83ced0ee62c, 0x001b7cd289d67670
        .quad   0x00ffed769f6d60e6, 0x00b628230ff6ce11, 0x00bed12d87ae9228, 0x006e38f5c3a64bfc
        .quad   0x0016539fc1bdd30d, 0x001356e538df4afb, 0x00c0545d85a1aedb, 0x00eb2037a489396b
        .quad   0x00897fcbd5660894, 0x0002a58a9b7d104a, 0x0057fa24cc96b980, 0x00f6448e35bd8946
        .quad   0x00ee727418805c83, 0x0010fa274992cfc6, 0x0095141939e66b21, 0x00e0ffa44bd08009
        .quad   0x00174332220da22b, 0x004891ff359e6831, 0x00407ed73a7d687b, 0x002fb4e0751d99cf
        .quad   0x002c5231921b3943, 0x00d324d5e5e27106, 0x008675389c370119, 0x00cb2dc4613725a6
        .quad   0x00f8c7ffaeed73d3, 0x0075f566b1a0a6a3, 0x004df7efe5e0ff1e, 0x0021b7f2716d6038
        .quad   0x0028fe9a19fddd5c, 0x0097465a7806e585, 0x007664623b1f2b32, 0x00d039042595afb8
        .quad   0x002bb046211b3e22, 0x009e85c2c408d2a7, 0x00344e49517df43a, 0x00af43becc7ff796
        .quad   0x00dc0a8bcd4ebc11, 0x004fc7aaf16ed146, 0x00e6a0b13ff05f9b, 0x0043576142f3d6db
        .quad   0x00981a64decbb562, 0x00eef29d40f4b1d8, 0x00db70deb638afa8, 0x00d24e162932cfa4
        .quad   0x000e472b2067a2cb, 0x005c76c001b1c3a7, 0x00891df119b1763f, 0x000a2b2e627b1826
        .quad   0x005bcfea60be72a1, 0x001457073c458572, 0x0021b08b8226a659, 0x000ecf376f68de6a
        .quad   0x000b042893594dbc, 0x00e77c26ebb2748d, 0x0021dfad2eaad3f6, 0x00cfd0d30f9ccf65
        .quad   0x00f788803e0a87e1, 0x00771179c2a1d36e, 0x00b2540021df6dde, 0x0038b1101fe169d9
        .quad   0x003e35031020e6d5, 0x00be9da3e3ad034c, 0x00c1b838132076fa, 0x00faa7e368e528fd
        .quad   0x00b0a24e3ed08943, 0x00530e806f928cf3, 0x00822ad94c532216, 0x00ceec2542a16f7d
        .quad   0x002d68d3bc707c0c, 0x00ee9d60c7584d0e, 0x006dc970878c11af, 0x00b3b5bf0f045d7b
        .quad   0x0021c32c7efe1f61, 0x00681eee78d1d080, 0x00f8120ffae6a0ac, 0x0089bb1891d9125c
        .quad   0x00a5f90cb22fe0e3, 0x00d7745d47cbcc76, 0x00632c369e3cd3a0, 0x0062a3d19b0e4964
        .quad   0x002be16a878cedf0, 0x00fb9fc428e89e37, 0x003ea4386f5ba770, 0x008e29fa077d892f
        .quad   0x0073f37081796a3f, 0x00bc891f73265b11, 0x0095f99c09062029, 0x002f0f8ac2b5c099
        .quad   0x00d2e662dbf07d3c, 0x00b2fe0dcced00c2, 0x0061c9877329acd1, 0x0025745a1868751e
        .quad   0x0014e6baf1205ede, 0x005f1841eb17c5a0, 0x00487f0aba3fed1e, 0x006f6f722f855b86
        .quad   0x0031598b2fea923b, 0x00db2383c68f87c6, 0x007f19a4b87ece09, 0x00e4a4e1a9712bf8
        .quad   0x00dbd3f50e6d5715, 0x0006f28cefd63beb, 0x0026c18cafeaaab6, 0x0025095d89223968
        .quad   0x00b0663afcb3db71, 0x00584777bd49b672, 0x00df8f32ca7bfbfb, 0x00345d827608a6f7
        .quad   0x00bc8f551eaa2d6f, 0x00d87733f9f97519, 0x0049796e72d5aa4c, 0x00ca71088b56aed4
        .quad   0x00db2559c58fbc88, 0x0015c2809d88c39b, 0x007d82238655c425, 0x0003a7ddd0efea59
        .quad   0x007ef254047f30b0, 0x0043d2dfe3d09a94, 0x00d451f2bb72c93e, 0x00e960c6d4767197
        .quad   0x008d2b9e429370a2, 0x00566a98db8ad8e1, 0x00ef13aea99b6814, 0x00c82559816d8c6a
        .quad   0x00b4b57d8534b2dc, 0x00e1ed5cda4a100f, 0x0031113bb3e5339c, 0x00164cf57325cabf
        .quad   0x00cb03b33d90dd61, 0x00418d6e8433c1d9, 0x0087ea17315d2171, 0x00f58639927b199d
        .quad   0x00983df6472fe75f, 0x00d74d3b3143c792, 0x000515ff15ac1194, 0x00c81fd36be998ab
        .quad   0x00394ce30274523a, 0x006f2db56ee878b5, 0x007095c78c079ba0, 0x00f4d9b63d883a8b
        .quad   0x0008390435511afe, 0x00e8b09a9d0ee40e, 0x00ad122289960606, 0x00fdaa3473ae2c04
        .quad   0x00966035de8946c9, 0x004ca6cae89b2ef8, 0x000827ecb285fe94, 0x001e328769fe63bf
        .quad   0x002ce1ceec68b381, 0x002bbc4dd7ed6a06, 0x00cb1fa4f5098e1b, 0x00e3efa096b49dbe
        .quad   0x00b26f08321635e2, 0x00874aa7f5482b24, 0x008e09b7c43d8adf, 0x0082cec9e535be31
        .quad   0x0089867c5762ef27, 0x0045308341da8d9f, 0x00c134a3256b5057, 0x00e7ffcc79bbfee7
        .quad   0x009ead533fb87aed, 0x00609bc810a8670a, 0x006d47c9578c2f92, 0x00610106c3a23b2f
        .quad   0x0006afe833f5aad1, 0x00f5ca87bbd68709, 0x00450b66dda23f26, 0x008dc89eb78e6636
        .quad   0x00f2887d12a37e6e, 0x00d30996b4ac01b7, 0x002767879395d00d, 0x002160332bc81554
        .quad   0x000fb2915a8f9b51, 0x0057246409bbc1b6, 0x00248692879b1ab9, 0x00b6e0e7e10bb783
        .quad   0x0033d08dcfc00cf5, 0x00f86216d661df90, 0x0042aca489867cdd, 0x004493669d991307
        .quad   0x00290cee1d3883e5, 0x000d10fd9081ba17, 0x0074873045609777, 0x00d86e08c4617716
        .quad   0x00a751fe6ef0b9ee, 0x0039f297e8778124, 0x00e335ac2a5edc1c, 0x003835340df3953c
        .quad   0x0041e35e1dcae6c5, 0x000e3de2055b0c71, 0x00b52bdb5270614a, 0x00a21de8b27c60ff
        .quad   0x00ad06ae192c8709, 0x002468680d7641dd, 0x008ac4ad3427e371, 0x00ec9c72f124bc05
        .quad   0x009723e5612fb476, 0x00a318339953e8d4, 0x0099e1cfba3081aa, 0x00d73d42559f50ea
        .quad   0x002233db5ca03062, 0x00dd22a3cf8dd1a5, 0x009fb95897477ab5, 0x008d8ee4d5730939
        .quad   0x003bd8cc78e124e7, 0x00c354b8be52e91c, 0x00e817bde21989e7, 0x0045ae87523415ae
        .quad   0x0086796c01e858ef, 0x00b52b74d91de477, 0x0036fcb34b71ca3b, 0x00ff919b179ac5af
        .quad   0x00b62fc27a368fd1, 0x000a95b8c4af6979, 0x008f4dcd6bdf4b63, 0x00381305f6a51353
        .quad   0x0017e1e03bf1e755, 0x008debefe7b54504, 0x00753a0bb7dd7f6c, 0x004634c16a924b47
        .quad   0x00988777c589f23f, 0x007e03ebb38e5f60, 0x00a8395343ef1bc3, 0x0005927a20a5b151
        .quad   0x006674c1506a8be1, 0x0022a0f830ff621f, 0x00dcc8c98017ce5c, 0x007e67d43be1f8b8
        .quad   0x0047f225e6a75022, 0x000e24bfcdd139a5, 0x005240cc49468acf, 0x00150e1112505c52
        .quad   0x00040a3cd1f01a3f, 0x0088f99331c59f67, 0x0038a1f6232c28dc, 0x00ddd051d9bd21e7
        .quad   0x00809ce9974609b2, 0x00bde30e4c120092, 0x005c1792921af3de, 0x00a4a1ead810b707
        .quad   0x00e7bad29644b2b1, 0x0034bfe010a31205, 0x00d5d62ac74bda44, 0x00c6434ea01912a4
        .quad   0x009450cf29ad359b, 0x002ddb90aa9b0d51, 0x00f02751201ae17e, 0x007193dfeb00a82d
        .quad   0x0017e7bc0acc3ab3, 0x00ee5d4718e5ecfb, 0x0027c3515b8270d1, 0x000de63ae99bd14e
        .quad   0x004a598f28249e44, 0x0049d7ebdaf223d7, 0x002ab103069d296f, 0x008320e007ad3c1d
        .quad   0x007183549516e3f2, 0x0016e55c3a61ea38, 0x00c53e1dafd9c257, 0x00b2f724bcc555a2
        .quad   0x00152f0bba6f2261, 0x00e93914ffeeac33, 0x00e366f2f0d229a7, 0x00aad26e14dc2ed2
        .quad   0x0044309e7d49489f, 0x00335c3976cfbfd0, 0x00f67e148ff6ce5a, 0x00cc4c5945c05b5b
        .quad   0x000c71e4c119cafe, 0x00e3124c0967c7e2, 0x003c3c4ead7a64f6, 0x00a762eadbeb0a92
        .quad   0x0053a7b04dea0340, 0x00610c73053626ec, 0x00561020263a7599, 0x00347f4a6f21338d
        .quad   0x000cde258e05fe41, 0x00f39fcfe4573fa8, 0x008d99e1b21d37de, 0x00a5324747fabdc7
        .quad   0x007a86bee510f5fe, 0x007c69a8d639e204, 0x00fc46fa75b59d4f, 0x002d7eca208b38de
        .quad   0x002cf1d74e03e300, 0x00ab5bcbc5bf50fe, 0x00da5e86c6d75ef0, 0x00a8e63cbe559098
        .quad   0x0039778e4b91fb51, 0x00f0f5802f7729e2, 0x00d065dbf0b6198c, 0x006f5ed2970dc3dc
        .quad   0x00f09d3f9778807a, 0x003c6fa9c7dd55e8, 0x00faf6594671e65e, 0x005462bd46fd032e
        .quad   0x002ba7d8212bef7c, 0x00c59b7305f14acc, 0x00587214106d1812, 0x00ccba96bd1ba70e
        .quad   0x00a761542aed44ea, 0x0039463b24bef73c, 0x009991265ea5732e, 0x005325946db19f30
        .quad   0x00b8a36168dd0a2d, 0x0091f519db0c5995, 0x0053db6e99820e65, 0x002d6c8245ade621
        .quad   0x001296e126ca13ad, 0x000e3bd8214df1a0, 0x004bbb12e863175c, 0x00006089e7e990fe
        .quad   0x0063c0d27e9e4b77, 0x0083e23d87789c69, 0x003236a6696991bf, 0x008d00094ff9d0d4
        .quad   0x004eb9ed57f228ac, 0x001b715a16330d77, 0x00e65c6d512dba51, 0x00ed2975ca2513d9
        .quad   0x00aabad5af19ae56, 0x00db9922086d15eb, 0x00bbe60e9e6bd689, 0x0032c9dc27c15e6d
        .quad   0x00d9d801a15f74ac, 0x005f5c914a207d53, 0x00d59fae8a61244f, 0x003ac755ff21511d
        .quad   0x008c5717ba3346d6, 0x00f32d3941b5590a, 0x0028b836528b5c46, 0x00a46ff5121b4be3
        .quad   0x00a0768e9002fe73, 0x00eb6d5c6d7ed4a3, 0x002b8599fe5363b2, 0x005299a3a3471a8b
        .quad   0x003dda2a7a4b0219, 0x00c2f69e7a3255e8, 0x00e02b7cccdcc749, 0x00603d342bbd6e48
        .quad   0x00d503ec291a6344, 0x001d7a800adc5405, 0x00e76a71296fd5df, 0x004125f3feba9ed9
        .quad   0x00445b1ead4b236a, 0x0052dd82265857fc, 0x00885f4b0b42e30f, 0x00823d8b938cdb17
        .quad   0x00585b31cf15fc92, 0x0058c4c3e8e2ff75, 0x009513e1952e643f, 0x00d1c810bea83c83
        .quad   0x000440d9501effe1, 0x00cc0dcb1084a258, 0x000af1171d2db8f0, 0x00e4776d9572e689
        .quad   0x007bc507cc21cc80, 0x003ba5ca12664374, 0x002e7637246b83fa, 0x0026decdf33fcf7f
        .quad   0x0088df2008db1a8a, 0x009fff633281a993, 0x0001cae9ab892a0d, 0x000a0192bb59f0e7
        .quad   0x003d7c2fa081f089, 0x0077f9758e350512, 0x0066f11142f1b3e8, 0x00c522f2eb75b61a
        .quad   0x00ba4324a24bf948, 0x001d7bdc193b4483, 0x00ddcdf0697a9530, 0x0053e5b08548db2d
        .quad   0x00c4db59da1e20c8, 0x00e5fbf1c92baacd, 0x00087365edf49c3b, 0x0063abfb3f97a2cd
        .quad   0x0053fca78bfeac94, 0x001e22ca7325fec7, 0x00d44ebc893ba993, 0x009184a24f36231e
        .quad   0x0005dc9eecc11fa6, 0x00f2535d107ab993, 0x00834663b9258118, 0x00b3e78b6207aabc
        .quad   0x00252b01d2cf5a8e, 0x0074b610b66696ef, 0x000891ebfdac226c, 0x000c0fc9c70af10b
        .quad   0x00f0980efb11b585, 0x004ae326bbe3da69, 0x00ebdf13c1385a47, 0x002f0fc0c1805e54
        .quad   0x00ecbb2a7a1316d8, 0x0078889268830e5d, 0x00c5c8c7474190cf, 0x00ed2b6bcd3363d8
        .quad   0x003d9b2a7a5e38da, 0x004ff4c8e952b915, 0x0075e15c45616b5e, 0x007fd8157bc8cf8e
        .quad   0x008e560d471d4374, 0x0037c2a777924db7, 0x00d290ab6aff28bc, 0x00900bd03032885e
        .quad   0x008c4a73eea4d518, 0x00295782c2d7dcd7, 0x000b6f167f2fffe2, 0x00c5d56694308422
        .quad   0x007e88b9afcff0bf, 0x000fdc5c6aaf4408, 0x00ab8ca5df2dc546, 0x00031793cc4da5aa
        .quad   0x006681304e0f877c, 0x008f642a40c5a683, 0x00f84b9862174163, 0x00857ce553c057a4
        .quad   0x00486317bf7f0cd2, 0x00064e76badfd228, 0x00d03e05550bc5b9, 0x00070e516db865d5
        .quad   0x00ecac9e9dce9430, 0x006cac5a65f714b6, 0x00030eeff2540379, 0x00cd2e9ae729717a
        .quad   0x00057b979e50035a, 0x0080c586e597a5ff, 0x0016fb5b8b700e6b, 0x0024dea7b7505767
        .quad   0x00a82c8c57f74188, 0x003ac2309ef5627e, 0x003ce6f123013f5a, 0x0017510f023c2d5a
        .quad   0x0092d638e4e045c8, 0x0096b6cd0934e173, 0x00b2a291af1f5258, 0x004b338092d057d7
        .quad   0x00ce559b74122c0c, 0x00b2be61f8819186, 0x00e430cfcea84c1d, 0x00ffcb792753327c
        .quad   0x00736ced60eb49c1, 0x00b4ce481de897eb, 0x007f6b4cd8269f92, 0x00c191d7b40f967d
        .quad   0x002fb860672ae047, 0x003381cc08a5ca30, 0x009371a65840e612, 0x00ae62baea8be4b8
        .quad   0x006c641a1a89dc96, 0x005406deb680fd30, 0x000206ddb55c2765, 0x00d2d4fbb0d4fa70
        .quad   0x0089a0bef5dfb2da, 0x00e93fe2c7cf043f, 0x003f1a5019f4bf01, 0x00d903a55b829471
        .quad   0x00cf0ef7555db6bf, 0x00360553c7d53104, 0x006642a588e74191, 0x003331bfa0510e02
        .quad   0x009f9516043b4f65, 0x00656195f6a69f2c, 0x005a4ceb0f152156, 0x00b67d3561e12801
        .quad   0x00f2f353642c26d5, 0x00052c736bef0188, 0x00ffcfe16aeec573, 0x00d23682d87ac140
        .quad   0x00c16cf125fda87c, 0x0088047f8c0aaa8d, 0x008a8deb7fe982a7, 0x00e474024f65fb11
        .quad   0x004ced71c2900c3d, 0x0030d7ff5990cceb, 0x00452371390bbad4, 0x0071e089b07422a8
        .quad   0x006fe01b53ba4532, 0x005fbb7ae3187cfb, 0x0005263e7d0d79f5, 0x00be81e0ab60cdc5
        .quad   0x0078ae931a38cdc0, 0x000053b710f13906, 0x009e47752e3fecbf, 0x00de38a78e171296
        .quad   0x00c616c53750299a, 0x002073b74574a0e5, 0x00729cf947d602d1, 0x0002d27b7fcfcdd9
        .quad   0x00710b615989e045, 0x008c839e3f29bb6c, 0x00e0b79099355559, 0x00e63d719af54dc6
        .quad   0x0064125f7ab21db4, 0x00370f68d7ce1f13, 0x00789da5b037cc29, 0x002668b25a83f69d
        .quad   0x004c5e7d11d1d681, 0x00c0a4e22956d52e, 0x001b5b96d7cb2d57, 0x009a48d8df55990a
        .quad   0x00c4948d790df465, 0x006789abf2700e80, 0x007f942272c89a68, 0x005334a9d1126d5a
        .quad   0x00c874e403f70a6d, 0x004031e8fcc9aba5, 0x00f4a2094723dac1, 0x004714a08154d256
        .quad   0x00d775774657ee3e, 0x00232beb255d23cf, 0x00ec092d6cf6bed7, 0x00c474effe5ca5c2
        .quad   0x00ace594cbad70c1, 0x00e86d798972e46a, 0x00fcc73769ee4928, 0x005c9f800b5247e8
        .quad   0x0005b015b136c04a, 0x0022f8fb36fa62f3, 0x0028b1da1946fd27, 0x0093a4b450962623
        .quad   0x00e9b3c76b0ffff3, 0x008ae55923a9ad9d, 0x00fb384ae10703e8, 0x0099794784b5f1b0
        .quad   0x0006e716e562f1f3, 0x0092b1725fa21bfd, 0x00f7ff540c97275e, 0x002a37f996222fd4
        .quad   0x00331b0b45928467, 0x0033af9267cbb5d1, 0x0058bf6671a8008d, 0x0067d45c6008383b
        .quad   0x00d33463086d0d8b, 0x00690abf3d6673c6, 0x002c4a98de55ef23, 0x00f844719d669f3c
        .quad   0x004dbd943c075a86, 0x005f5653c0d9d012, 0x00cb74e83ec09654, 0x00360f60bbd9b497
        .quad   0x002637565a46fbe3, 0x002d4bf154d19560, 0x00923dd38d78f56a, 0x00e2abb58b3c8a7b
        .quad   0x00abea2871156e2b, 0x00b8d9223508c70f, 0x003c27a4bd59e2b8, 0x0054b377248e82da
        .quad   0x0008c5d42459b2fb, 0x005cc40ad9075b23, 0x0084ddea6de6f3ce, 0x0013a1b0989cd785
        .quad   0x000ea51691b59b52, 0x0060d404034f03ac, 0x00212ab12bff7a45, 0x004eb873762b20d9
        .quad   0x005c5312d19e2875, 0x0076cb68f366d6bc, 0x00b4fc6a6dbec510, 0x00336ab3c30f54e7
        .quad   0x006f01e5a4d08b86, 0x001856cbb33a6206, 0x00678c1352e51fef, 0x0079f17490370d8b
        .quad   0x005715eef8028327, 0x000ea9e5fc585118, 0x00989d247fb722cf, 0x0023d49627267245
        .quad   0x00ab33fed43fa7f5, 0x006b1b6ded534651, 0x000be0bb5e4cd7e7, 0x00aadf4211c633c1
        .quad   0x001b060d9d46387c, 0x0077e9c40ac5aad2, 0x00760f30c7f0e825, 0x00b9529a2cc350b1
        .quad   0x001a2432e72067dc, 0x00ed00cc7e160d35, 0x00008e7848a936f0, 0x000ff40d03800f6b
        .quad   0x009c2089e2fa59aa, 0x00c98dfab39f354d, 0x00704db3985eeb89, 0x00eafe2aa900908a
        .quad   0x00df675bfa3cb2d0, 0x00db197ff223ef16, 0x00a77e7611120b2f, 0x004326ae2a761611
        .quad   0x00c124d4b35e1ab4, 0x00b1f1161a3ccc98, 0x00f8cac6f4cbb464, 0x008a96af99ffd801
        .quad   0x00771dda82e9b186, 0x00a97cef4928e1ef, 0x00d8fcf7bfd3d91d, 0x00a0029c47a770c9
        .quad   0x00145824d1c71f7a, 0x00168a634958c146, 0x00754025bd837c6d, 0x00f0a0aafa1ece6d
        .quad   0x0008db4a5ca1c4c4, 0x00d9e6d0641e8fb7, 0x0080aff9757840c3, 0x00299840c2df93d9
        .quad   0x002f1e8e94d48693, 0x00a789adb8d047d7, 0x0084c7483b81e831, 0x00b781f792ab3f3d
        .quad   0x0069e0e68be29485, 0x00c93d50361b3c6b, 0x00349ee97056543f, 0x00b79fb3c37b78b0
        .quad   0x0077d74d5735cdf3, 0x00c7d993ef2eeb10, 0x00aa4f98e57c0bf8, 0x00625f2c0f8ba6c2
        .quad   0x002458988bdad3f9, 0x00663c6239d08b4a, 0x00e8098280b0c6c7, 0x001866bc1fd42c48
        .quad   0x007c0c0c789ae272, 0x00e06fba63577fe5, 0x00e31d3c4b97e8a3, 0x0031b2581ad73b83
        .quad   0x00d7a37d316a2d4a, 0x00a09fb6e039bd94, 0x005c81dec1ea5ee1, 0x00506a3596c82bb9
        .quad   0x009bb50e01bd5046, 0x0069d351550375e1, 0x0019893a4d055d2d, 0x00a22707a0790deb
        .quad   0x00f2f16df6af792a, 0x00e4496a020e482e, 0x00146721c4a30d65, 0x00470259de2232e7
        .quad   0x001dd0417e18fe11, 0x000e5e69e846adc4, 0x00088dff72130a57, 0x006d54c0115ee49d
        .quad   0x00a50cd9233f1941, 0x00d0f1d8c23dc4fe, 0x005aa464ad1ca351, 0x00f3414488cd1d54
        .quad   0x009ec2356dfc1b84, 0x00c71cb58d4f9236, 0x008059a6c62cd2f9, 0x00b4afc1db4f0b8b
        .quad   0x00912ff8cb0a713b, 0x005a3e28c5d47118, 0x0050356550836c05, 0x004f9b9afc452ce2
        .quad   0x00c593429384f445, 0x0060751f4231d769, 0x00420c4e4f93d893, 0x00cf002e0740d7d1
        .quad   0x0078a7b6bac75b0d, 0x001a7d565cd970dd, 0x00db6bdb13119dbd, 0x001469cc1b680f48
        .quad   0x00d6374e75570809, 0x00a0fdc73a54a858, 0x00f05dff8c60ce31, 0x00f157b407c0b5a6
        .quad   0x0086fee4c0e110b3, 0x00a181a6ca75dacf, 0x000f6a087a6c23a3, 0x007510947622d83a
        .quad   0x00717d92e40385e3, 0x0050198da2e0f78f, 0x007c3fa1a8681bd2, 0x00000f83e4fe375e
        .quad   0x004012216aa45c8b, 0x00516cb7c8187907, 0x00e5be20c0dff8b5, 0x00d8d285f4beae60
        .quad   0x00ae1d6244b3a2d5, 0x00dbe0d1e2c82958, 0x00d7c1d4ca99b076, 0x0057ecc66c268301
        .quad   0x00941f0ba08e7663, 0x001b6c669b7aa13e, 0x00e38a431612edc5, 0x006db8c77d052c83
        .quad   0x00e307e80cbc36fe, 0x002180d648969028, 0x00c3ae7a03e8150c, 0x003ab22737e8d96f
        .quad   0x00c33d90bf1535bd, 0x00fbd6758585b00f, 0x00d095ec85ed87e8, 0x00d487aece417c96
        .quad   0x00050a0cf9f0a162, 0x0015f56c1a3318ef, 0x00f83840a9143a5c, 0x006aaf9199175039
        .quad   0x001e257b48b2d32f, 0x00c23f63c341521c, 0x00ff856bdf6cb7d7, 0x00301bafa0ce412b
        .quad   0x0094f7ae8a541597, 0x00e3aabbcbf48fda, 0x0057c89070ec123e, 0x00e4e4ba8c2b632e
        .quad   0x001d3f7b1d41bc97, 0x006a24b07747425a, 0x00584d87b675fe0a, 0x003405f5cfcbf900
        .quad   0x0036c4adcc5247c8, 0x00224e9393264baa, 0x0023fef83f1c0de6, 0x008bbc0fa2bfd91d
        .quad   0x0092eac9885a9942, 0x0096aa74c69b2593, 0x001f961356d5d6ae, 0x00a7457a8a576fa1
        .quad   0x00065649eac05e78, 0x008e83455d80d60c, 0x003e5a4d87b510db, 0x00dbc2bf13783d35
        .quad   0x00a71d61d6f24399, 0x0080b14b1e17caec, 0x003b54632cadbed2, 0x00bdf7b61c4ed630
        .quad   0x0092eb24db4f03e5, 0x005784e03da73b44, 0x000330072549d9bb, 0x005cafce61935a33
        .quad   0x0095d2b69dd0c38f, 0x00e5f108f74ac5a8, 0x00874bee541ef22e, 0x00f5e810a1a56c33
        .quad   0x00c2a434fe4c6a60, 0x0032617f81715cd5, 0x005e11d8d27d5bff, 0x0090182e0fe7d2da
        .quad   0x000614ff98e5850f, 0x00be5783912768ae, 0x00acd6ec37e74c1a, 0x004112395601826c
        .quad   0x00798d0358763a38, 0x00f109f9de03b6ce, 0x00988173c776a669, 0x009944c7f40dbd0d
        .quad   0x00384baf71c508c8, 0x00b24fb30a69f1c6, 0x005778363fdbd96b, 0x00b0b33d6d637c28
        .quad   0x00b9750de06d9aab, 0x00338510e6033b65, 0x006095748d12f968, 0x009eca01f812a98d
        .quad   0x005a79cd2eac456c, 0x006db5ce49cf8ba8, 0x007d67c9414bc657, 0x008f43ef762b8802
        .quad   0x004d6c9f1affddbd, 0x00f440a7ffb7d35c, 0x00ec88309e9ddfc6, 0x00e7a40fa516c4f4
        .quad   0x00b392d47037cf6c, 0x001a3b832b1b6dbd, 0x00a71beb50d3f1b7, 0x006eea1bcec35b7a
        .quad   0x0017de906e605248, 0x008fd935269e185f, 0x001ce011c7facd84, 0x0067c0504fe5984d
        .quad   0x00dfda526b317df5, 0x00c981e16005ffde, 0x002cb660f9a57de3, 0x00aa78737c643972
        .quad   0x009dd8091bd29ff0, 0x001becaded7ee892, 0x000386dd012ecccf, 0x0041c6cba84d9ad7
        .quad   0x0005793de34364b8, 0x0065471711df12f9, 0x003e6bd1541dbbfe, 0x0015e49820940187
        .quad   0x009ee465730d439d, 0x00f969473ac7483d, 0x00a09fdcf813f6e5, 0x00820a744783766c
        .quad   0x00db20c5d8d7be2d, 0x00eae87ea5e98b50, 0x0007913576ff2451, 0x0020e60fc1e52a91
        .quad   0x00d75def4fd5a4ce, 0x00707a2ff5ca788f, 0x00107ecb4449205d, 0x00ca93df68242de7
        .quad   0x0084e6f164222028, 0x001d1ae11f7c2ed1, 0x00f83c0238a2a67c, 0x007d0880c7776375
        .quad   0x00f308a49e5214ac, 0x0047d038b822f98c, 0x009813cd3e8f2414, 0x00931945d18170d9
        .quad   0x008173dfa17ab6a3, 0x009ae9fa4a5d2892, 0x006a927eb37b15b2, 0x00c67c92b306e0e5
        .quad   0x00b7afe65e2e3b73, 0x00e97b08f0d492a9, 0x00b27369859d7e31, 0x00db8302f5afe2d8
        .quad   0x001ab6b4e723d09f, 0x009d42615d8db9ac, 0x000c2f767652641a, 0x00d028f8f426a497
        .quad   0x007a25559edcbe85, 0x008148b4572efa14, 0x00e2d067aa4b57fa, 0x00e2c1520fe8ce62
        .quad   0x0026616803ff4741, 0x004bc6e87b1f1dbd, 0x0019561f36660e9c, 0x00d984e51ad392d4
        .quad   0x0079cabc1ae6b874, 0x008ef558ac975e0c, 0x003a8d065eb4b838, 0x00fb7217bf7a17c8
        .quad   0x0054b5db780a95c0, 0x004eeda96aca2aa9, 0x00e53d0739e72347, 0x00b7bcdd9da33588
        .quad   0x00e607684cebbfb9, 0x005fbc1b2c66e23c, 0x00205e6bcb211233, 0x00df4bbce562c8c9
        .quad   0x00158e875b8c068d, 0x007db2a689d9b7a9, 0x0089b05267a6c692, 0x00dab503ac967fcd
        .quad   0x000fb7276debe181, 0x00fab6dee1f732f5, 0x00f191c9346d572c, 0x00700eba987cd62a
        .quad   0x0085628682c29370, 0x001287ad5eae81c2, 0x00b09fcff09094a4, 0x00616685cfd783f0
        .quad   0x00d380f74665fe71, 0x00aff69cc17e3359, 0x006120d28e1cd3a4, 0x0080a8e12bbd9161
        .quad   0x007cfacda1024d21, 0x001268f12c636862, 0x00b59373ee4e636b, 0x00a220833de5595a
        .quad   0x0098a22c55c467fe, 0x0039168578d20a17, 0x00f3664e8d60b38c, 0x00654610fc231119
        .quad   0x00c3eb10ca9b8fc1, 0x004923e53adb8e87, 0x004e63a157f7c75e, 0x0054dd51269ae821
        .quad   0x007570825d3c1811, 0x0011771e2f74137b, 0x0059b380818013f8, 0x0080de37c56ec926
        .quad   0x00fbb23ae0cece06, 0x0002c38b309ac950, 0x0073851140bd3b89, 0x00c2e205a00e4239
        .quad   0x00ba77b5eb515eec, 0x0096f508a100ec10, 0x0037c34ea4704741, 0x003fc1ff467d00f4
        .quad   0x00d94280453753ad, 0x00ae0d5786dda427, 0x00818bb2630eff34, 0x00ec47a1c3617e37
        .quad   0x00b55bcda6015aff, 0x00269eb478e90571, 0x0056f8dece6706cb, 0x0065e118cffeb89e
        .quad   0x0097c6282f69a30c, 0x002282161723d525, 0x00b24bd11d1bbbf0, 0x007938029001add7
        .quad   0x007a7bdf5ffe6b02, 0x000b51092daf2ed3, 0x00ada4990bbce61b, 0x00425ce2953de67a
        .quad   0x00e198467b1c7489, 0x00f5c849e228e06f, 0x00d2f071f4edcf38, 0x0050070b0e1c99a6
        .quad   0x00a1aa34e1270bef, 0x002a7cb1919983a0, 0x00d66d9850696b1b, 0x006b8e6036d32d1c
        .quad   0x0017cbd049a25d4e, 0x00792ba41c7c9523, 0x00472265806bf393, 0x006eb4968d1d3553
        .quad   0x00def2641fa38136, 0x00db9535ab57a374, 0x00b17323761c26c1, 0x002180e2627f46d2
        .quad   0x00ba2f9e2de3c9c4, 0x0092853650c814ec, 0x00989c4ac295df15, 0x00207d534e09dfdb
        .quad   0x008dc8e4e15f5623, 0x0041bf43aa985b74, 0x009e60398827d83a, 0x00cca8bf59431770
        .quad   0x0017600770ba7221, 0x0083e44eaf3b8445, 0x0002ecd77b9d383a, 0x00a1781e9fdbd58b
        .quad   0x00d88a25bbde4e50, 0x0058d423b209748b, 0x007abe394c4d127e, 0x002475c44a29f75a
        .quad   0x00453a46936020ff, 0x00b10d6a2a340fcf, 0x003047c4649ce09a, 0x00fc783d8d208f8a
        .quad   0x00a0ca9125164b10, 0x005c6809c10e6b47, 0x006f48c8db4ac003, 0x00462790066256b8
        .quad   0x0014c9b9cf5cf2ad, 0x00f0c882a1b05a09, 0x00ef000b90bdf59b, 0x0056c6ed659a9c19
        .quad   0x0074982b1ec9bf83, 0x00283c1be5a24065, 0x0050526c18acebed, 0x0010a081dd85d10a
        .quad   0x00275b8d2440a3f0, 0x0003bb48fa7b65ba, 0x00fd8fc300b99dac, 0x002fc1f932117a50
        .quad   0x00e67263a4765873, 0x00172f2b8c35e11d, 0x00e61075ef860a91, 0x00ecf8ce86e639b4
        .quad   0x00111fbecaa41134, 0x0007f83137352a84, 0x004ed7eee40e182c, 0x00f883482ac563ea
        .quad   0x0095230e086eb954, 0x00915fa10e1d204a, 0x001a04a4dd9ba175, 0x007f954a4a85df12
        .quad   0x00c1e2cc89cfad33, 0x00221ea57290f3e4, 0x00d8cf7bc9ef4e50, 0x00a87d7f4916ab92
        .quad   0x00635434a6458975, 0x0081bc18c1bd244a, 0x001993d78b7d6d57, 0x00b2d4cd4b57c849
        .quad   0x001a2574394f6c1f, 0x00b4462156e58cd7, 0x00ead5813248f929, 0x00c1be70108e060e
        .quad   0x00215a51212406d6, 0x00a3da2cf1e589e2, 0x006d308a7d3b7386, 0x0011f966208d4fb8
        .quad   0x007a9519f8a95c8e, 0x00f9fb41b1759e99, 0x00e5a9377f616433, 0x00546cff0fe3d4b8
        .quad   0x0078ca0b26b07310, 0x00d977224ebb09bb, 0x00eaebe5a92a1bd2, 0x007fbcf17863cabe
        .quad   0x001b4bd34d104397, 0x00253f4f711ae70f, 0x0023f7198d12aae0, 0x003949ddbd6332f1
        .quad   0x0080e0785894c821, 0x002cf3d4748f0f89, 0x0029eca7f0ed2903, 0x0082becd70f85bae
        .quad   0x00e984bb51102bfb, 0x002ee1eeeef02b65, 0x00430a4d2db4e22d, 0x00716608e8039b41
        .quad   0x006c22103b86fe4f, 0x003fd8652a0330b5, 0x00f5e6412000e6f2, 0x0079a3865bc8754f
        .quad   0x00561bac56c88fd4, 0x00968ee42df2d70f, 0x00a412af7d22a7f6, 0x0019847d2942d721
        .quad   0x0053a0fc3555e8c4, 0x0077a6f7ef3f7291, 0x00b9c4e1602da453, 0x00f3972501db6558
        .quad   0x0023deff90e378fe, 0x00ffdf2b8c72e3f9, 0x00432d2cf41e759d, 0x00544140a0064ada
        .quad   0x00ef4d6fd25f19bc, 0x000197992eddfaa4, 0x00c681ce389b29fa, 0x00ce5e7e8acd9d37
        .quad   0x002c77efc7e276b9, 0x00f4a73cf549a9bb, 0x00e80655c71b2781, 0x004e9a12a82190a3
        .quad   0x00230fcc47873f46, 0x001e3c6239a8a31b, 0x00e993f286d32edc, 0x00d4f4e8ae473c8b
        .quad   0x007599a7aba21993, 0x007d84f43b4ff370, 0x00b58fe1e60395ed, 0x002d544e45846238
        .quad   0x00c2e64d32d671b2, 0x004f266c032c928f, 0x009958e805690f56, 0x00e7a379dc2733ff
        .quad   0x0043c1c9a2d5ef96, 0x00f4e2b474150023, 0x006d05d4ecc3731f, 0x009b7fabf1d60751
        .quad   0x0047d5b4c2333eb5, 0x0031eb4561f56ea8, 0x005d93cde2b84224, 0x00dece148f9fb89d
        .quad   0x003cdaf2f6ccd8cf, 0x00195acd552ff78e, 0x0080b5773e2113a5, 0x002fd9d47ef75f61
        .quad   0x00a660764c696bfb, 0x0068a3625617a300, 0x000c9e9ec4971fa3, 0x00ce04352d6a4379
        .quad   0x0079611afc7d84d6, 0x007e37ed48d770ef, 0x001d83de3dbb512c, 0x00f3fc797e5f0f39
        .quad   0x007b5d7595360f88, 0x00671af314b94991, 0x00aa4933cbde1b54, 0x00638dfb52eb8116
        .quad   0x008d3e8ac3bd219c, 0x0082cdd2f5244260, 0x00ea726a75ae4218, 0x00ea274306424a77
        .quad   0x00b548c9c04c0fe1, 0x008be67ff741d1da, 0x00a363ed3300013a, 0x00abb21a351d1818
        .quad   0x00ef6a79c740a941, 0x0005fb9e8e727db4, 0x000689f52b876010, 0x00980c004d57c89b
        .quad   0x005083aa99fd35ce, 0x0042d5adf097308d, 0x00dc7e863b907ddb, 0x00790457cfa32e49
        .quad   0x00653b3b5684a6c0, 0x00b02a85c6bdfb94, 0x00923025dcd9c171, 0x003c0ab77e4e17cb
        .quad   0x009a8a7b1b92364c, 0x00f1abd9729636e4, 0x002cbb0c1097b325, 0x0092e1c3f455bf06
        .quad   0x00ebecc5ddba1157, 0x00a4ccd059471e99, 0x00112b6789ca9966, 0x007fc0545b6d7e23
        .quad   0x00d812547abb8f08, 0x000d35cb44e4e761, 0x00e163b5addb32d0, 0x002d6b7748ed78bc
        .quad   0x0089eabadd0ee4e3, 0x0041df0a6df63b9e, 0x00166609eff29ebd, 0x0049045de3a396a0
        .quad   0x000c436dd281b123, 0x00cad8d69b5bc7c7, 0x00f0cfecee0f1c11, 0x00449240fe1c8664
        .quad   0x0099c87f053a8515, 0x00611365058ac798, 0x00e89daba0f1e8d1, 0x005d98cb5d31935e
        .quad   0x006ae429177e61b0, 0x00de1d55f98c73b9, 0x005169c158ff21fe, 0x006b10205e61062b
        .quad   0x00636d3ffdebdf0e, 0x00b5a63369384b6d, 0x008a58215833abfc, 0x0025f2f51e04847a
        .quad   0x002d6a41983e9044, 0x0029c6b907da31bd, 0x00a3d880871ce0cc, 0x002d9d1a33b00f25
        .quad   0x00cff877b25aebd3, 0x009407d98bccb2dd, 0x0057553e657b6d35, 0x00937d98f229cfa7
        .quad   0x000be85012718080, 0x005716df1c22c98e, 0x001406ed0ff83019, 0x0049c7e3795fd86b
        .quad   0x003f457752e5ad62, 0x00a50c752c0dfcb8, 0x008390bc3c5bcde9, 0x004735b81f5bd00f
        .quad   0x00400a26666c8f4c, 0x00dd98c7cc9d5521, 0x009b6cc73bb35762, 0x00ec5eeb21061cb1
        .quad   0x00302a9b5b5b0dcf, 0x003e4d1a9e683384, 0x001961833ff054e8, 0x0047f489e4a1d248
        .quad   0x00b35cc831f6225b, 0x0007c5896a12d7f2, 0x0038ae4663df4a5b, 0x006c7c4bbd01c885
        .quad   0x0029c6cc9b5abbbb, 0x00d88d15b2b51701, 0x00fa8a0a268ecbf0, 0x006ae551f3143de0
        .quad   0x00fb7bfa75d0614e, 0x0090ae76c91ff866, 0x00c67345adb12ba0, 0x000d2992423f64dc
        .quad   0x00f8f3f4cfd6e572, 0x00da06fe6e0438c5, 0x00dfbcad448d54d6, 0x000e56381b5ced2c
        .quad   0x000aac277955cbe0, 0x00d8041b5a8f741b, 0x0060868c688d0878, 0x0043aa55585a1967
        .quad   0x004c303646d5d053, 0x00077d4411458910, 0x005403a5367c7321, 0x00134aeb7bd9bd8c
        .quad   0x0083d836e0d2d15f, 0x0038c837ec329fcb, 0x001db766a34e178a, 0x003e96be4b8c3064
        .quad   0x00d8a5c5c509a8fa, 0x006dfe5401ec7db9, 0x0085d6bff6d4aff1, 0x00df352f1bb10d22
        .quad   0x003a07c4ccbe1790, 0x00bac66d0d22e6aa, 0x004de6495650814b, 0x007c674b591486f5
        .quad   0x00d63911f7a149ab, 0x002039835e84e943, 0x00249f00911c5c6d, 0x005af0cd780b2513
        .quad   0x00af3bd9708fd15d, 0x0000c2d9bf610651, 0x007c8aa42c3681aa, 0x00b85e9c05914483
        .quad   0x004a176ae1bf705b, 0x0081b7091f74318a, 0x0072677a9f920424, 0x0056dbee222f9efc
        .quad   0x00973d78df3b2ed1, 0x00ea45193bf79326, 0x00d0f58d50e6e656, 0x00425bec956d2dd5
        .quad   0x00d8609f5320b136, 0x00b8aacec7b0c733, 0x00a5f4988cb2cf35, 0x00349447016fdca1

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
