// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Double scalar multiplication for edwards448, fresh and base point
// Input scalar[7], point[14], bscalar[7]; output res[14]
//
// extern void edwards448_scalarmuldouble_VARIABLE_TIME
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

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(edwards448_scalarmuldouble_VARIABLE_TIME)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(edwards448_scalarmuldouble_VARIABLE_TIME)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(edwards448_scalarmuldouble_VARIABLE_TIME)

        .text
        .balign 4

#define NSPACE 4080

S2N_BN_SYMBOL(edwards448_scalarmuldouble_VARIABLE_TIME):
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
        CFI_DEC_SP(NSPACE)

        str     x0, [sp, #1096]
        str     x2, [sp, #1024]
        add     x4, sp, #3056
        ldp     x5, x6, [x1]
        ldp     x7, x8, [x1, #16]
        ldp     x9, x10, [x1, #32]
        ldr     x1, [x1, #48]
        stp     x5, x6, [x4]
        stp     x7, x8, [x4, #16]
        stp     x9, x10, [x4, #32]
        stp     x1, xzr, [x4, #48]
        add     x4, sp, #3120
        ldp     x5, x6, [x3]
        ldp     x7, x8, [x3, #16]
        ldp     x9, x10, [x3, #32]
        ldr     x3, [x3, #48]
        stp     x5, x6, [x4]
        stp     x7, x8, [x4, #16]
        stp     x9, x10, [x4, #32]
        stp     x3, xzr, [x4, #48]
        add     x0, sp, #2144
        add     x1, sp, #3056
        mov     x2, #4
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_recode)
        add     x0, sp, #2600
        add     x1, sp, #3120
        mov     x2, #8
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_recode)
#if defined(__ELF__)
        adrp    x2, S2N_BN_SYMBOL(edwards448_scalarmuldouble_VARIABLE_TIME_table)
        add     x2, x2, :lo12:S2N_BN_SYMBOL(edwards448_scalarmuldouble_VARIABLE_TIME_table)
#else
        adrp    x2, S2N_BN_SYMBOL(edwards448_scalarmuldouble_VARIABLE_TIME_table)@PAGE
        add     x2, x2, S2N_BN_SYMBOL(edwards448_scalarmuldouble_VARIABLE_TIME_table)@PAGEOFF
#endif
        str     x2, [sp, #1032]
        add     x0, sp, #512
        ldr     x4, [sp, #1024]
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
        and     x13, x12, #0xfffffff
        lsr     x12, x12, #28
        orr     x12, x13, x12, lsl #32
        and     x13, x5, #0xfffffff
        lsr     x5, x5, #28
        orr     x5, x13, x5, lsl #32
        and     x13, x6, #0xfffffff
        lsr     x6, x6, #28
        orr     x6, x13, x6, lsl #32
        and     x13, x7, #0xfffffff
        lsr     x7, x7, #28
        orr     x7, x13, x7, lsl #32
        and     x13, x8, #0xfffffff
        lsr     x8, x8, #28
        orr     x8, x13, x8, lsl #32
        and     x13, x9, #0xfffffff
        lsr     x9, x9, #28
        orr     x9, x13, x9, lsl #32
        and     x13, x10, #0xfffffff
        lsr     x10, x10, #28
        orr     x10, x13, x10, lsl #32
        and     x13, x11, #0xfffffff
        lsr     x11, x11, #28
        orr     x11, x13, x11, lsl #32
        stp     x12, x5, [x0]
        stp     x6, x7, [x0, #16]
        stp     x8, x9, [x0, #32]
        stp     x10, x11, [x0, #48]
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
        and     x12, x11, #0xfffffff
        lsr     x11, x11, #28
        orr     x11, x12, x11, lsl #32
        and     x12, x5, #0xfffffff
        lsr     x5, x5, #28
        orr     x5, x12, x5, lsl #32
        and     x12, x6, #0xfffffff
        lsr     x6, x6, #28
        orr     x6, x12, x6, lsl #32
        and     x12, x7, #0xfffffff
        lsr     x7, x7, #28
        orr     x7, x12, x7, lsl #32
        and     x12, x8, #0xfffffff
        lsr     x8, x8, #28
        orr     x8, x12, x8, lsl #32
        and     x12, x9, #0xfffffff
        lsr     x9, x9, #28
        orr     x9, x12, x9, lsl #32
        and     x12, x10, #0xfffffff
        lsr     x10, x10, #28
        orr     x10, x12, x10, lsl #32
        and     x12, x4, #0xfffffff
        lsr     x4, x4, #28
        orr     x4, x12, x4, lsl #32
        stp     x11, x5, [x0, #64]
        stp     x6, x7, [x0, #80]
        stp     x8, x9, [x0, #96]
        stp     x10, x4, [x0, #112]
        mov     x4, #1
        stp     x4, xzr, [x0, #128]
        stp     xzr, xzr, [x0, #144]
        stp     xzr, xzr, [x0, #160]
        stp     xzr, xzr, [x0, #176]
        add     x1, x0, #0
        add     x2, x0, #64
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_pmul)
        ldp     x4, x5, [sp, #256]
        stp     x4, x5, [x0, #192]
        ldp     x4, x5, [sp, #272]
        stp     x4, x5, [x0, #208]
        ldp     x4, x5, [sp, #288]
        stp     x4, x5, [x0, #224]
        ldp     x4, x5, [sp, #304]
        stp     x4, x5, [x0, #240]
        ldr     x2, [sp, #1032]
        add     x2, x2, #3, lsl #12
        add     x1, x0, #192
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_pmul)
        add     x4, sp, #3056
        ldp     x5, x6, [x0]
        stp     x5, x6, [x4]
        ldp     x5, x6, [x0, #16]
        stp     x5, x6, [x4, #16]
        ldp     x5, x6, [x0, #32]
        stp     x5, x6, [x4, #32]
        ldp     x5, x6, [x0, #48]
        stp     x5, x6, [x4, #48]
        ldp     x5, x6, [x0, #64]
        stp     x5, x6, [x4, #64]
        ldp     x5, x6, [x0, #80]
        stp     x5, x6, [x4, #80]
        ldp     x5, x6, [x0, #96]
        stp     x5, x6, [x4, #96]
        ldp     x5, x6, [x0, #112]
        stp     x5, x6, [x4, #112]
        ldp     x5, x6, [sp, #256]
        stp     x5, x6, [x4, #128]
        ldp     x5, x6, [sp, #272]
        stp     x5, x6, [x4, #144]
        ldp     x5, x6, [sp, #288]
        stp     x5, x6, [x4, #160]
        ldp     x5, x6, [sp, #304]
        stp     x5, x6, [x4, #176]
        ldp     x5, x6, [x0, #128]
        stp     x5, x6, [x4, #192]
        ldp     x5, x6, [x0, #144]
        stp     x5, x6, [x4, #208]
        ldp     x5, x6, [x0, #160]
        stp     x5, x6, [x4, #224]
        ldp     x5, x6, [x0, #176]
        stp     x5, x6, [x4, #240]
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_dbl)
        ldr     x2, [sp, #1032]
        add     x2, x2, #3, lsl #12
        add     x1, x0, #192
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_pmul)
        ldp     x4, x5, [x0]
        stp     x4, x5, [x0, #256]
        ldp     x4, x5, [x0, #16]
        stp     x4, x5, [x0, #272]
        ldp     x4, x5, [x0, #32]
        stp     x4, x5, [x0, #288]
        ldp     x4, x5, [x0, #48]
        stp     x4, x5, [x0, #304]
        ldp     x4, x5, [x0, #64]
        stp     x4, x5, [x0, #320]
        ldp     x4, x5, [x0, #80]
        stp     x4, x5, [x0, #336]
        ldp     x4, x5, [x0, #96]
        stp     x4, x5, [x0, #352]
        ldp     x4, x5, [x0, #112]
        stp     x4, x5, [x0, #368]
        ldp     x4, x5, [sp, #256]
        stp     x4, x5, [x0, #384]
        ldp     x4, x5, [sp, #272]
        stp     x4, x5, [x0, #400]
        ldp     x4, x5, [sp, #288]
        stp     x4, x5, [x0, #416]
        ldp     x4, x5, [sp, #304]
        stp     x4, x5, [x0, #432]
        ldp     x4, x5, [x0, #128]
        stp     x4, x5, [x0, #448]
        ldp     x4, x5, [x0, #144]
        stp     x4, x5, [x0, #464]
        ldp     x4, x5, [x0, #160]
        stp     x4, x5, [x0, #480]
        ldp     x4, x5, [x0, #176]
        stp     x4, x5, [x0, #496]
        ldr     x4, [sp, #1024]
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
        and     x13, x12, #0xfffffff
        lsr     x12, x12, #28
        orr     x12, x13, x12, lsl #32
        and     x13, x5, #0xfffffff
        lsr     x5, x5, #28
        orr     x5, x13, x5, lsl #32
        and     x13, x6, #0xfffffff
        lsr     x6, x6, #28
        orr     x6, x13, x6, lsl #32
        and     x13, x7, #0xfffffff
        lsr     x7, x7, #28
        orr     x7, x13, x7, lsl #32
        and     x13, x8, #0xfffffff
        lsr     x8, x8, #28
        orr     x8, x13, x8, lsl #32
        and     x13, x9, #0xfffffff
        lsr     x9, x9, #28
        orr     x9, x13, x9, lsl #32
        and     x13, x10, #0xfffffff
        lsr     x10, x10, #28
        orr     x10, x13, x10, lsl #32
        and     x13, x11, #0xfffffff
        lsr     x11, x11, #28
        orr     x11, x13, x11, lsl #32
        stp     x12, x5, [x0]
        stp     x6, x7, [x0, #16]
        stp     x8, x9, [x0, #32]
        stp     x10, x11, [x0, #48]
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
        and     x12, x11, #0xfffffff
        lsr     x11, x11, #28
        orr     x11, x12, x11, lsl #32
        and     x12, x5, #0xfffffff
        lsr     x5, x5, #28
        orr     x5, x12, x5, lsl #32
        and     x12, x6, #0xfffffff
        lsr     x6, x6, #28
        orr     x6, x12, x6, lsl #32
        and     x12, x7, #0xfffffff
        lsr     x7, x7, #28
        orr     x7, x12, x7, lsl #32
        and     x12, x8, #0xfffffff
        lsr     x8, x8, #28
        orr     x8, x12, x8, lsl #32
        and     x12, x9, #0xfffffff
        lsr     x9, x9, #28
        orr     x9, x12, x9, lsl #32
        and     x12, x10, #0xfffffff
        lsr     x10, x10, #28
        orr     x10, x12, x10, lsl #32
        and     x12, x4, #0xfffffff
        lsr     x4, x4, #28
        orr     x4, x12, x4, lsl #32
        stp     x11, x5, [x0, #64]
        stp     x6, x7, [x0, #80]
        stp     x8, x9, [x0, #96]
        stp     x10, x4, [x0, #112]
        mov     x4, #1
        stp     x4, xzr, [x0, #128]
        stp     xzr, xzr, [x0, #144]
        stp     xzr, xzr, [x0, #160]
        stp     xzr, xzr, [x0, #176]
        add     x1, x0, #0
        add     x2, x0, #64
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_pmul)
        ldp     x4, x5, [sp, #256]
        stp     x4, x5, [x0, #192]
        ldp     x4, x5, [sp, #272]
        stp     x4, x5, [x0, #208]
        ldp     x4, x5, [sp, #288]
        stp     x4, x5, [x0, #224]
        ldp     x4, x5, [sp, #304]
        stp     x4, x5, [x0, #240]
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_add)
        ldr     x2, [sp, #1032]
        add     x2, x2, #3, lsl #12
        add     x1, x0, #192
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_pmul)
        add     x4, sp, #3056
        add     x4, x4, #256
        ldp     x5, x6, [x0]
        stp     x5, x6, [x4]
        ldp     x5, x6, [x0, #16]
        stp     x5, x6, [x4, #16]
        ldp     x5, x6, [x0, #32]
        stp     x5, x6, [x4, #32]
        ldp     x5, x6, [x0, #48]
        stp     x5, x6, [x4, #48]
        ldp     x5, x6, [x0, #64]
        stp     x5, x6, [x4, #64]
        ldp     x5, x6, [x0, #80]
        stp     x5, x6, [x4, #80]
        ldp     x5, x6, [x0, #96]
        stp     x5, x6, [x4, #96]
        ldp     x5, x6, [x0, #112]
        stp     x5, x6, [x4, #112]
        ldp     x5, x6, [sp, #256]
        stp     x5, x6, [x4, #128]
        ldp     x5, x6, [sp, #272]
        stp     x5, x6, [x4, #144]
        ldp     x5, x6, [sp, #288]
        stp     x5, x6, [x4, #160]
        ldp     x5, x6, [sp, #304]
        stp     x5, x6, [x4, #176]
        ldp     x5, x6, [x0, #128]
        stp     x5, x6, [x4, #192]
        ldp     x5, x6, [x0, #144]
        stp     x5, x6, [x4, #208]
        ldp     x5, x6, [x0, #160]
        stp     x5, x6, [x4, #224]
        ldp     x5, x6, [x0, #176]
        stp     x5, x6, [x4, #240]
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_add)
        ldr     x2, [sp, #1032]
        add     x2, x2, #3, lsl #12
        add     x1, x0, #192
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_pmul)
        add     x4, sp, #3056
        add     x4, x4, #512
        ldp     x5, x6, [x0]
        stp     x5, x6, [x4]
        ldp     x5, x6, [x0, #16]
        stp     x5, x6, [x4, #16]
        ldp     x5, x6, [x0, #32]
        stp     x5, x6, [x4, #32]
        ldp     x5, x6, [x0, #48]
        stp     x5, x6, [x4, #48]
        ldp     x5, x6, [x0, #64]
        stp     x5, x6, [x4, #64]
        ldp     x5, x6, [x0, #80]
        stp     x5, x6, [x4, #80]
        ldp     x5, x6, [x0, #96]
        stp     x5, x6, [x4, #96]
        ldp     x5, x6, [x0, #112]
        stp     x5, x6, [x4, #112]
        ldp     x5, x6, [sp, #256]
        stp     x5, x6, [x4, #128]
        ldp     x5, x6, [sp, #272]
        stp     x5, x6, [x4, #144]
        ldp     x5, x6, [sp, #288]
        stp     x5, x6, [x4, #160]
        ldp     x5, x6, [sp, #304]
        stp     x5, x6, [x4, #176]
        ldp     x5, x6, [x0, #128]
        stp     x5, x6, [x4, #192]
        ldp     x5, x6, [x0, #144]
        stp     x5, x6, [x4, #208]
        ldp     x5, x6, [x0, #160]
        stp     x5, x6, [x4, #224]
        ldp     x5, x6, [x0, #176]
        stp     x5, x6, [x4, #240]
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_add)
        ldr     x2, [sp, #1032]
        add     x2, x2, #3, lsl #12
        add     x1, x0, #192
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_pmul)
        add     x4, sp, #3056
        add     x4, x4, #768
        ldp     x5, x6, [x0]
        stp     x5, x6, [x4]
        ldp     x5, x6, [x0, #16]
        stp     x5, x6, [x4, #16]
        ldp     x5, x6, [x0, #32]
        stp     x5, x6, [x4, #32]
        ldp     x5, x6, [x0, #48]
        stp     x5, x6, [x4, #48]
        ldp     x5, x6, [x0, #64]
        stp     x5, x6, [x4, #64]
        ldp     x5, x6, [x0, #80]
        stp     x5, x6, [x4, #80]
        ldp     x5, x6, [x0, #96]
        stp     x5, x6, [x4, #96]
        ldp     x5, x6, [x0, #112]
        stp     x5, x6, [x4, #112]
        ldp     x5, x6, [sp, #256]
        stp     x5, x6, [x4, #128]
        ldp     x5, x6, [sp, #272]
        stp     x5, x6, [x4, #144]
        ldp     x5, x6, [sp, #288]
        stp     x5, x6, [x4, #160]
        ldp     x5, x6, [sp, #304]
        stp     x5, x6, [x4, #176]
        ldp     x5, x6, [x0, #128]
        stp     x5, x6, [x4, #192]
        ldp     x5, x6, [x0, #144]
        stp     x5, x6, [x4, #208]
        ldp     x5, x6, [x0, #160]
        stp     x5, x6, [x4, #224]
        ldp     x5, x6, [x0, #176]
        stp     x5, x6, [x4, #240]
        mov     x4, #1
        stp     xzr, xzr, [x0, #0]
        stp     xzr, xzr, [x0, #16]
        stp     xzr, xzr, [x0, #32]
        stp     xzr, xzr, [x0, #48]
        stp     x4, xzr, [x0, #64]
        stp     xzr, xzr, [x0, #80]
        stp     xzr, xzr, [x0, #96]
        stp     xzr, xzr, [x0, #112]
        stp     x4, xzr, [x0, #128]
        stp     xzr, xzr, [x0, #144]
        stp     xzr, xzr, [x0, #160]
        stp     xzr, xzr, [x0, #176]
        stp     xzr, xzr, [x0, #192]
        stp     xzr, xzr, [x0, #208]
        stp     xzr, xzr, [x0, #224]
        stp     xzr, xzr, [x0, #240]
        mov     x1, #448
        str     x1, [sp, #1040]
Ledwards448_scalarmuldouble_VARIABLE_TIME_loop:
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_dbl)
        ldr     x1, [sp, #1040]
        add     x2, sp, #2144
        ldrsb   x3, [x2, x1]
        cbz     x3, Ledwards448_scalarmuldouble_VARIABLE_TIME_skipp
        cmp     x3, xzr
        cneg    x4, x3, mi
        csetm   x2, mi
        lsr     x4, x4, #1
        add     x1, sp, #3056
        add     x1, x1, x4, lsl #8
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_selp)
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_add)
Ledwards448_scalarmuldouble_VARIABLE_TIME_skipp:
        ldr     x1, [sp, #1040]
        add     x2, sp, #2600
        ldrsb   x3, [x2, x1]
        cbz     x3, Ledwards448_scalarmuldouble_VARIABLE_TIME_next
        cmp     x3, xzr
        cneg    x4, x3, mi
        csetm   x2, mi
        lsr     x4, x4, #1
        ldr     x1, [sp, #1032]
        add     x4, x4, x4, lsl #1
        add     x1, x1, x4, lsl #6
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_selb)
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_madd)
Ledwards448_scalarmuldouble_VARIABLE_TIME_next:
        ldr     x1, [sp, #1040]
        subs    x1, x1, #1
        str     x1, [sp, #1040]
        bcs     Ledwards448_scalarmuldouble_VARIABLE_TIME_loop
        ldp     x4, x5, [x0]
        ldp     x6, x7, [x0, #16]
        ldp     x8, x9, [x0, #32]
        ldp     x10, x11, [x0, #48]
        and     x12, x4, #0xffffffff
        lsr     x4, x4, #32
        add     x4, x12, x4, lsl #28
        and     x12, x5, #0xffffffff
        lsr     x5, x5, #32
        add     x5, x12, x5, lsl #28
        and     x12, x6, #0xffffffff
        lsr     x6, x6, #32
        add     x6, x12, x6, lsl #28
        and     x12, x7, #0xffffffff
        lsr     x7, x7, #32
        add     x7, x12, x7, lsl #28
        and     x12, x8, #0xffffffff
        lsr     x8, x8, #32
        add     x8, x12, x8, lsl #28
        and     x12, x9, #0xffffffff
        lsr     x9, x9, #32
        add     x9, x12, x9, lsl #28
        and     x12, x10, #0xffffffff
        lsr     x10, x10, #32
        add     x10, x12, x10, lsl #28
        and     x12, x11, #0xffffffff
        lsr     x11, x11, #32
        add     x11, x12, x11, lsl #28
        stp     x4, x5, [x0]
        stp     x6, x7, [x0, #16]
        stp     x8, x9, [x0, #32]
        stp     x10, x11, [x0, #48]
        ldp     x4, x5, [x0, #64]
        ldp     x6, x7, [x0, #80]
        ldp     x8, x9, [x0, #96]
        ldp     x10, x11, [x0, #112]
        and     x12, x4, #0xffffffff
        lsr     x4, x4, #32
        add     x4, x12, x4, lsl #28
        and     x12, x5, #0xffffffff
        lsr     x5, x5, #32
        add     x5, x12, x5, lsl #28
        and     x12, x6, #0xffffffff
        lsr     x6, x6, #32
        add     x6, x12, x6, lsl #28
        and     x12, x7, #0xffffffff
        lsr     x7, x7, #32
        add     x7, x12, x7, lsl #28
        and     x12, x8, #0xffffffff
        lsr     x8, x8, #32
        add     x8, x12, x8, lsl #28
        and     x12, x9, #0xffffffff
        lsr     x9, x9, #32
        add     x9, x12, x9, lsl #28
        and     x12, x10, #0xffffffff
        lsr     x10, x10, #32
        add     x10, x12, x10, lsl #28
        and     x12, x11, #0xffffffff
        lsr     x11, x11, #32
        add     x11, x12, x11, lsl #28
        stp     x4, x5, [x0, #64]
        stp     x6, x7, [x0, #80]
        stp     x8, x9, [x0, #96]
        stp     x10, x11, [x0, #112]
        ldp     x4, x5, [x0, #128]
        ldp     x6, x7, [x0, #144]
        ldp     x8, x9, [x0, #160]
        ldp     x10, x11, [x0, #176]
        and     x12, x4, #0xffffffff
        lsr     x4, x4, #32
        add     x4, x12, x4, lsl #28
        and     x12, x5, #0xffffffff
        lsr     x5, x5, #32
        add     x5, x12, x5, lsl #28
        and     x12, x6, #0xffffffff
        lsr     x6, x6, #32
        add     x6, x12, x6, lsl #28
        and     x12, x7, #0xffffffff
        lsr     x7, x7, #32
        add     x7, x12, x7, lsl #28
        and     x12, x8, #0xffffffff
        lsr     x8, x8, #32
        add     x8, x12, x8, lsl #28
        and     x12, x9, #0xffffffff
        lsr     x9, x9, #32
        add     x9, x12, x9, lsl #28
        and     x12, x10, #0xffffffff
        lsr     x10, x10, #32
        add     x10, x12, x10, lsl #28
        and     x12, x11, #0xffffffff
        lsr     x11, x11, #32
        add     x11, x12, x11, lsl #28
        stp     x4, x5, [x0, #128]
        stp     x6, x7, [x0, #144]
        stp     x8, x9, [x0, #160]
        stp     x10, x11, [x0, #176]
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
        add     x11, sp, #1120
        stp     x4, x5, [x11]
        stp     x6, x7, [x11, #16]
        stp     x8, x9, [x11, #32]
        str     x10, [x11, #48]
        add     x0, sp, #1120
        add     x1, sp, #1120
        CFI_BL(Ledwards448_scalarmuldouble_VARIABLE_TIME_bignum_inv_p448)
        add     x0, sp, #512
        add     x4, sp, #1120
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
        ldr     x4, [sp, #1096]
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

S2N_BN_SIZE_DIRECTIVE(edwards448_scalarmuldouble_VARIABLE_TIME)

// Local subroutine: wNAF recoding of a scalar k < 2^448: x0 = output (449
// signed bytes), x1 = k (8 words, the top one zero), x2 = the width w

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_recode)

Ledwards448_scalarmuldouble_VARIABLE_TIME_recode:
        CFI_START
        mov     x3, #1
        lsl     x4, x3, x2
        sub     x5, x2, #1
        lsl     x5, x3, x5
        sub     x6, x4, #1
        ldr     x7, [x1]
        and     x7, x7, x6
        mov     x8, xzr
Ledwards448_scalarmuldouble_VARIABLE_TIME_recode_loop:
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
        bne     Ledwards448_scalarmuldouble_VARIABLE_TIME_recode_loop
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_recode)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_dbl)

Ledwards448_scalarmuldouble_VARIABLE_TIME_dbl:
        CFI_START
        ldp     q0, q1, [x0, #0]
        ldp     q2, q3, [x0, #32]
        ldp     q4, q5, [x0, #64]
        ldp     q6, q7, [x0, #96]
        zip1    v8.4s, v0.4s, v4.4s
        zip2    v0.4s, v0.4s, v4.4s
        zip1    v4.4s, v1.4s, v5.4s
        zip2    v1.4s, v1.4s, v5.4s
        zip1    v5.4s, v2.4s, v6.4s
        zip2    v2.4s, v2.4s, v6.4s
        zip1    v6.4s, v3.4s, v7.4s
        zip2    v3.4s, v3.4s, v7.4s
        add     v7.4s, v8.4s, v5.4s
        add     v9.4s, v0.4s, v2.4s
        add     v10.4s, v4.4s, v6.4s
        add     v11.4s, v1.4s, v3.4s
        umull2  v12.2d, v7.4s, v11.4s
        umull2  v13.2d, v7.4s, v11.4s
        umlal   v12.2d, v9.2s, v11.2s
        umlal   v13.2d, v9.2s, v11.2s
        umull2  v14.2d, v9.4s, v11.4s
        umull2  v15.2d, v9.4s, v11.4s
        umlal   v14.2d, v10.2s, v11.2s
        umlal   v15.2d, v10.2s, v11.2s
        umull2  v16.2d, v10.4s, v11.4s
        umull2  v17.2d, v10.4s, v11.4s
        umull   v18.2d, v7.2s, v11.2s
        umlal2  v12.2d, v9.4s, v10.4s
        umlal2  v13.2d, v9.4s, v10.4s
        umlal   v17.2d, v7.2s, v10.2s
        umlal2  v18.2d, v7.4s, v10.4s
        umlal   v18.2d, v9.2s, v10.2s
        umlal2  v13.2d, v5.4s, v3.4s
        umlal   v13.2d, v2.2s, v3.2s
        umlal2  v15.2d, v2.4s, v3.4s
        umlal   v15.2d, v6.2s, v3.2s
        umlal2  v17.2d, v6.4s, v3.4s
        umull   v19.2d, v5.2s, v3.2s
        umlal2  v13.2d, v2.4s, v6.4s
        umlal   v16.2d, v5.2s, v6.2s
        umlal2  v19.2d, v5.4s, v6.4s
        umlal   v19.2d, v2.2s, v6.2s
        umlal   v14.2d, v5.2s, v2.2s
        umlal2  v16.2d, v5.4s, v2.4s
        umlal   v15.2d, v7.2s, v9.2s
        umlal2  v17.2d, v7.4s, v9.4s
        umlal   v19.2d, v8.2s, v1.2s
        umlsl2  v12.2d, v8.4s, v1.4s
        umlsl   v12.2d, v0.2s, v1.2s
        umlsl2  v14.2d, v0.4s, v1.4s
        umlsl   v14.2d, v4.2s, v1.2s
        umlsl2  v16.2d, v4.4s, v1.4s
        umlsl   v18.2d, v8.2s, v1.2s
        umlal   v16.2d, v8.2s, v4.2s
        umlal2  v19.2d, v8.4s, v4.4s
        umlal   v19.2d, v0.2s, v4.2s
        umlsl2  v12.2d, v0.4s, v4.4s
        umlsl   v17.2d, v8.2s, v4.2s
        umlsl2  v18.2d, v8.4s, v4.4s
        umlsl   v18.2d, v0.2s, v4.2s
        umlal   v14.2d, v8.2s, v0.2s
        umlal2  v16.2d, v8.4s, v0.4s
        umlsl   v15.2d, v8.2s, v0.2s
        umlsl2  v17.2d, v8.4s, v0.4s
        add     v12.2d, v12.2d, v12.2d
        add     v13.2d, v13.2d, v13.2d
        add     v14.2d, v14.2d, v14.2d
        add     v15.2d, v15.2d, v15.2d
        add     v16.2d, v16.2d, v16.2d
        add     v17.2d, v17.2d, v17.2d
        add     v18.2d, v18.2d, v18.2d
        add     v19.2d, v19.2d, v19.2d
        umlal   v12.2d, v8.2s, v8.2s
        umlal   v12.2d, v10.2s, v10.2s
        umlal   v13.2d, v10.2s, v10.2s
        umlal   v12.2d, v5.2s, v5.2s
        umlal   v13.2d, v6.2s, v6.2s
        umlal   v13.2d, v7.2s, v7.2s
        umlal2  v14.2d, v8.4s, v8.4s
        umlal2  v14.2d, v10.4s, v10.4s
        umlal2  v15.2d, v10.4s, v10.4s
        umlal2  v14.2d, v5.4s, v5.4s
        umlal2  v15.2d, v6.4s, v6.4s
        umlal2  v15.2d, v7.4s, v7.4s
        umlal   v16.2d, v0.2s, v0.2s
        umlal   v16.2d, v11.2s, v11.2s
        umlal   v17.2d, v11.2s, v11.2s
        umlal   v16.2d, v2.2s, v2.2s
        umlal   v17.2d, v3.2s, v3.2s
        umlal   v17.2d, v9.2s, v9.2s
        umlal2  v19.2d, v0.4s, v0.4s
        umlal2  v19.2d, v11.4s, v11.4s
        umlal2  v18.2d, v11.4s, v11.4s
        umlal2  v19.2d, v2.4s, v2.4s
        umlal2  v18.2d, v3.4s, v3.4s
        umlal2  v18.2d, v9.4s, v9.4s
        umlsl   v13.2d, v8.2s, v8.2s
        umlsl   v12.2d, v4.2s, v4.2s
        umlsl2  v15.2d, v8.4s, v8.4s
        umlsl2  v14.2d, v4.4s, v4.4s
        umlsl   v17.2d, v0.2s, v0.2s
        umlsl   v16.2d, v1.2s, v1.2s
        umlsl2  v18.2d, v0.4s, v0.4s
        umlsl2  v19.2d, v1.4s, v1.4s
        ext     v20.16b, v11.16b, v11.16b, #8
        umull   v21.2d, v9.2s, v20.2s
        umull   v22.2d, v9.2s, v20.2s
        umull   v23.2d, v10.2s, v20.2s
        umull   v24.2d, v10.2s, v20.2s
        umull   v25.2d, v11.2s, v20.2s
        umull   v26.2d, v11.2s, v20.2s
        umull   v20.2d, v7.2s, v20.2s
        ext     v11.16b, v10.16b, v11.16b, #8
        umlal2  v21.2d, v9.4s, v11.4s
        umlal2  v22.2d, v9.4s, v11.4s
        umlal   v21.2d, v10.2s, v11.2s
        umlal   v22.2d, v10.2s, v11.2s
        umlal2  v23.2d, v10.4s, v11.4s
        umlal2  v24.2d, v10.4s, v11.4s
        umlal   v26.2d, v7.2s, v11.2s
        umlal2  v20.2d, v7.4s, v11.4s
        umlal   v20.2d, v9.2s, v11.2s
        ext     v11.16b, v5.16b, v2.16b, #8
        umlal   v21.2d, v5.2s, v11.2s
        umlal2  v23.2d, v5.4s, v11.4s
        ext     v11.16b, v3.16b, v3.16b, #8
        umlal   v22.2d, v2.2s, v11.2s
        umlal   v24.2d, v6.2s, v11.2s
        umlal   v26.2d, v3.2s, v11.2s
        umull   v11.2d, v5.2s, v11.2s
        ext     v3.16b, v6.16b, v3.16b, #8
        umlal2  v22.2d, v2.4s, v3.4s
        umlal   v22.2d, v6.2s, v3.2s
        umlal2  v24.2d, v6.4s, v3.4s
        umlal   v25.2d, v5.2s, v3.2s
        umlal2  v11.2d, v5.4s, v3.4s
        umlal   v11.2d, v2.2s, v3.2s
        ext     v3.16b, v7.16b, v9.16b, #8
        umlal   v22.2d, v7.2s, v3.2s
        umlal2  v24.2d, v7.4s, v3.4s
        ext     v3.16b, v2.16b, v6.16b, #8
        umlal   v23.2d, v5.2s, v3.2s
        umlal2  v25.2d, v5.4s, v3.4s
        umlal   v25.2d, v2.2s, v3.2s
        umlal2  v11.2d, v2.4s, v3.4s
        ext     v2.16b, v9.16b, v10.16b, #8
        umlal   v24.2d, v7.2s, v2.2s
        umlal2  v26.2d, v7.4s, v2.4s
        umlal   v26.2d, v9.2s, v2.2s
        umlal2  v20.2d, v9.4s, v2.4s
        ext     v2.16b, v8.16b, v0.16b, #8
        umlal   v21.2d, v8.2s, v2.2s
        umlal2  v23.2d, v8.4s, v2.4s
        umlsl   v22.2d, v8.2s, v2.2s
        umlsl2  v24.2d, v8.4s, v2.4s
        ext     v2.16b, v1.16b, v5.16b, #8
        umlal   v11.2d, v8.2s, v2.2s
        umlsl   v21.2d, v0.2s, v2.2s
        umlsl   v23.2d, v4.2s, v2.2s
        umlsl   v25.2d, v1.2s, v2.2s
        umlsl   v20.2d, v8.2s, v2.2s
        ext     v1.16b, v4.16b, v1.16b, #8
        umlal   v25.2d, v8.2s, v1.2s
        umlal2  v11.2d, v8.4s, v1.4s
        umlal   v11.2d, v0.2s, v1.2s
        umlsl2  v21.2d, v0.4s, v1.4s
        umlsl   v21.2d, v4.2s, v1.2s
        umlsl2  v23.2d, v4.4s, v1.4s
        umlsl   v26.2d, v8.2s, v1.2s
        umlsl2  v20.2d, v8.4s, v1.4s
        umlsl   v20.2d, v0.2s, v1.2s
        ext     v1.16b, v0.16b, v4.16b, #8
        umlal   v23.2d, v8.2s, v1.2s
        umlal2  v25.2d, v8.4s, v1.4s
        umlal   v25.2d, v0.2s, v1.2s
        umlal2  v11.2d, v0.4s, v1.4s
        umlsl   v24.2d, v8.2s, v1.2s
        umlsl2  v26.2d, v8.4s, v1.4s
        umlsl   v26.2d, v0.2s, v1.2s
        umlsl2  v20.2d, v0.4s, v1.4s
        add     v0.2d, v21.2d, v21.2d
        add     v1.2d, v22.2d, v22.2d
        add     v2.2d, v23.2d, v23.2d
        add     v3.2d, v24.2d, v24.2d
        add     v4.2d, v25.2d, v25.2d
        add     v5.2d, v26.2d, v26.2d
        add     v6.2d, v20.2d, v20.2d
        add     v7.2d, v11.2d, v11.2d
        movi    v8.2d, #0xffffffff
        ushr    v8.2d, v8.2d, #4
        usra    v0.2d, v12.2d, #28
        and     v9.16b, v12.16b, v8.16b
        usra    v1.2d, v13.2d, #28
        and     v10.16b, v13.16b, v8.16b
        usra    v14.2d, v0.2d, #28
        and     v0.16b, v0.16b, v8.16b
        usra    v15.2d, v1.2d, #28
        and     v1.16b, v1.16b, v8.16b
        usra    v2.2d, v14.2d, #28
        and     v11.16b, v14.16b, v8.16b
        usra    v3.2d, v15.2d, #28
        and     v12.16b, v15.16b, v8.16b
        usra    v16.2d, v2.2d, #28
        and     v2.16b, v2.16b, v8.16b
        usra    v17.2d, v3.2d, #28
        and     v3.16b, v3.16b, v8.16b
        usra    v4.2d, v16.2d, #28
        and     v13.16b, v16.16b, v8.16b
        usra    v5.2d, v17.2d, #28
        and     v14.16b, v17.16b, v8.16b
        usra    v19.2d, v4.2d, #28
        and     v4.16b, v4.16b, v8.16b
        usra    v18.2d, v5.2d, #28
        and     v5.16b, v5.16b, v8.16b
        usra    v7.2d, v19.2d, #28
        and     v15.16b, v19.16b, v8.16b
        usra    v6.2d, v18.2d, #28
        and     v16.16b, v18.16b, v8.16b
        usra    v10.2d, v7.2d, #28
        usra    v10.2d, v6.2d, #28
        usra    v9.2d, v6.2d, #28
        and     v7.16b, v7.16b, v8.16b
        and     v6.16b, v6.16b, v8.16b
        usra    v0.2d, v9.2d, #28
        and     v9.16b, v9.16b, v8.16b
        usra    v1.2d, v10.2d, #28
        and     v8.16b, v10.16b, v8.16b
        uzp1    v0.4s, v9.4s, v0.4s
        uzp1    v2.4s, v11.4s, v2.4s
        uzp1    v4.4s, v13.4s, v4.4s
        uzp1    v7.4s, v15.4s, v7.4s
        uzp1    v1.4s, v8.4s, v1.4s
        uzp1    v3.4s, v12.4s, v3.4s
        uzp1    v5.4s, v14.4s, v5.4s
        uzp1    v6.4s, v16.4s, v6.4s
        stp     q0, q2, [sp, #0]
        stp     q4, q7, [sp, #32]
        stp     q1, q3, [sp, #64]
        stp     q5, q6, [sp, #96]
        ldp     q0, q1, [x0, #0]
        ldp     q2, q3, [x0, #32]
        ldp     q4, q5, [x0, #64]
        ldp     q6, q7, [x0, #96]
        ldp     q8, q9, [x0, #128]
        ldp     q10, q11, [x0, #160]
        add     v0.4s, v0.4s, v4.4s
        add     v1.4s, v1.4s, v5.4s
        add     v2.4s, v2.4s, v6.4s
        add     v3.4s, v3.4s, v7.4s
        zip1    v4.4s, v8.4s, v0.4s
        zip2    v0.4s, v8.4s, v0.4s
        zip1    v5.4s, v9.4s, v1.4s
        zip2    v1.4s, v9.4s, v1.4s
        zip1    v6.4s, v10.4s, v2.4s
        zip2    v2.4s, v10.4s, v2.4s
        zip1    v7.4s, v11.4s, v3.4s
        zip2    v3.4s, v11.4s, v3.4s
        add     v8.4s, v4.4s, v6.4s
        add     v9.4s, v0.4s, v2.4s
        add     v10.4s, v5.4s, v7.4s
        add     v11.4s, v1.4s, v3.4s
        umull2  v12.2d, v8.4s, v11.4s
        umull2  v13.2d, v8.4s, v11.4s
        umlal   v12.2d, v9.2s, v11.2s
        umlal   v13.2d, v9.2s, v11.2s
        umull2  v14.2d, v9.4s, v11.4s
        umull2  v15.2d, v9.4s, v11.4s
        umlal   v14.2d, v10.2s, v11.2s
        umlal   v15.2d, v10.2s, v11.2s
        umull2  v16.2d, v10.4s, v11.4s
        umull2  v17.2d, v10.4s, v11.4s
        umull   v18.2d, v8.2s, v11.2s
        umlal2  v12.2d, v9.4s, v10.4s
        umlal2  v13.2d, v9.4s, v10.4s
        umlal   v17.2d, v8.2s, v10.2s
        umlal2  v18.2d, v8.4s, v10.4s
        umlal   v18.2d, v9.2s, v10.2s
        umlal2  v13.2d, v6.4s, v3.4s
        umlal   v13.2d, v2.2s, v3.2s
        umlal2  v15.2d, v2.4s, v3.4s
        umlal   v15.2d, v7.2s, v3.2s
        umlal2  v17.2d, v7.4s, v3.4s
        umull   v19.2d, v6.2s, v3.2s
        umlal2  v13.2d, v2.4s, v7.4s
        umlal   v16.2d, v6.2s, v7.2s
        umlal2  v19.2d, v6.4s, v7.4s
        umlal   v19.2d, v2.2s, v7.2s
        umlal   v14.2d, v6.2s, v2.2s
        umlal2  v16.2d, v6.4s, v2.4s
        umlal   v15.2d, v8.2s, v9.2s
        umlal2  v17.2d, v8.4s, v9.4s
        umlal   v19.2d, v4.2s, v1.2s
        umlsl2  v12.2d, v4.4s, v1.4s
        umlsl   v12.2d, v0.2s, v1.2s
        umlsl2  v14.2d, v0.4s, v1.4s
        umlsl   v14.2d, v5.2s, v1.2s
        umlsl2  v16.2d, v5.4s, v1.4s
        umlsl   v18.2d, v4.2s, v1.2s
        umlal   v16.2d, v4.2s, v5.2s
        umlal2  v19.2d, v4.4s, v5.4s
        umlal   v19.2d, v0.2s, v5.2s
        umlsl2  v12.2d, v0.4s, v5.4s
        umlsl   v17.2d, v4.2s, v5.2s
        umlsl2  v18.2d, v4.4s, v5.4s
        umlsl   v18.2d, v0.2s, v5.2s
        umlal   v14.2d, v4.2s, v0.2s
        umlal2  v16.2d, v4.4s, v0.4s
        umlsl   v15.2d, v4.2s, v0.2s
        umlsl2  v17.2d, v4.4s, v0.4s
        add     v12.2d, v12.2d, v12.2d
        add     v13.2d, v13.2d, v13.2d
        add     v14.2d, v14.2d, v14.2d
        add     v15.2d, v15.2d, v15.2d
        add     v16.2d, v16.2d, v16.2d
        add     v17.2d, v17.2d, v17.2d
        add     v18.2d, v18.2d, v18.2d
        add     v19.2d, v19.2d, v19.2d
        umlal   v12.2d, v4.2s, v4.2s
        umlal   v12.2d, v10.2s, v10.2s
        umlal   v13.2d, v10.2s, v10.2s
        umlal   v12.2d, v6.2s, v6.2s
        umlal   v13.2d, v7.2s, v7.2s
        umlal   v13.2d, v8.2s, v8.2s
        umlal2  v14.2d, v4.4s, v4.4s
        umlal2  v14.2d, v10.4s, v10.4s
        umlal2  v15.2d, v10.4s, v10.4s
        umlal2  v14.2d, v6.4s, v6.4s
        umlal2  v15.2d, v7.4s, v7.4s
        umlal2  v15.2d, v8.4s, v8.4s
        umlal   v16.2d, v0.2s, v0.2s
        umlal   v16.2d, v11.2s, v11.2s
        umlal   v17.2d, v11.2s, v11.2s
        umlal   v16.2d, v2.2s, v2.2s
        umlal   v17.2d, v3.2s, v3.2s
        umlal   v17.2d, v9.2s, v9.2s
        umlal2  v19.2d, v0.4s, v0.4s
        umlal2  v19.2d, v11.4s, v11.4s
        umlal2  v18.2d, v11.4s, v11.4s
        umlal2  v19.2d, v2.4s, v2.4s
        umlal2  v18.2d, v3.4s, v3.4s
        umlal2  v18.2d, v9.4s, v9.4s
        umlsl   v13.2d, v4.2s, v4.2s
        umlsl   v12.2d, v5.2s, v5.2s
        umlsl2  v15.2d, v4.4s, v4.4s
        umlsl2  v14.2d, v5.4s, v5.4s
        umlsl   v17.2d, v0.2s, v0.2s
        umlsl   v16.2d, v1.2s, v1.2s
        umlsl2  v18.2d, v0.4s, v0.4s
        umlsl2  v19.2d, v1.4s, v1.4s
        ext     v20.16b, v11.16b, v11.16b, #8
        umull   v21.2d, v9.2s, v20.2s
        umull   v22.2d, v9.2s, v20.2s
        umull   v23.2d, v10.2s, v20.2s
        umull   v24.2d, v10.2s, v20.2s
        umull   v25.2d, v11.2s, v20.2s
        umull   v26.2d, v11.2s, v20.2s
        umull   v20.2d, v8.2s, v20.2s
        ext     v11.16b, v10.16b, v11.16b, #8
        umlal2  v21.2d, v9.4s, v11.4s
        umlal2  v22.2d, v9.4s, v11.4s
        umlal   v21.2d, v10.2s, v11.2s
        umlal   v22.2d, v10.2s, v11.2s
        umlal2  v23.2d, v10.4s, v11.4s
        umlal2  v24.2d, v10.4s, v11.4s
        umlal   v26.2d, v8.2s, v11.2s
        umlal2  v20.2d, v8.4s, v11.4s
        umlal   v20.2d, v9.2s, v11.2s
        ext     v11.16b, v6.16b, v2.16b, #8
        umlal   v21.2d, v6.2s, v11.2s
        umlal2  v23.2d, v6.4s, v11.4s
        ext     v11.16b, v3.16b, v3.16b, #8
        umlal   v22.2d, v2.2s, v11.2s
        umlal   v24.2d, v7.2s, v11.2s
        umlal   v26.2d, v3.2s, v11.2s
        umull   v11.2d, v6.2s, v11.2s
        ext     v3.16b, v7.16b, v3.16b, #8
        umlal2  v22.2d, v2.4s, v3.4s
        umlal   v22.2d, v7.2s, v3.2s
        umlal2  v24.2d, v7.4s, v3.4s
        umlal   v25.2d, v6.2s, v3.2s
        umlal2  v11.2d, v6.4s, v3.4s
        umlal   v11.2d, v2.2s, v3.2s
        ext     v3.16b, v8.16b, v9.16b, #8
        umlal   v22.2d, v8.2s, v3.2s
        umlal2  v24.2d, v8.4s, v3.4s
        ext     v3.16b, v2.16b, v7.16b, #8
        umlal   v23.2d, v6.2s, v3.2s
        umlal2  v25.2d, v6.4s, v3.4s
        umlal   v25.2d, v2.2s, v3.2s
        umlal2  v11.2d, v2.4s, v3.4s
        ext     v2.16b, v9.16b, v10.16b, #8
        umlal   v24.2d, v8.2s, v2.2s
        umlal2  v26.2d, v8.4s, v2.4s
        umlal   v26.2d, v9.2s, v2.2s
        umlal2  v20.2d, v9.4s, v2.4s
        ext     v2.16b, v4.16b, v0.16b, #8
        umlal   v21.2d, v4.2s, v2.2s
        umlal2  v23.2d, v4.4s, v2.4s
        umlsl   v22.2d, v4.2s, v2.2s
        umlsl2  v24.2d, v4.4s, v2.4s
        ext     v2.16b, v1.16b, v6.16b, #8
        umlal   v11.2d, v4.2s, v2.2s
        umlsl   v21.2d, v0.2s, v2.2s
        umlsl   v23.2d, v5.2s, v2.2s
        umlsl   v25.2d, v1.2s, v2.2s
        umlsl   v20.2d, v4.2s, v2.2s
        ext     v1.16b, v5.16b, v1.16b, #8
        umlal   v25.2d, v4.2s, v1.2s
        umlal2  v11.2d, v4.4s, v1.4s
        umlal   v11.2d, v0.2s, v1.2s
        umlsl2  v21.2d, v0.4s, v1.4s
        umlsl   v21.2d, v5.2s, v1.2s
        umlsl2  v23.2d, v5.4s, v1.4s
        umlsl   v26.2d, v4.2s, v1.2s
        umlsl2  v20.2d, v4.4s, v1.4s
        umlsl   v20.2d, v0.2s, v1.2s
        ext     v1.16b, v0.16b, v5.16b, #8
        umlal   v23.2d, v4.2s, v1.2s
        umlal2  v25.2d, v4.4s, v1.4s
        umlal   v25.2d, v0.2s, v1.2s
        umlal2  v11.2d, v0.4s, v1.4s
        umlsl   v24.2d, v4.2s, v1.2s
        umlsl2  v26.2d, v4.4s, v1.4s
        umlsl   v26.2d, v0.2s, v1.2s
        umlsl2  v20.2d, v0.4s, v1.4s
        add     v0.2d, v21.2d, v21.2d
        add     v1.2d, v22.2d, v22.2d
        add     v2.2d, v23.2d, v23.2d
        add     v3.2d, v24.2d, v24.2d
        add     v4.2d, v25.2d, v25.2d
        add     v5.2d, v26.2d, v26.2d
        add     v6.2d, v20.2d, v20.2d
        add     v7.2d, v11.2d, v11.2d
        movi    v8.2d, #0xffffffff
        ushr    v8.2d, v8.2d, #4
        usra    v0.2d, v12.2d, #28
        and     v9.16b, v12.16b, v8.16b
        usra    v1.2d, v13.2d, #28
        and     v10.16b, v13.16b, v8.16b
        usra    v14.2d, v0.2d, #28
        and     v0.16b, v0.16b, v8.16b
        usra    v15.2d, v1.2d, #28
        and     v1.16b, v1.16b, v8.16b
        usra    v2.2d, v14.2d, #28
        and     v11.16b, v14.16b, v8.16b
        usra    v3.2d, v15.2d, #28
        and     v12.16b, v15.16b, v8.16b
        usra    v16.2d, v2.2d, #28
        and     v2.16b, v2.16b, v8.16b
        usra    v17.2d, v3.2d, #28
        and     v3.16b, v3.16b, v8.16b
        usra    v4.2d, v16.2d, #28
        and     v13.16b, v16.16b, v8.16b
        usra    v5.2d, v17.2d, #28
        and     v14.16b, v17.16b, v8.16b
        usra    v19.2d, v4.2d, #28
        and     v4.16b, v4.16b, v8.16b
        usra    v18.2d, v5.2d, #28
        and     v5.16b, v5.16b, v8.16b
        usra    v7.2d, v19.2d, #28
        and     v15.16b, v19.16b, v8.16b
        usra    v6.2d, v18.2d, #28
        and     v16.16b, v18.16b, v8.16b
        usra    v10.2d, v7.2d, #28
        usra    v10.2d, v6.2d, #28
        usra    v9.2d, v6.2d, #28
        and     v7.16b, v7.16b, v8.16b
        and     v6.16b, v6.16b, v8.16b
        usra    v0.2d, v9.2d, #28
        and     v9.16b, v9.16b, v8.16b
        usra    v1.2d, v10.2d, #28
        and     v8.16b, v10.16b, v8.16b
        uzp1    v0.4s, v9.4s, v0.4s
        uzp1    v2.4s, v11.4s, v2.4s
        uzp1    v4.4s, v13.4s, v4.4s
        uzp1    v7.4s, v15.4s, v7.4s
        uzp1    v1.4s, v8.4s, v1.4s
        uzp1    v3.4s, v12.4s, v3.4s
        uzp1    v5.4s, v14.4s, v5.4s
        uzp1    v6.4s, v16.4s, v6.4s
        ldp     q8, q9, [sp, #0]
        ldp     q10, q11, [sp, #32]
        ldp     q12, q13, [sp, #64]
        ldp     q14, q15, [sp, #96]
        movi    v16.2d, #0xffffffffffffffff
        ushr    v17.4s, v16.4s, #4
        shl     v17.4s, v17.4s, #1
        ushr    v16.4s, v16.4s, #5
        shl     v16.4s, v16.4s, #2
        zip1    v16.2d, v16.2d, v17.2d
        shl     v18.4s, v17.4s, #1
        shl     v19.4s, v16.4s, #1
        rev64   v20.4s, v8.4s
        add     v21.4s, v8.4s, v20.4s
        add     v22.4s, v0.4s, v18.4s
        sub     v22.4s, v22.4s, v21.4s
        trn2    v21.4s, v22.4s, v21.4s
        add     v0.4s, v0.4s, v22.4s
        add     v20.4s, v20.4s, v17.4s
        sub     v8.4s, v20.4s, v8.4s
        trn1    v0.4s, v0.4s, v8.4s
        rev64   v8.4s, v9.4s
        add     v20.4s, v9.4s, v8.4s
        add     v22.4s, v2.4s, v18.4s
        sub     v22.4s, v22.4s, v20.4s
        trn2    v20.4s, v22.4s, v20.4s
        add     v2.4s, v2.4s, v22.4s
        add     v8.4s, v8.4s, v17.4s
        sub     v8.4s, v8.4s, v9.4s
        trn1    v2.4s, v2.4s, v8.4s
        rev64   v8.4s, v10.4s
        add     v9.4s, v10.4s, v8.4s
        add     v22.4s, v4.4s, v18.4s
        sub     v22.4s, v22.4s, v9.4s
        trn2    v9.4s, v22.4s, v9.4s
        add     v4.4s, v4.4s, v22.4s
        add     v8.4s, v8.4s, v17.4s
        sub     v8.4s, v8.4s, v10.4s
        trn1    v4.4s, v4.4s, v8.4s
        rev64   v8.4s, v11.4s
        add     v10.4s, v11.4s, v8.4s
        add     v22.4s, v7.4s, v18.4s
        sub     v22.4s, v22.4s, v10.4s
        trn2    v10.4s, v22.4s, v10.4s
        add     v7.4s, v7.4s, v22.4s
        add     v8.4s, v8.4s, v17.4s
        sub     v8.4s, v8.4s, v11.4s
        trn1    v7.4s, v7.4s, v8.4s
        rev64   v8.4s, v12.4s
        add     v11.4s, v12.4s, v8.4s
        add     v19.4s, v1.4s, v19.4s
        sub     v19.4s, v19.4s, v11.4s
        trn2    v11.4s, v19.4s, v11.4s
        add     v1.4s, v1.4s, v19.4s
        add     v8.4s, v8.4s, v16.4s
        sub     v8.4s, v8.4s, v12.4s
        trn1    v1.4s, v1.4s, v8.4s
        rev64   v8.4s, v13.4s
        add     v12.4s, v13.4s, v8.4s
        add     v16.4s, v3.4s, v18.4s
        sub     v16.4s, v16.4s, v12.4s
        trn2    v12.4s, v16.4s, v12.4s
        add     v3.4s, v3.4s, v16.4s
        add     v8.4s, v8.4s, v17.4s
        sub     v8.4s, v8.4s, v13.4s
        trn1    v3.4s, v3.4s, v8.4s
        rev64   v8.4s, v14.4s
        add     v13.4s, v14.4s, v8.4s
        add     v16.4s, v5.4s, v18.4s
        sub     v16.4s, v16.4s, v13.4s
        trn2    v13.4s, v16.4s, v13.4s
        add     v5.4s, v5.4s, v16.4s
        add     v8.4s, v8.4s, v17.4s
        sub     v8.4s, v8.4s, v14.4s
        trn1    v5.4s, v5.4s, v8.4s
        rev64   v8.4s, v15.4s
        add     v14.4s, v15.4s, v8.4s
        add     v16.4s, v6.4s, v18.4s
        sub     v16.4s, v16.4s, v14.4s
        trn2    v14.4s, v16.4s, v14.4s
        add     v6.4s, v6.4s, v16.4s
        add     v8.4s, v8.4s, v17.4s
        sub     v8.4s, v8.4s, v15.4s
        trn1    v6.4s, v6.4s, v8.4s
        movi    v8.2d, #0xffffffffffffffff
        ushr    v8.4s, v8.4s, #4
        ushr    v15.4s, v0.4s, #28
        ushr    v16.4s, v2.4s, #28
        ushr    v17.4s, v4.4s, #28
        ushr    v18.4s, v7.4s, #28
        ushr    v19.4s, v1.4s, #28
        ushr    v22.4s, v3.4s, #28
        ushr    v23.4s, v5.4s, #28
        ushr    v24.4s, v6.4s, #28
        and     v0.16b, v0.16b, v8.16b
        and     v2.16b, v2.16b, v8.16b
        and     v4.16b, v4.16b, v8.16b
        and     v7.16b, v7.16b, v8.16b
        and     v1.16b, v1.16b, v8.16b
        and     v3.16b, v3.16b, v8.16b
        and     v5.16b, v5.16b, v8.16b
        and     v6.16b, v6.16b, v8.16b
        ext     v8.16b, v24.16b, v15.16b, #8
        add     v0.4s, v0.4s, v8.4s
        ext     v8.16b, v15.16b, v16.16b, #8
        add     v2.4s, v2.4s, v8.4s
        ext     v8.16b, v16.16b, v17.16b, #8
        add     v4.4s, v4.4s, v8.4s
        ext     v8.16b, v17.16b, v18.16b, #8
        add     v7.4s, v7.4s, v8.4s
        add     v8.4s, v18.4s, v24.4s
        ext     v8.16b, v8.16b, v19.16b, #8
        add     v1.4s, v1.4s, v8.4s
        ext     v8.16b, v19.16b, v22.16b, #8
        add     v3.4s, v3.4s, v8.4s
        ext     v8.16b, v22.16b, v23.16b, #8
        add     v5.4s, v5.4s, v8.4s
        ext     v8.16b, v23.16b, v24.16b, #8
        add     v6.4s, v6.4s, v8.4s
        add     x4, sp, #1952
        add     v8.4s, v0.4s, v1.4s
        add     v15.4s, v2.4s, v3.4s
        add     v16.4s, v4.4s, v5.4s
        add     v17.4s, v7.4s, v6.4s
        add     v18.4s, v8.4s, v1.4s
        add     v19.4s, v15.4s, v3.4s
        add     v22.4s, v16.4s, v5.4s
        add     v23.4s, v17.4s, v6.4s
        stp     q0, q2, [x4, #-112]
        stp     q4, q7, [x4, #-80]
        stp     q1, q3, [x4, #-48]
        stp     q5, q6, [x4, #-16]
        stp     q8, q15, [x4, #32]
        stp     q16, q17, [x4, #64]
        stp     q18, q19, [x4, #112]
        stp     q22, q23, [x4, #144]
        movi    v0.2d, #0xffffffffffffffff
        ushr    v0.4s, v0.4s, #4
        ushr    v1.4s, v21.4s, #28
        ushr    v2.4s, v20.4s, #28
        ushr    v3.4s, v9.4s, #28
        ushr    v4.4s, v10.4s, #28
        ushr    v5.4s, v11.4s, #28
        ushr    v6.4s, v12.4s, #28
        ushr    v7.4s, v13.4s, #28
        ushr    v8.4s, v14.4s, #28
        and     v15.16b, v21.16b, v0.16b
        and     v16.16b, v20.16b, v0.16b
        and     v9.16b, v9.16b, v0.16b
        and     v10.16b, v10.16b, v0.16b
        and     v11.16b, v11.16b, v0.16b
        and     v12.16b, v12.16b, v0.16b
        and     v13.16b, v13.16b, v0.16b
        and     v0.16b, v14.16b, v0.16b
        ext     v14.16b, v8.16b, v1.16b, #8
        add     v14.4s, v15.4s, v14.4s
        ext     v1.16b, v1.16b, v2.16b, #8
        add     v1.4s, v16.4s, v1.4s
        ext     v2.16b, v2.16b, v3.16b, #8
        add     v2.4s, v9.4s, v2.4s
        ext     v3.16b, v3.16b, v4.16b, #8
        add     v3.4s, v10.4s, v3.4s
        add     v4.4s, v4.4s, v8.4s
        ext     v4.16b, v4.16b, v5.16b, #8
        add     v4.4s, v11.4s, v4.4s
        ext     v5.16b, v5.16b, v6.16b, #8
        add     v5.4s, v12.4s, v5.4s
        ext     v6.16b, v6.16b, v7.16b, #8
        add     v6.4s, v13.4s, v6.4s
        ext     v7.16b, v7.16b, v8.16b, #8
        add     v0.4s, v0.4s, v7.4s
        stp     q14, q1, [sp, #128]
        stp     q2, q3, [sp, #160]
        stp     q4, q5, [sp, #192]
        stp     q6, q0, [sp, #224]
        ldur    q7, [x4, #-112]
        umull   v8.2d, v14.2s, v7.2s
        umull2  v9.2d, v14.4s, v7.4s
        umlal   v9.2d, v1.2s, v7.2s
        umull2  v10.2d, v1.4s, v7.4s
        umlal   v10.2d, v2.2s, v7.2s
        umull2  v11.2d, v2.4s, v7.4s
        umlal   v11.2d, v3.2s, v7.2s
        ldur    q7, [x4, #-48]
        umull   v12.2d, v4.2s, v7.2s
        umlal2  v8.2d, v3.4s, v7.4s
        umull2  v13.2d, v4.4s, v7.4s
        umlal   v13.2d, v5.2s, v7.2s
        umull2  v15.2d, v5.4s, v7.4s
        umlal   v15.2d, v6.2s, v7.2s
        umull2  v16.2d, v6.4s, v7.4s
        umlal   v16.2d, v0.2s, v7.2s
        ldr     q7, [x4, #0]
        umlal2  v8.2d, v14.4s, v7.4s
        umlal   v8.2d, v1.2s, v7.2s
        umlal2  v9.2d, v1.4s, v7.4s
        umlal   v9.2d, v2.2s, v7.2s
        umlal2  v10.2d, v2.4s, v7.4s
        umlal   v10.2d, v3.2s, v7.2s
        umlal   v16.2d, v4.2s, v7.2s
        umlal2  v11.2d, v3.4s, v7.4s
        ldr     q7, [x4, #80]
        umlal2  v12.2d, v4.4s, v7.4s
        umlal   v12.2d, v5.2s, v7.2s
        umlal2  v13.2d, v5.4s, v7.4s
        umlal   v13.2d, v6.2s, v7.2s
        umlal2  v15.2d, v6.4s, v7.4s
        umlal   v15.2d, v0.2s, v7.2s
        umlal2  v16.2d, v0.4s, v7.4s
        ldur    q7, [x4, #-16]
        umlal2  v8.2d, v1.4s, v7.4s
        umlal   v8.2d, v2.2s, v7.2s
        umlal2  v9.2d, v2.4s, v7.4s
        umlal   v9.2d, v3.2s, v7.2s
        umlal   v15.2d, v4.2s, v7.2s
        umlal2  v10.2d, v3.4s, v7.4s
        umlal2  v16.2d, v4.4s, v7.4s
        umlal   v16.2d, v5.2s, v7.2s
        ldr     q7, [x4, #64]
        umlal2  v12.2d, v5.4s, v7.4s
        umlal   v12.2d, v6.2s, v7.2s
        umlal2  v13.2d, v6.4s, v7.4s
        umlal   v13.2d, v0.2s, v7.2s
        umlal2  v15.2d, v0.4s, v7.4s
        ldur    q7, [x4, #-32]
        umlal2  v8.2d, v2.4s, v7.4s
        umlal   v8.2d, v3.2s, v7.2s
        umlal   v13.2d, v4.2s, v7.2s
        umlal2  v9.2d, v3.4s, v7.4s
        umlal2  v15.2d, v4.4s, v7.4s
        umlal   v15.2d, v5.2s, v7.2s
        umlal2  v16.2d, v5.4s, v7.4s
        umlal   v16.2d, v6.2s, v7.2s
        ldr     q7, [x4, #48]
        umlal2  v12.2d, v6.4s, v7.4s
        umlal   v12.2d, v0.2s, v7.2s
        umlal2  v13.2d, v0.4s, v7.4s
        ldr     q7, [x4, #32]
        umlal2  v12.2d, v0.4s, v7.4s
        ldur    q7, [x4, #-96]
        umlal   v9.2d, v14.2s, v7.2s
        umlal2  v10.2d, v14.4s, v7.4s
        umlal   v10.2d, v1.2s, v7.2s
        umlal2  v11.2d, v1.4s, v7.4s
        umlal   v11.2d, v2.2s, v7.2s
        ldur    q7, [x4, #-80]
        umlal   v10.2d, v14.2s, v7.2s
        umlal2  v11.2d, v14.4s, v7.4s
        umlal   v11.2d, v1.2s, v7.2s
        ldur    q7, [x4, #-64]
        umlal   v11.2d, v14.2s, v7.2s
        add     v7.2d, v12.2d, v8.2d
        add     v12.2d, v13.2d, v9.2d
        add     v13.2d, v15.2d, v10.2d
        add     v15.2d, v16.2d, v11.2d
        ldr     q16, [x4, #32]
        add     v17.4s, v14.4s, v4.4s
        add     v18.4s, v1.4s, v5.4s
        add     v19.4s, v2.4s, v6.4s
        add     v20.4s, v3.4s, v0.4s
        umull   v21.2d, v17.2s, v16.2s
        umull2  v22.2d, v17.4s, v16.4s
        umlal   v22.2d, v18.2s, v16.2s
        umull2  v23.2d, v18.4s, v16.4s
        umlal   v23.2d, v19.2s, v16.2s
        umull2  v24.2d, v19.4s, v16.4s
        umlal   v24.2d, v20.2s, v16.2s
        ldr     q16, [x4, #160]
        umlal2  v21.2d, v17.4s, v16.4s
        umlal   v21.2d, v18.2s, v16.2s
        umlal2  v22.2d, v18.4s, v16.4s
        umlal   v22.2d, v19.2s, v16.2s
        umlal2  v23.2d, v19.4s, v16.4s
        umlal   v23.2d, v20.2s, v16.2s
        umlal2  v24.2d, v20.4s, v16.4s
        ldr     q16, [x4, #144]
        umlal2  v21.2d, v18.4s, v16.4s
        umlal   v21.2d, v19.2s, v16.2s
        umlal2  v22.2d, v19.4s, v16.4s
        umlal   v22.2d, v20.2s, v16.2s
        umlal2  v23.2d, v20.4s, v16.4s
        ldr     q16, [x4, #128]
        umlal2  v21.2d, v19.4s, v16.4s
        umlal   v21.2d, v20.2s, v16.2s
        umlal2  v22.2d, v20.4s, v16.4s
        ldr     q16, [x4, #112]
        umlal2  v21.2d, v20.4s, v16.4s
        ldr     q16, [x4, #48]
        umlal   v22.2d, v17.2s, v16.2s
        umlal2  v23.2d, v17.4s, v16.4s
        umlal   v23.2d, v18.2s, v16.2s
        umlal2  v24.2d, v18.4s, v16.4s
        umlal   v24.2d, v19.2s, v16.2s
        ldr     q16, [x4, #64]
        umlal   v23.2d, v17.2s, v16.2s
        umlal2  v24.2d, v17.4s, v16.4s
        umlal   v24.2d, v18.2s, v16.2s
        ldr     q16, [x4, #80]
        umlal   v24.2d, v17.2s, v16.2s
        sub     v8.2d, v21.2d, v8.2d
        sub     v9.2d, v22.2d, v9.2d
        sub     v10.2d, v23.2d, v10.2d
        sub     v11.2d, v24.2d, v11.2d
        ldur    q16, [x4, #-104]
        umull   v21.2d, v14.2s, v16.2s
        umull2  v22.2d, v14.4s, v16.4s
        umlal   v22.2d, v1.2s, v16.2s
        umull2  v23.2d, v1.4s, v16.4s
        umlal   v23.2d, v2.2s, v16.2s
        umull2  v24.2d, v2.4s, v16.4s
        umlal   v24.2d, v3.2s, v16.2s
        ldur    q16, [x4, #-40]
        umull   v25.2d, v4.2s, v16.2s
        umlal2  v21.2d, v3.4s, v16.4s
        umull2  v26.2d, v4.4s, v16.4s
        umlal   v26.2d, v5.2s, v16.2s
        umull2  v27.2d, v5.4s, v16.4s
        umlal   v27.2d, v6.2s, v16.2s
        umull2  v28.2d, v6.4s, v16.4s
        umlal   v28.2d, v0.2s, v16.2s
        ldur    q16, [x4, #-120]
        umlal2  v21.2d, v14.4s, v16.4s
        umlal2  v22.2d, v1.4s, v16.4s
        umlal2  v23.2d, v2.4s, v16.4s
        umlal2  v24.2d, v3.4s, v16.4s
        ldur    q16, [x4, #-56]
        umlal2  v25.2d, v4.4s, v16.4s
        umlal2  v26.2d, v5.4s, v16.4s
        umlal2  v27.2d, v6.4s, v16.4s
        umlal   v24.2d, v14.2s, v16.2s
        umlal2  v28.2d, v0.4s, v16.4s
        ldur    q16, [x4, #8]
        umlal   v21.2d, v1.2s, v16.2s
        umlal   v22.2d, v2.2s, v16.2s
        umlal   v23.2d, v3.2s, v16.2s
        umlal   v28.2d, v4.2s, v16.2s
        ldur    q16, [x4, #88]
        umlal   v25.2d, v5.2s, v16.2s
        umlal   v26.2d, v6.2s, v16.2s
        umlal   v27.2d, v0.2s, v16.2s
        ldur    q16, [x4, #-8]
        umlal2  v21.2d, v1.4s, v16.4s
        umlal   v21.2d, v2.2s, v16.2s
        umlal2  v22.2d, v2.4s, v16.4s
        umlal   v22.2d, v3.2s, v16.2s
        umlal   v27.2d, v4.2s, v16.2s
        umlal2  v23.2d, v3.4s, v16.4s
        umlal2  v28.2d, v4.4s, v16.4s
        umlal   v28.2d, v5.2s, v16.2s
        ldur    q16, [x4, #72]
        umlal2  v25.2d, v5.4s, v16.4s
        umlal   v25.2d, v6.2s, v16.2s
        umlal2  v26.2d, v6.4s, v16.4s
        umlal   v26.2d, v0.2s, v16.2s
        umlal2  v27.2d, v0.4s, v16.4s
        ldur    q16, [x4, #-24]
        umlal2  v21.2d, v2.4s, v16.4s
        umlal   v21.2d, v3.2s, v16.2s
        umlal   v26.2d, v4.2s, v16.2s
        umlal2  v22.2d, v3.4s, v16.4s
        umlal2  v27.2d, v4.4s, v16.4s
        umlal   v27.2d, v5.2s, v16.2s
        umlal2  v28.2d, v5.4s, v16.4s
        umlal   v28.2d, v6.2s, v16.2s
        ldur    q3, [x4, #56]
        umlal2  v25.2d, v6.4s, v3.4s
        umlal   v25.2d, v0.2s, v3.2s
        umlal2  v26.2d, v0.4s, v3.4s
        ldur    q3, [x4, #40]
        umlal2  v25.2d, v0.4s, v3.4s
        ldur    q0, [x4, #-88]
        umlal   v22.2d, v14.2s, v0.2s
        umlal2  v23.2d, v14.4s, v0.4s
        umlal   v23.2d, v1.2s, v0.2s
        umlal2  v24.2d, v1.4s, v0.4s
        umlal   v24.2d, v2.2s, v0.2s
        ldur    q0, [x4, #-72]
        umlal   v23.2d, v14.2s, v0.2s
        umlal2  v24.2d, v14.4s, v0.4s
        umlal   v24.2d, v1.2s, v0.2s
        add     v0.2d, v25.2d, v21.2d
        add     v1.2d, v26.2d, v22.2d
        add     v2.2d, v27.2d, v23.2d
        add     v3.2d, v28.2d, v24.2d
        ldur    q4, [x4, #40]
        umull   v5.2d, v17.2s, v4.2s
        umull2  v6.2d, v17.4s, v4.4s
        umlal   v6.2d, v18.2s, v4.2s
        umull2  v14.2d, v18.4s, v4.4s
        umlal   v14.2d, v19.2s, v4.2s
        umull2  v16.2d, v19.4s, v4.4s
        umlal   v16.2d, v20.2s, v4.2s
        ldur    q4, [x4, #24]
        umlal2  v5.2d, v17.4s, v4.4s
        umlal2  v6.2d, v18.4s, v4.4s
        umlal2  v14.2d, v19.4s, v4.4s
        umlal2  v16.2d, v20.4s, v4.4s
        ldur    q4, [x4, #168]
        umlal   v5.2d, v18.2s, v4.2s
        umlal   v6.2d, v19.2s, v4.2s
        umlal   v14.2d, v20.2s, v4.2s
        ldur    q4, [x4, #152]
        umlal2  v5.2d, v18.4s, v4.4s
        umlal   v5.2d, v19.2s, v4.2s
        umlal2  v6.2d, v19.4s, v4.4s
        umlal   v6.2d, v20.2s, v4.2s
        umlal2  v14.2d, v20.4s, v4.4s
        ldur    q4, [x4, #136]
        umlal2  v5.2d, v19.4s, v4.4s
        umlal   v5.2d, v20.2s, v4.2s
        umlal2  v6.2d, v20.4s, v4.4s
        ldur    q4, [x4, #120]
        umlal2  v5.2d, v20.4s, v4.4s
        ldur    q4, [x4, #56]
        umlal   v6.2d, v17.2s, v4.2s
        umlal2  v14.2d, v17.4s, v4.4s
        umlal   v14.2d, v18.2s, v4.2s
        umlal2  v16.2d, v18.4s, v4.4s
        umlal   v16.2d, v19.2s, v4.2s
        ldur    q4, [x4, #72]
        umlal   v14.2d, v17.2s, v4.2s
        umlal2  v16.2d, v17.4s, v4.4s
        umlal   v16.2d, v18.2s, v4.2s
        ldur    q4, [x4, #88]
        umlal   v16.2d, v17.2s, v4.2s
        sub     v4.2d, v5.2d, v21.2d
        sub     v5.2d, v6.2d, v22.2d
        sub     v6.2d, v14.2d, v23.2d
        sub     v14.2d, v16.2d, v24.2d
        movi    v16.2d, #0xffffffff
        ushr    v16.2d, v16.2d, #4
        usra    v0.2d, v7.2d, #28
        and     v7.16b, v7.16b, v16.16b
        usra    v4.2d, v8.2d, #28
        and     v8.16b, v8.16b, v16.16b
        usra    v12.2d, v0.2d, #28
        and     v0.16b, v0.16b, v16.16b
        usra    v9.2d, v4.2d, #28
        and     v4.16b, v4.16b, v16.16b
        usra    v1.2d, v12.2d, #28
        and     v12.16b, v12.16b, v16.16b
        usra    v5.2d, v9.2d, #28
        and     v9.16b, v9.16b, v16.16b
        usra    v13.2d, v1.2d, #28
        and     v1.16b, v1.16b, v16.16b
        usra    v10.2d, v5.2d, #28
        and     v5.16b, v5.16b, v16.16b
        usra    v2.2d, v13.2d, #28
        and     v13.16b, v13.16b, v16.16b
        usra    v6.2d, v10.2d, #28
        and     v10.16b, v10.16b, v16.16b
        usra    v15.2d, v2.2d, #28
        and     v2.16b, v2.16b, v16.16b
        usra    v11.2d, v6.2d, #28
        and     v6.16b, v6.16b, v16.16b
        usra    v3.2d, v15.2d, #28
        and     v15.16b, v15.16b, v16.16b
        usra    v14.2d, v11.2d, #28
        and     v11.16b, v11.16b, v16.16b
        usra    v8.2d, v3.2d, #28
        usra    v8.2d, v14.2d, #28
        usra    v7.2d, v14.2d, #28
        and     v3.16b, v3.16b, v16.16b
        and     v14.16b, v14.16b, v16.16b
        usra    v0.2d, v7.2d, #28
        and     v7.16b, v7.16b, v16.16b
        usra    v4.2d, v8.2d, #28
        and     v8.16b, v8.16b, v16.16b
        uzp1    v0.4s, v7.4s, v0.4s
        uzp1    v1.4s, v12.4s, v1.4s
        uzp1    v2.4s, v13.4s, v2.4s
        uzp1    v3.4s, v15.4s, v3.4s
        uzp1    v4.4s, v8.4s, v4.4s
        uzp1    v5.4s, v9.4s, v5.4s
        uzp1    v6.4s, v10.4s, v6.4s
        uzp1    v7.4s, v11.4s, v14.4s
        uzp1    v8.4s, v0.4s, v1.4s
        uzp1    v9.4s, v2.4s, v3.4s
        uzp1    v10.4s, v4.4s, v5.4s
        uzp1    v11.4s, v6.4s, v7.4s
        stp     q8, q9, [x0, #0]
        stp     q10, q11, [x0, #32]
        uzp2    v0.4s, v0.4s, v1.4s
        uzp2    v1.4s, v2.4s, v3.4s
        uzp2    v2.4s, v4.4s, v5.4s
        uzp2    v3.4s, v6.4s, v7.4s
        stp     q0, q1, [x0, #64]
        stp     q2, q3, [x0, #96]
        ldp     q0, q1, [sp, #128]
        ldp     q2, q3, [sp, #160]
        ldp     q4, q5, [sp, #192]
        ldp     q6, q7, [sp, #224]
        rev64   v0.4s, v0.4s
        rev64   v1.4s, v1.4s
        rev64   v2.4s, v2.4s
        rev64   v3.4s, v3.4s
        rev64   v4.4s, v4.4s
        rev64   v5.4s, v5.4s
        rev64   v6.4s, v6.4s
        rev64   v7.4s, v7.4s
        ldur    q8, [x4, #-112]
        umull   v9.2d, v0.2s, v8.2s
        umull2  v10.2d, v0.4s, v8.4s
        umlal   v10.2d, v1.2s, v8.2s
        umull2  v11.2d, v1.4s, v8.4s
        umlal   v11.2d, v2.2s, v8.2s
        umull2  v12.2d, v2.4s, v8.4s
        umlal   v12.2d, v3.2s, v8.2s
        ldur    q8, [x4, #-48]
        umull   v13.2d, v4.2s, v8.2s
        umlal2  v9.2d, v3.4s, v8.4s
        umull2  v14.2d, v4.4s, v8.4s
        umlal   v14.2d, v5.2s, v8.2s
        umull2  v15.2d, v5.4s, v8.4s
        umlal   v15.2d, v6.2s, v8.2s
        umull2  v16.2d, v6.4s, v8.4s
        umlal   v16.2d, v7.2s, v8.2s
        ldr     q8, [x4, #0]
        umlal2  v9.2d, v0.4s, v8.4s
        umlal   v9.2d, v1.2s, v8.2s
        umlal2  v10.2d, v1.4s, v8.4s
        umlal   v10.2d, v2.2s, v8.2s
        umlal2  v11.2d, v2.4s, v8.4s
        umlal   v11.2d, v3.2s, v8.2s
        umlal   v16.2d, v4.2s, v8.2s
        umlal2  v12.2d, v3.4s, v8.4s
        ldr     q8, [x4, #80]
        umlal2  v13.2d, v4.4s, v8.4s
        umlal   v13.2d, v5.2s, v8.2s
        umlal2  v14.2d, v5.4s, v8.4s
        umlal   v14.2d, v6.2s, v8.2s
        umlal2  v15.2d, v6.4s, v8.4s
        umlal   v15.2d, v7.2s, v8.2s
        umlal2  v16.2d, v7.4s, v8.4s
        ldur    q8, [x4, #-16]
        umlal2  v9.2d, v1.4s, v8.4s
        umlal   v9.2d, v2.2s, v8.2s
        umlal2  v10.2d, v2.4s, v8.4s
        umlal   v10.2d, v3.2s, v8.2s
        umlal   v15.2d, v4.2s, v8.2s
        umlal2  v11.2d, v3.4s, v8.4s
        umlal2  v16.2d, v4.4s, v8.4s
        umlal   v16.2d, v5.2s, v8.2s
        ldr     q8, [x4, #64]
        umlal2  v13.2d, v5.4s, v8.4s
        umlal   v13.2d, v6.2s, v8.2s
        umlal2  v14.2d, v6.4s, v8.4s
        umlal   v14.2d, v7.2s, v8.2s
        umlal2  v15.2d, v7.4s, v8.4s
        ldur    q8, [x4, #-32]
        umlal2  v9.2d, v2.4s, v8.4s
        umlal   v9.2d, v3.2s, v8.2s
        umlal   v14.2d, v4.2s, v8.2s
        umlal2  v10.2d, v3.4s, v8.4s
        umlal2  v15.2d, v4.4s, v8.4s
        umlal   v15.2d, v5.2s, v8.2s
        umlal2  v16.2d, v5.4s, v8.4s
        umlal   v16.2d, v6.2s, v8.2s
        ldr     q8, [x4, #48]
        umlal2  v13.2d, v6.4s, v8.4s
        umlal   v13.2d, v7.2s, v8.2s
        umlal2  v14.2d, v7.4s, v8.4s
        ldr     q8, [x4, #32]
        umlal2  v13.2d, v7.4s, v8.4s
        ldur    q8, [x4, #-96]
        umlal   v10.2d, v0.2s, v8.2s
        umlal2  v11.2d, v0.4s, v8.4s
        umlal   v11.2d, v1.2s, v8.2s
        umlal2  v12.2d, v1.4s, v8.4s
        umlal   v12.2d, v2.2s, v8.2s
        ldur    q8, [x4, #-80]
        umlal   v11.2d, v0.2s, v8.2s
        umlal2  v12.2d, v0.4s, v8.4s
        umlal   v12.2d, v1.2s, v8.2s
        ldur    q8, [x4, #-64]
        umlal   v12.2d, v0.2s, v8.2s
        add     v8.2d, v13.2d, v9.2d
        add     v13.2d, v14.2d, v10.2d
        add     v14.2d, v15.2d, v11.2d
        add     v15.2d, v16.2d, v12.2d
        ldr     q16, [x4, #32]
        add     v17.4s, v0.4s, v4.4s
        add     v18.4s, v1.4s, v5.4s
        add     v19.4s, v2.4s, v6.4s
        add     v20.4s, v3.4s, v7.4s
        umull   v21.2d, v17.2s, v16.2s
        umull2  v22.2d, v17.4s, v16.4s
        umlal   v22.2d, v18.2s, v16.2s
        umull2  v23.2d, v18.4s, v16.4s
        umlal   v23.2d, v19.2s, v16.2s
        umull2  v24.2d, v19.4s, v16.4s
        umlal   v24.2d, v20.2s, v16.2s
        ldr     q16, [x4, #160]
        umlal2  v21.2d, v17.4s, v16.4s
        umlal   v21.2d, v18.2s, v16.2s
        umlal2  v22.2d, v18.4s, v16.4s
        umlal   v22.2d, v19.2s, v16.2s
        umlal2  v23.2d, v19.4s, v16.4s
        umlal   v23.2d, v20.2s, v16.2s
        umlal2  v24.2d, v20.4s, v16.4s
        ldr     q16, [x4, #144]
        umlal2  v21.2d, v18.4s, v16.4s
        umlal   v21.2d, v19.2s, v16.2s
        umlal2  v22.2d, v19.4s, v16.4s
        umlal   v22.2d, v20.2s, v16.2s
        umlal2  v23.2d, v20.4s, v16.4s
        ldr     q16, [x4, #128]
        umlal2  v21.2d, v19.4s, v16.4s
        umlal   v21.2d, v20.2s, v16.2s
        umlal2  v22.2d, v20.4s, v16.4s
        ldr     q16, [x4, #112]
        umlal2  v21.2d, v20.4s, v16.4s
        ldr     q16, [x4, #48]
        umlal   v22.2d, v17.2s, v16.2s
        umlal2  v23.2d, v17.4s, v16.4s
        umlal   v23.2d, v18.2s, v16.2s
        umlal2  v24.2d, v18.4s, v16.4s
        umlal   v24.2d, v19.2s, v16.2s
        ldr     q16, [x4, #64]
        umlal   v23.2d, v17.2s, v16.2s
        umlal2  v24.2d, v17.4s, v16.4s
        umlal   v24.2d, v18.2s, v16.2s
        ldr     q16, [x4, #80]
        umlal   v24.2d, v17.2s, v16.2s
        sub     v9.2d, v21.2d, v9.2d
        sub     v10.2d, v22.2d, v10.2d
        sub     v11.2d, v23.2d, v11.2d
        sub     v12.2d, v24.2d, v12.2d
        ldur    q16, [x4, #-104]
        umull   v21.2d, v0.2s, v16.2s
        umull2  v22.2d, v0.4s, v16.4s
        umlal   v22.2d, v1.2s, v16.2s
        umull2  v23.2d, v1.4s, v16.4s
        umlal   v23.2d, v2.2s, v16.2s
        umull2  v24.2d, v2.4s, v16.4s
        umlal   v24.2d, v3.2s, v16.2s
        ldur    q16, [x4, #-40]
        umull   v25.2d, v4.2s, v16.2s
        umlal2  v21.2d, v3.4s, v16.4s
        umull2  v26.2d, v4.4s, v16.4s
        umlal   v26.2d, v5.2s, v16.2s
        umull2  v27.2d, v5.4s, v16.4s
        umlal   v27.2d, v6.2s, v16.2s
        umull2  v28.2d, v6.4s, v16.4s
        umlal   v28.2d, v7.2s, v16.2s
        ldur    q16, [x4, #-120]
        umlal2  v21.2d, v0.4s, v16.4s
        umlal2  v22.2d, v1.4s, v16.4s
        umlal2  v23.2d, v2.4s, v16.4s
        umlal2  v24.2d, v3.4s, v16.4s
        ldur    q16, [x4, #-56]
        umlal2  v25.2d, v4.4s, v16.4s
        umlal2  v26.2d, v5.4s, v16.4s
        umlal2  v27.2d, v6.4s, v16.4s
        umlal   v24.2d, v0.2s, v16.2s
        umlal2  v28.2d, v7.4s, v16.4s
        ldur    q16, [x4, #8]
        umlal   v21.2d, v1.2s, v16.2s
        umlal   v22.2d, v2.2s, v16.2s
        umlal   v23.2d, v3.2s, v16.2s
        umlal   v28.2d, v4.2s, v16.2s
        ldur    q16, [x4, #88]
        umlal   v25.2d, v5.2s, v16.2s
        umlal   v26.2d, v6.2s, v16.2s
        umlal   v27.2d, v7.2s, v16.2s
        ldur    q16, [x4, #-8]
        umlal2  v21.2d, v1.4s, v16.4s
        umlal   v21.2d, v2.2s, v16.2s
        umlal2  v22.2d, v2.4s, v16.4s
        umlal   v22.2d, v3.2s, v16.2s
        umlal   v27.2d, v4.2s, v16.2s
        umlal2  v23.2d, v3.4s, v16.4s
        umlal2  v28.2d, v4.4s, v16.4s
        umlal   v28.2d, v5.2s, v16.2s
        ldur    q16, [x4, #72]
        umlal2  v25.2d, v5.4s, v16.4s
        umlal   v25.2d, v6.2s, v16.2s
        umlal2  v26.2d, v6.4s, v16.4s
        umlal   v26.2d, v7.2s, v16.2s
        umlal2  v27.2d, v7.4s, v16.4s
        ldur    q16, [x4, #-24]
        umlal2  v21.2d, v2.4s, v16.4s
        umlal   v21.2d, v3.2s, v16.2s
        umlal   v26.2d, v4.2s, v16.2s
        umlal2  v22.2d, v3.4s, v16.4s
        umlal2  v27.2d, v4.4s, v16.4s
        umlal   v27.2d, v5.2s, v16.2s
        umlal2  v28.2d, v5.4s, v16.4s
        umlal   v28.2d, v6.2s, v16.2s
        ldur    q3, [x4, #56]
        umlal2  v25.2d, v6.4s, v3.4s
        umlal   v25.2d, v7.2s, v3.2s
        umlal2  v26.2d, v7.4s, v3.4s
        ldur    q3, [x4, #40]
        umlal2  v25.2d, v7.4s, v3.4s
        ldur    q3, [x4, #-88]
        umlal   v22.2d, v0.2s, v3.2s
        umlal2  v23.2d, v0.4s, v3.4s
        umlal   v23.2d, v1.2s, v3.2s
        umlal2  v24.2d, v1.4s, v3.4s
        umlal   v24.2d, v2.2s, v3.2s
        ldur    q2, [x4, #-72]
        umlal   v23.2d, v0.2s, v2.2s
        umlal2  v24.2d, v0.4s, v2.4s
        umlal   v24.2d, v1.2s, v2.2s
        add     v0.2d, v25.2d, v21.2d
        add     v1.2d, v26.2d, v22.2d
        add     v2.2d, v27.2d, v23.2d
        add     v3.2d, v28.2d, v24.2d
        ldur    q4, [x4, #40]
        umull   v5.2d, v17.2s, v4.2s
        umull2  v6.2d, v17.4s, v4.4s
        umlal   v6.2d, v18.2s, v4.2s
        umull2  v7.2d, v18.4s, v4.4s
        umlal   v7.2d, v19.2s, v4.2s
        umull2  v16.2d, v19.4s, v4.4s
        umlal   v16.2d, v20.2s, v4.2s
        ldur    q4, [x4, #24]
        umlal2  v5.2d, v17.4s, v4.4s
        umlal2  v6.2d, v18.4s, v4.4s
        umlal2  v7.2d, v19.4s, v4.4s
        umlal2  v16.2d, v20.4s, v4.4s
        ldur    q4, [x4, #168]
        umlal   v5.2d, v18.2s, v4.2s
        umlal   v6.2d, v19.2s, v4.2s
        umlal   v7.2d, v20.2s, v4.2s
        ldur    q4, [x4, #152]
        umlal2  v5.2d, v18.4s, v4.4s
        umlal   v5.2d, v19.2s, v4.2s
        umlal2  v6.2d, v19.4s, v4.4s
        umlal   v6.2d, v20.2s, v4.2s
        umlal2  v7.2d, v20.4s, v4.4s
        ldur    q4, [x4, #136]
        umlal2  v5.2d, v19.4s, v4.4s
        umlal   v5.2d, v20.2s, v4.2s
        umlal2  v6.2d, v20.4s, v4.4s
        ldur    q4, [x4, #120]
        umlal2  v5.2d, v20.4s, v4.4s
        ldur    q4, [x4, #56]
        umlal   v6.2d, v17.2s, v4.2s
        umlal2  v7.2d, v17.4s, v4.4s
        umlal   v7.2d, v18.2s, v4.2s
        umlal2  v16.2d, v18.4s, v4.4s
        umlal   v16.2d, v19.2s, v4.2s
        ldur    q4, [x4, #72]
        umlal   v7.2d, v17.2s, v4.2s
        umlal2  v16.2d, v17.4s, v4.4s
        umlal   v16.2d, v18.2s, v4.2s
        ldur    q4, [x4, #88]
        umlal   v16.2d, v17.2s, v4.2s
        sub     v4.2d, v5.2d, v21.2d
        sub     v5.2d, v6.2d, v22.2d
        sub     v6.2d, v7.2d, v23.2d
        sub     v7.2d, v16.2d, v24.2d
        movi    v16.2d, #0xffffffff
        ushr    v16.2d, v16.2d, #4
        usra    v0.2d, v8.2d, #28
        and     v8.16b, v8.16b, v16.16b
        usra    v4.2d, v9.2d, #28
        and     v9.16b, v9.16b, v16.16b
        usra    v13.2d, v0.2d, #28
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
        stp     q8, q9, [x0, #128]
        stp     q10, q11, [x0, #160]
        uzp2    v0.4s, v0.4s, v1.4s
        uzp2    v1.4s, v2.4s, v3.4s
        uzp2    v2.4s, v4.4s, v5.4s
        uzp2    v3.4s, v6.4s, v7.4s
        stp     q0, q1, [x0, #192]
        stp     q2, q3, [x0, #224]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_dbl)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_add)

Ledwards448_scalarmuldouble_VARIABLE_TIME_add:
        CFI_START
        ldp     q0, q1, [x0, #256]
        ldp     q2, q3, [x0, #288]
        ldp     q4, q5, [x0, #320]
        ldp     q6, q7, [x0, #352]
        zip1    v8.4s, v0.4s, v4.4s
        zip2    v0.4s, v0.4s, v4.4s
        zip1    v4.4s, v1.4s, v5.4s
        zip2    v1.4s, v1.4s, v5.4s
        zip1    v5.4s, v2.4s, v6.4s
        zip2    v2.4s, v2.4s, v6.4s
        zip1    v6.4s, v3.4s, v7.4s
        zip2    v3.4s, v3.4s, v7.4s
        add     x4, sp, #1312
        add     v7.4s, v8.4s, v5.4s
        add     v9.4s, v0.4s, v2.4s
        add     v10.4s, v4.4s, v6.4s
        add     v11.4s, v1.4s, v3.4s
        add     v12.4s, v7.4s, v5.4s
        add     v13.4s, v9.4s, v2.4s
        add     v14.4s, v10.4s, v6.4s
        add     v15.4s, v11.4s, v3.4s
        stp     q8, q0, [x4, #-112]
        stp     q4, q1, [x4, #-80]
        stp     q5, q2, [x4, #-48]
        stp     q6, q3, [x4, #-16]
        stp     q7, q9, [x4, #32]
        stp     q10, q11, [x4, #64]
        stp     q12, q13, [x4, #112]
        stp     q14, q15, [x4, #144]
        ldp     q0, q1, [x0, #384]
        ldp     q2, q3, [x0, #416]
        ldp     q4, q5, [x0, #448]
        ldp     q6, q7, [x0, #480]
        zip1    v8.4s, v0.4s, v4.4s
        zip2    v0.4s, v0.4s, v4.4s
        zip1    v4.4s, v1.4s, v5.4s
        zip2    v1.4s, v1.4s, v5.4s
        zip1    v5.4s, v2.4s, v6.4s
        zip2    v2.4s, v2.4s, v6.4s
        zip1    v6.4s, v3.4s, v7.4s
        zip2    v3.4s, v3.4s, v7.4s
        add     x5, sp, #1632
        add     v7.4s, v8.4s, v5.4s
        add     v9.4s, v0.4s, v2.4s
        add     v10.4s, v4.4s, v6.4s
        add     v11.4s, v1.4s, v3.4s
        add     v12.4s, v7.4s, v5.4s
        add     v13.4s, v9.4s, v2.4s
        add     v14.4s, v10.4s, v6.4s
        add     v15.4s, v11.4s, v3.4s
        stp     q8, q0, [x5, #-112]
        stp     q4, q1, [x5, #-80]
        stp     q5, q2, [x5, #-48]
        stp     q6, q3, [x5, #-16]
        stp     q7, q9, [x5, #32]
        stp     q10, q11, [x5, #64]
        stp     q12, q13, [x5, #112]
        stp     q14, q15, [x5, #144]
        ldp     q0, q1, [x0, #0]
        ldp     q2, q3, [x0, #32]
        ldp     q4, q5, [x0, #64]
        ldp     q6, q7, [x0, #96]
        zip1    v8.4s, v0.4s, v4.4s
        zip2    v0.4s, v0.4s, v4.4s
        zip1    v4.4s, v1.4s, v5.4s
        zip2    v1.4s, v1.4s, v5.4s
        zip1    v5.4s, v2.4s, v6.4s
        zip2    v2.4s, v2.4s, v6.4s
        zip1    v6.4s, v3.4s, v7.4s
        zip2    v3.4s, v3.4s, v7.4s
        ldur    q7, [x4, #-112]
        umull   v9.2d, v8.2s, v7.2s
        umull2  v10.2d, v8.4s, v7.4s
        umlal   v10.2d, v0.2s, v7.2s
        umull2  v11.2d, v0.4s, v7.4s
        umlal   v11.2d, v4.2s, v7.2s
        umull2  v12.2d, v4.4s, v7.4s
        umlal   v12.2d, v1.2s, v7.2s
        ldur    q7, [x4, #-48]
        umull   v13.2d, v5.2s, v7.2s
        umlal2  v9.2d, v1.4s, v7.4s
        umull2  v14.2d, v5.4s, v7.4s
        umlal   v14.2d, v2.2s, v7.2s
        umull2  v15.2d, v2.4s, v7.4s
        umlal   v15.2d, v6.2s, v7.2s
        umull2  v16.2d, v6.4s, v7.4s
        umlal   v16.2d, v3.2s, v7.2s
        ldr     q7, [x4, #0]
        umlal2  v9.2d, v8.4s, v7.4s
        umlal   v9.2d, v0.2s, v7.2s
        umlal2  v10.2d, v0.4s, v7.4s
        umlal   v10.2d, v4.2s, v7.2s
        umlal2  v11.2d, v4.4s, v7.4s
        umlal   v11.2d, v1.2s, v7.2s
        umlal   v16.2d, v5.2s, v7.2s
        umlal2  v12.2d, v1.4s, v7.4s
        ldr     q7, [x4, #80]
        umlal2  v13.2d, v5.4s, v7.4s
        umlal   v13.2d, v2.2s, v7.2s
        umlal2  v14.2d, v2.4s, v7.4s
        umlal   v14.2d, v6.2s, v7.2s
        umlal2  v15.2d, v6.4s, v7.4s
        umlal   v15.2d, v3.2s, v7.2s
        umlal2  v16.2d, v3.4s, v7.4s
        ldur    q7, [x4, #-16]
        umlal2  v9.2d, v0.4s, v7.4s
        umlal   v9.2d, v4.2s, v7.2s
        umlal2  v10.2d, v4.4s, v7.4s
        umlal   v10.2d, v1.2s, v7.2s
        umlal   v15.2d, v5.2s, v7.2s
        umlal2  v11.2d, v1.4s, v7.4s
        umlal2  v16.2d, v5.4s, v7.4s
        umlal   v16.2d, v2.2s, v7.2s
        ldr     q7, [x4, #64]
        umlal2  v13.2d, v2.4s, v7.4s
        umlal   v13.2d, v6.2s, v7.2s
        umlal2  v14.2d, v6.4s, v7.4s
        umlal   v14.2d, v3.2s, v7.2s
        umlal2  v15.2d, v3.4s, v7.4s
        ldur    q7, [x4, #-32]
        umlal2  v9.2d, v4.4s, v7.4s
        umlal   v9.2d, v1.2s, v7.2s
        umlal   v14.2d, v5.2s, v7.2s
        umlal2  v10.2d, v1.4s, v7.4s
        umlal2  v15.2d, v5.4s, v7.4s
        umlal   v15.2d, v2.2s, v7.2s
        umlal2  v16.2d, v2.4s, v7.4s
        umlal   v16.2d, v6.2s, v7.2s
        ldr     q7, [x4, #48]
        umlal2  v13.2d, v6.4s, v7.4s
        umlal   v13.2d, v3.2s, v7.2s
        umlal2  v14.2d, v3.4s, v7.4s
        ldr     q7, [x4, #32]
        umlal2  v13.2d, v3.4s, v7.4s
        ldur    q7, [x4, #-96]
        umlal   v10.2d, v8.2s, v7.2s
        umlal2  v11.2d, v8.4s, v7.4s
        umlal   v11.2d, v0.2s, v7.2s
        umlal2  v12.2d, v0.4s, v7.4s
        umlal   v12.2d, v4.2s, v7.2s
        ldur    q7, [x4, #-80]
        umlal   v11.2d, v8.2s, v7.2s
        umlal2  v12.2d, v8.4s, v7.4s
        umlal   v12.2d, v0.2s, v7.2s
        ldur    q7, [x4, #-64]
        umlal   v12.2d, v8.2s, v7.2s
        add     v7.2d, v13.2d, v9.2d
        add     v13.2d, v14.2d, v10.2d
        add     v14.2d, v15.2d, v11.2d
        add     v15.2d, v16.2d, v12.2d
        ldr     q16, [x4, #32]
        add     v17.4s, v8.4s, v5.4s
        add     v18.4s, v0.4s, v2.4s
        add     v19.4s, v4.4s, v6.4s
        add     v20.4s, v1.4s, v3.4s
        umull   v21.2d, v17.2s, v16.2s
        umull2  v22.2d, v17.4s, v16.4s
        umlal   v22.2d, v18.2s, v16.2s
        umull2  v23.2d, v18.4s, v16.4s
        umlal   v23.2d, v19.2s, v16.2s
        umull2  v24.2d, v19.4s, v16.4s
        umlal   v24.2d, v20.2s, v16.2s
        ldr     q16, [x4, #160]
        umlal2  v21.2d, v17.4s, v16.4s
        umlal   v21.2d, v18.2s, v16.2s
        umlal2  v22.2d, v18.4s, v16.4s
        umlal   v22.2d, v19.2s, v16.2s
        umlal2  v23.2d, v19.4s, v16.4s
        umlal   v23.2d, v20.2s, v16.2s
        umlal2  v24.2d, v20.4s, v16.4s
        ldr     q16, [x4, #144]
        umlal2  v21.2d, v18.4s, v16.4s
        umlal   v21.2d, v19.2s, v16.2s
        umlal2  v22.2d, v19.4s, v16.4s
        umlal   v22.2d, v20.2s, v16.2s
        umlal2  v23.2d, v20.4s, v16.4s
        ldr     q16, [x4, #128]
        umlal2  v21.2d, v19.4s, v16.4s
        umlal   v21.2d, v20.2s, v16.2s
        umlal2  v22.2d, v20.4s, v16.4s
        ldr     q16, [x4, #112]
        umlal2  v21.2d, v20.4s, v16.4s
        ldr     q16, [x4, #48]
        umlal   v22.2d, v17.2s, v16.2s
        umlal2  v23.2d, v17.4s, v16.4s
        umlal   v23.2d, v18.2s, v16.2s
        umlal2  v24.2d, v18.4s, v16.4s
        umlal   v24.2d, v19.2s, v16.2s
        ldr     q16, [x4, #64]
        umlal   v23.2d, v17.2s, v16.2s
        umlal2  v24.2d, v17.4s, v16.4s
        umlal   v24.2d, v18.2s, v16.2s
        ldr     q16, [x4, #80]
        umlal   v24.2d, v17.2s, v16.2s
        sub     v9.2d, v21.2d, v9.2d
        sub     v10.2d, v22.2d, v10.2d
        sub     v11.2d, v23.2d, v11.2d
        sub     v12.2d, v24.2d, v12.2d
        ldur    q16, [x4, #-104]
        umull   v21.2d, v8.2s, v16.2s
        umull2  v22.2d, v8.4s, v16.4s
        umlal   v22.2d, v0.2s, v16.2s
        umull2  v23.2d, v0.4s, v16.4s
        umlal   v23.2d, v4.2s, v16.2s
        umull2  v24.2d, v4.4s, v16.4s
        umlal   v24.2d, v1.2s, v16.2s
        ldur    q16, [x4, #-40]
        umull   v25.2d, v5.2s, v16.2s
        umlal2  v21.2d, v1.4s, v16.4s
        umull2  v26.2d, v5.4s, v16.4s
        umlal   v26.2d, v2.2s, v16.2s
        umull2  v27.2d, v2.4s, v16.4s
        umlal   v27.2d, v6.2s, v16.2s
        umull2  v28.2d, v6.4s, v16.4s
        umlal   v28.2d, v3.2s, v16.2s
        ldur    q16, [x4, #-120]
        umlal2  v21.2d, v8.4s, v16.4s
        umlal2  v22.2d, v0.4s, v16.4s
        umlal2  v23.2d, v4.4s, v16.4s
        umlal2  v24.2d, v1.4s, v16.4s
        ldur    q16, [x4, #-56]
        umlal2  v25.2d, v5.4s, v16.4s
        umlal2  v26.2d, v2.4s, v16.4s
        umlal2  v27.2d, v6.4s, v16.4s
        umlal   v24.2d, v8.2s, v16.2s
        umlal2  v28.2d, v3.4s, v16.4s
        ldur    q16, [x4, #8]
        umlal   v21.2d, v0.2s, v16.2s
        umlal   v22.2d, v4.2s, v16.2s
        umlal   v23.2d, v1.2s, v16.2s
        umlal   v28.2d, v5.2s, v16.2s
        ldur    q16, [x4, #88]
        umlal   v25.2d, v2.2s, v16.2s
        umlal   v26.2d, v6.2s, v16.2s
        umlal   v27.2d, v3.2s, v16.2s
        ldur    q16, [x4, #-8]
        umlal2  v21.2d, v0.4s, v16.4s
        umlal   v21.2d, v4.2s, v16.2s
        umlal2  v22.2d, v4.4s, v16.4s
        umlal   v22.2d, v1.2s, v16.2s
        umlal   v27.2d, v5.2s, v16.2s
        umlal2  v23.2d, v1.4s, v16.4s
        umlal2  v28.2d, v5.4s, v16.4s
        umlal   v28.2d, v2.2s, v16.2s
        ldur    q16, [x4, #72]
        umlal2  v25.2d, v2.4s, v16.4s
        umlal   v25.2d, v6.2s, v16.2s
        umlal2  v26.2d, v6.4s, v16.4s
        umlal   v26.2d, v3.2s, v16.2s
        umlal2  v27.2d, v3.4s, v16.4s
        ldur    q16, [x4, #-24]
        umlal2  v21.2d, v4.4s, v16.4s
        umlal   v21.2d, v1.2s, v16.2s
        umlal   v26.2d, v5.2s, v16.2s
        umlal2  v22.2d, v1.4s, v16.4s
        umlal2  v27.2d, v5.4s, v16.4s
        umlal   v27.2d, v2.2s, v16.2s
        umlal2  v28.2d, v2.4s, v16.4s
        umlal   v28.2d, v6.2s, v16.2s
        ldur    q1, [x4, #56]
        umlal2  v25.2d, v6.4s, v1.4s
        umlal   v25.2d, v3.2s, v1.2s
        umlal2  v26.2d, v3.4s, v1.4s
        ldur    q1, [x4, #40]
        umlal2  v25.2d, v3.4s, v1.4s
        ldur    q1, [x4, #-88]
        umlal   v22.2d, v8.2s, v1.2s
        umlal2  v23.2d, v8.4s, v1.4s
        umlal   v23.2d, v0.2s, v1.2s
        umlal2  v24.2d, v0.4s, v1.4s
        umlal   v24.2d, v4.2s, v1.2s
        ldur    q1, [x4, #-72]
        umlal   v23.2d, v8.2s, v1.2s
        umlal2  v24.2d, v8.4s, v1.4s
        umlal   v24.2d, v0.2s, v1.2s
        add     v0.2d, v25.2d, v21.2d
        add     v1.2d, v26.2d, v22.2d
        add     v2.2d, v27.2d, v23.2d
        add     v3.2d, v28.2d, v24.2d
        ldur    q4, [x4, #40]
        umull   v5.2d, v17.2s, v4.2s
        umull2  v6.2d, v17.4s, v4.4s
        umlal   v6.2d, v18.2s, v4.2s
        umull2  v8.2d, v18.4s, v4.4s
        umlal   v8.2d, v19.2s, v4.2s
        umull2  v16.2d, v19.4s, v4.4s
        umlal   v16.2d, v20.2s, v4.2s
        ldur    q4, [x4, #24]
        umlal2  v5.2d, v17.4s, v4.4s
        umlal2  v6.2d, v18.4s, v4.4s
        umlal2  v8.2d, v19.4s, v4.4s
        umlal2  v16.2d, v20.4s, v4.4s
        ldur    q4, [x4, #168]
        umlal   v5.2d, v18.2s, v4.2s
        umlal   v6.2d, v19.2s, v4.2s
        umlal   v8.2d, v20.2s, v4.2s
        ldur    q4, [x4, #152]
        umlal2  v5.2d, v18.4s, v4.4s
        umlal   v5.2d, v19.2s, v4.2s
        umlal2  v6.2d, v19.4s, v4.4s
        umlal   v6.2d, v20.2s, v4.2s
        umlal2  v8.2d, v20.4s, v4.4s
        ldur    q4, [x4, #136]
        umlal2  v5.2d, v19.4s, v4.4s
        umlal   v5.2d, v20.2s, v4.2s
        umlal2  v6.2d, v20.4s, v4.4s
        ldur    q4, [x4, #120]
        umlal2  v5.2d, v20.4s, v4.4s
        ldur    q4, [x4, #56]
        umlal   v6.2d, v17.2s, v4.2s
        umlal2  v8.2d, v17.4s, v4.4s
        umlal   v8.2d, v18.2s, v4.2s
        umlal2  v16.2d, v18.4s, v4.4s
        umlal   v16.2d, v19.2s, v4.2s
        ldur    q4, [x4, #72]
        umlal   v8.2d, v17.2s, v4.2s
        umlal2  v16.2d, v17.4s, v4.4s
        umlal   v16.2d, v18.2s, v4.2s
        ldur    q4, [x4, #88]
        umlal   v16.2d, v17.2s, v4.2s
        sub     v4.2d, v5.2d, v21.2d
        sub     v5.2d, v6.2d, v22.2d
        sub     v6.2d, v8.2d, v23.2d
        sub     v8.2d, v16.2d, v24.2d
        movi    v16.2d, #0xffffffff
        ushr    v16.2d, v16.2d, #4
        usra    v0.2d, v7.2d, #28
        and     v7.16b, v7.16b, v16.16b
        usra    v4.2d, v9.2d, #28
        and     v9.16b, v9.16b, v16.16b
        usra    v13.2d, v0.2d, #28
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
        usra    v8.2d, v12.2d, #28
        and     v12.16b, v12.16b, v16.16b
        usra    v9.2d, v3.2d, #28
        usra    v9.2d, v8.2d, #28
        usra    v7.2d, v8.2d, #28
        and     v3.16b, v3.16b, v16.16b
        and     v8.16b, v8.16b, v16.16b
        usra    v0.2d, v7.2d, #28
        and     v7.16b, v7.16b, v16.16b
        usra    v4.2d, v9.2d, #28
        and     v9.16b, v9.16b, v16.16b
        uzp1    v0.4s, v7.4s, v0.4s
        uzp1    v1.4s, v13.4s, v1.4s
        uzp1    v2.4s, v14.4s, v2.4s
        uzp1    v3.4s, v15.4s, v3.4s
        uzp1    v4.4s, v9.4s, v4.4s
        uzp1    v5.4s, v10.4s, v5.4s
        uzp1    v6.4s, v11.4s, v6.4s
        uzp1    v7.4s, v12.4s, v8.4s
        stp     q0, q1, [sp, #0]
        stp     q2, q3, [sp, #32]
        stp     q4, q5, [sp, #64]
        stp     q6, q7, [sp, #96]
        ldp     q0, q1, [x0, #0]
        ldp     q2, q3, [x0, #32]
        ldp     q4, q5, [x0, #64]
        ldp     q6, q7, [x0, #96]
        zip1    v8.4s, v4.4s, v0.4s
        zip2    v0.4s, v4.4s, v0.4s
        zip1    v4.4s, v5.4s, v1.4s
        zip2    v1.4s, v5.4s, v1.4s
        zip1    v5.4s, v6.4s, v2.4s
        zip2    v2.4s, v6.4s, v2.4s
        zip1    v6.4s, v7.4s, v3.4s
        zip2    v3.4s, v7.4s, v3.4s
        ldur    q7, [x4, #-112]
        umull   v9.2d, v8.2s, v7.2s
        umull2  v10.2d, v8.4s, v7.4s
        umlal   v10.2d, v0.2s, v7.2s
        umull2  v11.2d, v0.4s, v7.4s
        umlal   v11.2d, v4.2s, v7.2s
        umull2  v12.2d, v4.4s, v7.4s
        umlal   v12.2d, v1.2s, v7.2s
        ldur    q7, [x4, #-48]
        umull   v13.2d, v5.2s, v7.2s
        umlal2  v9.2d, v1.4s, v7.4s
        umull2  v14.2d, v5.4s, v7.4s
        umlal   v14.2d, v2.2s, v7.2s
        umull2  v15.2d, v2.4s, v7.4s
        umlal   v15.2d, v6.2s, v7.2s
        umull2  v16.2d, v6.4s, v7.4s
        umlal   v16.2d, v3.2s, v7.2s
        ldr     q7, [x4, #0]
        umlal2  v9.2d, v8.4s, v7.4s
        umlal   v9.2d, v0.2s, v7.2s
        umlal2  v10.2d, v0.4s, v7.4s
        umlal   v10.2d, v4.2s, v7.2s
        umlal2  v11.2d, v4.4s, v7.4s
        umlal   v11.2d, v1.2s, v7.2s
        umlal   v16.2d, v5.2s, v7.2s
        umlal2  v12.2d, v1.4s, v7.4s
        ldr     q7, [x4, #80]
        umlal2  v13.2d, v5.4s, v7.4s
        umlal   v13.2d, v2.2s, v7.2s
        umlal2  v14.2d, v2.4s, v7.4s
        umlal   v14.2d, v6.2s, v7.2s
        umlal2  v15.2d, v6.4s, v7.4s
        umlal   v15.2d, v3.2s, v7.2s
        umlal2  v16.2d, v3.4s, v7.4s
        ldur    q7, [x4, #-16]
        umlal2  v9.2d, v0.4s, v7.4s
        umlal   v9.2d, v4.2s, v7.2s
        umlal2  v10.2d, v4.4s, v7.4s
        umlal   v10.2d, v1.2s, v7.2s
        umlal   v15.2d, v5.2s, v7.2s
        umlal2  v11.2d, v1.4s, v7.4s
        umlal2  v16.2d, v5.4s, v7.4s
        umlal   v16.2d, v2.2s, v7.2s
        ldr     q7, [x4, #64]
        umlal2  v13.2d, v2.4s, v7.4s
        umlal   v13.2d, v6.2s, v7.2s
        umlal2  v14.2d, v6.4s, v7.4s
        umlal   v14.2d, v3.2s, v7.2s
        umlal2  v15.2d, v3.4s, v7.4s
        ldur    q7, [x4, #-32]
        umlal2  v9.2d, v4.4s, v7.4s
        umlal   v9.2d, v1.2s, v7.2s
        umlal   v14.2d, v5.2s, v7.2s
        umlal2  v10.2d, v1.4s, v7.4s
        umlal2  v15.2d, v5.4s, v7.4s
        umlal   v15.2d, v2.2s, v7.2s
        umlal2  v16.2d, v2.4s, v7.4s
        umlal   v16.2d, v6.2s, v7.2s
        ldr     q7, [x4, #48]
        umlal2  v13.2d, v6.4s, v7.4s
        umlal   v13.2d, v3.2s, v7.2s
        umlal2  v14.2d, v3.4s, v7.4s
        ldr     q7, [x4, #32]
        umlal2  v13.2d, v3.4s, v7.4s
        ldur    q7, [x4, #-96]
        umlal   v10.2d, v8.2s, v7.2s
        umlal2  v11.2d, v8.4s, v7.4s
        umlal   v11.2d, v0.2s, v7.2s
        umlal2  v12.2d, v0.4s, v7.4s
        umlal   v12.2d, v4.2s, v7.2s
        ldur    q7, [x4, #-80]
        umlal   v11.2d, v8.2s, v7.2s
        umlal2  v12.2d, v8.4s, v7.4s
        umlal   v12.2d, v0.2s, v7.2s
        ldur    q7, [x4, #-64]
        umlal   v12.2d, v8.2s, v7.2s
        add     v7.2d, v13.2d, v9.2d
        add     v13.2d, v14.2d, v10.2d
        add     v14.2d, v15.2d, v11.2d
        add     v15.2d, v16.2d, v12.2d
        ldr     q16, [x4, #32]
        add     v17.4s, v8.4s, v5.4s
        add     v18.4s, v0.4s, v2.4s
        add     v19.4s, v4.4s, v6.4s
        add     v20.4s, v1.4s, v3.4s
        umull   v21.2d, v17.2s, v16.2s
        umull2  v22.2d, v17.4s, v16.4s
        umlal   v22.2d, v18.2s, v16.2s
        umull2  v23.2d, v18.4s, v16.4s
        umlal   v23.2d, v19.2s, v16.2s
        umull2  v24.2d, v19.4s, v16.4s
        umlal   v24.2d, v20.2s, v16.2s
        ldr     q16, [x4, #160]
        umlal2  v21.2d, v17.4s, v16.4s
        umlal   v21.2d, v18.2s, v16.2s
        umlal2  v22.2d, v18.4s, v16.4s
        umlal   v22.2d, v19.2s, v16.2s
        umlal2  v23.2d, v19.4s, v16.4s
        umlal   v23.2d, v20.2s, v16.2s
        umlal2  v24.2d, v20.4s, v16.4s
        ldr     q16, [x4, #144]
        umlal2  v21.2d, v18.4s, v16.4s
        umlal   v21.2d, v19.2s, v16.2s
        umlal2  v22.2d, v19.4s, v16.4s
        umlal   v22.2d, v20.2s, v16.2s
        umlal2  v23.2d, v20.4s, v16.4s
        ldr     q16, [x4, #128]
        umlal2  v21.2d, v19.4s, v16.4s
        umlal   v21.2d, v20.2s, v16.2s
        umlal2  v22.2d, v20.4s, v16.4s
        ldr     q16, [x4, #112]
        umlal2  v21.2d, v20.4s, v16.4s
        ldr     q16, [x4, #48]
        umlal   v22.2d, v17.2s, v16.2s
        umlal2  v23.2d, v17.4s, v16.4s
        umlal   v23.2d, v18.2s, v16.2s
        umlal2  v24.2d, v18.4s, v16.4s
        umlal   v24.2d, v19.2s, v16.2s
        ldr     q16, [x4, #64]
        umlal   v23.2d, v17.2s, v16.2s
        umlal2  v24.2d, v17.4s, v16.4s
        umlal   v24.2d, v18.2s, v16.2s
        ldr     q16, [x4, #80]
        umlal   v24.2d, v17.2s, v16.2s
        sub     v9.2d, v21.2d, v9.2d
        sub     v10.2d, v22.2d, v10.2d
        sub     v11.2d, v23.2d, v11.2d
        sub     v12.2d, v24.2d, v12.2d
        ldur    q16, [x4, #-104]
        umull   v21.2d, v8.2s, v16.2s
        umull2  v22.2d, v8.4s, v16.4s
        umlal   v22.2d, v0.2s, v16.2s
        umull2  v23.2d, v0.4s, v16.4s
        umlal   v23.2d, v4.2s, v16.2s
        umull2  v24.2d, v4.4s, v16.4s
        umlal   v24.2d, v1.2s, v16.2s
        ldur    q16, [x4, #-40]
        umull   v25.2d, v5.2s, v16.2s
        umlal2  v21.2d, v1.4s, v16.4s
        umull2  v26.2d, v5.4s, v16.4s
        umlal   v26.2d, v2.2s, v16.2s
        umull2  v27.2d, v2.4s, v16.4s
        umlal   v27.2d, v6.2s, v16.2s
        umull2  v28.2d, v6.4s, v16.4s
        umlal   v28.2d, v3.2s, v16.2s
        ldur    q16, [x4, #-120]
        umlal2  v21.2d, v8.4s, v16.4s
        umlal2  v22.2d, v0.4s, v16.4s
        umlal2  v23.2d, v4.4s, v16.4s
        umlal2  v24.2d, v1.4s, v16.4s
        ldur    q16, [x4, #-56]
        umlal2  v25.2d, v5.4s, v16.4s
        umlal2  v26.2d, v2.4s, v16.4s
        umlal2  v27.2d, v6.4s, v16.4s
        umlal   v24.2d, v8.2s, v16.2s
        umlal2  v28.2d, v3.4s, v16.4s
        ldur    q16, [x4, #8]
        umlal   v21.2d, v0.2s, v16.2s
        umlal   v22.2d, v4.2s, v16.2s
        umlal   v23.2d, v1.2s, v16.2s
        umlal   v28.2d, v5.2s, v16.2s
        ldur    q16, [x4, #88]
        umlal   v25.2d, v2.2s, v16.2s
        umlal   v26.2d, v6.2s, v16.2s
        umlal   v27.2d, v3.2s, v16.2s
        ldur    q16, [x4, #-8]
        umlal2  v21.2d, v0.4s, v16.4s
        umlal   v21.2d, v4.2s, v16.2s
        umlal2  v22.2d, v4.4s, v16.4s
        umlal   v22.2d, v1.2s, v16.2s
        umlal   v27.2d, v5.2s, v16.2s
        umlal2  v23.2d, v1.4s, v16.4s
        umlal2  v28.2d, v5.4s, v16.4s
        umlal   v28.2d, v2.2s, v16.2s
        ldur    q16, [x4, #72]
        umlal2  v25.2d, v2.4s, v16.4s
        umlal   v25.2d, v6.2s, v16.2s
        umlal2  v26.2d, v6.4s, v16.4s
        umlal   v26.2d, v3.2s, v16.2s
        umlal2  v27.2d, v3.4s, v16.4s
        ldur    q16, [x4, #-24]
        umlal2  v21.2d, v4.4s, v16.4s
        umlal   v21.2d, v1.2s, v16.2s
        umlal   v26.2d, v5.2s, v16.2s
        umlal2  v22.2d, v1.4s, v16.4s
        umlal2  v27.2d, v5.4s, v16.4s
        umlal   v27.2d, v2.2s, v16.2s
        umlal2  v28.2d, v2.4s, v16.4s
        umlal   v28.2d, v6.2s, v16.2s
        ldur    q1, [x4, #56]
        umlal2  v25.2d, v6.4s, v1.4s
        umlal   v25.2d, v3.2s, v1.2s
        umlal2  v26.2d, v3.4s, v1.4s
        ldur    q1, [x4, #40]
        umlal2  v25.2d, v3.4s, v1.4s
        ldur    q1, [x4, #-88]
        umlal   v22.2d, v8.2s, v1.2s
        umlal2  v23.2d, v8.4s, v1.4s
        umlal   v23.2d, v0.2s, v1.2s
        umlal2  v24.2d, v0.4s, v1.4s
        umlal   v24.2d, v4.2s, v1.2s
        ldur    q1, [x4, #-72]
        umlal   v23.2d, v8.2s, v1.2s
        umlal2  v24.2d, v8.4s, v1.4s
        umlal   v24.2d, v0.2s, v1.2s
        add     v0.2d, v25.2d, v21.2d
        add     v1.2d, v26.2d, v22.2d
        add     v2.2d, v27.2d, v23.2d
        add     v3.2d, v28.2d, v24.2d
        ldur    q4, [x4, #40]
        umull   v5.2d, v17.2s, v4.2s
        umull2  v6.2d, v17.4s, v4.4s
        umlal   v6.2d, v18.2s, v4.2s
        umull2  v8.2d, v18.4s, v4.4s
        umlal   v8.2d, v19.2s, v4.2s
        umull2  v16.2d, v19.4s, v4.4s
        umlal   v16.2d, v20.2s, v4.2s
        ldur    q4, [x4, #24]
        umlal2  v5.2d, v17.4s, v4.4s
        umlal2  v6.2d, v18.4s, v4.4s
        umlal2  v8.2d, v19.4s, v4.4s
        umlal2  v16.2d, v20.4s, v4.4s
        ldur    q4, [x4, #168]
        umlal   v5.2d, v18.2s, v4.2s
        umlal   v6.2d, v19.2s, v4.2s
        umlal   v8.2d, v20.2s, v4.2s
        ldur    q4, [x4, #152]
        umlal2  v5.2d, v18.4s, v4.4s
        umlal   v5.2d, v19.2s, v4.2s
        umlal2  v6.2d, v19.4s, v4.4s
        umlal   v6.2d, v20.2s, v4.2s
        umlal2  v8.2d, v20.4s, v4.4s
        ldur    q4, [x4, #136]
        umlal2  v5.2d, v19.4s, v4.4s
        umlal   v5.2d, v20.2s, v4.2s
        umlal2  v6.2d, v20.4s, v4.4s
        ldur    q4, [x4, #120]
        umlal2  v5.2d, v20.4s, v4.4s
        ldur    q4, [x4, #56]
        umlal   v6.2d, v17.2s, v4.2s
        umlal2  v8.2d, v17.4s, v4.4s
        umlal   v8.2d, v18.2s, v4.2s
        umlal2  v16.2d, v18.4s, v4.4s
        umlal   v16.2d, v19.2s, v4.2s
        ldur    q4, [x4, #72]
        umlal   v8.2d, v17.2s, v4.2s
        umlal2  v16.2d, v17.4s, v4.4s
        umlal   v16.2d, v18.2s, v4.2s
        ldur    q4, [x4, #88]
        umlal   v16.2d, v17.2s, v4.2s
        sub     v4.2d, v5.2d, v21.2d
        sub     v5.2d, v6.2d, v22.2d
        sub     v6.2d, v8.2d, v23.2d
        sub     v8.2d, v16.2d, v24.2d
        movi    v16.2d, #0xffffffff
        ushr    v16.2d, v16.2d, #4
        usra    v0.2d, v7.2d, #28
        and     v7.16b, v7.16b, v16.16b
        usra    v4.2d, v9.2d, #28
        and     v9.16b, v9.16b, v16.16b
        usra    v13.2d, v0.2d, #28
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
        usra    v8.2d, v12.2d, #28
        and     v12.16b, v12.16b, v16.16b
        usra    v9.2d, v3.2d, #28
        usra    v9.2d, v8.2d, #28
        usra    v7.2d, v8.2d, #28
        and     v3.16b, v3.16b, v16.16b
        and     v8.16b, v8.16b, v16.16b
        usra    v0.2d, v7.2d, #28
        and     v7.16b, v7.16b, v16.16b
        usra    v4.2d, v9.2d, #28
        and     v9.16b, v9.16b, v16.16b
        uzp1    v0.4s, v7.4s, v0.4s
        uzp1    v1.4s, v13.4s, v1.4s
        uzp1    v2.4s, v14.4s, v2.4s
        uzp1    v3.4s, v15.4s, v3.4s
        uzp1    v4.4s, v9.4s, v4.4s
        uzp1    v5.4s, v10.4s, v5.4s
        uzp1    v6.4s, v11.4s, v6.4s
        uzp1    v7.4s, v12.4s, v8.4s
        stp     q0, q1, [sp, #128]
        stp     q2, q3, [sp, #160]
        stp     q4, q5, [sp, #192]
        stp     q6, q7, [sp, #224]
        ldp     q0, q1, [x0, #192]
        ldp     q2, q3, [x0, #224]
        ldp     q4, q5, [x0, #128]
        ldp     q6, q7, [x0, #160]
        zip1    v8.4s, v0.4s, v4.4s
        zip2    v0.4s, v0.4s, v4.4s
        zip1    v4.4s, v1.4s, v5.4s
        zip2    v1.4s, v1.4s, v5.4s
        zip1    v5.4s, v2.4s, v6.4s
        zip2    v2.4s, v2.4s, v6.4s
        zip1    v6.4s, v3.4s, v7.4s
        zip2    v3.4s, v3.4s, v7.4s
        ldur    q7, [x5, #-112]
        umull   v9.2d, v8.2s, v7.2s
        umull2  v10.2d, v8.4s, v7.4s
        umlal   v10.2d, v0.2s, v7.2s
        umull2  v11.2d, v0.4s, v7.4s
        umlal   v11.2d, v4.2s, v7.2s
        umull2  v12.2d, v4.4s, v7.4s
        umlal   v12.2d, v1.2s, v7.2s
        ldur    q7, [x5, #-48]
        umull   v13.2d, v5.2s, v7.2s
        umlal2  v9.2d, v1.4s, v7.4s
        umull2  v14.2d, v5.4s, v7.4s
        umlal   v14.2d, v2.2s, v7.2s
        umull2  v15.2d, v2.4s, v7.4s
        umlal   v15.2d, v6.2s, v7.2s
        umull2  v16.2d, v6.4s, v7.4s
        umlal   v16.2d, v3.2s, v7.2s
        ldr     q7, [x5, #0]
        umlal2  v9.2d, v8.4s, v7.4s
        umlal   v9.2d, v0.2s, v7.2s
        umlal2  v10.2d, v0.4s, v7.4s
        umlal   v10.2d, v4.2s, v7.2s
        umlal2  v11.2d, v4.4s, v7.4s
        umlal   v11.2d, v1.2s, v7.2s
        umlal   v16.2d, v5.2s, v7.2s
        umlal2  v12.2d, v1.4s, v7.4s
        ldr     q7, [x5, #80]
        umlal2  v13.2d, v5.4s, v7.4s
        umlal   v13.2d, v2.2s, v7.2s
        umlal2  v14.2d, v2.4s, v7.4s
        umlal   v14.2d, v6.2s, v7.2s
        umlal2  v15.2d, v6.4s, v7.4s
        umlal   v15.2d, v3.2s, v7.2s
        umlal2  v16.2d, v3.4s, v7.4s
        ldur    q7, [x5, #-16]
        umlal2  v9.2d, v0.4s, v7.4s
        umlal   v9.2d, v4.2s, v7.2s
        umlal2  v10.2d, v4.4s, v7.4s
        umlal   v10.2d, v1.2s, v7.2s
        umlal   v15.2d, v5.2s, v7.2s
        umlal2  v11.2d, v1.4s, v7.4s
        umlal2  v16.2d, v5.4s, v7.4s
        umlal   v16.2d, v2.2s, v7.2s
        ldr     q7, [x5, #64]
        umlal2  v13.2d, v2.4s, v7.4s
        umlal   v13.2d, v6.2s, v7.2s
        umlal2  v14.2d, v6.4s, v7.4s
        umlal   v14.2d, v3.2s, v7.2s
        umlal2  v15.2d, v3.4s, v7.4s
        ldur    q7, [x5, #-32]
        umlal2  v9.2d, v4.4s, v7.4s
        umlal   v9.2d, v1.2s, v7.2s
        umlal   v14.2d, v5.2s, v7.2s
        umlal2  v10.2d, v1.4s, v7.4s
        umlal2  v15.2d, v5.4s, v7.4s
        umlal   v15.2d, v2.2s, v7.2s
        umlal2  v16.2d, v2.4s, v7.4s
        umlal   v16.2d, v6.2s, v7.2s
        ldr     q7, [x5, #48]
        umlal2  v13.2d, v6.4s, v7.4s
        umlal   v13.2d, v3.2s, v7.2s
        umlal2  v14.2d, v3.4s, v7.4s
        ldr     q7, [x5, #32]
        umlal2  v13.2d, v3.4s, v7.4s
        ldur    q7, [x5, #-96]
        umlal   v10.2d, v8.2s, v7.2s
        umlal2  v11.2d, v8.4s, v7.4s
        umlal   v11.2d, v0.2s, v7.2s
        umlal2  v12.2d, v0.4s, v7.4s
        umlal   v12.2d, v4.2s, v7.2s
        ldur    q7, [x5, #-80]
        umlal   v11.2d, v8.2s, v7.2s
        umlal2  v12.2d, v8.4s, v7.4s
        umlal   v12.2d, v0.2s, v7.2s
        ldur    q7, [x5, #-64]
        umlal   v12.2d, v8.2s, v7.2s
        add     v7.2d, v13.2d, v9.2d
        add     v13.2d, v14.2d, v10.2d
        add     v14.2d, v15.2d, v11.2d
        add     v15.2d, v16.2d, v12.2d
        ldr     q16, [x5, #32]
        add     v17.4s, v8.4s, v5.4s
        add     v18.4s, v0.4s, v2.4s
        add     v19.4s, v4.4s, v6.4s
        add     v20.4s, v1.4s, v3.4s
        umull   v21.2d, v17.2s, v16.2s
        umull2  v22.2d, v17.4s, v16.4s
        umlal   v22.2d, v18.2s, v16.2s
        umull2  v23.2d, v18.4s, v16.4s
        umlal   v23.2d, v19.2s, v16.2s
        umull2  v24.2d, v19.4s, v16.4s
        umlal   v24.2d, v20.2s, v16.2s
        ldr     q16, [x5, #160]
        umlal2  v21.2d, v17.4s, v16.4s
        umlal   v21.2d, v18.2s, v16.2s
        umlal2  v22.2d, v18.4s, v16.4s
        umlal   v22.2d, v19.2s, v16.2s
        umlal2  v23.2d, v19.4s, v16.4s
        umlal   v23.2d, v20.2s, v16.2s
        umlal2  v24.2d, v20.4s, v16.4s
        ldr     q16, [x5, #144]
        umlal2  v21.2d, v18.4s, v16.4s
        umlal   v21.2d, v19.2s, v16.2s
        umlal2  v22.2d, v19.4s, v16.4s
        umlal   v22.2d, v20.2s, v16.2s
        umlal2  v23.2d, v20.4s, v16.4s
        ldr     q16, [x5, #128]
        umlal2  v21.2d, v19.4s, v16.4s
        umlal   v21.2d, v20.2s, v16.2s
        umlal2  v22.2d, v20.4s, v16.4s
        ldr     q16, [x5, #112]
        umlal2  v21.2d, v20.4s, v16.4s
        ldr     q16, [x5, #48]
        umlal   v22.2d, v17.2s, v16.2s
        umlal2  v23.2d, v17.4s, v16.4s
        umlal   v23.2d, v18.2s, v16.2s
        umlal2  v24.2d, v18.4s, v16.4s
        umlal   v24.2d, v19.2s, v16.2s
        ldr     q16, [x5, #64]
        umlal   v23.2d, v17.2s, v16.2s
        umlal2  v24.2d, v17.4s, v16.4s
        umlal   v24.2d, v18.2s, v16.2s
        ldr     q16, [x5, #80]
        umlal   v24.2d, v17.2s, v16.2s
        sub     v9.2d, v21.2d, v9.2d
        sub     v10.2d, v22.2d, v10.2d
        sub     v11.2d, v23.2d, v11.2d
        sub     v12.2d, v24.2d, v12.2d
        ldur    q16, [x5, #-104]
        umull   v21.2d, v8.2s, v16.2s
        umull2  v22.2d, v8.4s, v16.4s
        umlal   v22.2d, v0.2s, v16.2s
        umull2  v23.2d, v0.4s, v16.4s
        umlal   v23.2d, v4.2s, v16.2s
        umull2  v24.2d, v4.4s, v16.4s
        umlal   v24.2d, v1.2s, v16.2s
        ldur    q16, [x5, #-40]
        umull   v25.2d, v5.2s, v16.2s
        umlal2  v21.2d, v1.4s, v16.4s
        umull2  v26.2d, v5.4s, v16.4s
        umlal   v26.2d, v2.2s, v16.2s
        umull2  v27.2d, v2.4s, v16.4s
        umlal   v27.2d, v6.2s, v16.2s
        umull2  v28.2d, v6.4s, v16.4s
        umlal   v28.2d, v3.2s, v16.2s
        ldur    q16, [x5, #-120]
        umlal2  v21.2d, v8.4s, v16.4s
        umlal2  v22.2d, v0.4s, v16.4s
        umlal2  v23.2d, v4.4s, v16.4s
        umlal2  v24.2d, v1.4s, v16.4s
        ldur    q16, [x5, #-56]
        umlal2  v25.2d, v5.4s, v16.4s
        umlal2  v26.2d, v2.4s, v16.4s
        umlal2  v27.2d, v6.4s, v16.4s
        umlal   v24.2d, v8.2s, v16.2s
        umlal2  v28.2d, v3.4s, v16.4s
        ldur    q16, [x5, #8]
        umlal   v21.2d, v0.2s, v16.2s
        umlal   v22.2d, v4.2s, v16.2s
        umlal   v23.2d, v1.2s, v16.2s
        umlal   v28.2d, v5.2s, v16.2s
        ldur    q16, [x5, #88]
        umlal   v25.2d, v2.2s, v16.2s
        umlal   v26.2d, v6.2s, v16.2s
        umlal   v27.2d, v3.2s, v16.2s
        ldur    q16, [x5, #-8]
        umlal2  v21.2d, v0.4s, v16.4s
        umlal   v21.2d, v4.2s, v16.2s
        umlal2  v22.2d, v4.4s, v16.4s
        umlal   v22.2d, v1.2s, v16.2s
        umlal   v27.2d, v5.2s, v16.2s
        umlal2  v23.2d, v1.4s, v16.4s
        umlal2  v28.2d, v5.4s, v16.4s
        umlal   v28.2d, v2.2s, v16.2s
        ldur    q16, [x5, #72]
        umlal2  v25.2d, v2.4s, v16.4s
        umlal   v25.2d, v6.2s, v16.2s
        umlal2  v26.2d, v6.4s, v16.4s
        umlal   v26.2d, v3.2s, v16.2s
        umlal2  v27.2d, v3.4s, v16.4s
        ldur    q16, [x5, #-24]
        umlal2  v21.2d, v4.4s, v16.4s
        umlal   v21.2d, v1.2s, v16.2s
        umlal   v26.2d, v5.2s, v16.2s
        umlal2  v22.2d, v1.4s, v16.4s
        umlal2  v27.2d, v5.4s, v16.4s
        umlal   v27.2d, v2.2s, v16.2s
        umlal2  v28.2d, v2.4s, v16.4s
        umlal   v28.2d, v6.2s, v16.2s
        ldur    q1, [x5, #56]
        umlal2  v25.2d, v6.4s, v1.4s
        umlal   v25.2d, v3.2s, v1.2s
        umlal2  v26.2d, v3.4s, v1.4s
        ldur    q1, [x5, #40]
        umlal2  v25.2d, v3.4s, v1.4s
        ldur    q1, [x5, #-88]
        umlal   v22.2d, v8.2s, v1.2s
        umlal2  v23.2d, v8.4s, v1.4s
        umlal   v23.2d, v0.2s, v1.2s
        umlal2  v24.2d, v0.4s, v1.4s
        umlal   v24.2d, v4.2s, v1.2s
        ldur    q1, [x5, #-72]
        umlal   v23.2d, v8.2s, v1.2s
        umlal2  v24.2d, v8.4s, v1.4s
        umlal   v24.2d, v0.2s, v1.2s
        add     v0.2d, v25.2d, v21.2d
        add     v1.2d, v26.2d, v22.2d
        add     v2.2d, v27.2d, v23.2d
        add     v3.2d, v28.2d, v24.2d
        ldur    q4, [x5, #40]
        umull   v5.2d, v17.2s, v4.2s
        umull2  v6.2d, v17.4s, v4.4s
        umlal   v6.2d, v18.2s, v4.2s
        umull2  v8.2d, v18.4s, v4.4s
        umlal   v8.2d, v19.2s, v4.2s
        umull2  v16.2d, v19.4s, v4.4s
        umlal   v16.2d, v20.2s, v4.2s
        ldur    q4, [x5, #24]
        umlal2  v5.2d, v17.4s, v4.4s
        umlal2  v6.2d, v18.4s, v4.4s
        umlal2  v8.2d, v19.4s, v4.4s
        umlal2  v16.2d, v20.4s, v4.4s
        ldur    q4, [x5, #168]
        umlal   v5.2d, v18.2s, v4.2s
        umlal   v6.2d, v19.2s, v4.2s
        umlal   v8.2d, v20.2s, v4.2s
        ldur    q4, [x5, #152]
        umlal2  v5.2d, v18.4s, v4.4s
        umlal   v5.2d, v19.2s, v4.2s
        umlal2  v6.2d, v19.4s, v4.4s
        umlal   v6.2d, v20.2s, v4.2s
        umlal2  v8.2d, v20.4s, v4.4s
        ldur    q4, [x5, #136]
        umlal2  v5.2d, v19.4s, v4.4s
        umlal   v5.2d, v20.2s, v4.2s
        umlal2  v6.2d, v20.4s, v4.4s
        ldur    q4, [x5, #120]
        umlal2  v5.2d, v20.4s, v4.4s
        ldur    q4, [x5, #56]
        umlal   v6.2d, v17.2s, v4.2s
        umlal2  v8.2d, v17.4s, v4.4s
        umlal   v8.2d, v18.2s, v4.2s
        umlal2  v16.2d, v18.4s, v4.4s
        umlal   v16.2d, v19.2s, v4.2s
        ldur    q4, [x5, #72]
        umlal   v8.2d, v17.2s, v4.2s
        umlal2  v16.2d, v17.4s, v4.4s
        umlal   v16.2d, v18.2s, v4.2s
        ldur    q4, [x5, #88]
        umlal   v16.2d, v17.2s, v4.2s
        sub     v4.2d, v5.2d, v21.2d
        sub     v5.2d, v6.2d, v22.2d
        sub     v6.2d, v8.2d, v23.2d
        sub     v8.2d, v16.2d, v24.2d
        movi    v16.2d, #0xffffffff
        ushr    v16.2d, v16.2d, #4
        usra    v0.2d, v7.2d, #28
        and     v7.16b, v7.16b, v16.16b
        usra    v4.2d, v9.2d, #28
        and     v9.16b, v9.16b, v16.16b
        usra    v13.2d, v0.2d, #28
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
        usra    v8.2d, v12.2d, #28
        and     v12.16b, v12.16b, v16.16b
        usra    v9.2d, v3.2d, #28
        usra    v9.2d, v8.2d, #28
        usra    v7.2d, v8.2d, #28
        and     v3.16b, v3.16b, v16.16b
        and     v8.16b, v8.16b, v16.16b
        usra    v0.2d, v7.2d, #28
        and     v7.16b, v7.16b, v16.16b
        usra    v4.2d, v9.2d, #28
        and     v9.16b, v9.16b, v16.16b
        uzp1    v0.4s, v7.4s, v0.4s
        uzp1    v1.4s, v13.4s, v1.4s
        uzp1    v2.4s, v14.4s, v2.4s
        uzp1    v3.4s, v15.4s, v3.4s
        uzp1    v4.4s, v9.4s, v4.4s
        uzp1    v5.4s, v10.4s, v5.4s
        uzp1    v6.4s, v11.4s, v6.4s
        uzp1    v7.4s, v12.4s, v8.4s
        movi    v8.2d, #0xffffffffffffffff
        ushr    v9.4s, v8.4s, #4
        shl     v9.4s, v9.4s, #1
        ushr    v8.4s, v8.4s, #5
        shl     v8.4s, v8.4s, #2
        zip1    v8.2d, v8.2d, v9.2d
        ldp     q10, q11, [sp, #0]
        ldp     q12, q13, [sp, #32]
        ldp     q14, q15, [sp, #64]
        ldp     q16, q17, [sp, #96]
        rev64   v18.4s, v10.4s
        add     v18.4s, v18.4s, v9.4s
        sub     v10.4s, v18.4s, v10.4s
        rev64   v18.4s, v11.4s
        add     v18.4s, v18.4s, v9.4s
        sub     v11.4s, v18.4s, v11.4s
        rev64   v18.4s, v12.4s
        add     v18.4s, v18.4s, v9.4s
        sub     v12.4s, v18.4s, v12.4s
        rev64   v18.4s, v13.4s
        add     v18.4s, v18.4s, v9.4s
        sub     v13.4s, v18.4s, v13.4s
        rev64   v18.4s, v14.4s
        add     v18.4s, v18.4s, v8.4s
        sub     v14.4s, v18.4s, v14.4s
        rev64   v18.4s, v15.4s
        add     v18.4s, v18.4s, v9.4s
        sub     v15.4s, v18.4s, v15.4s
        rev64   v18.4s, v16.4s
        add     v18.4s, v18.4s, v9.4s
        sub     v16.4s, v18.4s, v16.4s
        rev64   v18.4s, v17.4s
        add     v18.4s, v18.4s, v9.4s
        sub     v17.4s, v18.4s, v17.4s
        rev64   v18.4s, v0.4s
        add     v18.4s, v18.4s, v9.4s
        sub     v18.4s, v18.4s, v0.4s
        trn1    v10.4s, v18.4s, v10.4s
        rev64   v18.4s, v1.4s
        add     v18.4s, v18.4s, v9.4s
        sub     v18.4s, v18.4s, v1.4s
        trn1    v11.4s, v18.4s, v11.4s
        rev64   v18.4s, v2.4s
        add     v18.4s, v18.4s, v9.4s
        sub     v18.4s, v18.4s, v2.4s
        trn1    v12.4s, v18.4s, v12.4s
        rev64   v18.4s, v3.4s
        add     v18.4s, v18.4s, v9.4s
        sub     v18.4s, v18.4s, v3.4s
        trn1    v13.4s, v18.4s, v13.4s
        rev64   v18.4s, v4.4s
        add     v8.4s, v18.4s, v8.4s
        sub     v8.4s, v8.4s, v4.4s
        trn1    v8.4s, v8.4s, v14.4s
        rev64   v14.4s, v5.4s
        add     v14.4s, v14.4s, v9.4s
        sub     v14.4s, v14.4s, v5.4s
        trn1    v14.4s, v14.4s, v15.4s
        rev64   v15.4s, v6.4s
        add     v15.4s, v15.4s, v9.4s
        sub     v15.4s, v15.4s, v6.4s
        trn1    v15.4s, v15.4s, v16.4s
        rev64   v16.4s, v7.4s
        add     v9.4s, v16.4s, v9.4s
        sub     v9.4s, v9.4s, v7.4s
        trn1    v9.4s, v9.4s, v17.4s
        movi    v16.2d, #0xffffffffffffffff
        ushr    v16.4s, v16.4s, #4
        ushr    v17.4s, v10.4s, #28
        ushr    v18.4s, v11.4s, #28
        ushr    v19.4s, v12.4s, #28
        ushr    v20.4s, v13.4s, #28
        ushr    v21.4s, v8.4s, #28
        ushr    v22.4s, v14.4s, #28
        ushr    v23.4s, v15.4s, #28
        ushr    v24.4s, v9.4s, #28
        and     v10.16b, v10.16b, v16.16b
        and     v11.16b, v11.16b, v16.16b
        and     v12.16b, v12.16b, v16.16b
        and     v13.16b, v13.16b, v16.16b
        and     v8.16b, v8.16b, v16.16b
        and     v14.16b, v14.16b, v16.16b
        and     v15.16b, v15.16b, v16.16b
        and     v9.16b, v9.16b, v16.16b
        ext     v16.16b, v24.16b, v17.16b, #8
        add     v10.4s, v10.4s, v16.4s
        ext     v16.16b, v17.16b, v18.16b, #8
        add     v11.4s, v11.4s, v16.4s
        ext     v16.16b, v18.16b, v19.16b, #8
        add     v12.4s, v12.4s, v16.4s
        ext     v16.16b, v19.16b, v20.16b, #8
        add     v13.4s, v13.4s, v16.4s
        add     v16.4s, v20.4s, v24.4s
        ext     v16.16b, v16.16b, v21.16b, #8
        add     v8.4s, v8.4s, v16.4s
        ext     v16.16b, v21.16b, v22.16b, #8
        add     v14.4s, v14.4s, v16.4s
        ext     v16.16b, v22.16b, v23.16b, #8
        add     v15.4s, v15.4s, v16.4s
        ext     v16.16b, v23.16b, v24.16b, #8
        add     v9.4s, v9.4s, v16.4s
        add     x4, sp, #1952
        add     v16.4s, v10.4s, v8.4s
        add     v17.4s, v11.4s, v14.4s
        add     v18.4s, v12.4s, v15.4s
        add     v19.4s, v13.4s, v9.4s
        add     v20.4s, v16.4s, v8.4s
        add     v21.4s, v17.4s, v14.4s
        add     v22.4s, v18.4s, v15.4s
        add     v23.4s, v19.4s, v9.4s
        stp     q10, q11, [x4, #-112]
        stp     q12, q13, [x4, #-80]
        stp     q8, q14, [x4, #-48]
        stp     q15, q9, [x4, #-16]
        stp     q16, q17, [x4, #32]
        stp     q18, q19, [x4, #64]
        stp     q20, q21, [x4, #112]
        stp     q22, q23, [x4, #144]
        ldp     q8, q9, [sp, #128]
        ldp     q10, q11, [sp, #160]
        ldp     q12, q13, [sp, #192]
        ldp     q14, q15, [sp, #224]
        rev64   v16.4s, v8.4s
        add     v8.4s, v8.4s, v16.4s
        rev64   v16.4s, v0.4s
        add     v0.4s, v0.4s, v16.4s
        trn1    v0.4s, v8.4s, v0.4s
        rev64   v8.4s, v9.4s
        add     v8.4s, v9.4s, v8.4s
        rev64   v9.4s, v1.4s
        add     v1.4s, v1.4s, v9.4s
        trn1    v1.4s, v8.4s, v1.4s
        rev64   v8.4s, v10.4s
        add     v8.4s, v10.4s, v8.4s
        rev64   v9.4s, v2.4s
        add     v2.4s, v2.4s, v9.4s
        trn1    v2.4s, v8.4s, v2.4s
        rev64   v8.4s, v11.4s
        add     v8.4s, v11.4s, v8.4s
        rev64   v9.4s, v3.4s
        add     v3.4s, v3.4s, v9.4s
        trn1    v3.4s, v8.4s, v3.4s
        rev64   v8.4s, v12.4s
        add     v8.4s, v12.4s, v8.4s
        rev64   v9.4s, v4.4s
        add     v4.4s, v4.4s, v9.4s
        trn1    v4.4s, v8.4s, v4.4s
        rev64   v8.4s, v13.4s
        add     v8.4s, v13.4s, v8.4s
        rev64   v9.4s, v5.4s
        add     v5.4s, v5.4s, v9.4s
        trn1    v5.4s, v8.4s, v5.4s
        rev64   v8.4s, v14.4s
        add     v8.4s, v14.4s, v8.4s
        rev64   v9.4s, v6.4s
        add     v6.4s, v6.4s, v9.4s
        trn1    v6.4s, v8.4s, v6.4s
        rev64   v8.4s, v15.4s
        add     v8.4s, v15.4s, v8.4s
        rev64   v9.4s, v7.4s
        add     v7.4s, v7.4s, v9.4s
        trn1    v7.4s, v8.4s, v7.4s
        movi    v8.2d, #0xffffffffffffffff
        ushr    v8.4s, v8.4s, #4
        ushr    v9.4s, v0.4s, #28
        ushr    v10.4s, v1.4s, #28
        ushr    v11.4s, v2.4s, #28
        ushr    v12.4s, v3.4s, #28
        ushr    v13.4s, v4.4s, #28
        ushr    v14.4s, v5.4s, #28
        ushr    v15.4s, v6.4s, #28
        ushr    v16.4s, v7.4s, #28
        and     v0.16b, v0.16b, v8.16b
        and     v1.16b, v1.16b, v8.16b
        and     v2.16b, v2.16b, v8.16b
        and     v3.16b, v3.16b, v8.16b
        and     v4.16b, v4.16b, v8.16b
        and     v5.16b, v5.16b, v8.16b
        and     v6.16b, v6.16b, v8.16b
        and     v7.16b, v7.16b, v8.16b
        ext     v8.16b, v16.16b, v9.16b, #8
        add     v0.4s, v0.4s, v8.4s
        ext     v8.16b, v9.16b, v10.16b, #8
        add     v1.4s, v1.4s, v8.4s
        ext     v8.16b, v10.16b, v11.16b, #8
        add     v2.4s, v2.4s, v8.4s
        ext     v8.16b, v11.16b, v12.16b, #8
        add     v3.4s, v3.4s, v8.4s
        add     v8.4s, v12.4s, v16.4s
        ext     v8.16b, v8.16b, v13.16b, #8
        add     v4.4s, v4.4s, v8.4s
        ext     v8.16b, v13.16b, v14.16b, #8
        add     v5.4s, v5.4s, v8.4s
        ext     v8.16b, v14.16b, v15.16b, #8
        add     v6.4s, v6.4s, v8.4s
        ext     v8.16b, v15.16b, v16.16b, #8
        add     v7.4s, v7.4s, v8.4s
        stp     q0, q1, [sp, #128]
        stp     q2, q3, [sp, #160]
        stp     q4, q5, [sp, #192]
        stp     q6, q7, [sp, #224]
        ldur    q8, [x4, #-112]
        umull   v9.2d, v0.2s, v8.2s
        umull2  v10.2d, v0.4s, v8.4s
        umlal   v10.2d, v1.2s, v8.2s
        umull2  v11.2d, v1.4s, v8.4s
        umlal   v11.2d, v2.2s, v8.2s
        umull2  v12.2d, v2.4s, v8.4s
        umlal   v12.2d, v3.2s, v8.2s
        ldur    q8, [x4, #-48]
        umull   v13.2d, v4.2s, v8.2s
        umlal2  v9.2d, v3.4s, v8.4s
        umull2  v14.2d, v4.4s, v8.4s
        umlal   v14.2d, v5.2s, v8.2s
        umull2  v15.2d, v5.4s, v8.4s
        umlal   v15.2d, v6.2s, v8.2s
        umull2  v16.2d, v6.4s, v8.4s
        umlal   v16.2d, v7.2s, v8.2s
        ldr     q8, [x4, #0]
        umlal2  v9.2d, v0.4s, v8.4s
        umlal   v9.2d, v1.2s, v8.2s
        umlal2  v10.2d, v1.4s, v8.4s
        umlal   v10.2d, v2.2s, v8.2s
        umlal2  v11.2d, v2.4s, v8.4s
        umlal   v11.2d, v3.2s, v8.2s
        umlal   v16.2d, v4.2s, v8.2s
        umlal2  v12.2d, v3.4s, v8.4s
        ldr     q8, [x4, #80]
        umlal2  v13.2d, v4.4s, v8.4s
        umlal   v13.2d, v5.2s, v8.2s
        umlal2  v14.2d, v5.4s, v8.4s
        umlal   v14.2d, v6.2s, v8.2s
        umlal2  v15.2d, v6.4s, v8.4s
        umlal   v15.2d, v7.2s, v8.2s
        umlal2  v16.2d, v7.4s, v8.4s
        ldur    q8, [x4, #-16]
        umlal2  v9.2d, v1.4s, v8.4s
        umlal   v9.2d, v2.2s, v8.2s
        umlal2  v10.2d, v2.4s, v8.4s
        umlal   v10.2d, v3.2s, v8.2s
        umlal   v15.2d, v4.2s, v8.2s
        umlal2  v11.2d, v3.4s, v8.4s
        umlal2  v16.2d, v4.4s, v8.4s
        umlal   v16.2d, v5.2s, v8.2s
        ldr     q8, [x4, #64]
        umlal2  v13.2d, v5.4s, v8.4s
        umlal   v13.2d, v6.2s, v8.2s
        umlal2  v14.2d, v6.4s, v8.4s
        umlal   v14.2d, v7.2s, v8.2s
        umlal2  v15.2d, v7.4s, v8.4s
        ldur    q8, [x4, #-32]
        umlal2  v9.2d, v2.4s, v8.4s
        umlal   v9.2d, v3.2s, v8.2s
        umlal   v14.2d, v4.2s, v8.2s
        umlal2  v10.2d, v3.4s, v8.4s
        umlal2  v15.2d, v4.4s, v8.4s
        umlal   v15.2d, v5.2s, v8.2s
        umlal2  v16.2d, v5.4s, v8.4s
        umlal   v16.2d, v6.2s, v8.2s
        ldr     q8, [x4, #48]
        umlal2  v13.2d, v6.4s, v8.4s
        umlal   v13.2d, v7.2s, v8.2s
        umlal2  v14.2d, v7.4s, v8.4s
        ldr     q8, [x4, #32]
        umlal2  v13.2d, v7.4s, v8.4s
        ldur    q8, [x4, #-96]
        umlal   v10.2d, v0.2s, v8.2s
        umlal2  v11.2d, v0.4s, v8.4s
        umlal   v11.2d, v1.2s, v8.2s
        umlal2  v12.2d, v1.4s, v8.4s
        umlal   v12.2d, v2.2s, v8.2s
        ldur    q8, [x4, #-80]
        umlal   v11.2d, v0.2s, v8.2s
        umlal2  v12.2d, v0.4s, v8.4s
        umlal   v12.2d, v1.2s, v8.2s
        ldur    q8, [x4, #-64]
        umlal   v12.2d, v0.2s, v8.2s
        add     v8.2d, v13.2d, v9.2d
        add     v13.2d, v14.2d, v10.2d
        add     v14.2d, v15.2d, v11.2d
        add     v15.2d, v16.2d, v12.2d
        ldr     q16, [x4, #32]
        add     v17.4s, v0.4s, v4.4s
        add     v18.4s, v1.4s, v5.4s
        add     v19.4s, v2.4s, v6.4s
        add     v20.4s, v3.4s, v7.4s
        umull   v21.2d, v17.2s, v16.2s
        umull2  v22.2d, v17.4s, v16.4s
        umlal   v22.2d, v18.2s, v16.2s
        umull2  v23.2d, v18.4s, v16.4s
        umlal   v23.2d, v19.2s, v16.2s
        umull2  v24.2d, v19.4s, v16.4s
        umlal   v24.2d, v20.2s, v16.2s
        ldr     q16, [x4, #160]
        umlal2  v21.2d, v17.4s, v16.4s
        umlal   v21.2d, v18.2s, v16.2s
        umlal2  v22.2d, v18.4s, v16.4s
        umlal   v22.2d, v19.2s, v16.2s
        umlal2  v23.2d, v19.4s, v16.4s
        umlal   v23.2d, v20.2s, v16.2s
        umlal2  v24.2d, v20.4s, v16.4s
        ldr     q16, [x4, #144]
        umlal2  v21.2d, v18.4s, v16.4s
        umlal   v21.2d, v19.2s, v16.2s
        umlal2  v22.2d, v19.4s, v16.4s
        umlal   v22.2d, v20.2s, v16.2s
        umlal2  v23.2d, v20.4s, v16.4s
        ldr     q16, [x4, #128]
        umlal2  v21.2d, v19.4s, v16.4s
        umlal   v21.2d, v20.2s, v16.2s
        umlal2  v22.2d, v20.4s, v16.4s
        ldr     q16, [x4, #112]
        umlal2  v21.2d, v20.4s, v16.4s
        ldr     q16, [x4, #48]
        umlal   v22.2d, v17.2s, v16.2s
        umlal2  v23.2d, v17.4s, v16.4s
        umlal   v23.2d, v18.2s, v16.2s
        umlal2  v24.2d, v18.4s, v16.4s
        umlal   v24.2d, v19.2s, v16.2s
        ldr     q16, [x4, #64]
        umlal   v23.2d, v17.2s, v16.2s
        umlal2  v24.2d, v17.4s, v16.4s
        umlal   v24.2d, v18.2s, v16.2s
        ldr     q16, [x4, #80]
        umlal   v24.2d, v17.2s, v16.2s
        sub     v9.2d, v21.2d, v9.2d
        sub     v10.2d, v22.2d, v10.2d
        sub     v11.2d, v23.2d, v11.2d
        sub     v12.2d, v24.2d, v12.2d
        ldur    q16, [x4, #-104]
        umull   v21.2d, v0.2s, v16.2s
        umull2  v22.2d, v0.4s, v16.4s
        umlal   v22.2d, v1.2s, v16.2s
        umull2  v23.2d, v1.4s, v16.4s
        umlal   v23.2d, v2.2s, v16.2s
        umull2  v24.2d, v2.4s, v16.4s
        umlal   v24.2d, v3.2s, v16.2s
        ldur    q16, [x4, #-40]
        umull   v25.2d, v4.2s, v16.2s
        umlal2  v21.2d, v3.4s, v16.4s
        umull2  v26.2d, v4.4s, v16.4s
        umlal   v26.2d, v5.2s, v16.2s
        umull2  v27.2d, v5.4s, v16.4s
        umlal   v27.2d, v6.2s, v16.2s
        umull2  v28.2d, v6.4s, v16.4s
        umlal   v28.2d, v7.2s, v16.2s
        ldur    q16, [x4, #-120]
        umlal2  v21.2d, v0.4s, v16.4s
        umlal2  v22.2d, v1.4s, v16.4s
        umlal2  v23.2d, v2.4s, v16.4s
        umlal2  v24.2d, v3.4s, v16.4s
        ldur    q16, [x4, #-56]
        umlal2  v25.2d, v4.4s, v16.4s
        umlal2  v26.2d, v5.4s, v16.4s
        umlal2  v27.2d, v6.4s, v16.4s
        umlal   v24.2d, v0.2s, v16.2s
        umlal2  v28.2d, v7.4s, v16.4s
        ldur    q16, [x4, #8]
        umlal   v21.2d, v1.2s, v16.2s
        umlal   v22.2d, v2.2s, v16.2s
        umlal   v23.2d, v3.2s, v16.2s
        umlal   v28.2d, v4.2s, v16.2s
        ldur    q16, [x4, #88]
        umlal   v25.2d, v5.2s, v16.2s
        umlal   v26.2d, v6.2s, v16.2s
        umlal   v27.2d, v7.2s, v16.2s
        ldur    q16, [x4, #-8]
        umlal2  v21.2d, v1.4s, v16.4s
        umlal   v21.2d, v2.2s, v16.2s
        umlal2  v22.2d, v2.4s, v16.4s
        umlal   v22.2d, v3.2s, v16.2s
        umlal   v27.2d, v4.2s, v16.2s
        umlal2  v23.2d, v3.4s, v16.4s
        umlal2  v28.2d, v4.4s, v16.4s
        umlal   v28.2d, v5.2s, v16.2s
        ldur    q16, [x4, #72]
        umlal2  v25.2d, v5.4s, v16.4s
        umlal   v25.2d, v6.2s, v16.2s
        umlal2  v26.2d, v6.4s, v16.4s
        umlal   v26.2d, v7.2s, v16.2s
        umlal2  v27.2d, v7.4s, v16.4s
        ldur    q16, [x4, #-24]
        umlal2  v21.2d, v2.4s, v16.4s
        umlal   v21.2d, v3.2s, v16.2s
        umlal   v26.2d, v4.2s, v16.2s
        umlal2  v22.2d, v3.4s, v16.4s
        umlal2  v27.2d, v4.4s, v16.4s
        umlal   v27.2d, v5.2s, v16.2s
        umlal2  v28.2d, v5.4s, v16.4s
        umlal   v28.2d, v6.2s, v16.2s
        ldur    q3, [x4, #56]
        umlal2  v25.2d, v6.4s, v3.4s
        umlal   v25.2d, v7.2s, v3.2s
        umlal2  v26.2d, v7.4s, v3.4s
        ldur    q3, [x4, #40]
        umlal2  v25.2d, v7.4s, v3.4s
        ldur    q3, [x4, #-88]
        umlal   v22.2d, v0.2s, v3.2s
        umlal2  v23.2d, v0.4s, v3.4s
        umlal   v23.2d, v1.2s, v3.2s
        umlal2  v24.2d, v1.4s, v3.4s
        umlal   v24.2d, v2.2s, v3.2s
        ldur    q2, [x4, #-72]
        umlal   v23.2d, v0.2s, v2.2s
        umlal2  v24.2d, v0.4s, v2.4s
        umlal   v24.2d, v1.2s, v2.2s
        add     v0.2d, v25.2d, v21.2d
        add     v1.2d, v26.2d, v22.2d
        add     v2.2d, v27.2d, v23.2d
        add     v3.2d, v28.2d, v24.2d
        ldur    q4, [x4, #40]
        umull   v5.2d, v17.2s, v4.2s
        umull2  v6.2d, v17.4s, v4.4s
        umlal   v6.2d, v18.2s, v4.2s
        umull2  v7.2d, v18.4s, v4.4s
        umlal   v7.2d, v19.2s, v4.2s
        umull2  v16.2d, v19.4s, v4.4s
        umlal   v16.2d, v20.2s, v4.2s
        ldur    q4, [x4, #24]
        umlal2  v5.2d, v17.4s, v4.4s
        umlal2  v6.2d, v18.4s, v4.4s
        umlal2  v7.2d, v19.4s, v4.4s
        umlal2  v16.2d, v20.4s, v4.4s
        ldur    q4, [x4, #168]
        umlal   v5.2d, v18.2s, v4.2s
        umlal   v6.2d, v19.2s, v4.2s
        umlal   v7.2d, v20.2s, v4.2s
        ldur    q4, [x4, #152]
        umlal2  v5.2d, v18.4s, v4.4s
        umlal   v5.2d, v19.2s, v4.2s
        umlal2  v6.2d, v19.4s, v4.4s
        umlal   v6.2d, v20.2s, v4.2s
        umlal2  v7.2d, v20.4s, v4.4s
        ldur    q4, [x4, #136]
        umlal2  v5.2d, v19.4s, v4.4s
        umlal   v5.2d, v20.2s, v4.2s
        umlal2  v6.2d, v20.4s, v4.4s
        ldur    q4, [x4, #120]
        umlal2  v5.2d, v20.4s, v4.4s
        ldur    q4, [x4, #56]
        umlal   v6.2d, v17.2s, v4.2s
        umlal2  v7.2d, v17.4s, v4.4s
        umlal   v7.2d, v18.2s, v4.2s
        umlal2  v16.2d, v18.4s, v4.4s
        umlal   v16.2d, v19.2s, v4.2s
        ldur    q4, [x4, #72]
        umlal   v7.2d, v17.2s, v4.2s
        umlal2  v16.2d, v17.4s, v4.4s
        umlal   v16.2d, v18.2s, v4.2s
        ldur    q4, [x4, #88]
        umlal   v16.2d, v17.2s, v4.2s
        sub     v4.2d, v5.2d, v21.2d
        sub     v5.2d, v6.2d, v22.2d
        sub     v6.2d, v7.2d, v23.2d
        sub     v7.2d, v16.2d, v24.2d
        movi    v16.2d, #0xffffffff
        ushr    v16.2d, v16.2d, #4
        usra    v0.2d, v8.2d, #28
        and     v8.16b, v8.16b, v16.16b
        usra    v4.2d, v9.2d, #28
        and     v9.16b, v9.16b, v16.16b
        usra    v13.2d, v0.2d, #28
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
        stp     q8, q9, [x0, #0]
        stp     q10, q11, [x0, #32]
        uzp2    v0.4s, v0.4s, v1.4s
        uzp2    v1.4s, v2.4s, v3.4s
        uzp2    v2.4s, v4.4s, v5.4s
        uzp2    v3.4s, v6.4s, v7.4s
        stp     q0, q1, [x0, #64]
        stp     q2, q3, [x0, #96]
        ldp     q0, q1, [sp, #128]
        ldp     q2, q3, [sp, #160]
        ldp     q4, q5, [sp, #192]
        ldp     q6, q7, [sp, #224]
        rev64   v0.4s, v0.4s
        rev64   v1.4s, v1.4s
        rev64   v2.4s, v2.4s
        rev64   v3.4s, v3.4s
        rev64   v4.4s, v4.4s
        rev64   v5.4s, v5.4s
        rev64   v6.4s, v6.4s
        rev64   v7.4s, v7.4s
        ldur    q8, [x4, #-112]
        umull   v9.2d, v0.2s, v8.2s
        umull2  v10.2d, v0.4s, v8.4s
        umlal   v10.2d, v1.2s, v8.2s
        umull2  v11.2d, v1.4s, v8.4s
        umlal   v11.2d, v2.2s, v8.2s
        umull2  v12.2d, v2.4s, v8.4s
        umlal   v12.2d, v3.2s, v8.2s
        ldur    q8, [x4, #-48]
        umull   v13.2d, v4.2s, v8.2s
        umlal2  v9.2d, v3.4s, v8.4s
        umull2  v14.2d, v4.4s, v8.4s
        umlal   v14.2d, v5.2s, v8.2s
        umull2  v15.2d, v5.4s, v8.4s
        umlal   v15.2d, v6.2s, v8.2s
        umull2  v16.2d, v6.4s, v8.4s
        umlal   v16.2d, v7.2s, v8.2s
        ldr     q8, [x4, #0]
        umlal2  v9.2d, v0.4s, v8.4s
        umlal   v9.2d, v1.2s, v8.2s
        umlal2  v10.2d, v1.4s, v8.4s
        umlal   v10.2d, v2.2s, v8.2s
        umlal2  v11.2d, v2.4s, v8.4s
        umlal   v11.2d, v3.2s, v8.2s
        umlal   v16.2d, v4.2s, v8.2s
        umlal2  v12.2d, v3.4s, v8.4s
        ldr     q8, [x4, #80]
        umlal2  v13.2d, v4.4s, v8.4s
        umlal   v13.2d, v5.2s, v8.2s
        umlal2  v14.2d, v5.4s, v8.4s
        umlal   v14.2d, v6.2s, v8.2s
        umlal2  v15.2d, v6.4s, v8.4s
        umlal   v15.2d, v7.2s, v8.2s
        umlal2  v16.2d, v7.4s, v8.4s
        ldur    q8, [x4, #-16]
        umlal2  v9.2d, v1.4s, v8.4s
        umlal   v9.2d, v2.2s, v8.2s
        umlal2  v10.2d, v2.4s, v8.4s
        umlal   v10.2d, v3.2s, v8.2s
        umlal   v15.2d, v4.2s, v8.2s
        umlal2  v11.2d, v3.4s, v8.4s
        umlal2  v16.2d, v4.4s, v8.4s
        umlal   v16.2d, v5.2s, v8.2s
        ldr     q8, [x4, #64]
        umlal2  v13.2d, v5.4s, v8.4s
        umlal   v13.2d, v6.2s, v8.2s
        umlal2  v14.2d, v6.4s, v8.4s
        umlal   v14.2d, v7.2s, v8.2s
        umlal2  v15.2d, v7.4s, v8.4s
        ldur    q8, [x4, #-32]
        umlal2  v9.2d, v2.4s, v8.4s
        umlal   v9.2d, v3.2s, v8.2s
        umlal   v14.2d, v4.2s, v8.2s
        umlal2  v10.2d, v3.4s, v8.4s
        umlal2  v15.2d, v4.4s, v8.4s
        umlal   v15.2d, v5.2s, v8.2s
        umlal2  v16.2d, v5.4s, v8.4s
        umlal   v16.2d, v6.2s, v8.2s
        ldr     q8, [x4, #48]
        umlal2  v13.2d, v6.4s, v8.4s
        umlal   v13.2d, v7.2s, v8.2s
        umlal2  v14.2d, v7.4s, v8.4s
        ldr     q8, [x4, #32]
        umlal2  v13.2d, v7.4s, v8.4s
        ldur    q8, [x4, #-96]
        umlal   v10.2d, v0.2s, v8.2s
        umlal2  v11.2d, v0.4s, v8.4s
        umlal   v11.2d, v1.2s, v8.2s
        umlal2  v12.2d, v1.4s, v8.4s
        umlal   v12.2d, v2.2s, v8.2s
        ldur    q8, [x4, #-80]
        umlal   v11.2d, v0.2s, v8.2s
        umlal2  v12.2d, v0.4s, v8.4s
        umlal   v12.2d, v1.2s, v8.2s
        ldur    q8, [x4, #-64]
        umlal   v12.2d, v0.2s, v8.2s
        add     v8.2d, v13.2d, v9.2d
        add     v13.2d, v14.2d, v10.2d
        add     v14.2d, v15.2d, v11.2d
        add     v15.2d, v16.2d, v12.2d
        ldr     q16, [x4, #32]
        add     v17.4s, v0.4s, v4.4s
        add     v18.4s, v1.4s, v5.4s
        add     v19.4s, v2.4s, v6.4s
        add     v20.4s, v3.4s, v7.4s
        umull   v21.2d, v17.2s, v16.2s
        umull2  v22.2d, v17.4s, v16.4s
        umlal   v22.2d, v18.2s, v16.2s
        umull2  v23.2d, v18.4s, v16.4s
        umlal   v23.2d, v19.2s, v16.2s
        umull2  v24.2d, v19.4s, v16.4s
        umlal   v24.2d, v20.2s, v16.2s
        ldr     q16, [x4, #160]
        umlal2  v21.2d, v17.4s, v16.4s
        umlal   v21.2d, v18.2s, v16.2s
        umlal2  v22.2d, v18.4s, v16.4s
        umlal   v22.2d, v19.2s, v16.2s
        umlal2  v23.2d, v19.4s, v16.4s
        umlal   v23.2d, v20.2s, v16.2s
        umlal2  v24.2d, v20.4s, v16.4s
        ldr     q16, [x4, #144]
        umlal2  v21.2d, v18.4s, v16.4s
        umlal   v21.2d, v19.2s, v16.2s
        umlal2  v22.2d, v19.4s, v16.4s
        umlal   v22.2d, v20.2s, v16.2s
        umlal2  v23.2d, v20.4s, v16.4s
        ldr     q16, [x4, #128]
        umlal2  v21.2d, v19.4s, v16.4s
        umlal   v21.2d, v20.2s, v16.2s
        umlal2  v22.2d, v20.4s, v16.4s
        ldr     q16, [x4, #112]
        umlal2  v21.2d, v20.4s, v16.4s
        ldr     q16, [x4, #48]
        umlal   v22.2d, v17.2s, v16.2s
        umlal2  v23.2d, v17.4s, v16.4s
        umlal   v23.2d, v18.2s, v16.2s
        umlal2  v24.2d, v18.4s, v16.4s
        umlal   v24.2d, v19.2s, v16.2s
        ldr     q16, [x4, #64]
        umlal   v23.2d, v17.2s, v16.2s
        umlal2  v24.2d, v17.4s, v16.4s
        umlal   v24.2d, v18.2s, v16.2s
        ldr     q16, [x4, #80]
        umlal   v24.2d, v17.2s, v16.2s
        sub     v9.2d, v21.2d, v9.2d
        sub     v10.2d, v22.2d, v10.2d
        sub     v11.2d, v23.2d, v11.2d
        sub     v12.2d, v24.2d, v12.2d
        ldur    q16, [x4, #-104]
        umull   v21.2d, v0.2s, v16.2s
        umull2  v22.2d, v0.4s, v16.4s
        umlal   v22.2d, v1.2s, v16.2s
        umull2  v23.2d, v1.4s, v16.4s
        umlal   v23.2d, v2.2s, v16.2s
        umull2  v24.2d, v2.4s, v16.4s
        umlal   v24.2d, v3.2s, v16.2s
        ldur    q16, [x4, #-40]
        umull   v25.2d, v4.2s, v16.2s
        umlal2  v21.2d, v3.4s, v16.4s
        umull2  v26.2d, v4.4s, v16.4s
        umlal   v26.2d, v5.2s, v16.2s
        umull2  v27.2d, v5.4s, v16.4s
        umlal   v27.2d, v6.2s, v16.2s
        umull2  v28.2d, v6.4s, v16.4s
        umlal   v28.2d, v7.2s, v16.2s
        ldur    q16, [x4, #-120]
        umlal2  v21.2d, v0.4s, v16.4s
        umlal2  v22.2d, v1.4s, v16.4s
        umlal2  v23.2d, v2.4s, v16.4s
        umlal2  v24.2d, v3.4s, v16.4s
        ldur    q16, [x4, #-56]
        umlal2  v25.2d, v4.4s, v16.4s
        umlal2  v26.2d, v5.4s, v16.4s
        umlal2  v27.2d, v6.4s, v16.4s
        umlal   v24.2d, v0.2s, v16.2s
        umlal2  v28.2d, v7.4s, v16.4s
        ldur    q16, [x4, #8]
        umlal   v21.2d, v1.2s, v16.2s
        umlal   v22.2d, v2.2s, v16.2s
        umlal   v23.2d, v3.2s, v16.2s
        umlal   v28.2d, v4.2s, v16.2s
        ldur    q16, [x4, #88]
        umlal   v25.2d, v5.2s, v16.2s
        umlal   v26.2d, v6.2s, v16.2s
        umlal   v27.2d, v7.2s, v16.2s
        ldur    q16, [x4, #-8]
        umlal2  v21.2d, v1.4s, v16.4s
        umlal   v21.2d, v2.2s, v16.2s
        umlal2  v22.2d, v2.4s, v16.4s
        umlal   v22.2d, v3.2s, v16.2s
        umlal   v27.2d, v4.2s, v16.2s
        umlal2  v23.2d, v3.4s, v16.4s
        umlal2  v28.2d, v4.4s, v16.4s
        umlal   v28.2d, v5.2s, v16.2s
        ldur    q16, [x4, #72]
        umlal2  v25.2d, v5.4s, v16.4s
        umlal   v25.2d, v6.2s, v16.2s
        umlal2  v26.2d, v6.4s, v16.4s
        umlal   v26.2d, v7.2s, v16.2s
        umlal2  v27.2d, v7.4s, v16.4s
        ldur    q16, [x4, #-24]
        umlal2  v21.2d, v2.4s, v16.4s
        umlal   v21.2d, v3.2s, v16.2s
        umlal   v26.2d, v4.2s, v16.2s
        umlal2  v22.2d, v3.4s, v16.4s
        umlal2  v27.2d, v4.4s, v16.4s
        umlal   v27.2d, v5.2s, v16.2s
        umlal2  v28.2d, v5.4s, v16.4s
        umlal   v28.2d, v6.2s, v16.2s
        ldur    q3, [x4, #56]
        umlal2  v25.2d, v6.4s, v3.4s
        umlal   v25.2d, v7.2s, v3.2s
        umlal2  v26.2d, v7.4s, v3.4s
        ldur    q3, [x4, #40]
        umlal2  v25.2d, v7.4s, v3.4s
        ldur    q3, [x4, #-88]
        umlal   v22.2d, v0.2s, v3.2s
        umlal2  v23.2d, v0.4s, v3.4s
        umlal   v23.2d, v1.2s, v3.2s
        umlal2  v24.2d, v1.4s, v3.4s
        umlal   v24.2d, v2.2s, v3.2s
        ldur    q2, [x4, #-72]
        umlal   v23.2d, v0.2s, v2.2s
        umlal2  v24.2d, v0.4s, v2.4s
        umlal   v24.2d, v1.2s, v2.2s
        add     v0.2d, v25.2d, v21.2d
        add     v1.2d, v26.2d, v22.2d
        add     v2.2d, v27.2d, v23.2d
        add     v3.2d, v28.2d, v24.2d
        ldur    q4, [x4, #40]
        umull   v5.2d, v17.2s, v4.2s
        umull2  v6.2d, v17.4s, v4.4s
        umlal   v6.2d, v18.2s, v4.2s
        umull2  v7.2d, v18.4s, v4.4s
        umlal   v7.2d, v19.2s, v4.2s
        umull2  v16.2d, v19.4s, v4.4s
        umlal   v16.2d, v20.2s, v4.2s
        ldur    q4, [x4, #24]
        umlal2  v5.2d, v17.4s, v4.4s
        umlal2  v6.2d, v18.4s, v4.4s
        umlal2  v7.2d, v19.4s, v4.4s
        umlal2  v16.2d, v20.4s, v4.4s
        ldur    q4, [x4, #168]
        umlal   v5.2d, v18.2s, v4.2s
        umlal   v6.2d, v19.2s, v4.2s
        umlal   v7.2d, v20.2s, v4.2s
        ldur    q4, [x4, #152]
        umlal2  v5.2d, v18.4s, v4.4s
        umlal   v5.2d, v19.2s, v4.2s
        umlal2  v6.2d, v19.4s, v4.4s
        umlal   v6.2d, v20.2s, v4.2s
        umlal2  v7.2d, v20.4s, v4.4s
        ldur    q4, [x4, #136]
        umlal2  v5.2d, v19.4s, v4.4s
        umlal   v5.2d, v20.2s, v4.2s
        umlal2  v6.2d, v20.4s, v4.4s
        ldur    q4, [x4, #120]
        umlal2  v5.2d, v20.4s, v4.4s
        ldur    q4, [x4, #56]
        umlal   v6.2d, v17.2s, v4.2s
        umlal2  v7.2d, v17.4s, v4.4s
        umlal   v7.2d, v18.2s, v4.2s
        umlal2  v16.2d, v18.4s, v4.4s
        umlal   v16.2d, v19.2s, v4.2s
        ldur    q4, [x4, #72]
        umlal   v7.2d, v17.2s, v4.2s
        umlal2  v16.2d, v17.4s, v4.4s
        umlal   v16.2d, v18.2s, v4.2s
        ldur    q4, [x4, #88]
        umlal   v16.2d, v17.2s, v4.2s
        sub     v4.2d, v5.2d, v21.2d
        sub     v5.2d, v6.2d, v22.2d
        sub     v6.2d, v7.2d, v23.2d
        sub     v7.2d, v16.2d, v24.2d
        movi    v16.2d, #0xffffffff
        ushr    v16.2d, v16.2d, #4
        usra    v0.2d, v8.2d, #28
        and     v8.16b, v8.16b, v16.16b
        usra    v4.2d, v9.2d, #28
        and     v9.16b, v9.16b, v16.16b
        usra    v13.2d, v0.2d, #28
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
        stp     q8, q9, [x0, #128]
        stp     q10, q11, [x0, #160]
        uzp2    v0.4s, v0.4s, v1.4s
        uzp2    v1.4s, v2.4s, v3.4s
        uzp2    v2.4s, v4.4s, v5.4s
        uzp2    v3.4s, v6.4s, v7.4s
        stp     q0, q1, [x0, #192]
        stp     q2, q3, [x0, #224]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_add)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_madd)

Ledwards448_scalarmuldouble_VARIABLE_TIME_madd:
        CFI_START
        ldp     q0, q1, [x0, #256]
        ldp     q2, q3, [x0, #288]
        ldp     q4, q5, [x0, #320]
        ldp     q6, q7, [x0, #352]
        add     v8.4s, v0.4s, v4.4s
        add     v9.4s, v1.4s, v5.4s
        add     v10.4s, v2.4s, v6.4s
        add     v11.4s, v3.4s, v7.4s
        zip1    v12.4s, v0.4s, v4.4s
        zip2    v0.4s, v0.4s, v4.4s
        zip1    v4.4s, v1.4s, v5.4s
        zip2    v1.4s, v1.4s, v5.4s
        zip1    v5.4s, v2.4s, v6.4s
        zip2    v2.4s, v2.4s, v6.4s
        zip1    v6.4s, v3.4s, v7.4s
        zip2    v3.4s, v3.4s, v7.4s
        add     x4, sp, #1312
        add     v7.4s, v12.4s, v5.4s
        add     v13.4s, v0.4s, v2.4s
        add     v14.4s, v4.4s, v6.4s
        add     v15.4s, v1.4s, v3.4s
        add     v16.4s, v7.4s, v5.4s
        add     v17.4s, v13.4s, v2.4s
        add     v18.4s, v14.4s, v6.4s
        add     v19.4s, v15.4s, v3.4s
        stp     q12, q0, [x4, #-112]
        stp     q4, q1, [x4, #-80]
        stp     q5, q2, [x4, #-48]
        stp     q6, q3, [x4, #-16]
        stp     q7, q13, [x4, #32]
        stp     q14, q15, [x4, #64]
        stp     q16, q17, [x4, #112]
        stp     q18, q19, [x4, #144]
        ldp     q0, q1, [x0, #384]
        ldp     q2, q3, [x0, #416]
        zip1    v4.4s, v0.4s, v8.4s
        zip2    v0.4s, v0.4s, v8.4s
        zip1    v5.4s, v1.4s, v9.4s
        zip2    v1.4s, v1.4s, v9.4s
        zip1    v6.4s, v2.4s, v10.4s
        zip2    v2.4s, v2.4s, v10.4s
        zip1    v7.4s, v3.4s, v11.4s
        zip2    v3.4s, v3.4s, v11.4s
        movi    v8.2d, #0xffffffffffffffff
        ushr    v8.4s, v8.4s, #4
        ushr    v9.4s, v4.4s, #28
        ushr    v10.4s, v0.4s, #28
        ushr    v11.4s, v5.4s, #28
        ushr    v12.4s, v1.4s, #28
        ushr    v13.4s, v6.4s, #28
        ushr    v14.4s, v2.4s, #28
        ushr    v15.4s, v7.4s, #28
        ushr    v16.4s, v3.4s, #28
        and     v4.16b, v4.16b, v8.16b
        and     v0.16b, v0.16b, v8.16b
        and     v5.16b, v5.16b, v8.16b
        and     v1.16b, v1.16b, v8.16b
        and     v6.16b, v6.16b, v8.16b
        and     v2.16b, v2.16b, v8.16b
        and     v7.16b, v7.16b, v8.16b
        and     v3.16b, v3.16b, v8.16b
        ext     v8.16b, v16.16b, v9.16b, #8
        add     v4.4s, v4.4s, v8.4s
        ext     v8.16b, v9.16b, v10.16b, #8
        add     v0.4s, v0.4s, v8.4s
        ext     v8.16b, v10.16b, v11.16b, #8
        add     v5.4s, v5.4s, v8.4s
        ext     v8.16b, v11.16b, v12.16b, #8
        add     v1.4s, v1.4s, v8.4s
        add     v8.4s, v12.4s, v16.4s
        ext     v8.16b, v8.16b, v13.16b, #8
        add     v6.4s, v6.4s, v8.4s
        ext     v8.16b, v13.16b, v14.16b, #8
        add     v2.4s, v2.4s, v8.4s
        ext     v8.16b, v14.16b, v15.16b, #8
        add     v7.4s, v7.4s, v8.4s
        ext     v8.16b, v15.16b, v16.16b, #8
        add     v3.4s, v3.4s, v8.4s
        add     x5, sp, #1632
        add     v8.4s, v4.4s, v6.4s
        add     v9.4s, v0.4s, v2.4s
        add     v10.4s, v5.4s, v7.4s
        add     v11.4s, v1.4s, v3.4s
        add     v12.4s, v8.4s, v6.4s
        add     v13.4s, v9.4s, v2.4s
        add     v14.4s, v10.4s, v7.4s
        add     v15.4s, v11.4s, v3.4s
        stp     q4, q0, [x5, #-112]
        stp     q5, q1, [x5, #-80]
        stp     q6, q2, [x5, #-48]
        stp     q7, q3, [x5, #-16]
        stp     q8, q9, [x5, #32]
        stp     q10, q11, [x5, #64]
        stp     q12, q13, [x5, #112]
        stp     q14, q15, [x5, #144]
        ldp     q0, q1, [x0, #0]
        ldp     q2, q3, [x0, #32]
        ldp     q4, q5, [x0, #64]
        ldp     q6, q7, [x0, #96]
        zip1    v8.4s, v0.4s, v4.4s
        zip2    v0.4s, v0.4s, v4.4s
        zip1    v4.4s, v1.4s, v5.4s
        zip2    v1.4s, v1.4s, v5.4s
        zip1    v5.4s, v2.4s, v6.4s
        zip2    v2.4s, v2.4s, v6.4s
        zip1    v6.4s, v3.4s, v7.4s
        zip2    v3.4s, v3.4s, v7.4s
        ldur    q7, [x4, #-112]
        umull   v9.2d, v8.2s, v7.2s
        umull2  v10.2d, v8.4s, v7.4s
        umlal   v10.2d, v0.2s, v7.2s
        umull2  v11.2d, v0.4s, v7.4s
        umlal   v11.2d, v4.2s, v7.2s
        umull2  v12.2d, v4.4s, v7.4s
        umlal   v12.2d, v1.2s, v7.2s
        ldur    q7, [x4, #-48]
        umull   v13.2d, v5.2s, v7.2s
        umlal2  v9.2d, v1.4s, v7.4s
        umull2  v14.2d, v5.4s, v7.4s
        umlal   v14.2d, v2.2s, v7.2s
        umull2  v15.2d, v2.4s, v7.4s
        umlal   v15.2d, v6.2s, v7.2s
        umull2  v16.2d, v6.4s, v7.4s
        umlal   v16.2d, v3.2s, v7.2s
        ldr     q7, [x4, #0]
        umlal2  v9.2d, v8.4s, v7.4s
        umlal   v9.2d, v0.2s, v7.2s
        umlal2  v10.2d, v0.4s, v7.4s
        umlal   v10.2d, v4.2s, v7.2s
        umlal2  v11.2d, v4.4s, v7.4s
        umlal   v11.2d, v1.2s, v7.2s
        umlal   v16.2d, v5.2s, v7.2s
        umlal2  v12.2d, v1.4s, v7.4s
        ldr     q7, [x4, #80]
        umlal2  v13.2d, v5.4s, v7.4s
        umlal   v13.2d, v2.2s, v7.2s
        umlal2  v14.2d, v2.4s, v7.4s
        umlal   v14.2d, v6.2s, v7.2s
        umlal2  v15.2d, v6.4s, v7.4s
        umlal   v15.2d, v3.2s, v7.2s
        umlal2  v16.2d, v3.4s, v7.4s
        ldur    q7, [x4, #-16]
        umlal2  v9.2d, v0.4s, v7.4s
        umlal   v9.2d, v4.2s, v7.2s
        umlal2  v10.2d, v4.4s, v7.4s
        umlal   v10.2d, v1.2s, v7.2s
        umlal   v15.2d, v5.2s, v7.2s
        umlal2  v11.2d, v1.4s, v7.4s
        umlal2  v16.2d, v5.4s, v7.4s
        umlal   v16.2d, v2.2s, v7.2s
        ldr     q7, [x4, #64]
        umlal2  v13.2d, v2.4s, v7.4s
        umlal   v13.2d, v6.2s, v7.2s
        umlal2  v14.2d, v6.4s, v7.4s
        umlal   v14.2d, v3.2s, v7.2s
        umlal2  v15.2d, v3.4s, v7.4s
        ldur    q7, [x4, #-32]
        umlal2  v9.2d, v4.4s, v7.4s
        umlal   v9.2d, v1.2s, v7.2s
        umlal   v14.2d, v5.2s, v7.2s
        umlal2  v10.2d, v1.4s, v7.4s
        umlal2  v15.2d, v5.4s, v7.4s
        umlal   v15.2d, v2.2s, v7.2s
        umlal2  v16.2d, v2.4s, v7.4s
        umlal   v16.2d, v6.2s, v7.2s
        ldr     q7, [x4, #48]
        umlal2  v13.2d, v6.4s, v7.4s
        umlal   v13.2d, v3.2s, v7.2s
        umlal2  v14.2d, v3.4s, v7.4s
        ldr     q7, [x4, #32]
        umlal2  v13.2d, v3.4s, v7.4s
        ldur    q7, [x4, #-96]
        umlal   v10.2d, v8.2s, v7.2s
        umlal2  v11.2d, v8.4s, v7.4s
        umlal   v11.2d, v0.2s, v7.2s
        umlal2  v12.2d, v0.4s, v7.4s
        umlal   v12.2d, v4.2s, v7.2s
        ldur    q7, [x4, #-80]
        umlal   v11.2d, v8.2s, v7.2s
        umlal2  v12.2d, v8.4s, v7.4s
        umlal   v12.2d, v0.2s, v7.2s
        ldur    q7, [x4, #-64]
        umlal   v12.2d, v8.2s, v7.2s
        add     v7.2d, v13.2d, v9.2d
        add     v13.2d, v14.2d, v10.2d
        add     v14.2d, v15.2d, v11.2d
        add     v15.2d, v16.2d, v12.2d
        ldr     q16, [x4, #32]
        add     v17.4s, v8.4s, v5.4s
        add     v18.4s, v0.4s, v2.4s
        add     v19.4s, v4.4s, v6.4s
        add     v20.4s, v1.4s, v3.4s
        umull   v21.2d, v17.2s, v16.2s
        umull2  v22.2d, v17.4s, v16.4s
        umlal   v22.2d, v18.2s, v16.2s
        umull2  v23.2d, v18.4s, v16.4s
        umlal   v23.2d, v19.2s, v16.2s
        umull2  v24.2d, v19.4s, v16.4s
        umlal   v24.2d, v20.2s, v16.2s
        ldr     q16, [x4, #160]
        umlal2  v21.2d, v17.4s, v16.4s
        umlal   v21.2d, v18.2s, v16.2s
        umlal2  v22.2d, v18.4s, v16.4s
        umlal   v22.2d, v19.2s, v16.2s
        umlal2  v23.2d, v19.4s, v16.4s
        umlal   v23.2d, v20.2s, v16.2s
        umlal2  v24.2d, v20.4s, v16.4s
        ldr     q16, [x4, #144]
        umlal2  v21.2d, v18.4s, v16.4s
        umlal   v21.2d, v19.2s, v16.2s
        umlal2  v22.2d, v19.4s, v16.4s
        umlal   v22.2d, v20.2s, v16.2s
        umlal2  v23.2d, v20.4s, v16.4s
        ldr     q16, [x4, #128]
        umlal2  v21.2d, v19.4s, v16.4s
        umlal   v21.2d, v20.2s, v16.2s
        umlal2  v22.2d, v20.4s, v16.4s
        ldr     q16, [x4, #112]
        umlal2  v21.2d, v20.4s, v16.4s
        ldr     q16, [x4, #48]
        umlal   v22.2d, v17.2s, v16.2s
        umlal2  v23.2d, v17.4s, v16.4s
        umlal   v23.2d, v18.2s, v16.2s
        umlal2  v24.2d, v18.4s, v16.4s
        umlal   v24.2d, v19.2s, v16.2s
        ldr     q16, [x4, #64]
        umlal   v23.2d, v17.2s, v16.2s
        umlal2  v24.2d, v17.4s, v16.4s
        umlal   v24.2d, v18.2s, v16.2s
        ldr     q16, [x4, #80]
        umlal   v24.2d, v17.2s, v16.2s
        sub     v9.2d, v21.2d, v9.2d
        sub     v10.2d, v22.2d, v10.2d
        sub     v11.2d, v23.2d, v11.2d
        sub     v12.2d, v24.2d, v12.2d
        ldur    q16, [x4, #-104]
        umull   v21.2d, v8.2s, v16.2s
        umull2  v22.2d, v8.4s, v16.4s
        umlal   v22.2d, v0.2s, v16.2s
        umull2  v23.2d, v0.4s, v16.4s
        umlal   v23.2d, v4.2s, v16.2s
        umull2  v24.2d, v4.4s, v16.4s
        umlal   v24.2d, v1.2s, v16.2s
        ldur    q16, [x4, #-40]
        umull   v25.2d, v5.2s, v16.2s
        umlal2  v21.2d, v1.4s, v16.4s
        umull2  v26.2d, v5.4s, v16.4s
        umlal   v26.2d, v2.2s, v16.2s
        umull2  v27.2d, v2.4s, v16.4s
        umlal   v27.2d, v6.2s, v16.2s
        umull2  v28.2d, v6.4s, v16.4s
        umlal   v28.2d, v3.2s, v16.2s
        ldur    q16, [x4, #-120]
        umlal2  v21.2d, v8.4s, v16.4s
        umlal2  v22.2d, v0.4s, v16.4s
        umlal2  v23.2d, v4.4s, v16.4s
        umlal2  v24.2d, v1.4s, v16.4s
        ldur    q16, [x4, #-56]
        umlal2  v25.2d, v5.4s, v16.4s
        umlal2  v26.2d, v2.4s, v16.4s
        umlal2  v27.2d, v6.4s, v16.4s
        umlal   v24.2d, v8.2s, v16.2s
        umlal2  v28.2d, v3.4s, v16.4s
        ldur    q16, [x4, #8]
        umlal   v21.2d, v0.2s, v16.2s
        umlal   v22.2d, v4.2s, v16.2s
        umlal   v23.2d, v1.2s, v16.2s
        umlal   v28.2d, v5.2s, v16.2s
        ldur    q16, [x4, #88]
        umlal   v25.2d, v2.2s, v16.2s
        umlal   v26.2d, v6.2s, v16.2s
        umlal   v27.2d, v3.2s, v16.2s
        ldur    q16, [x4, #-8]
        umlal2  v21.2d, v0.4s, v16.4s
        umlal   v21.2d, v4.2s, v16.2s
        umlal2  v22.2d, v4.4s, v16.4s
        umlal   v22.2d, v1.2s, v16.2s
        umlal   v27.2d, v5.2s, v16.2s
        umlal2  v23.2d, v1.4s, v16.4s
        umlal2  v28.2d, v5.4s, v16.4s
        umlal   v28.2d, v2.2s, v16.2s
        ldur    q16, [x4, #72]
        umlal2  v25.2d, v2.4s, v16.4s
        umlal   v25.2d, v6.2s, v16.2s
        umlal2  v26.2d, v6.4s, v16.4s
        umlal   v26.2d, v3.2s, v16.2s
        umlal2  v27.2d, v3.4s, v16.4s
        ldur    q16, [x4, #-24]
        umlal2  v21.2d, v4.4s, v16.4s
        umlal   v21.2d, v1.2s, v16.2s
        umlal   v26.2d, v5.2s, v16.2s
        umlal2  v22.2d, v1.4s, v16.4s
        umlal2  v27.2d, v5.4s, v16.4s
        umlal   v27.2d, v2.2s, v16.2s
        umlal2  v28.2d, v2.4s, v16.4s
        umlal   v28.2d, v6.2s, v16.2s
        ldur    q1, [x4, #56]
        umlal2  v25.2d, v6.4s, v1.4s
        umlal   v25.2d, v3.2s, v1.2s
        umlal2  v26.2d, v3.4s, v1.4s
        ldur    q1, [x4, #40]
        umlal2  v25.2d, v3.4s, v1.4s
        ldur    q1, [x4, #-88]
        umlal   v22.2d, v8.2s, v1.2s
        umlal2  v23.2d, v8.4s, v1.4s
        umlal   v23.2d, v0.2s, v1.2s
        umlal2  v24.2d, v0.4s, v1.4s
        umlal   v24.2d, v4.2s, v1.2s
        ldur    q1, [x4, #-72]
        umlal   v23.2d, v8.2s, v1.2s
        umlal2  v24.2d, v8.4s, v1.4s
        umlal   v24.2d, v0.2s, v1.2s
        add     v0.2d, v25.2d, v21.2d
        add     v1.2d, v26.2d, v22.2d
        add     v2.2d, v27.2d, v23.2d
        add     v3.2d, v28.2d, v24.2d
        ldur    q4, [x4, #40]
        umull   v5.2d, v17.2s, v4.2s
        umull2  v6.2d, v17.4s, v4.4s
        umlal   v6.2d, v18.2s, v4.2s
        umull2  v8.2d, v18.4s, v4.4s
        umlal   v8.2d, v19.2s, v4.2s
        umull2  v16.2d, v19.4s, v4.4s
        umlal   v16.2d, v20.2s, v4.2s
        ldur    q4, [x4, #24]
        umlal2  v5.2d, v17.4s, v4.4s
        umlal2  v6.2d, v18.4s, v4.4s
        umlal2  v8.2d, v19.4s, v4.4s
        umlal2  v16.2d, v20.4s, v4.4s
        ldur    q4, [x4, #168]
        umlal   v5.2d, v18.2s, v4.2s
        umlal   v6.2d, v19.2s, v4.2s
        umlal   v8.2d, v20.2s, v4.2s
        ldur    q4, [x4, #152]
        umlal2  v5.2d, v18.4s, v4.4s
        umlal   v5.2d, v19.2s, v4.2s
        umlal2  v6.2d, v19.4s, v4.4s
        umlal   v6.2d, v20.2s, v4.2s
        umlal2  v8.2d, v20.4s, v4.4s
        ldur    q4, [x4, #136]
        umlal2  v5.2d, v19.4s, v4.4s
        umlal   v5.2d, v20.2s, v4.2s
        umlal2  v6.2d, v20.4s, v4.4s
        ldur    q4, [x4, #120]
        umlal2  v5.2d, v20.4s, v4.4s
        ldur    q4, [x4, #56]
        umlal   v6.2d, v17.2s, v4.2s
        umlal2  v8.2d, v17.4s, v4.4s
        umlal   v8.2d, v18.2s, v4.2s
        umlal2  v16.2d, v18.4s, v4.4s
        umlal   v16.2d, v19.2s, v4.2s
        ldur    q4, [x4, #72]
        umlal   v8.2d, v17.2s, v4.2s
        umlal2  v16.2d, v17.4s, v4.4s
        umlal   v16.2d, v18.2s, v4.2s
        ldur    q4, [x4, #88]
        umlal   v16.2d, v17.2s, v4.2s
        sub     v4.2d, v5.2d, v21.2d
        sub     v5.2d, v6.2d, v22.2d
        sub     v6.2d, v8.2d, v23.2d
        sub     v8.2d, v16.2d, v24.2d
        movi    v16.2d, #0xffffffff
        ushr    v16.2d, v16.2d, #4
        usra    v0.2d, v7.2d, #28
        and     v7.16b, v7.16b, v16.16b
        usra    v4.2d, v9.2d, #28
        and     v9.16b, v9.16b, v16.16b
        usra    v13.2d, v0.2d, #28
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
        usra    v8.2d, v12.2d, #28
        and     v12.16b, v12.16b, v16.16b
        usra    v9.2d, v3.2d, #28
        usra    v9.2d, v8.2d, #28
        usra    v7.2d, v8.2d, #28
        and     v3.16b, v3.16b, v16.16b
        and     v8.16b, v8.16b, v16.16b
        usra    v0.2d, v7.2d, #28
        and     v7.16b, v7.16b, v16.16b
        usra    v4.2d, v9.2d, #28
        and     v9.16b, v9.16b, v16.16b
        uzp1    v0.4s, v7.4s, v0.4s
        uzp1    v1.4s, v13.4s, v1.4s
        uzp1    v2.4s, v14.4s, v2.4s
        uzp1    v3.4s, v15.4s, v3.4s
        uzp1    v4.4s, v9.4s, v4.4s
        uzp1    v5.4s, v10.4s, v5.4s
        uzp1    v6.4s, v11.4s, v6.4s
        uzp1    v7.4s, v12.4s, v8.4s
        stp     q0, q1, [sp, #0]
        stp     q2, q3, [sp, #32]
        stp     q4, q5, [sp, #64]
        stp     q6, q7, [sp, #96]
        ldp     q0, q1, [x0, #0]
        ldp     q2, q3, [x0, #32]
        ldp     q4, q5, [x0, #64]
        ldp     q6, q7, [x0, #96]
        ldp     q8, q9, [x0, #192]
        ldp     q10, q11, [x0, #224]
        add     v0.4s, v0.4s, v4.4s
        add     v1.4s, v1.4s, v5.4s
        add     v2.4s, v2.4s, v6.4s
        add     v3.4s, v3.4s, v7.4s
        zip1    v4.4s, v8.4s, v0.4s
        zip2    v0.4s, v8.4s, v0.4s
        zip1    v5.4s, v9.4s, v1.4s
        zip2    v1.4s, v9.4s, v1.4s
        zip1    v6.4s, v10.4s, v2.4s
        zip2    v2.4s, v10.4s, v2.4s
        zip1    v7.4s, v11.4s, v3.4s
        zip2    v3.4s, v11.4s, v3.4s
        ldur    q8, [x5, #-112]
        umull   v9.2d, v4.2s, v8.2s
        umull2  v10.2d, v4.4s, v8.4s
        umlal   v10.2d, v0.2s, v8.2s
        umull2  v11.2d, v0.4s, v8.4s
        umlal   v11.2d, v5.2s, v8.2s
        umull2  v12.2d, v5.4s, v8.4s
        umlal   v12.2d, v1.2s, v8.2s
        ldur    q8, [x5, #-48]
        umull   v13.2d, v6.2s, v8.2s
        umlal2  v9.2d, v1.4s, v8.4s
        umull2  v14.2d, v6.4s, v8.4s
        umlal   v14.2d, v2.2s, v8.2s
        umull2  v15.2d, v2.4s, v8.4s
        umlal   v15.2d, v7.2s, v8.2s
        umull2  v16.2d, v7.4s, v8.4s
        umlal   v16.2d, v3.2s, v8.2s
        ldr     q8, [x5, #0]
        umlal2  v9.2d, v4.4s, v8.4s
        umlal   v9.2d, v0.2s, v8.2s
        umlal2  v10.2d, v0.4s, v8.4s
        umlal   v10.2d, v5.2s, v8.2s
        umlal2  v11.2d, v5.4s, v8.4s
        umlal   v11.2d, v1.2s, v8.2s
        umlal   v16.2d, v6.2s, v8.2s
        umlal2  v12.2d, v1.4s, v8.4s
        ldr     q8, [x5, #80]
        umlal2  v13.2d, v6.4s, v8.4s
        umlal   v13.2d, v2.2s, v8.2s
        umlal2  v14.2d, v2.4s, v8.4s
        umlal   v14.2d, v7.2s, v8.2s
        umlal2  v15.2d, v7.4s, v8.4s
        umlal   v15.2d, v3.2s, v8.2s
        umlal2  v16.2d, v3.4s, v8.4s
        ldur    q8, [x5, #-16]
        umlal2  v9.2d, v0.4s, v8.4s
        umlal   v9.2d, v5.2s, v8.2s
        umlal2  v10.2d, v5.4s, v8.4s
        umlal   v10.2d, v1.2s, v8.2s
        umlal   v15.2d, v6.2s, v8.2s
        umlal2  v11.2d, v1.4s, v8.4s
        umlal2  v16.2d, v6.4s, v8.4s
        umlal   v16.2d, v2.2s, v8.2s
        ldr     q8, [x5, #64]
        umlal2  v13.2d, v2.4s, v8.4s
        umlal   v13.2d, v7.2s, v8.2s
        umlal2  v14.2d, v7.4s, v8.4s
        umlal   v14.2d, v3.2s, v8.2s
        umlal2  v15.2d, v3.4s, v8.4s
        ldur    q8, [x5, #-32]
        umlal2  v9.2d, v5.4s, v8.4s
        umlal   v9.2d, v1.2s, v8.2s
        umlal   v14.2d, v6.2s, v8.2s
        umlal2  v10.2d, v1.4s, v8.4s
        umlal2  v15.2d, v6.4s, v8.4s
        umlal   v15.2d, v2.2s, v8.2s
        umlal2  v16.2d, v2.4s, v8.4s
        umlal   v16.2d, v7.2s, v8.2s
        ldr     q8, [x5, #48]
        umlal2  v13.2d, v7.4s, v8.4s
        umlal   v13.2d, v3.2s, v8.2s
        umlal2  v14.2d, v3.4s, v8.4s
        ldr     q8, [x5, #32]
        umlal2  v13.2d, v3.4s, v8.4s
        ldur    q8, [x5, #-96]
        umlal   v10.2d, v4.2s, v8.2s
        umlal2  v11.2d, v4.4s, v8.4s
        umlal   v11.2d, v0.2s, v8.2s
        umlal2  v12.2d, v0.4s, v8.4s
        umlal   v12.2d, v5.2s, v8.2s
        ldur    q8, [x5, #-80]
        umlal   v11.2d, v4.2s, v8.2s
        umlal2  v12.2d, v4.4s, v8.4s
        umlal   v12.2d, v0.2s, v8.2s
        ldur    q8, [x5, #-64]
        umlal   v12.2d, v4.2s, v8.2s
        add     v8.2d, v13.2d, v9.2d
        add     v13.2d, v14.2d, v10.2d
        add     v14.2d, v15.2d, v11.2d
        add     v15.2d, v16.2d, v12.2d
        ldr     q16, [x5, #32]
        add     v17.4s, v4.4s, v6.4s
        add     v18.4s, v0.4s, v2.4s
        add     v19.4s, v5.4s, v7.4s
        add     v20.4s, v1.4s, v3.4s
        umull   v21.2d, v17.2s, v16.2s
        umull2  v22.2d, v17.4s, v16.4s
        umlal   v22.2d, v18.2s, v16.2s
        umull2  v23.2d, v18.4s, v16.4s
        umlal   v23.2d, v19.2s, v16.2s
        umull2  v24.2d, v19.4s, v16.4s
        umlal   v24.2d, v20.2s, v16.2s
        ldr     q16, [x5, #160]
        umlal2  v21.2d, v17.4s, v16.4s
        umlal   v21.2d, v18.2s, v16.2s
        umlal2  v22.2d, v18.4s, v16.4s
        umlal   v22.2d, v19.2s, v16.2s
        umlal2  v23.2d, v19.4s, v16.4s
        umlal   v23.2d, v20.2s, v16.2s
        umlal2  v24.2d, v20.4s, v16.4s
        ldr     q16, [x5, #144]
        umlal2  v21.2d, v18.4s, v16.4s
        umlal   v21.2d, v19.2s, v16.2s
        umlal2  v22.2d, v19.4s, v16.4s
        umlal   v22.2d, v20.2s, v16.2s
        umlal2  v23.2d, v20.4s, v16.4s
        ldr     q16, [x5, #128]
        umlal2  v21.2d, v19.4s, v16.4s
        umlal   v21.2d, v20.2s, v16.2s
        umlal2  v22.2d, v20.4s, v16.4s
        ldr     q16, [x5, #112]
        umlal2  v21.2d, v20.4s, v16.4s
        ldr     q16, [x5, #48]
        umlal   v22.2d, v17.2s, v16.2s
        umlal2  v23.2d, v17.4s, v16.4s
        umlal   v23.2d, v18.2s, v16.2s
        umlal2  v24.2d, v18.4s, v16.4s
        umlal   v24.2d, v19.2s, v16.2s
        ldr     q16, [x5, #64]
        umlal   v23.2d, v17.2s, v16.2s
        umlal2  v24.2d, v17.4s, v16.4s
        umlal   v24.2d, v18.2s, v16.2s
        ldr     q16, [x5, #80]
        umlal   v24.2d, v17.2s, v16.2s
        sub     v9.2d, v21.2d, v9.2d
        sub     v10.2d, v22.2d, v10.2d
        sub     v11.2d, v23.2d, v11.2d
        sub     v12.2d, v24.2d, v12.2d
        ldur    q16, [x5, #-104]
        umull   v21.2d, v4.2s, v16.2s
        umull2  v22.2d, v4.4s, v16.4s
        umlal   v22.2d, v0.2s, v16.2s
        umull2  v23.2d, v0.4s, v16.4s
        umlal   v23.2d, v5.2s, v16.2s
        umull2  v24.2d, v5.4s, v16.4s
        umlal   v24.2d, v1.2s, v16.2s
        ldur    q16, [x5, #-40]
        umull   v25.2d, v6.2s, v16.2s
        umlal2  v21.2d, v1.4s, v16.4s
        umull2  v26.2d, v6.4s, v16.4s
        umlal   v26.2d, v2.2s, v16.2s
        umull2  v27.2d, v2.4s, v16.4s
        umlal   v27.2d, v7.2s, v16.2s
        umull2  v28.2d, v7.4s, v16.4s
        umlal   v28.2d, v3.2s, v16.2s
        ldur    q16, [x5, #-120]
        umlal2  v21.2d, v4.4s, v16.4s
        umlal2  v22.2d, v0.4s, v16.4s
        umlal2  v23.2d, v5.4s, v16.4s
        umlal2  v24.2d, v1.4s, v16.4s
        ldur    q16, [x5, #-56]
        umlal2  v25.2d, v6.4s, v16.4s
        umlal2  v26.2d, v2.4s, v16.4s
        umlal2  v27.2d, v7.4s, v16.4s
        umlal   v24.2d, v4.2s, v16.2s
        umlal2  v28.2d, v3.4s, v16.4s
        ldur    q16, [x5, #8]
        umlal   v21.2d, v0.2s, v16.2s
        umlal   v22.2d, v5.2s, v16.2s
        umlal   v23.2d, v1.2s, v16.2s
        umlal   v28.2d, v6.2s, v16.2s
        ldur    q16, [x5, #88]
        umlal   v25.2d, v2.2s, v16.2s
        umlal   v26.2d, v7.2s, v16.2s
        umlal   v27.2d, v3.2s, v16.2s
        ldur    q16, [x5, #-8]
        umlal2  v21.2d, v0.4s, v16.4s
        umlal   v21.2d, v5.2s, v16.2s
        umlal2  v22.2d, v5.4s, v16.4s
        umlal   v22.2d, v1.2s, v16.2s
        umlal   v27.2d, v6.2s, v16.2s
        umlal2  v23.2d, v1.4s, v16.4s
        umlal2  v28.2d, v6.4s, v16.4s
        umlal   v28.2d, v2.2s, v16.2s
        ldur    q16, [x5, #72]
        umlal2  v25.2d, v2.4s, v16.4s
        umlal   v25.2d, v7.2s, v16.2s
        umlal2  v26.2d, v7.4s, v16.4s
        umlal   v26.2d, v3.2s, v16.2s
        umlal2  v27.2d, v3.4s, v16.4s
        ldur    q16, [x5, #-24]
        umlal2  v21.2d, v5.4s, v16.4s
        umlal   v21.2d, v1.2s, v16.2s
        umlal   v26.2d, v6.2s, v16.2s
        umlal2  v22.2d, v1.4s, v16.4s
        umlal2  v27.2d, v6.4s, v16.4s
        umlal   v27.2d, v2.2s, v16.2s
        umlal2  v28.2d, v2.4s, v16.4s
        umlal   v28.2d, v7.2s, v16.2s
        ldur    q1, [x5, #56]
        umlal2  v25.2d, v7.4s, v1.4s
        umlal   v25.2d, v3.2s, v1.2s
        umlal2  v26.2d, v3.4s, v1.4s
        ldur    q1, [x5, #40]
        umlal2  v25.2d, v3.4s, v1.4s
        ldur    q1, [x5, #-88]
        umlal   v22.2d, v4.2s, v1.2s
        umlal2  v23.2d, v4.4s, v1.4s
        umlal   v23.2d, v0.2s, v1.2s
        umlal2  v24.2d, v0.4s, v1.4s
        umlal   v24.2d, v5.2s, v1.2s
        ldur    q1, [x5, #-72]
        umlal   v23.2d, v4.2s, v1.2s
        umlal2  v24.2d, v4.4s, v1.4s
        umlal   v24.2d, v0.2s, v1.2s
        add     v0.2d, v25.2d, v21.2d
        add     v1.2d, v26.2d, v22.2d
        add     v2.2d, v27.2d, v23.2d
        add     v3.2d, v28.2d, v24.2d
        ldur    q4, [x5, #40]
        umull   v5.2d, v17.2s, v4.2s
        umull2  v6.2d, v17.4s, v4.4s
        umlal   v6.2d, v18.2s, v4.2s
        umull2  v7.2d, v18.4s, v4.4s
        umlal   v7.2d, v19.2s, v4.2s
        umull2  v16.2d, v19.4s, v4.4s
        umlal   v16.2d, v20.2s, v4.2s
        ldur    q4, [x5, #24]
        umlal2  v5.2d, v17.4s, v4.4s
        umlal2  v6.2d, v18.4s, v4.4s
        umlal2  v7.2d, v19.4s, v4.4s
        umlal2  v16.2d, v20.4s, v4.4s
        ldur    q4, [x5, #168]
        umlal   v5.2d, v18.2s, v4.2s
        umlal   v6.2d, v19.2s, v4.2s
        umlal   v7.2d, v20.2s, v4.2s
        ldur    q4, [x5, #152]
        umlal2  v5.2d, v18.4s, v4.4s
        umlal   v5.2d, v19.2s, v4.2s
        umlal2  v6.2d, v19.4s, v4.4s
        umlal   v6.2d, v20.2s, v4.2s
        umlal2  v7.2d, v20.4s, v4.4s
        ldur    q4, [x5, #136]
        umlal2  v5.2d, v19.4s, v4.4s
        umlal   v5.2d, v20.2s, v4.2s
        umlal2  v6.2d, v20.4s, v4.4s
        ldur    q4, [x5, #120]
        umlal2  v5.2d, v20.4s, v4.4s
        ldur    q4, [x5, #56]
        umlal   v6.2d, v17.2s, v4.2s
        umlal2  v7.2d, v17.4s, v4.4s
        umlal   v7.2d, v18.2s, v4.2s
        umlal2  v16.2d, v18.4s, v4.4s
        umlal   v16.2d, v19.2s, v4.2s
        ldur    q4, [x5, #72]
        umlal   v7.2d, v17.2s, v4.2s
        umlal2  v16.2d, v17.4s, v4.4s
        umlal   v16.2d, v18.2s, v4.2s
        ldur    q4, [x5, #88]
        umlal   v16.2d, v17.2s, v4.2s
        sub     v4.2d, v5.2d, v21.2d
        sub     v5.2d, v6.2d, v22.2d
        sub     v6.2d, v7.2d, v23.2d
        sub     v7.2d, v16.2d, v24.2d
        movi    v16.2d, #0xffffffff
        ushr    v16.2d, v16.2d, #4
        usra    v0.2d, v8.2d, #28
        and     v8.16b, v8.16b, v16.16b
        usra    v4.2d, v9.2d, #28
        and     v9.16b, v9.16b, v16.16b
        usra    v13.2d, v0.2d, #28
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
        ldp     q8, q9, [sp, #0]
        ldp     q10, q11, [sp, #32]
        ldp     q12, q13, [sp, #64]
        ldp     q14, q15, [sp, #96]
        ldp     q16, q17, [x0, #128]
        ldp     q18, q19, [x0, #160]
        movi    v20.2d, #0xffffffffffffffff
        ushr    v21.4s, v20.4s, #4
        shl     v21.4s, v21.4s, #1
        ushr    v20.4s, v20.4s, #5
        shl     v20.4s, v20.4s, #2
        zip1    v20.2d, v20.2d, v21.2d
        shl     v22.4s, v21.4s, #1
        shl     v23.4s, v20.4s, #1
        zip1    v24.4s, v16.4s, v16.4s
        trn2    v25.4s, v24.4s, v8.4s
        trn1    v26.4s, v0.4s, v8.4s
        add     v25.4s, v25.4s, v21.4s
        sub     v25.4s, v25.4s, v26.4s
        rev64   v26.4s, v8.4s
        add     v8.4s, v8.4s, v26.4s
        sub     v8.4s, v22.4s, v8.4s
        trn1    v8.4s, v8.4s, v0.4s
        trn2    v0.4s, v0.4s, v24.4s
        add     v0.4s, v0.4s, v8.4s
        zip2    v8.4s, v16.4s, v16.4s
        trn2    v16.4s, v8.4s, v9.4s
        trn1    v24.4s, v1.4s, v9.4s
        add     v16.4s, v16.4s, v21.4s
        sub     v16.4s, v16.4s, v24.4s
        rev64   v24.4s, v9.4s
        add     v9.4s, v9.4s, v24.4s
        sub     v9.4s, v22.4s, v9.4s
        trn1    v9.4s, v9.4s, v1.4s
        trn2    v1.4s, v1.4s, v8.4s
        add     v1.4s, v1.4s, v9.4s
        zip1    v8.4s, v17.4s, v17.4s
        trn2    v9.4s, v8.4s, v10.4s
        trn1    v24.4s, v2.4s, v10.4s
        add     v9.4s, v9.4s, v21.4s
        sub     v9.4s, v9.4s, v24.4s
        rev64   v24.4s, v10.4s
        add     v10.4s, v10.4s, v24.4s
        sub     v10.4s, v22.4s, v10.4s
        trn1    v10.4s, v10.4s, v2.4s
        trn2    v2.4s, v2.4s, v8.4s
        add     v2.4s, v2.4s, v10.4s
        zip2    v8.4s, v17.4s, v17.4s
        trn2    v10.4s, v8.4s, v11.4s
        trn1    v17.4s, v3.4s, v11.4s
        add     v10.4s, v10.4s, v21.4s
        sub     v10.4s, v10.4s, v17.4s
        rev64   v17.4s, v11.4s
        add     v11.4s, v11.4s, v17.4s
        sub     v11.4s, v22.4s, v11.4s
        trn1    v11.4s, v11.4s, v3.4s
        trn2    v3.4s, v3.4s, v8.4s
        add     v3.4s, v3.4s, v11.4s
        zip1    v8.4s, v18.4s, v18.4s
        trn2    v11.4s, v8.4s, v12.4s
        trn1    v17.4s, v4.4s, v12.4s
        add     v11.4s, v11.4s, v20.4s
        sub     v11.4s, v11.4s, v17.4s
        rev64   v17.4s, v12.4s
        add     v12.4s, v12.4s, v17.4s
        sub     v12.4s, v23.4s, v12.4s
        trn1    v12.4s, v12.4s, v4.4s
        trn2    v4.4s, v4.4s, v8.4s
        add     v4.4s, v4.4s, v12.4s
        zip2    v8.4s, v18.4s, v18.4s
        trn2    v12.4s, v8.4s, v13.4s
        trn1    v17.4s, v5.4s, v13.4s
        add     v12.4s, v12.4s, v21.4s
        sub     v12.4s, v12.4s, v17.4s
        rev64   v17.4s, v13.4s
        add     v13.4s, v13.4s, v17.4s
        sub     v13.4s, v22.4s, v13.4s
        trn1    v13.4s, v13.4s, v5.4s
        trn2    v5.4s, v5.4s, v8.4s
        add     v5.4s, v5.4s, v13.4s
        zip1    v8.4s, v19.4s, v19.4s
        trn2    v13.4s, v8.4s, v14.4s
        trn1    v17.4s, v6.4s, v14.4s
        add     v13.4s, v13.4s, v21.4s
        sub     v13.4s, v13.4s, v17.4s
        rev64   v17.4s, v14.4s
        add     v14.4s, v14.4s, v17.4s
        sub     v14.4s, v22.4s, v14.4s
        trn1    v14.4s, v14.4s, v6.4s
        trn2    v6.4s, v6.4s, v8.4s
        add     v6.4s, v6.4s, v14.4s
        zip2    v8.4s, v19.4s, v19.4s
        trn2    v14.4s, v8.4s, v15.4s
        trn1    v17.4s, v7.4s, v15.4s
        add     v14.4s, v14.4s, v21.4s
        sub     v14.4s, v14.4s, v17.4s
        rev64   v17.4s, v15.4s
        add     v15.4s, v15.4s, v17.4s
        sub     v15.4s, v22.4s, v15.4s
        trn1    v15.4s, v15.4s, v7.4s
        trn2    v7.4s, v7.4s, v8.4s
        add     v7.4s, v7.4s, v15.4s
        add     x4, sp, #1952
        add     v8.4s, v25.4s, v11.4s
        add     v15.4s, v16.4s, v12.4s
        add     v17.4s, v9.4s, v13.4s
        add     v18.4s, v10.4s, v14.4s
        add     v19.4s, v8.4s, v11.4s
        add     v20.4s, v15.4s, v12.4s
        add     v21.4s, v17.4s, v13.4s
        add     v22.4s, v18.4s, v14.4s
        stp     q25, q16, [x4, #-112]
        stp     q9, q10, [x4, #-80]
        stp     q11, q12, [x4, #-48]
        stp     q13, q14, [x4, #-16]
        stp     q8, q15, [x4, #32]
        stp     q17, q18, [x4, #64]
        stp     q19, q20, [x4, #112]
        stp     q21, q22, [x4, #144]
        movi    v8.2d, #0xffffffffffffffff
        ushr    v8.4s, v8.4s, #4
        ushr    v9.4s, v0.4s, #28
        ushr    v10.4s, v1.4s, #28
        ushr    v11.4s, v2.4s, #28
        ushr    v12.4s, v3.4s, #28
        ushr    v13.4s, v4.4s, #28
        ushr    v14.4s, v5.4s, #28
        ushr    v15.4s, v6.4s, #28
        ushr    v16.4s, v7.4s, #28
        and     v0.16b, v0.16b, v8.16b
        and     v1.16b, v1.16b, v8.16b
        and     v2.16b, v2.16b, v8.16b
        and     v3.16b, v3.16b, v8.16b
        and     v4.16b, v4.16b, v8.16b
        and     v5.16b, v5.16b, v8.16b
        and     v6.16b, v6.16b, v8.16b
        and     v7.16b, v7.16b, v8.16b
        ext     v8.16b, v16.16b, v9.16b, #8
        add     v0.4s, v0.4s, v8.4s
        ext     v8.16b, v9.16b, v10.16b, #8
        add     v1.4s, v1.4s, v8.4s
        ext     v8.16b, v10.16b, v11.16b, #8
        add     v2.4s, v2.4s, v8.4s
        ext     v8.16b, v11.16b, v12.16b, #8
        add     v3.4s, v3.4s, v8.4s
        add     v8.4s, v12.4s, v16.4s
        ext     v8.16b, v8.16b, v13.16b, #8
        add     v4.4s, v4.4s, v8.4s
        ext     v8.16b, v13.16b, v14.16b, #8
        add     v5.4s, v5.4s, v8.4s
        ext     v8.16b, v14.16b, v15.16b, #8
        add     v6.4s, v6.4s, v8.4s
        ext     v8.16b, v15.16b, v16.16b, #8
        add     v7.4s, v7.4s, v8.4s
        stp     q0, q1, [sp, #128]
        stp     q2, q3, [sp, #160]
        stp     q4, q5, [sp, #192]
        stp     q6, q7, [sp, #224]
        ldur    q8, [x4, #-112]
        umull   v9.2d, v0.2s, v8.2s
        umull2  v10.2d, v0.4s, v8.4s
        umlal   v10.2d, v1.2s, v8.2s
        umull2  v11.2d, v1.4s, v8.4s
        umlal   v11.2d, v2.2s, v8.2s
        umull2  v12.2d, v2.4s, v8.4s
        umlal   v12.2d, v3.2s, v8.2s
        ldur    q8, [x4, #-48]
        umull   v13.2d, v4.2s, v8.2s
        umlal2  v9.2d, v3.4s, v8.4s
        umull2  v14.2d, v4.4s, v8.4s
        umlal   v14.2d, v5.2s, v8.2s
        umull2  v15.2d, v5.4s, v8.4s
        umlal   v15.2d, v6.2s, v8.2s
        umull2  v16.2d, v6.4s, v8.4s
        umlal   v16.2d, v7.2s, v8.2s
        ldr     q8, [x4, #0]
        umlal2  v9.2d, v0.4s, v8.4s
        umlal   v9.2d, v1.2s, v8.2s
        umlal2  v10.2d, v1.4s, v8.4s
        umlal   v10.2d, v2.2s, v8.2s
        umlal2  v11.2d, v2.4s, v8.4s
        umlal   v11.2d, v3.2s, v8.2s
        umlal   v16.2d, v4.2s, v8.2s
        umlal2  v12.2d, v3.4s, v8.4s
        ldr     q8, [x4, #80]
        umlal2  v13.2d, v4.4s, v8.4s
        umlal   v13.2d, v5.2s, v8.2s
        umlal2  v14.2d, v5.4s, v8.4s
        umlal   v14.2d, v6.2s, v8.2s
        umlal2  v15.2d, v6.4s, v8.4s
        umlal   v15.2d, v7.2s, v8.2s
        umlal2  v16.2d, v7.4s, v8.4s
        ldur    q8, [x4, #-16]
        umlal2  v9.2d, v1.4s, v8.4s
        umlal   v9.2d, v2.2s, v8.2s
        umlal2  v10.2d, v2.4s, v8.4s
        umlal   v10.2d, v3.2s, v8.2s
        umlal   v15.2d, v4.2s, v8.2s
        umlal2  v11.2d, v3.4s, v8.4s
        umlal2  v16.2d, v4.4s, v8.4s
        umlal   v16.2d, v5.2s, v8.2s
        ldr     q8, [x4, #64]
        umlal2  v13.2d, v5.4s, v8.4s
        umlal   v13.2d, v6.2s, v8.2s
        umlal2  v14.2d, v6.4s, v8.4s
        umlal   v14.2d, v7.2s, v8.2s
        umlal2  v15.2d, v7.4s, v8.4s
        ldur    q8, [x4, #-32]
        umlal2  v9.2d, v2.4s, v8.4s
        umlal   v9.2d, v3.2s, v8.2s
        umlal   v14.2d, v4.2s, v8.2s
        umlal2  v10.2d, v3.4s, v8.4s
        umlal2  v15.2d, v4.4s, v8.4s
        umlal   v15.2d, v5.2s, v8.2s
        umlal2  v16.2d, v5.4s, v8.4s
        umlal   v16.2d, v6.2s, v8.2s
        ldr     q8, [x4, #48]
        umlal2  v13.2d, v6.4s, v8.4s
        umlal   v13.2d, v7.2s, v8.2s
        umlal2  v14.2d, v7.4s, v8.4s
        ldr     q8, [x4, #32]
        umlal2  v13.2d, v7.4s, v8.4s
        ldur    q8, [x4, #-96]
        umlal   v10.2d, v0.2s, v8.2s
        umlal2  v11.2d, v0.4s, v8.4s
        umlal   v11.2d, v1.2s, v8.2s
        umlal2  v12.2d, v1.4s, v8.4s
        umlal   v12.2d, v2.2s, v8.2s
        ldur    q8, [x4, #-80]
        umlal   v11.2d, v0.2s, v8.2s
        umlal2  v12.2d, v0.4s, v8.4s
        umlal   v12.2d, v1.2s, v8.2s
        ldur    q8, [x4, #-64]
        umlal   v12.2d, v0.2s, v8.2s
        add     v8.2d, v13.2d, v9.2d
        add     v13.2d, v14.2d, v10.2d
        add     v14.2d, v15.2d, v11.2d
        add     v15.2d, v16.2d, v12.2d
        ldr     q16, [x4, #32]
        add     v17.4s, v0.4s, v4.4s
        add     v18.4s, v1.4s, v5.4s
        add     v19.4s, v2.4s, v6.4s
        add     v20.4s, v3.4s, v7.4s
        umull   v21.2d, v17.2s, v16.2s
        umull2  v22.2d, v17.4s, v16.4s
        umlal   v22.2d, v18.2s, v16.2s
        umull2  v23.2d, v18.4s, v16.4s
        umlal   v23.2d, v19.2s, v16.2s
        umull2  v24.2d, v19.4s, v16.4s
        umlal   v24.2d, v20.2s, v16.2s
        ldr     q16, [x4, #160]
        umlal2  v21.2d, v17.4s, v16.4s
        umlal   v21.2d, v18.2s, v16.2s
        umlal2  v22.2d, v18.4s, v16.4s
        umlal   v22.2d, v19.2s, v16.2s
        umlal2  v23.2d, v19.4s, v16.4s
        umlal   v23.2d, v20.2s, v16.2s
        umlal2  v24.2d, v20.4s, v16.4s
        ldr     q16, [x4, #144]
        umlal2  v21.2d, v18.4s, v16.4s
        umlal   v21.2d, v19.2s, v16.2s
        umlal2  v22.2d, v19.4s, v16.4s
        umlal   v22.2d, v20.2s, v16.2s
        umlal2  v23.2d, v20.4s, v16.4s
        ldr     q16, [x4, #128]
        umlal2  v21.2d, v19.4s, v16.4s
        umlal   v21.2d, v20.2s, v16.2s
        umlal2  v22.2d, v20.4s, v16.4s
        ldr     q16, [x4, #112]
        umlal2  v21.2d, v20.4s, v16.4s
        ldr     q16, [x4, #48]
        umlal   v22.2d, v17.2s, v16.2s
        umlal2  v23.2d, v17.4s, v16.4s
        umlal   v23.2d, v18.2s, v16.2s
        umlal2  v24.2d, v18.4s, v16.4s
        umlal   v24.2d, v19.2s, v16.2s
        ldr     q16, [x4, #64]
        umlal   v23.2d, v17.2s, v16.2s
        umlal2  v24.2d, v17.4s, v16.4s
        umlal   v24.2d, v18.2s, v16.2s
        ldr     q16, [x4, #80]
        umlal   v24.2d, v17.2s, v16.2s
        sub     v9.2d, v21.2d, v9.2d
        sub     v10.2d, v22.2d, v10.2d
        sub     v11.2d, v23.2d, v11.2d
        sub     v12.2d, v24.2d, v12.2d
        ldur    q16, [x4, #-104]
        umull   v21.2d, v0.2s, v16.2s
        umull2  v22.2d, v0.4s, v16.4s
        umlal   v22.2d, v1.2s, v16.2s
        umull2  v23.2d, v1.4s, v16.4s
        umlal   v23.2d, v2.2s, v16.2s
        umull2  v24.2d, v2.4s, v16.4s
        umlal   v24.2d, v3.2s, v16.2s
        ldur    q16, [x4, #-40]
        umull   v25.2d, v4.2s, v16.2s
        umlal2  v21.2d, v3.4s, v16.4s
        umull2  v26.2d, v4.4s, v16.4s
        umlal   v26.2d, v5.2s, v16.2s
        umull2  v27.2d, v5.4s, v16.4s
        umlal   v27.2d, v6.2s, v16.2s
        umull2  v28.2d, v6.4s, v16.4s
        umlal   v28.2d, v7.2s, v16.2s
        ldur    q16, [x4, #-120]
        umlal2  v21.2d, v0.4s, v16.4s
        umlal2  v22.2d, v1.4s, v16.4s
        umlal2  v23.2d, v2.4s, v16.4s
        umlal2  v24.2d, v3.4s, v16.4s
        ldur    q16, [x4, #-56]
        umlal2  v25.2d, v4.4s, v16.4s
        umlal2  v26.2d, v5.4s, v16.4s
        umlal2  v27.2d, v6.4s, v16.4s
        umlal   v24.2d, v0.2s, v16.2s
        umlal2  v28.2d, v7.4s, v16.4s
        ldur    q16, [x4, #8]
        umlal   v21.2d, v1.2s, v16.2s
        umlal   v22.2d, v2.2s, v16.2s
        umlal   v23.2d, v3.2s, v16.2s
        umlal   v28.2d, v4.2s, v16.2s
        ldur    q16, [x4, #88]
        umlal   v25.2d, v5.2s, v16.2s
        umlal   v26.2d, v6.2s, v16.2s
        umlal   v27.2d, v7.2s, v16.2s
        ldur    q16, [x4, #-8]
        umlal2  v21.2d, v1.4s, v16.4s
        umlal   v21.2d, v2.2s, v16.2s
        umlal2  v22.2d, v2.4s, v16.4s
        umlal   v22.2d, v3.2s, v16.2s
        umlal   v27.2d, v4.2s, v16.2s
        umlal2  v23.2d, v3.4s, v16.4s
        umlal2  v28.2d, v4.4s, v16.4s
        umlal   v28.2d, v5.2s, v16.2s
        ldur    q16, [x4, #72]
        umlal2  v25.2d, v5.4s, v16.4s
        umlal   v25.2d, v6.2s, v16.2s
        umlal2  v26.2d, v6.4s, v16.4s
        umlal   v26.2d, v7.2s, v16.2s
        umlal2  v27.2d, v7.4s, v16.4s
        ldur    q16, [x4, #-24]
        umlal2  v21.2d, v2.4s, v16.4s
        umlal   v21.2d, v3.2s, v16.2s
        umlal   v26.2d, v4.2s, v16.2s
        umlal2  v22.2d, v3.4s, v16.4s
        umlal2  v27.2d, v4.4s, v16.4s
        umlal   v27.2d, v5.2s, v16.2s
        umlal2  v28.2d, v5.4s, v16.4s
        umlal   v28.2d, v6.2s, v16.2s
        ldur    q3, [x4, #56]
        umlal2  v25.2d, v6.4s, v3.4s
        umlal   v25.2d, v7.2s, v3.2s
        umlal2  v26.2d, v7.4s, v3.4s
        ldur    q3, [x4, #40]
        umlal2  v25.2d, v7.4s, v3.4s
        ldur    q3, [x4, #-88]
        umlal   v22.2d, v0.2s, v3.2s
        umlal2  v23.2d, v0.4s, v3.4s
        umlal   v23.2d, v1.2s, v3.2s
        umlal2  v24.2d, v1.4s, v3.4s
        umlal   v24.2d, v2.2s, v3.2s
        ldur    q2, [x4, #-72]
        umlal   v23.2d, v0.2s, v2.2s
        umlal2  v24.2d, v0.4s, v2.4s
        umlal   v24.2d, v1.2s, v2.2s
        add     v0.2d, v25.2d, v21.2d
        add     v1.2d, v26.2d, v22.2d
        add     v2.2d, v27.2d, v23.2d
        add     v3.2d, v28.2d, v24.2d
        ldur    q4, [x4, #40]
        umull   v5.2d, v17.2s, v4.2s
        umull2  v6.2d, v17.4s, v4.4s
        umlal   v6.2d, v18.2s, v4.2s
        umull2  v7.2d, v18.4s, v4.4s
        umlal   v7.2d, v19.2s, v4.2s
        umull2  v16.2d, v19.4s, v4.4s
        umlal   v16.2d, v20.2s, v4.2s
        ldur    q4, [x4, #24]
        umlal2  v5.2d, v17.4s, v4.4s
        umlal2  v6.2d, v18.4s, v4.4s
        umlal2  v7.2d, v19.4s, v4.4s
        umlal2  v16.2d, v20.4s, v4.4s
        ldur    q4, [x4, #168]
        umlal   v5.2d, v18.2s, v4.2s
        umlal   v6.2d, v19.2s, v4.2s
        umlal   v7.2d, v20.2s, v4.2s
        ldur    q4, [x4, #152]
        umlal2  v5.2d, v18.4s, v4.4s
        umlal   v5.2d, v19.2s, v4.2s
        umlal2  v6.2d, v19.4s, v4.4s
        umlal   v6.2d, v20.2s, v4.2s
        umlal2  v7.2d, v20.4s, v4.4s
        ldur    q4, [x4, #136]
        umlal2  v5.2d, v19.4s, v4.4s
        umlal   v5.2d, v20.2s, v4.2s
        umlal2  v6.2d, v20.4s, v4.4s
        ldur    q4, [x4, #120]
        umlal2  v5.2d, v20.4s, v4.4s
        ldur    q4, [x4, #56]
        umlal   v6.2d, v17.2s, v4.2s
        umlal2  v7.2d, v17.4s, v4.4s
        umlal   v7.2d, v18.2s, v4.2s
        umlal2  v16.2d, v18.4s, v4.4s
        umlal   v16.2d, v19.2s, v4.2s
        ldur    q4, [x4, #72]
        umlal   v7.2d, v17.2s, v4.2s
        umlal2  v16.2d, v17.4s, v4.4s
        umlal   v16.2d, v18.2s, v4.2s
        ldur    q4, [x4, #88]
        umlal   v16.2d, v17.2s, v4.2s
        sub     v4.2d, v5.2d, v21.2d
        sub     v5.2d, v6.2d, v22.2d
        sub     v6.2d, v7.2d, v23.2d
        sub     v7.2d, v16.2d, v24.2d
        movi    v16.2d, #0xffffffff
        ushr    v16.2d, v16.2d, #4
        usra    v0.2d, v8.2d, #28
        and     v8.16b, v8.16b, v16.16b
        usra    v4.2d, v9.2d, #28
        and     v9.16b, v9.16b, v16.16b
        usra    v13.2d, v0.2d, #28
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
        stp     q8, q9, [x0, #0]
        stp     q10, q11, [x0, #32]
        uzp2    v0.4s, v0.4s, v1.4s
        uzp2    v1.4s, v2.4s, v3.4s
        uzp2    v2.4s, v4.4s, v5.4s
        uzp2    v3.4s, v6.4s, v7.4s
        stp     q0, q1, [x0, #64]
        stp     q2, q3, [x0, #96]
        ldp     q0, q1, [sp, #128]
        ldp     q2, q3, [sp, #160]
        ldp     q4, q5, [sp, #192]
        ldp     q6, q7, [sp, #224]
        rev64   v0.4s, v0.4s
        rev64   v1.4s, v1.4s
        rev64   v2.4s, v2.4s
        rev64   v3.4s, v3.4s
        rev64   v4.4s, v4.4s
        rev64   v5.4s, v5.4s
        rev64   v6.4s, v6.4s
        rev64   v7.4s, v7.4s
        ldur    q8, [x4, #-112]
        umull   v9.2d, v0.2s, v8.2s
        umull2  v10.2d, v0.4s, v8.4s
        umlal   v10.2d, v1.2s, v8.2s
        umull2  v11.2d, v1.4s, v8.4s
        umlal   v11.2d, v2.2s, v8.2s
        umull2  v12.2d, v2.4s, v8.4s
        umlal   v12.2d, v3.2s, v8.2s
        ldur    q8, [x4, #-48]
        umull   v13.2d, v4.2s, v8.2s
        umlal2  v9.2d, v3.4s, v8.4s
        umull2  v14.2d, v4.4s, v8.4s
        umlal   v14.2d, v5.2s, v8.2s
        umull2  v15.2d, v5.4s, v8.4s
        umlal   v15.2d, v6.2s, v8.2s
        umull2  v16.2d, v6.4s, v8.4s
        umlal   v16.2d, v7.2s, v8.2s
        ldr     q8, [x4, #0]
        umlal2  v9.2d, v0.4s, v8.4s
        umlal   v9.2d, v1.2s, v8.2s
        umlal2  v10.2d, v1.4s, v8.4s
        umlal   v10.2d, v2.2s, v8.2s
        umlal2  v11.2d, v2.4s, v8.4s
        umlal   v11.2d, v3.2s, v8.2s
        umlal   v16.2d, v4.2s, v8.2s
        umlal2  v12.2d, v3.4s, v8.4s
        ldr     q8, [x4, #80]
        umlal2  v13.2d, v4.4s, v8.4s
        umlal   v13.2d, v5.2s, v8.2s
        umlal2  v14.2d, v5.4s, v8.4s
        umlal   v14.2d, v6.2s, v8.2s
        umlal2  v15.2d, v6.4s, v8.4s
        umlal   v15.2d, v7.2s, v8.2s
        umlal2  v16.2d, v7.4s, v8.4s
        ldur    q8, [x4, #-16]
        umlal2  v9.2d, v1.4s, v8.4s
        umlal   v9.2d, v2.2s, v8.2s
        umlal2  v10.2d, v2.4s, v8.4s
        umlal   v10.2d, v3.2s, v8.2s
        umlal   v15.2d, v4.2s, v8.2s
        umlal2  v11.2d, v3.4s, v8.4s
        umlal2  v16.2d, v4.4s, v8.4s
        umlal   v16.2d, v5.2s, v8.2s
        ldr     q8, [x4, #64]
        umlal2  v13.2d, v5.4s, v8.4s
        umlal   v13.2d, v6.2s, v8.2s
        umlal2  v14.2d, v6.4s, v8.4s
        umlal   v14.2d, v7.2s, v8.2s
        umlal2  v15.2d, v7.4s, v8.4s
        ldur    q8, [x4, #-32]
        umlal2  v9.2d, v2.4s, v8.4s
        umlal   v9.2d, v3.2s, v8.2s
        umlal   v14.2d, v4.2s, v8.2s
        umlal2  v10.2d, v3.4s, v8.4s
        umlal2  v15.2d, v4.4s, v8.4s
        umlal   v15.2d, v5.2s, v8.2s
        umlal2  v16.2d, v5.4s, v8.4s
        umlal   v16.2d, v6.2s, v8.2s
        ldr     q8, [x4, #48]
        umlal2  v13.2d, v6.4s, v8.4s
        umlal   v13.2d, v7.2s, v8.2s
        umlal2  v14.2d, v7.4s, v8.4s
        ldr     q8, [x4, #32]
        umlal2  v13.2d, v7.4s, v8.4s
        ldur    q8, [x4, #-96]
        umlal   v10.2d, v0.2s, v8.2s
        umlal2  v11.2d, v0.4s, v8.4s
        umlal   v11.2d, v1.2s, v8.2s
        umlal2  v12.2d, v1.4s, v8.4s
        umlal   v12.2d, v2.2s, v8.2s
        ldur    q8, [x4, #-80]
        umlal   v11.2d, v0.2s, v8.2s
        umlal2  v12.2d, v0.4s, v8.4s
        umlal   v12.2d, v1.2s, v8.2s
        ldur    q8, [x4, #-64]
        umlal   v12.2d, v0.2s, v8.2s
        add     v8.2d, v13.2d, v9.2d
        add     v13.2d, v14.2d, v10.2d
        add     v14.2d, v15.2d, v11.2d
        add     v15.2d, v16.2d, v12.2d
        ldr     q16, [x4, #32]
        add     v17.4s, v0.4s, v4.4s
        add     v18.4s, v1.4s, v5.4s
        add     v19.4s, v2.4s, v6.4s
        add     v20.4s, v3.4s, v7.4s
        umull   v21.2d, v17.2s, v16.2s
        umull2  v22.2d, v17.4s, v16.4s
        umlal   v22.2d, v18.2s, v16.2s
        umull2  v23.2d, v18.4s, v16.4s
        umlal   v23.2d, v19.2s, v16.2s
        umull2  v24.2d, v19.4s, v16.4s
        umlal   v24.2d, v20.2s, v16.2s
        ldr     q16, [x4, #160]
        umlal2  v21.2d, v17.4s, v16.4s
        umlal   v21.2d, v18.2s, v16.2s
        umlal2  v22.2d, v18.4s, v16.4s
        umlal   v22.2d, v19.2s, v16.2s
        umlal2  v23.2d, v19.4s, v16.4s
        umlal   v23.2d, v20.2s, v16.2s
        umlal2  v24.2d, v20.4s, v16.4s
        ldr     q16, [x4, #144]
        umlal2  v21.2d, v18.4s, v16.4s
        umlal   v21.2d, v19.2s, v16.2s
        umlal2  v22.2d, v19.4s, v16.4s
        umlal   v22.2d, v20.2s, v16.2s
        umlal2  v23.2d, v20.4s, v16.4s
        ldr     q16, [x4, #128]
        umlal2  v21.2d, v19.4s, v16.4s
        umlal   v21.2d, v20.2s, v16.2s
        umlal2  v22.2d, v20.4s, v16.4s
        ldr     q16, [x4, #112]
        umlal2  v21.2d, v20.4s, v16.4s
        ldr     q16, [x4, #48]
        umlal   v22.2d, v17.2s, v16.2s
        umlal2  v23.2d, v17.4s, v16.4s
        umlal   v23.2d, v18.2s, v16.2s
        umlal2  v24.2d, v18.4s, v16.4s
        umlal   v24.2d, v19.2s, v16.2s
        ldr     q16, [x4, #64]
        umlal   v23.2d, v17.2s, v16.2s
        umlal2  v24.2d, v17.4s, v16.4s
        umlal   v24.2d, v18.2s, v16.2s
        ldr     q16, [x4, #80]
        umlal   v24.2d, v17.2s, v16.2s
        sub     v9.2d, v21.2d, v9.2d
        sub     v10.2d, v22.2d, v10.2d
        sub     v11.2d, v23.2d, v11.2d
        sub     v12.2d, v24.2d, v12.2d
        ldur    q16, [x4, #-104]
        umull   v21.2d, v0.2s, v16.2s
        umull2  v22.2d, v0.4s, v16.4s
        umlal   v22.2d, v1.2s, v16.2s
        umull2  v23.2d, v1.4s, v16.4s
        umlal   v23.2d, v2.2s, v16.2s
        umull2  v24.2d, v2.4s, v16.4s
        umlal   v24.2d, v3.2s, v16.2s
        ldur    q16, [x4, #-40]
        umull   v25.2d, v4.2s, v16.2s
        umlal2  v21.2d, v3.4s, v16.4s
        umull2  v26.2d, v4.4s, v16.4s
        umlal   v26.2d, v5.2s, v16.2s
        umull2  v27.2d, v5.4s, v16.4s
        umlal   v27.2d, v6.2s, v16.2s
        umull2  v28.2d, v6.4s, v16.4s
        umlal   v28.2d, v7.2s, v16.2s
        ldur    q16, [x4, #-120]
        umlal2  v21.2d, v0.4s, v16.4s
        umlal2  v22.2d, v1.4s, v16.4s
        umlal2  v23.2d, v2.4s, v16.4s
        umlal2  v24.2d, v3.4s, v16.4s
        ldur    q16, [x4, #-56]
        umlal2  v25.2d, v4.4s, v16.4s
        umlal2  v26.2d, v5.4s, v16.4s
        umlal2  v27.2d, v6.4s, v16.4s
        umlal   v24.2d, v0.2s, v16.2s
        umlal2  v28.2d, v7.4s, v16.4s
        ldur    q16, [x4, #8]
        umlal   v21.2d, v1.2s, v16.2s
        umlal   v22.2d, v2.2s, v16.2s
        umlal   v23.2d, v3.2s, v16.2s
        umlal   v28.2d, v4.2s, v16.2s
        ldur    q16, [x4, #88]
        umlal   v25.2d, v5.2s, v16.2s
        umlal   v26.2d, v6.2s, v16.2s
        umlal   v27.2d, v7.2s, v16.2s
        ldur    q16, [x4, #-8]
        umlal2  v21.2d, v1.4s, v16.4s
        umlal   v21.2d, v2.2s, v16.2s
        umlal2  v22.2d, v2.4s, v16.4s
        umlal   v22.2d, v3.2s, v16.2s
        umlal   v27.2d, v4.2s, v16.2s
        umlal2  v23.2d, v3.4s, v16.4s
        umlal2  v28.2d, v4.4s, v16.4s
        umlal   v28.2d, v5.2s, v16.2s
        ldur    q16, [x4, #72]
        umlal2  v25.2d, v5.4s, v16.4s
        umlal   v25.2d, v6.2s, v16.2s
        umlal2  v26.2d, v6.4s, v16.4s
        umlal   v26.2d, v7.2s, v16.2s
        umlal2  v27.2d, v7.4s, v16.4s
        ldur    q16, [x4, #-24]
        umlal2  v21.2d, v2.4s, v16.4s
        umlal   v21.2d, v3.2s, v16.2s
        umlal   v26.2d, v4.2s, v16.2s
        umlal2  v22.2d, v3.4s, v16.4s
        umlal2  v27.2d, v4.4s, v16.4s
        umlal   v27.2d, v5.2s, v16.2s
        umlal2  v28.2d, v5.4s, v16.4s
        umlal   v28.2d, v6.2s, v16.2s
        ldur    q3, [x4, #56]
        umlal2  v25.2d, v6.4s, v3.4s
        umlal   v25.2d, v7.2s, v3.2s
        umlal2  v26.2d, v7.4s, v3.4s
        ldur    q3, [x4, #40]
        umlal2  v25.2d, v7.4s, v3.4s
        ldur    q3, [x4, #-88]
        umlal   v22.2d, v0.2s, v3.2s
        umlal2  v23.2d, v0.4s, v3.4s
        umlal   v23.2d, v1.2s, v3.2s
        umlal2  v24.2d, v1.4s, v3.4s
        umlal   v24.2d, v2.2s, v3.2s
        ldur    q2, [x4, #-72]
        umlal   v23.2d, v0.2s, v2.2s
        umlal2  v24.2d, v0.4s, v2.4s
        umlal   v24.2d, v1.2s, v2.2s
        add     v0.2d, v25.2d, v21.2d
        add     v1.2d, v26.2d, v22.2d
        add     v2.2d, v27.2d, v23.2d
        add     v3.2d, v28.2d, v24.2d
        ldur    q4, [x4, #40]
        umull   v5.2d, v17.2s, v4.2s
        umull2  v6.2d, v17.4s, v4.4s
        umlal   v6.2d, v18.2s, v4.2s
        umull2  v7.2d, v18.4s, v4.4s
        umlal   v7.2d, v19.2s, v4.2s
        umull2  v16.2d, v19.4s, v4.4s
        umlal   v16.2d, v20.2s, v4.2s
        ldur    q4, [x4, #24]
        umlal2  v5.2d, v17.4s, v4.4s
        umlal2  v6.2d, v18.4s, v4.4s
        umlal2  v7.2d, v19.4s, v4.4s
        umlal2  v16.2d, v20.4s, v4.4s
        ldur    q4, [x4, #168]
        umlal   v5.2d, v18.2s, v4.2s
        umlal   v6.2d, v19.2s, v4.2s
        umlal   v7.2d, v20.2s, v4.2s
        ldur    q4, [x4, #152]
        umlal2  v5.2d, v18.4s, v4.4s
        umlal   v5.2d, v19.2s, v4.2s
        umlal2  v6.2d, v19.4s, v4.4s
        umlal   v6.2d, v20.2s, v4.2s
        umlal2  v7.2d, v20.4s, v4.4s
        ldur    q4, [x4, #136]
        umlal2  v5.2d, v19.4s, v4.4s
        umlal   v5.2d, v20.2s, v4.2s
        umlal2  v6.2d, v20.4s, v4.4s
        ldur    q4, [x4, #120]
        umlal2  v5.2d, v20.4s, v4.4s
        ldur    q4, [x4, #56]
        umlal   v6.2d, v17.2s, v4.2s
        umlal2  v7.2d, v17.4s, v4.4s
        umlal   v7.2d, v18.2s, v4.2s
        umlal2  v16.2d, v18.4s, v4.4s
        umlal   v16.2d, v19.2s, v4.2s
        ldur    q4, [x4, #72]
        umlal   v7.2d, v17.2s, v4.2s
        umlal2  v16.2d, v17.4s, v4.4s
        umlal   v16.2d, v18.2s, v4.2s
        ldur    q4, [x4, #88]
        umlal   v16.2d, v17.2s, v4.2s
        sub     v4.2d, v5.2d, v21.2d
        sub     v5.2d, v6.2d, v22.2d
        sub     v6.2d, v7.2d, v23.2d
        sub     v7.2d, v16.2d, v24.2d
        movi    v16.2d, #0xffffffff
        ushr    v16.2d, v16.2d, #4
        usra    v0.2d, v8.2d, #28
        and     v8.16b, v8.16b, v16.16b
        usra    v4.2d, v9.2d, #28
        and     v9.16b, v9.16b, v16.16b
        usra    v13.2d, v0.2d, #28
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
        stp     q8, q9, [x0, #128]
        stp     q10, q11, [x0, #160]
        uzp2    v0.4s, v0.4s, v1.4s
        uzp2    v1.4s, v2.4s, v3.4s
        uzp2    v2.4s, v4.4s, v5.4s
        uzp2    v3.4s, v6.4s, v7.4s
        stp     q0, q1, [x0, #192]
        stp     q2, q3, [x0, #224]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_madd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_pmul)

Ledwards448_scalarmuldouble_VARIABLE_TIME_pmul:
        CFI_START
        ldp     q0, q1, [x1, #0]
        ldp     q2, q3, [x1, #32]
        ldp     q4, q5, [x2, #0]
        ldp     q6, q7, [x2, #32]
        zip1    v8.4s, v4.4s, v0.4s
        zip2    v9.4s, v4.4s, v0.4s
        zip1    v10.4s, v5.4s, v1.4s
        zip2    v11.4s, v5.4s, v1.4s
        zip1    v12.4s, v6.4s, v2.4s
        zip2    v13.4s, v6.4s, v2.4s
        zip1    v14.4s, v7.4s, v3.4s
        zip2    v15.4s, v7.4s, v3.4s
        add     x1, sp, #1312
        add     v16.4s, v8.4s, v12.4s
        add     v17.4s, v9.4s, v13.4s
        add     v18.4s, v10.4s, v14.4s
        add     v19.4s, v11.4s, v15.4s
        add     v20.4s, v16.4s, v12.4s
        add     v21.4s, v17.4s, v13.4s
        add     v22.4s, v18.4s, v14.4s
        add     v23.4s, v19.4s, v15.4s
        stp     q8, q9, [x1, #-112]
        stp     q10, q11, [x1, #-80]
        stp     q12, q13, [x1, #-48]
        stp     q14, q15, [x1, #-16]
        stp     q16, q17, [x1, #32]
        stp     q18, q19, [x1, #64]
        stp     q20, q21, [x1, #112]
        stp     q22, q23, [x1, #144]
        zip1    v8.4s, v0.4s, v4.4s
        zip2    v0.4s, v0.4s, v4.4s
        zip1    v4.4s, v1.4s, v5.4s
        zip2    v1.4s, v1.4s, v5.4s
        zip1    v5.4s, v2.4s, v6.4s
        zip2    v2.4s, v2.4s, v6.4s
        zip1    v6.4s, v3.4s, v7.4s
        zip2    v3.4s, v3.4s, v7.4s
        ldur    q7, [x1, #-112]
        umull   v9.2d, v8.2s, v7.2s
        umull2  v10.2d, v8.4s, v7.4s
        umlal   v10.2d, v0.2s, v7.2s
        umull2  v11.2d, v0.4s, v7.4s
        umlal   v11.2d, v4.2s, v7.2s
        umull2  v12.2d, v4.4s, v7.4s
        umlal   v12.2d, v1.2s, v7.2s
        ldur    q7, [x1, #-48]
        umull   v13.2d, v5.2s, v7.2s
        umlal2  v9.2d, v1.4s, v7.4s
        umull2  v14.2d, v5.4s, v7.4s
        umlal   v14.2d, v2.2s, v7.2s
        umull2  v15.2d, v2.4s, v7.4s
        umlal   v15.2d, v6.2s, v7.2s
        umull2  v16.2d, v6.4s, v7.4s
        umlal   v16.2d, v3.2s, v7.2s
        ldr     q7, [x1, #0]
        umlal2  v9.2d, v8.4s, v7.4s
        umlal   v9.2d, v0.2s, v7.2s
        umlal2  v10.2d, v0.4s, v7.4s
        umlal   v10.2d, v4.2s, v7.2s
        umlal2  v11.2d, v4.4s, v7.4s
        umlal   v11.2d, v1.2s, v7.2s
        umlal   v16.2d, v5.2s, v7.2s
        umlal2  v12.2d, v1.4s, v7.4s
        ldr     q7, [x1, #80]
        umlal2  v13.2d, v5.4s, v7.4s
        umlal   v13.2d, v2.2s, v7.2s
        umlal2  v14.2d, v2.4s, v7.4s
        umlal   v14.2d, v6.2s, v7.2s
        umlal2  v15.2d, v6.4s, v7.4s
        umlal   v15.2d, v3.2s, v7.2s
        umlal2  v16.2d, v3.4s, v7.4s
        ldur    q7, [x1, #-16]
        umlal2  v9.2d, v0.4s, v7.4s
        umlal   v9.2d, v4.2s, v7.2s
        umlal2  v10.2d, v4.4s, v7.4s
        umlal   v10.2d, v1.2s, v7.2s
        umlal   v15.2d, v5.2s, v7.2s
        umlal2  v11.2d, v1.4s, v7.4s
        umlal2  v16.2d, v5.4s, v7.4s
        umlal   v16.2d, v2.2s, v7.2s
        ldr     q7, [x1, #64]
        umlal2  v13.2d, v2.4s, v7.4s
        umlal   v13.2d, v6.2s, v7.2s
        umlal2  v14.2d, v6.4s, v7.4s
        umlal   v14.2d, v3.2s, v7.2s
        umlal2  v15.2d, v3.4s, v7.4s
        ldur    q7, [x1, #-32]
        umlal2  v9.2d, v4.4s, v7.4s
        umlal   v9.2d, v1.2s, v7.2s
        umlal   v14.2d, v5.2s, v7.2s
        umlal2  v10.2d, v1.4s, v7.4s
        umlal2  v15.2d, v5.4s, v7.4s
        umlal   v15.2d, v2.2s, v7.2s
        umlal2  v16.2d, v2.4s, v7.4s
        umlal   v16.2d, v6.2s, v7.2s
        ldr     q7, [x1, #48]
        umlal2  v13.2d, v6.4s, v7.4s
        umlal   v13.2d, v3.2s, v7.2s
        umlal2  v14.2d, v3.4s, v7.4s
        ldr     q7, [x1, #32]
        umlal2  v13.2d, v3.4s, v7.4s
        ldur    q7, [x1, #-96]
        umlal   v10.2d, v8.2s, v7.2s
        umlal2  v11.2d, v8.4s, v7.4s
        umlal   v11.2d, v0.2s, v7.2s
        umlal2  v12.2d, v0.4s, v7.4s
        umlal   v12.2d, v4.2s, v7.2s
        ldur    q7, [x1, #-80]
        umlal   v11.2d, v8.2s, v7.2s
        umlal2  v12.2d, v8.4s, v7.4s
        umlal   v12.2d, v0.2s, v7.2s
        ldur    q7, [x1, #-64]
        umlal   v12.2d, v8.2s, v7.2s
        add     v7.2d, v13.2d, v9.2d
        add     v13.2d, v14.2d, v10.2d
        add     v14.2d, v15.2d, v11.2d
        add     v15.2d, v16.2d, v12.2d
        ldr     q16, [x1, #32]
        add     v17.4s, v8.4s, v5.4s
        add     v18.4s, v0.4s, v2.4s
        add     v19.4s, v4.4s, v6.4s
        add     v20.4s, v1.4s, v3.4s
        umull   v21.2d, v17.2s, v16.2s
        umull2  v22.2d, v17.4s, v16.4s
        umlal   v22.2d, v18.2s, v16.2s
        umull2  v23.2d, v18.4s, v16.4s
        umlal   v23.2d, v19.2s, v16.2s
        umull2  v24.2d, v19.4s, v16.4s
        umlal   v24.2d, v20.2s, v16.2s
        ldr     q16, [x1, #160]
        umlal2  v21.2d, v17.4s, v16.4s
        umlal   v21.2d, v18.2s, v16.2s
        umlal2  v22.2d, v18.4s, v16.4s
        umlal   v22.2d, v19.2s, v16.2s
        umlal2  v23.2d, v19.4s, v16.4s
        umlal   v23.2d, v20.2s, v16.2s
        umlal2  v24.2d, v20.4s, v16.4s
        ldr     q16, [x1, #144]
        umlal2  v21.2d, v18.4s, v16.4s
        umlal   v21.2d, v19.2s, v16.2s
        umlal2  v22.2d, v19.4s, v16.4s
        umlal   v22.2d, v20.2s, v16.2s
        umlal2  v23.2d, v20.4s, v16.4s
        ldr     q16, [x1, #128]
        umlal2  v21.2d, v19.4s, v16.4s
        umlal   v21.2d, v20.2s, v16.2s
        umlal2  v22.2d, v20.4s, v16.4s
        ldr     q16, [x1, #112]
        umlal2  v21.2d, v20.4s, v16.4s
        ldr     q16, [x1, #48]
        umlal   v22.2d, v17.2s, v16.2s
        umlal2  v23.2d, v17.4s, v16.4s
        umlal   v23.2d, v18.2s, v16.2s
        umlal2  v24.2d, v18.4s, v16.4s
        umlal   v24.2d, v19.2s, v16.2s
        ldr     q16, [x1, #64]
        umlal   v23.2d, v17.2s, v16.2s
        umlal2  v24.2d, v17.4s, v16.4s
        umlal   v24.2d, v18.2s, v16.2s
        ldr     q16, [x1, #80]
        umlal   v24.2d, v17.2s, v16.2s
        sub     v9.2d, v21.2d, v9.2d
        sub     v10.2d, v22.2d, v10.2d
        sub     v11.2d, v23.2d, v11.2d
        sub     v12.2d, v24.2d, v12.2d
        ldur    q16, [x1, #-104]
        umull   v21.2d, v8.2s, v16.2s
        umull2  v22.2d, v8.4s, v16.4s
        umlal   v22.2d, v0.2s, v16.2s
        umull2  v23.2d, v0.4s, v16.4s
        umlal   v23.2d, v4.2s, v16.2s
        umull2  v24.2d, v4.4s, v16.4s
        umlal   v24.2d, v1.2s, v16.2s
        ldur    q16, [x1, #-40]
        umull   v25.2d, v5.2s, v16.2s
        umlal2  v21.2d, v1.4s, v16.4s
        umull2  v26.2d, v5.4s, v16.4s
        umlal   v26.2d, v2.2s, v16.2s
        umull2  v27.2d, v2.4s, v16.4s
        umlal   v27.2d, v6.2s, v16.2s
        umull2  v28.2d, v6.4s, v16.4s
        umlal   v28.2d, v3.2s, v16.2s
        ldur    q16, [x1, #-120]
        umlal2  v21.2d, v8.4s, v16.4s
        umlal2  v22.2d, v0.4s, v16.4s
        umlal2  v23.2d, v4.4s, v16.4s
        umlal2  v24.2d, v1.4s, v16.4s
        ldur    q16, [x1, #-56]
        umlal2  v25.2d, v5.4s, v16.4s
        umlal2  v26.2d, v2.4s, v16.4s
        umlal2  v27.2d, v6.4s, v16.4s
        umlal   v24.2d, v8.2s, v16.2s
        umlal2  v28.2d, v3.4s, v16.4s
        ldur    q16, [x1, #8]
        umlal   v21.2d, v0.2s, v16.2s
        umlal   v22.2d, v4.2s, v16.2s
        umlal   v23.2d, v1.2s, v16.2s
        umlal   v28.2d, v5.2s, v16.2s
        ldur    q16, [x1, #88]
        umlal   v25.2d, v2.2s, v16.2s
        umlal   v26.2d, v6.2s, v16.2s
        umlal   v27.2d, v3.2s, v16.2s
        ldur    q16, [x1, #-8]
        umlal2  v21.2d, v0.4s, v16.4s
        umlal   v21.2d, v4.2s, v16.2s
        umlal2  v22.2d, v4.4s, v16.4s
        umlal   v22.2d, v1.2s, v16.2s
        umlal   v27.2d, v5.2s, v16.2s
        umlal2  v23.2d, v1.4s, v16.4s
        umlal2  v28.2d, v5.4s, v16.4s
        umlal   v28.2d, v2.2s, v16.2s
        ldur    q16, [x1, #72]
        umlal2  v25.2d, v2.4s, v16.4s
        umlal   v25.2d, v6.2s, v16.2s
        umlal2  v26.2d, v6.4s, v16.4s
        umlal   v26.2d, v3.2s, v16.2s
        umlal2  v27.2d, v3.4s, v16.4s
        ldur    q16, [x1, #-24]
        umlal2  v21.2d, v4.4s, v16.4s
        umlal   v21.2d, v1.2s, v16.2s
        umlal   v26.2d, v5.2s, v16.2s
        umlal2  v22.2d, v1.4s, v16.4s
        umlal2  v27.2d, v5.4s, v16.4s
        umlal   v27.2d, v2.2s, v16.2s
        umlal2  v28.2d, v2.4s, v16.4s
        umlal   v28.2d, v6.2s, v16.2s
        ldur    q1, [x1, #56]
        umlal2  v25.2d, v6.4s, v1.4s
        umlal   v25.2d, v3.2s, v1.2s
        umlal2  v26.2d, v3.4s, v1.4s
        ldur    q1, [x1, #40]
        umlal2  v25.2d, v3.4s, v1.4s
        ldur    q1, [x1, #-88]
        umlal   v22.2d, v8.2s, v1.2s
        umlal2  v23.2d, v8.4s, v1.4s
        umlal   v23.2d, v0.2s, v1.2s
        umlal2  v24.2d, v0.4s, v1.4s
        umlal   v24.2d, v4.2s, v1.2s
        ldur    q1, [x1, #-72]
        umlal   v23.2d, v8.2s, v1.2s
        umlal2  v24.2d, v8.4s, v1.4s
        umlal   v24.2d, v0.2s, v1.2s
        add     v0.2d, v25.2d, v21.2d
        add     v1.2d, v26.2d, v22.2d
        add     v2.2d, v27.2d, v23.2d
        add     v3.2d, v28.2d, v24.2d
        ldur    q4, [x1, #40]
        umull   v5.2d, v17.2s, v4.2s
        umull2  v6.2d, v17.4s, v4.4s
        umlal   v6.2d, v18.2s, v4.2s
        umull2  v8.2d, v18.4s, v4.4s
        umlal   v8.2d, v19.2s, v4.2s
        umull2  v16.2d, v19.4s, v4.4s
        umlal   v16.2d, v20.2s, v4.2s
        ldur    q4, [x1, #24]
        umlal2  v5.2d, v17.4s, v4.4s
        umlal2  v6.2d, v18.4s, v4.4s
        umlal2  v8.2d, v19.4s, v4.4s
        umlal2  v16.2d, v20.4s, v4.4s
        ldur    q4, [x1, #168]
        umlal   v5.2d, v18.2s, v4.2s
        umlal   v6.2d, v19.2s, v4.2s
        umlal   v8.2d, v20.2s, v4.2s
        ldur    q4, [x1, #152]
        umlal2  v5.2d, v18.4s, v4.4s
        umlal   v5.2d, v19.2s, v4.2s
        umlal2  v6.2d, v19.4s, v4.4s
        umlal   v6.2d, v20.2s, v4.2s
        umlal2  v8.2d, v20.4s, v4.4s
        ldur    q4, [x1, #136]
        umlal2  v5.2d, v19.4s, v4.4s
        umlal   v5.2d, v20.2s, v4.2s
        umlal2  v6.2d, v20.4s, v4.4s
        ldur    q4, [x1, #120]
        umlal2  v5.2d, v20.4s, v4.4s
        ldur    q4, [x1, #56]
        umlal   v6.2d, v17.2s, v4.2s
        umlal2  v8.2d, v17.4s, v4.4s
        umlal   v8.2d, v18.2s, v4.2s
        umlal2  v16.2d, v18.4s, v4.4s
        umlal   v16.2d, v19.2s, v4.2s
        ldur    q4, [x1, #72]
        umlal   v8.2d, v17.2s, v4.2s
        umlal2  v16.2d, v17.4s, v4.4s
        umlal   v16.2d, v18.2s, v4.2s
        ldur    q4, [x1, #88]
        umlal   v16.2d, v17.2s, v4.2s
        sub     v4.2d, v5.2d, v21.2d
        sub     v5.2d, v6.2d, v22.2d
        sub     v6.2d, v8.2d, v23.2d
        sub     v8.2d, v16.2d, v24.2d
        movi    v16.2d, #0xffffffff
        ushr    v16.2d, v16.2d, #4
        usra    v0.2d, v7.2d, #28
        and     v7.16b, v7.16b, v16.16b
        usra    v4.2d, v9.2d, #28
        and     v9.16b, v9.16b, v16.16b
        usra    v13.2d, v0.2d, #28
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
        usra    v8.2d, v12.2d, #28
        and     v12.16b, v12.16b, v16.16b
        usra    v9.2d, v3.2d, #28
        usra    v9.2d, v8.2d, #28
        usra    v7.2d, v8.2d, #28
        and     v3.16b, v3.16b, v16.16b
        and     v8.16b, v8.16b, v16.16b
        usra    v0.2d, v7.2d, #28
        and     v7.16b, v7.16b, v16.16b
        usra    v4.2d, v9.2d, #28
        and     v9.16b, v9.16b, v16.16b
        uzp1    v0.4s, v7.4s, v0.4s
        uzp1    v1.4s, v13.4s, v1.4s
        uzp1    v2.4s, v14.4s, v2.4s
        uzp1    v3.4s, v15.4s, v3.4s
        uzp1    v4.4s, v9.4s, v4.4s
        uzp1    v5.4s, v10.4s, v5.4s
        uzp1    v6.4s, v11.4s, v6.4s
        uzp1    v7.4s, v12.4s, v8.4s
        uzp1    v0.4s, v0.4s, v1.4s
        uzp1    v1.4s, v2.4s, v3.4s
        uzp1    v2.4s, v4.4s, v5.4s
        uzp1    v3.4s, v6.4s, v7.4s
        stp     q0, q1, [sp, #256]
        stp     q2, q3, [sp, #288]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_pmul)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_selp)

Ledwards448_scalarmuldouble_VARIABLE_TIME_selp:
        CFI_START
        cmp     x2, xzr
        ldp     x2, x4, [x1]
        movz    x5, #0xfffe, lsl #0
        movk    x5, #0x1fff, lsl #16
        movk    x5, #0xfffe, lsl #32
        movk    x5, #0x1fff, lsl #48
        sub     x6, x5, x2
        csel    x2, x6, x2, ne
        sub     x6, x5, x4
        csel    x4, x6, x4, ne
        stp     x2, x4, [x0, #256]
        ldp     x2, x4, [x1, #16]
        sub     x6, x5, x2
        csel    x2, x6, x2, ne
        sub     x6, x5, x4
        csel    x4, x6, x4, ne
        stp     x2, x4, [x0, #272]
        ldp     x2, x4, [x1, #32]
        movz    x6, #0xfffc, lsl #0
        movk    x6, #0x1fff, lsl #16
        movk    x6, #0xfffe, lsl #32
        movk    x6, #0x1fff, lsl #48
        sub     x7, x6, x2
        csel    x2, x7, x2, ne
        sub     x7, x5, x4
        csel    x4, x7, x4, ne
        stp     x2, x4, [x0, #288]
        ldp     x2, x4, [x1, #48]
        sub     x7, x5, x2
        csel    x2, x7, x2, ne
        sub     x7, x5, x4
        csel    x4, x7, x4, ne
        stp     x2, x4, [x0, #304]
        ldp     x2, x4, [x1, #64]
        stp     x2, x4, [x0, #320]
        ldp     x2, x4, [x1, #80]
        stp     x2, x4, [x0, #336]
        ldp     x2, x4, [x1, #96]
        stp     x2, x4, [x0, #352]
        ldp     x2, x4, [x1, #112]
        stp     x2, x4, [x0, #368]
        ldp     x2, x4, [x1, #128]
        sub     x7, x5, x2
        csel    x2, x7, x2, ne
        sub     x7, x5, x4
        csel    x4, x7, x4, ne
        stp     x2, x4, [x0, #384]
        ldp     x2, x4, [x1, #144]
        sub     x7, x5, x2
        csel    x2, x7, x2, ne
        sub     x7, x5, x4
        csel    x4, x7, x4, ne
        stp     x2, x4, [x0, #400]
        ldp     x2, x4, [x1, #160]
        sub     x6, x6, x2
        csel    x2, x6, x2, ne
        sub     x6, x5, x4
        csel    x4, x6, x4, ne
        stp     x2, x4, [x0, #416]
        ldp     x2, x4, [x1, #176]
        sub     x6, x5, x2
        csel    x2, x6, x2, ne
        sub     x5, x5, x4
        csel    x4, x5, x4, ne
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

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_selp)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_selb)

Ledwards448_scalarmuldouble_VARIABLE_TIME_selb:
        CFI_START
        cmp     x2, xzr
        ldp     x2, x4, [x1]
        movz    x5, #0xfffe, lsl #0
        movk    x5, #0x1fff, lsl #16
        movk    x5, #0xfffe, lsl #32
        movk    x5, #0x1fff, lsl #48
        sub     x6, x5, x2
        csel    x2, x6, x2, ne
        sub     x6, x5, x4
        csel    x4, x6, x4, ne
        stp     x2, x4, [x0, #256]
        ldp     x2, x4, [x1, #16]
        sub     x6, x5, x2
        csel    x2, x6, x2, ne
        sub     x6, x5, x4
        csel    x4, x6, x4, ne
        stp     x2, x4, [x0, #272]
        ldp     x2, x4, [x1, #32]
        movz    x6, #0xfffc, lsl #0
        movk    x6, #0x1fff, lsl #16
        movk    x6, #0xfffe, lsl #32
        movk    x6, #0x1fff, lsl #48
        sub     x7, x6, x2
        csel    x2, x7, x2, ne
        sub     x7, x5, x4
        csel    x4, x7, x4, ne
        stp     x2, x4, [x0, #288]
        ldp     x2, x4, [x1, #48]
        sub     x7, x5, x2
        csel    x2, x7, x2, ne
        sub     x7, x5, x4
        csel    x4, x7, x4, ne
        stp     x2, x4, [x0, #304]
        ldp     x2, x4, [x1, #64]
        stp     x2, x4, [x0, #320]
        ldp     x2, x4, [x1, #80]
        stp     x2, x4, [x0, #336]
        ldp     x2, x4, [x1, #96]
        stp     x2, x4, [x0, #352]
        ldp     x2, x4, [x1, #112]
        stp     x2, x4, [x0, #368]
        ldp     x2, x4, [x1, #128]
        sub     x7, x5, x2
        csel    x2, x7, x2, ne
        sub     x7, x5, x4
        csel    x4, x7, x4, ne
        stp     x2, x4, [x0, #384]
        ldp     x2, x4, [x1, #144]
        sub     x7, x5, x2
        csel    x2, x7, x2, ne
        sub     x7, x5, x4
        csel    x4, x7, x4, ne
        stp     x2, x4, [x0, #400]
        ldp     x2, x4, [x1, #160]
        sub     x6, x6, x2
        csel    x2, x6, x2, ne
        sub     x6, x5, x4
        csel    x4, x6, x4, ne
        stp     x2, x4, [x0, #416]
        ldp     x1, x2, [x1, #176]
        sub     x4, x5, x1
        csel    x1, x4, x1, ne
        sub     x4, x5, x2
        csel    x2, x4, x2, ne
        stp     x1, x2, [x0, #432]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_selb)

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

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_bignum_inv_p448)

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

Ledwards448_scalarmuldouble_VARIABLE_TIME_bignum_inv_p448:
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
        b       Ledwards448_scalarmuldouble_VARIABLE_TIME_inv_midloop

Ledwards448_scalarmuldouble_VARIABLE_TIME_inv_loop:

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

Ledwards448_scalarmuldouble_VARIABLE_TIME_inv_midloop:

        mov     x1, d
        ldr     x2, [f]
        ldr     x3, [g]
        divstep59()
        mov     d, x1

// Next iteration

        subs    i, i, #1
        bne     Ledwards448_scalarmuldouble_VARIABLE_TIME_inv_loop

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

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmuldouble_VARIABLE_TIME_bignum_inv_p448)

#if defined(__ELF__)
.section .rodata
.type S2N_BN_SYMBOL(edwards448_scalarmuldouble_VARIABLE_TIME_table), %object
.size S2N_BN_SYMBOL(edwards448_scalarmuldouble_VARIABLE_TIME_table), 12352
#elif defined(__APPLE__)
.const_data
#endif

        .balign 64
S2N_BN_SYMBOL(edwards448_scalarmuldouble_VARIABLE_TIME_table):
        .quad   0x026a82bc070cc05e, 0x080e18b000938e26, 0x0f72ab660511433b, 0x0a3d3a460412ae1a
        .quad   0x00f1767e0a6de324, 0x036da9e104657047, 0x0ed221d105a622bf, 0x04f1970c066bed0d
        .quad   0x008795bf0230fa14, 0x0132c4ed07c8ad98, 0x01ce67c309c4fdbd, 0x005a0c2d073ad3ff
        .quad   0x0a39840807789c1e, 0x0c7624be0a73736c, 0x02488762003756c9, 0x0693f467016eb6bc
        .quad   0x06a7c937090d43b1, 0x085ee44c0273b40e, 0x0961292e05164ae4, 0x0f1ce00e083a6626
        .quad   0x011129e50cb41037, 0x0f4d1b860e904781, 0x0675b8a50541c3fa, 0x026afa9e048a9aa1
        .quad   0x0281732806ff2f8f, 0x0b7694650da85757, 0x0f7f62710fd6e862, 0x04a3fcfe08daa9cb
        .quad   0x0da82c7e02ba077a, 0x09433322041b8b8c, 0x06455bd604316cb6, 0x008658860b9108af
        .quad   0x022ac135088ed6fc, 0x09a68fed002dafb8, 0x01bdb67607f0bffa, 0x0ec4e1d508bb3a33
        .quad   0x056c3b9f0ce43c82, 0x0a6449a40a8d9523, 0x0f706cbd0a7ad43a, 0x0e005a8d0bd5125c
        .quad   0x0cd3a4160e267a3a, 0x0884610e05c7d816, 0x07e3e42f04031129, 0x00d31d3005649240
        .quad   0x0acf41980379c2b4, 0x0c41bda3009ec353, 0x010037a600e8dfc2, 0x04f44d9907609bbb
        .quad   0x0a99d10902030034, 0x02d8cefc06f950d0, 0x07a920c30c96f07b, 0x09588128008bc0d5
        .quad   0x062ada7506d761e8, 0x00def80c0bcf7285, 0x00e2ba76001eedb5, 0x07a9f93305a48dcb
        .quad   0x0b47314702f435eb, 0x055128810f225443, 0x0ee59d2b033c5840, 0x0b6980170127d7a4
        .quad   0x0b18fced086551f7, 0x00ade2600ca1823a, 0x0d3b91090ce4fd58, 0x0adfd7510a2517ed
        .quad   0x06c3e8e10f5bb305, 0x07034f020b36b2e0, 0x02d671330823c705, 0x03ae3e7900f84b33
        .quad   0x0e6491f5042ca451, 0x04b251a606a8a9db, 0x07aae0cf080dce8e, 0x067fe2680fc13b32
        .quad   0x0df9567c0eb5eaf7, 0x0110a6b4078ac7d7, 0x02d3350104706e0b, 0x00df9c7b00b5a209
        .quad   0x0ba4223d0568e684, 0x0d78af2d08c3719b, 0x077467b90a5291b6, 0x0079748e05c89bef
        .quad   0x0e20d3fa0dac377f, 0x034e8669072b5c09, 0x0d8687a30c40bbb7, 0x07b3946f0d2f84c9
        .quad   0x0d00e40c0a78f50e, 0x0b875944017e7179, 0x09c7373b0cb23583, 0x07ddeda30c90fd69
        .quad   0x0fae644308edf0d0, 0x025186aa089f8084, 0x0b4bbc9007a54de8, 0x0e1e5f1006f60ee2
        .quad   0x0dae6ce20338fdd5, 0x0340f5f40bcf6588, 0x0796abe20815418a, 0x06b8be3a0e56f3ca
        .quad   0x03d0def706ab686b, 0x01a467ec049f7c79, 0x03e53f4f0c8989ed, 0x0101e3440430a0d9
        .quad   0x0a3ae73108ad44ee, 0x0aefa6cd0ae1d134, 0x0aa8cd7d0824ad4d, 0x0ef1650c0ed584fc
        .quad   0x0a74df6704f4754f, 0x0f52cea80ef3fb8b, 0x047c32d402971140, 0x0391c15d0a256fbb
        .quad   0x0c165fab0a605671, 0x0f2518c6087993b9, 0x02daf7ac0bd5a84d, 0x01560b62098f12ae
        .quad   0x0b1f147001b36165, 0x0221c7d60637dd60, 0x041228a00d3d6770, 0x0e7afa4b02c05d30
        .quad   0x07a3dac009c3da0e, 0x038174ec08dff1a7, 0x0febc1260c03f1fe, 0x025e7aaa08ab328f
        .quad   0x0ef4da02054dc10a, 0x0631186505940db8, 0x0e20b149082f2948, 0x067b937705581dba
        .quad   0x0422ee71004f5029, 0x05d440db05122d34, 0x0b1e56d701a4c640, 0x0bf12abb0c2408ee
        .quad   0x00cc9f860016af01, 0x088366ab0f3d8cab, 0x085dda130a2efe12, 0x0390df6005d00674
        .quad   0x0f18f58006d187f7, 0x028c900f0f0c5d20, 0x0ad3081203e01733, 0x042d35b5054bf2fd
        .quad   0x03d0b90809f16d84, 0x086a8fcd05d6631b, 0x066d095f043e566d, 0x06a2274505a5e307
        .quad   0x05be52de08d4c06d, 0x07fba01102453f9c, 0x0d34b8d00c0726d9, 0x0bf2330409e130fc
        .quad   0x0009135f02ffb1f1, 0x0099fc7e08f9c605, 0x0cc67da6026bfa5a, 0x0c186d120344552b
        .quad   0x0b52325001b339e1, 0x070a544f0c9708c5, 0x006baaec01e928e7, 0x00baedd20ef0f50f
        .quad   0x0535d6d80bf479e5, 0x0156e5360e4ec3e9, 0x031657410ddb9be2, 0x0988af71059fd736
        .quad   0x013d8a7802e33ddd, 0x0546042104e69002, 0x034d56e00804a268, 0x0c59b84f00e52a4c
        .quad   0x025895500573fa9f, 0x00ca8f320a4e2d3c, 0x094668cd0ed1429f, 0x064da4a8081285b4
        .quad   0x0472f79f0f2c3830, 0x09ec7af7024a1439, 0x0ab3e2210cfde20d, 0x05a5aa3006a43ff3
        .quad   0x0525d45f024729d9, 0x05768aba08712327, 0x0a25e43b043035db, 0x015a1ee80927ef21
        .quad   0x0a785d2106056112, 0x045e2fbf0d508af9, 0x0b6f721a037ba969, 0x030d6d8c0216d8d3
        .quad   0x03065e08052074c3, 0x0fa40b4a02a0684e, 0x0851325a0763f955, 0x0d4ef19c09f25900
        .quad   0x0799c8690f665756, 0x07b0522203312990, 0x0c986c2b028db802, 0x0f48fb8f028ade0a
        .quad   0x05f3c04d0cf5e88e, 0x0914d8960e4eb0ea, 0x06a53e170ac9ef1e, 0x0fc9849c02f49da0
        .quad   0x0eafc74b05b564c6, 0x0474227005f183f3, 0x015c36190c2a76fb, 0x030ffa32068750bb
        .quad   0x01e4617301649b68, 0x0a96e5d605beb9dc, 0x0765ddff0481935d, 0x06cf132c09f3bf2a
        .quad   0x09f6c5c907c35658, 0x099cd13904696e60, 0x099fa92409c0d5e4, 0x01acd06308845a95
        .quad   0x00b0654103636087, 0x0ea20e780ea17b7f, 0x020afc5f06161967, 0x0fd6c8a20dc81028
        .quad   0x04ef13570e32c8fd, 0x08aa4004000e4a88, 0x0d6fcaef048cb82f, 0x07ba7c6d0b3cd4fa
        .quad   0x022e326404f7ab67, 0x0d46236a06e7892a, 0x02317a180055d318, 0x02c7e77d0eb6f9a4
        .quad   0x06705033062f5ad4, 0x0b084e6801980175, 0x060311f5018227bc, 0x083014870e64f361
        .quad   0x0f8434730d19c7ab, 0x0968e76d0c655c4d, 0x052c87d90c4b9c2f, 0x065f641a0e4aa082
        .quad   0x0491a397033c3603, 0x0a606ffe05810098, 0x009920e608bf8ad4, 0x0691a0c806db7882
        .quad   0x052058830a4d3ef5, 0x0ee839b70acf2efe, 0x04b78e2a0c00ca66, 0x0be3f0710f9fcb91
        .quad   0x061e66c90bf6943a, 0x0e9b4e570061b79d, 0x08d1b01b056c06bd, 0x00dfa3150df76ae5
        .quad   0x0859854d074126a2, 0x06ffaac60e5b9176, 0x0cfd26c80d65bf6c, 0x0bda605609230bf3
        .quad   0x01bb15f5003565dd, 0x0d3d9b860412da57, 0x0c9d8fcd01768b5a, 0x02b8a6b9078e2866
        .quad   0x0803df650f1fd093, 0x01cd65230489b77e, 0x02cd2e150c20e295, 0x0cd490be09b912d1
        .quad   0x0dd9a2ff02e886d2, 0x0a3c836d0fe9d72a, 0x0fcad5f20298e0c1, 0x0ed126e204bcf067
        .quad   0x01e3395303dc81bc, 0x0bea4d760ece6a08, 0x01d15de30991b252, 0x074cc5cf0e6daf97
        .quad   0x05ad343f00826493, 0x02d38a4701064049, 0x0f7f47b90ffcfa4d, 0x0ef144900418066c
        .quad   0x0224ac480e9604d6, 0x0fa9cd560fefd1b1, 0x005068f50acc111f, 0x01fcfd0f080f5887
        .quad   0x096253f702e8f81a, 0x0c078e60092bd63a, 0x09a0fde60afbd73c, 0x03287d2107218a51
        .quad   0x04e7f86b09bb55ab, 0x0310d78503f496a3, 0x0bd682fc00dec42c, 0x0bde047a0411d32a
        .quad   0x0ea639b40c5a5ea2, 0x050520780ba08fa1, 0x0c968b23007729f2, 0x0567b5a6023d3e28
        .quad   0x0171e8250977fbf7, 0x00319c700be990aa, 0x08f650230e12cd69, 0x01fb9b190f5015e6
        .quad   0x00083f6003568a7c, 0x0ba3d30b01f3c5ac, 0x0e7b509d03d7a988, 0x02318b990cd0f6b6
        .quad   0x0bc4588604775926, 0x0b8d5aa3073c17d1, 0x0642859a03656660, 0x02e39e160f0e09f9
        .quad   0x08be000b069fac69, 0x00d3bdce0a0da5c7, 0x0cec468f021b6ac0, 0x0b2323ae035fe3b8
        .quad   0x054d3b87093ab2cf, 0x0366abea0d2d8306, 0x066e8eb60d7a4977, 0x0a61888c0ae0072e
        .quad   0x09eeeef50dbc3315, 0x093f09db0163e7f5, 0x0ee90959059ade9a, 0x0af7f5780ce59be0
        .quad   0x024bfd8d05ece59e, 0x08aa698b03689523, 0x0a9a65de02de92cf, 0x0ec11dbc0a6ad300
        .quad   0x0217f3fa009f88ca, 0x0f6c33e30b4d6af7, 0x0cd3bfa201d86d2d, 0x01497f8305f13f25
        .quad   0x04d6d5b50d82a175, 0x0a3df9330803b017, 0x06a7ea0208b677bc, 0x0b85b735058f1039
        .quad   0x05018b680653933e, 0x0513d8bf0d43533f, 0x0e7ef2450f92f57c, 0x042a88d00089c768
        .quad   0x0a5795680cd03d1d, 0x0d717cda0e158af6, 0x059eda970389a19f, 0x0b32c3700099e99c
        .quad   0x0a2dba910dabb591, 0x06d697d5077c2c97, 0x05423fc20d43fa6d, 0x056ea8a500b382bf
        .quad   0x04a987ba0d80c11a, 0x0e4cde2107d590a5, 0x03dd88600f97e559, 0x0ff45e25043b593c
        .quad   0x000eb45305343cb5, 0x006b9b9907bbfbdd, 0x04da36b7016aea24, 0x02476517057a624e
        .quad   0x06041be802e08b08, 0x0e6159650b274181, 0x09030c4406c78f1a, 0x067e3ae50166db35
        .quad   0x0ac4f17302ab7922, 0x0638b00f037f1b00, 0x07d743f90391411d, 0x032301a105159b6f
        .quad   0x032207d003474e0d, 0x03ffbf040b41cc73, 0x05c4dc450319eb39, 0x0fee29be0758b463
        .quad   0x0cc8a3810c30c7a7, 0x0147f4e409fe0e53, 0x005b2e260e35a2de, 0x04362f02092f3666
        .quad   0x00476d0c08474b85, 0x09d8c65f0ccaf108, 0x0f58d40401d54b6a, 0x03ee68620f38e4b0
        .quad   0x07c7c9d503b44f54, 0x036a3fd800fb0db5, 0x0fcd94ba018a8ac8, 0x0c1b1d5608f35c05
        .quad   0x0ff2fa410b3c9465, 0x0ba997250e890c94, 0x0cfc83ce0d0ee62c, 0x01b7cd2809d67670
        .quad   0x0ffed7690f6d60e6, 0x0b6282300ff6ce11, 0x0bed12d807ae9228, 0x06e38f5c03a64bfc
        .quad   0x016539fc01bdd30d, 0x01356e5308df4afb, 0x0c0545d805a1aedb, 0x0eb2037a0489396b
        .quad   0x0897fcbd05660894, 0x002a58a90b7d104a, 0x057fa24c0c96b980, 0x0f6448e305bd8946
        .quad   0x0ee7274108805c83, 0x010fa2740992cfc6, 0x0951419309e66b21, 0x0e0ffa440bd08009
        .quad   0x01743322020da22b, 0x04891ff3059e6831, 0x0407ed730a7d687b, 0x02fb4e07051d99cf
        .quad   0x02c52319021b3943, 0x0d324d5e05e27106, 0x086753890c370119, 0x0cb2dc46013725a6
        .quad   0x0f8c7ffa0eed73d3, 0x075f566b01a0a6a3, 0x04df7efe05e0ff1e, 0x021b7f27016d6038
        .quad   0x028fe9a109fddd5c, 0x097465a70806e585, 0x076646230b1f2b32, 0x0d0390420595afb8
        .quad   0x02bb0462011b3e22, 0x09e85c2c0408d2a7, 0x0344e495017df43a, 0x0af43bec0c7ff796
        .quad   0x0dc0a8bc0d4ebc11, 0x04fc7aaf016ed146, 0x0e6a0b130ff05f9b, 0x0435761402f3d6db
        .quad   0x0981a64d0ecbb562, 0x0eef29d400f4b1d8, 0x0db70deb0638afa8, 0x0d24e1620932cfa4
        .quad   0x00e472b20067a2cb, 0x05c76c0001b1c3a7, 0x0891df1109b1763f, 0x00a2b2e6027b1826
        .quad   0x05bcfea600be72a1, 0x014570730c458572, 0x021b08b80226a659, 0x00ecf3760f68de6a
        .quad   0x00b0428903594dbc, 0x0e77c26e0bb2748d, 0x021dfad20eaad3f6, 0x0cfd0d300f9ccf65
        .quad   0x0f7888030e0a87e1, 0x0771179c02a1d36e, 0x0b25400201df6dde, 0x038b11010fe169d9
        .quad   0x03e350310020e6d5, 0x0be9da3e03ad034c, 0x0c1b8381032076fa, 0x0faa7e3608e528fd
        .quad   0x0b0a24e30ed08943, 0x0530e8060f928cf3, 0x0822ad940c532216, 0x0ceec25402a16f7d
        .quad   0x02d68d3b0c707c0c, 0x0ee9d60c07584d0e, 0x06dc9708078c11af, 0x0b3b5bf00f045d7b
        .quad   0x021c32c70efe1f61, 0x0681eee708d1d080, 0x0f8120ff0ae6a0ac, 0x089bb18901d9125c
        .quad   0x0a5f90cb022fe0e3, 0x0d7745d407cbcc76, 0x0632c3690e3cd3a0, 0x062a3d190b0e4964
        .quad   0x02be16a8078cedf0, 0x0fb9fc4208e89e37, 0x03ea43860f5ba770, 0x08e29fa0077d892f
        .quad   0x073f370801796a3f, 0x0bc891f703265b11, 0x095f99c009062029, 0x02f0f8ac02b5c099
        .quad   0x0d2e662d0bf07d3c, 0x0b2fe0dc0ced00c2, 0x061c98770329acd1, 0x025745a10868751e
        .quad   0x014e6baf01205ede, 0x05f1841e0b17c5a0, 0x0487f0ab0a3fed1e, 0x06f6f7220f855b86
        .quad   0x031598b20fea923b, 0x0db2383c068f87c6, 0x07f19a4b087ece09, 0x0e4a4e1a09712bf8
        .quad   0x0dbd3f500e6d5715, 0x006f28ce0fd63beb, 0x026c18ca0feaaab6, 0x025095d809223968
        .quad   0x0b0663af0cb3db71, 0x0584777b0d49b672, 0x0df8f32c0a7bfbfb, 0x0345d8270608a6f7
        .quad   0x0bc8f5510eaa2d6f, 0x0d87733f09f97519, 0x049796e702d5aa4c, 0x0ca710880b56aed4
        .quad   0x0db2559c058fbc88, 0x015c28090d88c39b, 0x07d822380655c425, 0x003a7ddd00efea59
        .quad   0x07ef2540047f30b0, 0x043d2dfe03d09a94, 0x0d451f2b0b72c93e, 0x0e960c6d04767197
        .quad   0x08d2b9e4029370a2, 0x0566a98d0b8ad8e1, 0x0ef13aea099b6814, 0x0c825598016d8c6a
        .quad   0x0b4b57d80534b2dc, 0x0e1ed5cd0a4a100f, 0x031113bb03e5339c, 0x0164cf570325cabf
        .quad   0x0cb03b330d90dd61, 0x0418d6e80433c1d9, 0x087ea173015d2171, 0x0f586399027b199d
        .quad   0x0983df64072fe75f, 0x0d74d3b30143c792, 0x00515ff105ac1194, 0x0c81fd360be998ab
        .quad   0x0394ce300274523a, 0x06f2db560ee878b5, 0x07095c780c079ba0, 0x0f4d9b630d883a8b
        .quad   0x0083904305511afe, 0x0e8b09a90d0ee40e, 0x0ad1222809960606, 0x0fdaa34703ae2c04
        .quad   0x0966035d0e8946c9, 0x04ca6cae089b2ef8, 0x00827ecb0285fe94, 0x01e3287609fe63bf
        .quad   0x02ce1cee0c68b381, 0x02bbc4dd07ed6a06, 0x0cb1fa4f05098e1b, 0x0e3efa0906b49dbe
        .quad   0x0b26f083021635e2, 0x0874aa7f05482b24, 0x08e09b7c043d8adf, 0x082cec9e0535be31
        .quad   0x089867c50762ef27, 0x0453083401da8d9f, 0x0c134a32056b5057, 0x0e7ffcc709bbfee7
        .quad   0x09ead5330fb87aed, 0x0609bc8100a8670a, 0x06d47c95078c2f92, 0x0610106c03a23b2f
        .quad   0x006afe8303f5aad1, 0x0f5ca87b0bd68709, 0x0450b66d0da23f26, 0x08dc89eb078e6636
        .quad   0x0f2887d102a37e6e, 0x0d30996b04ac01b7, 0x027678790395d00d, 0x021603320bc81554
        .quad   0x00fb29150a8f9b51, 0x0572464009bbc1b6, 0x02486928079b1ab9, 0x0b6e0e7e010bb783
        .quad   0x033d08dc0fc00cf5, 0x0f86216d0661df90, 0x042aca4809867cdd, 0x044936690d991307
        .quad   0x0290cee10d3883e5, 0x00d10fd90081ba17, 0x0748730405609777, 0x0d86e08c04617716
        .quad   0x0a751fe60ef0b9ee, 0x039f297e08778124, 0x0e335ac20a5edc1c, 0x038353400df3953c
        .quad   0x041e35e10dcae6c5, 0x00e3de20055b0c71, 0x0b52bdb50270614a, 0x0a21de8b027c60ff
        .quad   0x0ad06ae1092c8709, 0x024686800d7641dd, 0x08ac4ad30427e371, 0x0ec9c72f0124bc05
        .quad   0x09723e56012fb476, 0x0a3183390953e8d4, 0x099e1cfb0a3081aa, 0x0d73d425059f50ea
        .quad   0x02233db50ca03062, 0x0dd22a3c0f8dd1a5, 0x09fb958907477ab5, 0x08d8ee4d05730939
        .quad   0x03bd8cc708e124e7, 0x0c354b8b0e52e91c, 0x0e817bde021989e7, 0x045ae875023415ae
        .quad   0x086796c001e858ef, 0x0b52b74d091de477, 0x036fcb340b71ca3b, 0x0ff919b1079ac5af
        .quad   0x0b62fc270a368fd1, 0x00a95b8c04af6979, 0x08f4dcd60bdf4b63, 0x0381305f06a51353
        .quad   0x017e1e030bf1e755, 0x08debefe07b54504, 0x0753a0bb07dd7f6c, 0x04634c160a924b47
        .quad   0x0988777c0589f23f, 0x07e03ebb038e5f60, 0x0a83953403ef1bc3, 0x005927a200a5b151
        .quad   0x06674c15006a8be1, 0x022a0f8300ff621f, 0x0dcc8c980017ce5c, 0x07e67d430be1f8b8
        .quad   0x047f225e06a75022, 0x00e24bfc0dd139a5, 0x05240cc409468acf, 0x0150e11102505c52
        .quad   0x0040a3cd01f01a3f, 0x088f993301c59f67, 0x038a1f62032c28dc, 0x0ddd051d09bd21e7
        .quad   0x0809ce99074609b2, 0x0bde30e40c120092, 0x05c17929021af3de, 0x0a4a1ead0810b707
        .quad   0x0e7bad290644b2b1, 0x034bfe0100a31205, 0x0d5d62ac074bda44, 0x0c6434ea001912a4
        .quad   0x09450cf209ad359b, 0x02ddb90a0a9b0d51, 0x0f027512001ae17e, 0x07193dfe0b00a82d
        .quad   0x017e7bc00acc3ab3, 0x0ee5d47108e5ecfb, 0x027c35150b8270d1, 0x00de63ae099bd14e
        .quad   0x04a598f208249e44, 0x049d7ebd0af223d7, 0x02ab1030069d296f, 0x08320e0007ad3c1d
        .quad   0x071835490516e3f2, 0x016e55c30a61ea38, 0x0c53e1da0fd9c257, 0x0b2f724b0cc555a2
        .quad   0x0152f0bb0a6f2261, 0x0e93914f0feeac33, 0x0e366f2f00d229a7, 0x0aad26e104dc2ed2
        .quad   0x044309e70d49489f, 0x0335c39706cfbfd0, 0x0f67e1480ff6ce5a, 0x0cc4c59405c05b5b
        .quad   0x00c71e4c0119cafe, 0x0e3124c00967c7e2, 0x03c3c4ea0d7a64f6, 0x0a762ead0beb0a92
        .quad   0x053a7b040dea0340, 0x0610c730053626ec, 0x05610202063a7599, 0x0347f4a60f21338d
        .quad   0x00cde2580e05fe41, 0x0f39fcfe04573fa8, 0x08d99e1b021d37de, 0x0a53247407fabdc7
        .quad   0x07a86bee0510f5fe, 0x07c69a8d0639e204, 0x0fc46fa705b59d4f, 0x02d7eca2008b38de
        .quad   0x02cf1d740e03e300, 0x0ab5bcbc05bf50fe, 0x0da5e86c06d75ef0, 0x0a8e63cb0e559098
        .quad   0x039778e40b91fb51, 0x0f0f58020f7729e2, 0x0d065dbf00b6198c, 0x06f5ed29070dc3dc
        .quad   0x0f09d3f90778807a, 0x03c6fa9c07dd55e8, 0x0faf65940671e65e, 0x05462bd406fd032e
        .quad   0x02ba7d82012bef7c, 0x0c59b73005f14acc, 0x05872141006d1812, 0x0ccba96b0d1ba70e
        .quad   0x0a7615420aed44ea, 0x039463b204bef73c, 0x099912650ea5732e, 0x053259460db19f30
        .quad   0x0b8a361608dd0a2d, 0x091f519d0b0c5995, 0x053db6e909820e65, 0x02d6c82405ade621
        .quad   0x01296e1206ca13ad, 0x00e3bd82014df1a0, 0x04bbb12e0863175c, 0x0006089e07e990fe
        .quad   0x063c0d270e9e4b77, 0x083e23d807789c69, 0x03236a66096991bf, 0x08d000940ff9d0d4
        .quad   0x04eb9ed507f228ac, 0x01b715a106330d77, 0x0e65c6d5012dba51, 0x0ed2975c0a2513d9
        .quad   0x0aabad5a0f19ae56, 0x0db99220086d15eb, 0x0bbe60e90e6bd689, 0x032c9dc207c15e6d
        .quad   0x0d9d801a015f74ac, 0x05f5c9140a207d53, 0x0d59fae80a61244f, 0x03ac755f0f21511d
        .quad   0x08c5717b0a3346d6, 0x0f32d39401b5590a, 0x028b8365028b5c46, 0x0a46ff51021b4be3
        .quad   0x0a0768e90002fe73, 0x0eb6d5c60d7ed4a3, 0x02b8599f0e5363b2, 0x05299a3a03471a8b
        .quad   0x03dda2a70a4b0219, 0x0c2f69e70a3255e8, 0x0e02b7cc0cdcc749, 0x0603d3420bbd6e48
        .quad   0x0d503ec2091a6344, 0x01d7a8000adc5405, 0x0e76a712096fd5df, 0x04125f3f0eba9ed9
        .quad   0x0445b1ea0d4b236a, 0x052dd822065857fc, 0x0885f4b00b42e30f, 0x0823d8b9038cdb17
        .quad   0x0585b31c0f15fc92, 0x058c4c3e08e2ff75, 0x09513e19052e643f, 0x0d1c810b0ea83c83
        .quad   0x00440d95001effe1, 0x0cc0dcb10084a258, 0x00af11710d2db8f0, 0x0e4776d90572e689
        .quad   0x07bc507c0c21cc80, 0x03ba5ca102664374, 0x02e76372046b83fa, 0x026decdf033fcf7f
        .quad   0x088df20008db1a8a, 0x09fff6330281a993, 0x001cae9a0b892a0d, 0x00a0192b0b59f0e7
        .quad   0x03d7c2fa0081f089, 0x077f97580e350512, 0x066f111402f1b3e8, 0x0c522f2e0b75b61a
        .quad   0x0ba4324a024bf948, 0x01d7bdc1093b4483, 0x0ddcdf06097a9530, 0x053e5b080548db2d
        .quad   0x0c4db59d0a1e20c8, 0x0e5fbf1c092baacd, 0x0087365e0df49c3b, 0x063abfb30f97a2cd
        .quad   0x053fca780bfeac94, 0x01e22ca70325fec7, 0x0d44ebc8093ba993, 0x09184a240f36231e
        .quad   0x005dc9ee0cc11fa6, 0x0f2535d1007ab993, 0x0834663b09258118, 0x0b3e78b60207aabc
        .quad   0x0252b01d02cf5a8e, 0x074b610b066696ef, 0x00891ebf0dac226c, 0x00c0fc9c070af10b
        .quad   0x0f0980ef0b11b585, 0x04ae326b0be3da69, 0x0ebdf13c01385a47, 0x02f0fc0c01805e54
        .quad   0x0ecbb2a70a1316d8, 0x0788892608830e5d, 0x0c5c8c74074190cf, 0x0ed2b6bc0d3363d8
        .quad   0x03d9b2a70a5e38da, 0x04ff4c8e0952b915, 0x075e15c405616b5e, 0x07fd81570bc8cf8e
        .quad   0x08e560d4071d4374, 0x037c2a7707924db7, 0x0d290ab60aff28bc, 0x0900bd030032885e
        .quad   0x08c4a73e0ea4d518, 0x0295782c02d7dcd7, 0x00b6f1670f2fffe2, 0x0c5d566904308422
        .quad   0x07e88b9a0fcff0bf, 0x00fdc5c60aaf4408, 0x0ab8ca5d0f2dc546, 0x0031793c0c4da5aa
        .quad   0x066813040e0f877c, 0x08f642a400c5a683, 0x0f84b98602174163, 0x0857ce5503c057a4
        .quad   0x0486317b0f7f0cd2, 0x0064e76b0adfd228, 0x0d03e055050bc5b9, 0x0070e5160db865d5
        .quad   0x0ecac9e90dce9430, 0x06cac5a605f714b6, 0x0030eeff02540379, 0x0cd2e9ae0729717a
        .quad   0x0057b9790e50035a, 0x080c586e0597a5ff, 0x016fb5b80b700e6b, 0x024dea7b07505767
        .quad   0x0a82c8c507f74188, 0x03ac23090ef5627e, 0x03ce6f1203013f5a, 0x017510f0023c2d5a
        .quad   0x092d638e04e045c8, 0x096b6cd00934e173, 0x0b2a291a0f1f5258, 0x04b3380902d057d7
        .quad   0x0ce559b704122c0c, 0x0b2be61f08819186, 0x0e430cfc0ea84c1d, 0x0ffcb7920753327c
        .quad   0x0736ced600eb49c1, 0x0b4ce4810de897eb, 0x07f6b4cd08269f92, 0x0c191d7b040f967d
        .quad   0x02fb8606072ae047, 0x03381cc008a5ca30, 0x09371a650840e612, 0x0ae62bae0a8be4b8
        .quad   0x06c641a10a89dc96, 0x05406deb0680fd30, 0x00206ddb055c2765, 0x0d2d4fbb00d4fa70
        .quad   0x089a0bef05dfb2da, 0x0e93fe2c07cf043f, 0x03f1a50109f4bf01, 0x0d903a550b829471
        .quad   0x0cf0ef75055db6bf, 0x0360553c07d53104, 0x06642a5808e74191, 0x03331bfa00510e02
        .quad   0x09f95160043b4f65, 0x0656195f06a69f2c, 0x05a4ceb00f152156, 0x0b67d35601e12801
        .quad   0x0f2f3536042c26d5, 0x0052c7360bef0188, 0x0ffcfe160aeec573, 0x0d23682d087ac140
        .quad   0x0c16cf1205fda87c, 0x088047f80c0aaa8d, 0x08a8deb70fe982a7, 0x0e4740240f65fb11
        .quad   0x04ced71c02900c3d, 0x030d7ff50990cceb, 0x04523713090bbad4, 0x071e089b007422a8
        .quad   0x06fe01b503ba4532, 0x05fbb7ae03187cfb, 0x005263e70d0d79f5, 0x0be81e0a0b60cdc5
        .quad   0x078ae9310a38cdc0, 0x00053b7100f13906, 0x09e477520e3fecbf, 0x0de38a780e171296
        .quad   0x0c616c530750299a, 0x02073b740574a0e5, 0x0729cf9407d602d1, 0x002d27b70fcfcdd9
        .quad   0x0710b6150989e045, 0x08c839e30f29bb6c, 0x0e0b790909355559, 0x0e63d7190af54dc6
        .quad   0x064125f70ab21db4, 0x0370f68d07ce1f13, 0x0789da5b0037cc29, 0x02668b250a83f69d
        .quad   0x04c5e7d101d1d681, 0x0c0a4e220956d52e, 0x01b5b96d07cb2d57, 0x09a48d8d0f55990a
        .quad   0x0c4948d7090df465, 0x06789abf02700e80, 0x07f9422702c89a68, 0x05334a9d01126d5a
        .quad   0x0c874e4003f70a6d, 0x04031e8f0cc9aba5, 0x0f4a20940723dac1, 0x04714a080154d256
        .quad   0x0d7757740657ee3e, 0x0232beb2055d23cf, 0x0ec092d60cf6bed7, 0x0c474eff0e5ca5c2
        .quad   0x0ace594c0bad70c1, 0x0e86d7980972e46a, 0x0fcc737609ee4928, 0x05c9f8000b5247e8
        .quad   0x005b015b0136c04a, 0x022f8fb306fa62f3, 0x028b1da10946fd27, 0x093a4b4500962623
        .quad   0x0e9b3c760b0ffff3, 0x08ae559203a9ad9d, 0x0fb384ae010703e8, 0x0997947804b5f1b0
        .quad   0x006e716e0562f1f3, 0x092b17250fa21bfd, 0x0f7ff5400c97275e, 0x02a37f9906222fd4
        .quad   0x0331b0b405928467, 0x033af92607cbb5d1, 0x058bf66701a8008d, 0x067d45c60008383b
        .quad   0x0d334630086d0d8b, 0x0690abf30d6673c6, 0x02c4a98d0e55ef23, 0x0f8447190d669f3c
        .quad   0x04dbd9430c075a86, 0x05f5653c00d9d012, 0x0cb74e830ec09654, 0x0360f60b0bd9b497
        .quad   0x026375650a46fbe3, 0x02d4bf1504d19560, 0x0923dd380d78f56a, 0x0e2abb580b3c8a7b
        .quad   0x0abea28701156e2b, 0x0b8d92230508c70f, 0x03c27a4b0d59e2b8, 0x054b3772048e82da
        .quad   0x008c5d420459b2fb, 0x05cc40ad09075b23, 0x084ddea60de6f3ce, 0x013a1b09089cd785
        .quad   0x00ea516901b59b52, 0x060d4040034f03ac, 0x0212ab120bff7a45, 0x04eb8737062b20d9
        .quad   0x05c5312d019e2875, 0x076cb68f0366d6bc, 0x0b4fc6a60dbec510, 0x0336ab3c030f54e7
        .quad   0x06f01e5a04d08b86, 0x01856cbb033a6206, 0x0678c13502e51fef, 0x079f174900370d8b
        .quad   0x05715eef08028327, 0x00ea9e5f0c585118, 0x0989d2470fb722cf, 0x023d496207267245
        .quad   0x0ab33fed043fa7f5, 0x06b1b6de0d534651, 0x00be0bb50e4cd7e7, 0x0aadf42101c633c1
        .quad   0x01b060d90d46387c, 0x077e9c400ac5aad2, 0x0760f30c07f0e825, 0x0b9529a20cc350b1
        .quad   0x01a2432e072067dc, 0x0ed00cc70e160d35, 0x0008e78408a936f0, 0x00ff40d003800f6b
        .quad   0x09c2089e02fa59aa, 0x0c98dfab039f354d, 0x0704db39085eeb89, 0x0eafe2aa0900908a
        .quad   0x0df675bf0a3cb2d0, 0x0db197ff0223ef16, 0x0a77e76101120b2f, 0x04326ae20a761611
        .quad   0x0c124d4b035e1ab4, 0x0b1f11610a3ccc98, 0x0f8cac6f04cbb464, 0x08a96af909ffd801
        .quad   0x0771dda802e9b186, 0x0a97cef40928e1ef, 0x0d8fcf7b0fd3d91d, 0x0a0029c407a770c9
        .quad   0x0145824d01c71f7a, 0x0168a6340958c146, 0x0754025b0d837c6d, 0x0f0a0aaf0a1ece6d
        .quad   0x008db4a50ca1c4c4, 0x0d9e6d06041e8fb7, 0x080aff97057840c3, 0x0299840c02df93d9
        .quad   0x02f1e8e904d48693, 0x0a789adb08d047d7, 0x084c74830b81e831, 0x0b781f7902ab3f3d
        .quad   0x069e0e680be29485, 0x0c93d503061b3c6b, 0x0349ee970056543f, 0x0b79fb3c037b78b0
        .quad   0x077d74d50735cdf3, 0x0c7d993e0f2eeb10, 0x0aa4f98e057c0bf8, 0x0625f2c00f8ba6c2
        .quad   0x024589880bdad3f9, 0x0663c62309d08b4a, 0x0e80982800b0c6c7, 0x01866bc10fd42c48
        .quad   0x07c0c0c7089ae272, 0x0e06fba603577fe5, 0x0e31d3c40b97e8a3, 0x031b25810ad73b83
        .quad   0x0d7a37d3016a2d4a, 0x0a09fb6e0039bd94, 0x05c81dec01ea5ee1, 0x0506a35906c82bb9
        .quad   0x09bb50e001bd5046, 0x069d3515050375e1, 0x019893a40d055d2d, 0x0a22707a00790deb
        .quad   0x0f2f16df06af792a, 0x0e4496a0020e482e, 0x0146721c04a30d65, 0x0470259d0e2232e7
        .quad   0x01dd04170e18fe11, 0x00e5e69e0846adc4, 0x0088dff702130a57, 0x06d54c01015ee49d
        .quad   0x0a50cd92033f1941, 0x0d0f1d8c023dc4fe, 0x05aa464a0d1ca351, 0x0f34144808cd1d54
        .quad   0x09ec23560dfc1b84, 0x0c71cb580d4f9236, 0x08059a6c062cd2f9, 0x0b4afc1d0b4f0b8b
        .quad   0x0912ff8c0b0a713b, 0x05a3e28c05d47118, 0x0503565500836c05, 0x04f9b9af0c452ce2
        .quad   0x0c5934290384f445, 0x060751f40231d769, 0x0420c4e40f93d893, 0x0cf002e00740d7d1
        .quad   0x078a7b6b0ac75b0d, 0x01a7d5650cd970dd, 0x0db6bdb103119dbd, 0x01469cc10b680f48
        .quad   0x0d6374e705570809, 0x0a0fdc730a54a858, 0x0f05dff80c60ce31, 0x0f157b4007c0b5a6
        .quad   0x086fee4c00e110b3, 0x0a181a6c0a75dacf, 0x00f6a0870a6c23a3, 0x075109470622d83a
        .quad   0x0717d92e040385e3, 0x050198da02e0f78f, 0x07c3fa1a08681bd2, 0x0000f83e04fe375e
        .quad   0x040122160aa45c8b, 0x0516cb7c08187907, 0x0e5be20c00dff8b5, 0x0d8d285f04beae60
        .quad   0x0ae1d62404b3a2d5, 0x0dbe0d1e02c82958, 0x0d7c1d4c0a99b076, 0x057ecc660c268301
        .quad   0x0941f0ba008e7663, 0x01b6c6690b7aa13e, 0x0e38a4310612edc5, 0x06db8c770d052c83
        .quad   0x0e307e800cbc36fe, 0x02180d6408969028, 0x0c3ae7a003e8150c, 0x03ab227307e8d96f
        .quad   0x0c33d90b0f1535bd, 0x0fbd67580585b00f, 0x0d095ec805ed87e8, 0x0d487aec0e417c96
        .quad   0x0050a0cf09f0a162, 0x015f56c10a3318ef, 0x0f83840a09143a5c, 0x06aaf91909175039
        .quad   0x01e257b408b2d32f, 0x0c23f63c0341521c, 0x0ff856bd0f6cb7d7, 0x0301bafa00ce412b
        .quad   0x094f7ae80a541597, 0x0e3aabbc0bf48fda, 0x057c890700ec123e, 0x0e4e4ba80c2b632e
        .quad   0x01d3f7b10d41bc97, 0x06a24b070747425a, 0x0584d87b0675fe0a, 0x03405f5c0fcbf900
        .quad   0x036c4adc0c5247c8, 0x0224e93903264baa, 0x023fef830f1c0de6, 0x08bbc0fa02bfd91d
        .quad   0x092eac98085a9942, 0x096aa74c069b2593, 0x01f9613506d5d6ae, 0x0a7457a80a576fa1
        .quad   0x0065649e0ac05e78, 0x08e834550d80d60c, 0x03e5a4d807b510db, 0x0dbc2bf103783d35
        .quad   0x0a71d61d06f24399, 0x080b14b10e17caec, 0x03b546320cadbed2, 0x0bdf7b610c4ed630
        .quad   0x092eb24d0b4f03e5, 0x05784e030da73b44, 0x003300720549d9bb, 0x05cafce601935a33
        .quad   0x095d2b690dd0c38f, 0x0e5f108f074ac5a8, 0x0874bee5041ef22e, 0x0f5e810a01a56c33
        .quad   0x0c2a434f0e4c6a60, 0x032617f801715cd5, 0x05e11d8d027d5bff, 0x090182e00fe7d2da
        .quad   0x00614ff908e5850f, 0x0be57839012768ae, 0x0acd6ec307e74c1a, 0x041123950601826c
        .quad   0x0798d03508763a38, 0x0f109f9d0e03b6ce, 0x0988173c0776a669, 0x09944c7f040dbd0d
        .quad   0x0384baf701c508c8, 0x0b24fb300a69f1c6, 0x057783630fdbd96b, 0x0b0b33d60d637c28
        .quad   0x0b9750de006d9aab, 0x0338510e06033b65, 0x060957480d12f968, 0x09eca01f0812a98d
        .quad   0x05a79cd20eac456c, 0x06db5ce409cf8ba8, 0x07d67c94014bc657, 0x08f43ef7062b8802
        .quad   0x04d6c9f10affddbd, 0x0f440a7f0fb7d35c, 0x0ec883090e9ddfc6, 0x0e7a40fa0516c4f4
        .quad   0x0b392d470037cf6c, 0x01a3b8320b1b6dbd, 0x0a71beb500d3f1b7, 0x06eea1bc0ec35b7a
        .quad   0x017de9060e605248, 0x08fd9352069e185f, 0x01ce011c07facd84, 0x067c05040fe5984d
        .quad   0x0dfda5260b317df5, 0x0c981e160005ffde, 0x02cb660f09a57de3, 0x0aa787370c643972
        .quad   0x09dd80910bd29ff0, 0x01becade0d7ee892, 0x00386dd0012ecccf, 0x041c6cba084d9ad7
        .quad   0x005793de034364b8, 0x0654717101df12f9, 0x03e6bd15041dbbfe, 0x015e498200940187
        .quad   0x09ee4657030d439d, 0x0f9694730ac7483d, 0x0a09fdcf0813f6e5, 0x0820a7440783766c
        .quad   0x0db20c5d08d7be2d, 0x0eae87ea05e98b50, 0x0079135706ff2451, 0x020e60fc01e52a91
        .quad   0x0d75def40fd5a4ce, 0x0707a2ff05ca788f, 0x0107ecb40449205d, 0x0ca93df608242de7
        .quad   0x084e6f1604222028, 0x01d1ae110f7c2ed1, 0x0f83c02308a2a67c, 0x07d0880c07776375
        .quad   0x0f308a490e5214ac, 0x047d038b0822f98c, 0x09813cd30e8f2414, 0x0931945d018170d9
        .quad   0x08173dfa017ab6a3, 0x09ae9fa40a5d2892, 0x06a927eb037b15b2, 0x0c67c92b0306e0e5
        .quad   0x0b7afe650e2e3b73, 0x0e97b08f00d492a9, 0x0b273698059d7e31, 0x0db8302f05afe2d8
        .quad   0x01ab6b4e0723d09f, 0x09d426150d8db9ac, 0x00c2f7670652641a, 0x0d028f8f0426a497
        .quad   0x07a255590edcbe85, 0x08148b45072efa14, 0x0e2d067a0a4b57fa, 0x0e2c15200fe8ce62
        .quad   0x0266168003ff4741, 0x04bc6e870b1f1dbd, 0x019561f306660e9c, 0x0d984e510ad392d4
        .quad   0x079cabc10ae6b874, 0x08ef558a0c975e0c, 0x03a8d0650eb4b838, 0x0fb7217b0f7a17c8
        .quad   0x054b5db7080a95c0, 0x04eeda960aca2aa9, 0x0e53d07309e72347, 0x0b7bcdd90da33588
        .quad   0x0e6076840cebbfb9, 0x05fbc1b20c66e23c, 0x0205e6bc0b211233, 0x0df4bbce0562c8c9
        .quad   0x0158e8750b8c068d, 0x07db2a6809d9b7a9, 0x089b052607a6c692, 0x0dab503a0c967fcd
        .quad   0x00fb72760debe181, 0x0fab6dee01f732f5, 0x0f191c93046d572c, 0x0700eba9087cd62a
        .quad   0x0856286802c29370, 0x01287ad50eae81c2, 0x0b09fcff009094a4, 0x0616685c0fd783f0
        .quad   0x0d380f740665fe71, 0x0aff69cc017e3359, 0x06120d280e1cd3a4, 0x080a8e120bbd9161
        .quad   0x07cfacda01024d21, 0x01268f120c636862, 0x0b59373e0e4e636b, 0x0a2208330de5595a
        .quad   0x098a22c505c467fe, 0x0391685708d20a17, 0x0f3664e80d60b38c, 0x0654610f0c231119
        .quad   0x0c3eb10c0a9b8fc1, 0x04923e530adb8e87, 0x04e63a1507f7c75e, 0x054dd512069ae821
        .quad   0x075708250d3c1811, 0x011771e20f74137b, 0x059b3808018013f8, 0x080de37c056ec926
        .quad   0x0fbb23ae00cece06, 0x002c38b3009ac950, 0x0738511400bd3b89, 0x0c2e205a000e4239
        .quad   0x0ba77b5e0b515eec, 0x096f508a0100ec10, 0x037c34ea04704741, 0x03fc1ff4067d00f4
        .quad   0x0d942804053753ad, 0x0ae0d57806dda427, 0x0818bb26030eff34, 0x0ec47a1c03617e37
        .quad   0x0b55bcda06015aff, 0x0269eb4708e90571, 0x056f8dec0e6706cb, 0x065e118c0ffeb89e
        .quad   0x097c62820f69a30c, 0x022821610723d525, 0x0b24bd110d1bbbf0, 0x079380290001add7
        .quad   0x07a7bdf50ffe6b02, 0x00b510920daf2ed3, 0x0ada49900bbce61b, 0x0425ce29053de67a
        .quad   0x0e1984670b1c7489, 0x0f5c849e0228e06f, 0x0d2f071f04edcf38, 0x050070b00e1c99a6
        .quad   0x0a1aa34e01270bef, 0x02a7cb19019983a0, 0x0d66d98500696b1b, 0x06b8e60306d32d1c
        .quad   0x017cbd0409a25d4e, 0x0792ba410c7c9523, 0x04722658006bf393, 0x06eb49680d1d3553
        .quad   0x0def26410fa38136, 0x0db9535a0b57a374, 0x0b173237061c26c1, 0x02180e26027f46d2
        .quad   0x0ba2f9e20de3c9c4, 0x0928536500c814ec, 0x0989c4ac0295df15, 0x0207d5340e09dfdb
        .quad   0x08dc8e4e015f5623, 0x041bf43a0a985b74, 0x09e603980827d83a, 0x0cca8bf509431770
        .quad   0x0176007700ba7221, 0x083e44ea0f3b8445, 0x002ecd770b9d383a, 0x0a1781e90fdbd58b
        .quad   0x0d88a25b0bde4e50, 0x058d423b0209748b, 0x07abe3940c4d127e, 0x02475c440a29f75a
        .quad   0x0453a469036020ff, 0x0b10d6a20a340fcf, 0x03047c46049ce09a, 0x0fc783d80d208f8a
        .quad   0x0a0ca91205164b10, 0x05c6809c010e6b47, 0x06f48c8d0b4ac003, 0x04627900066256b8
        .quad   0x014c9b9c0f5cf2ad, 0x0f0c882a01b05a09, 0x0ef000b900bdf59b, 0x056c6ed6059a9c19
        .quad   0x074982b10ec9bf83, 0x0283c1be05a24065, 0x050526c108acebed, 0x010a081d0d85d10a
        .quad   0x0275b8d20440a3f0, 0x003bb48f0a7b65ba, 0x0fd8fc3000b99dac, 0x02fc1f9302117a50
        .quad   0x0e67263a04765873, 0x0172f2b80c35e11d, 0x0e61075e0f860a91, 0x0ecf8ce806e639b4
        .quad   0x0111fbec0aa41134, 0x007f831307352a84, 0x04ed7eee040e182c, 0x0f8834820ac563ea
        .quad   0x095230e0086eb954, 0x0915fa100e1d204a, 0x01a04a4d0d9ba175, 0x07f954a40a85df12
        .quad   0x0c1e2cc809cfad33, 0x0221ea570290f3e4, 0x0d8cf7bc09ef4e50, 0x0a87d7f40916ab92
        .quad   0x0635434a06458975, 0x081bc18c01bd244a, 0x01993d780b7d6d57, 0x0b2d4cd40b57c849
        .quad   0x01a25743094f6c1f, 0x0b44621506e58cd7, 0x0ead58130248f929, 0x0c1be701008e060e
        .quad   0x0215a512012406d6, 0x0a3da2cf01e589e2, 0x06d308a70d3b7386, 0x011f9662008d4fb8
        .quad   0x07a9519f08a95c8e, 0x0f9fb41b01759e99, 0x0e5a93770f616433, 0x0546cff00fe3d4b8
        .quad   0x078ca0b206b07310, 0x0d9772240ebb09bb, 0x0eaebe5a092a1bd2, 0x07fbcf170863cabe
        .quad   0x01b4bd340d104397, 0x0253f4f7011ae70f, 0x023f71980d12aae0, 0x03949ddb0d6332f1
        .quad   0x080e07850894c821, 0x02cf3d47048f0f89, 0x029eca7f00ed2903, 0x082becd700f85bae
        .quad   0x0e984bb501102bfb, 0x02ee1eee0ef02b65, 0x0430a4d20db4e22d, 0x0716608e08039b41
        .quad   0x06c221030b86fe4f, 0x03fd86520a0330b5, 0x0f5e64120000e6f2, 0x079a38650bc8754f
        .quad   0x0561bac506c88fd4, 0x0968ee420df2d70f, 0x0a412af70d22a7f6, 0x019847d20942d721
        .quad   0x053a0fc30555e8c4, 0x077a6f7e0f3f7291, 0x0b9c4e16002da453, 0x0f39725001db6558
        .quad   0x023deff900e378fe, 0x0ffdf2b80c72e3f9, 0x0432d2cf041e759d, 0x0544140a00064ada
        .quad   0x0ef4d6fd025f19bc, 0x001979920eddfaa4, 0x0c681ce3089b29fa, 0x0ce5e7e80acd9d37
        .quad   0x02c77efc07e276b9, 0x0f4a73cf0549a9bb, 0x0e80655c071b2781, 0x04e9a12a082190a3
        .quad   0x0230fcc407873f46, 0x01e3c62309a8a31b, 0x0e993f2806d32edc, 0x0d4f4e8a0e473c8b
        .quad   0x07599a7a0ba21993, 0x07d84f430b4ff370, 0x0b58fe1e060395ed, 0x02d544e405846238
        .quad   0x0c2e64d302d671b2, 0x04f266c0032c928f, 0x09958e8005690f56, 0x0e7a379d0c2733ff
        .quad   0x043c1c9a02d5ef96, 0x0f4e2b4704150023, 0x06d05d4e0cc3731f, 0x09b7fabf01d60751
        .quad   0x047d5b4c02333eb5, 0x031eb45601f56ea8, 0x05d93cde02b84224, 0x0dece1480f9fb89d
        .quad   0x03cdaf2f06ccd8cf, 0x0195acd5052ff78e, 0x080b57730e2113a5, 0x02fd9d470ef75f61
        .quad   0x0a6607640c696bfb, 0x068a36250617a300, 0x00c9e9ec04971fa3, 0x0ce043520d6a4379
        .quad   0x079611af0c7d84d6, 0x07e37ed408d770ef, 0x01d83de30dbb512c, 0x0f3fc7970e5f0f39
        .quad   0x07b5d75905360f88, 0x0671af3104b94991, 0x0aa4933c0bde1b54, 0x0638dfb502eb8116
        .quad   0x08d3e8ac03bd219c, 0x082cdd2f05244260, 0x0ea726a705ae4218, 0x0ea2743006424a77
        .quad   0x0b548c9c004c0fe1, 0x08be67ff0741d1da, 0x0a363ed30300013a, 0x0abb21a3051d1818
        .quad   0x0ef6a79c0740a941, 0x005fb9e80e727db4, 0x00689f520b876010, 0x0980c0040d57c89b
        .quad   0x05083aa909fd35ce, 0x042d5adf0097308d, 0x0dc7e8630b907ddb, 0x0790457c0fa32e49
        .quad   0x0653b3b50684a6c0, 0x0b02a85c06bdfb94, 0x0923025d0cd9c171, 0x03c0ab770e4e17cb
        .quad   0x09a8a7b10b92364c, 0x0f1abd97029636e4, 0x02cbb0c10097b325, 0x092e1c3f0455bf06
        .quad   0x0ebecc5d0dba1157, 0x0a4ccd0509471e99, 0x0112b67809ca9966, 0x07fc05450b6d7e23
        .quad   0x0d8125470abb8f08, 0x00d35cb404e4e761, 0x0e163b5a0ddb32d0, 0x02d6b77408ed78bc
        .quad   0x089eabad0d0ee4e3, 0x041df0a60df63b9e, 0x0166609e0ff29ebd, 0x049045de03a396a0
        .quad   0x00c436dd0281b123, 0x0cad8d690b5bc7c7, 0x0f0cfece0e0f1c11, 0x0449240f0e1c8664
        .quad   0x099c87f0053a8515, 0x06113650058ac798, 0x0e89daba00f1e8d1, 0x05d98cb50d31935e
        .quad   0x06ae4291077e61b0, 0x0de1d55f098c73b9, 0x05169c1508ff21fe, 0x06b102050e61062b
        .quad   0x0636d3ff0debdf0e, 0x0b5a633609384b6d, 0x08a582150833abfc, 0x025f2f510e04847a
        .quad   0x02d6a419083e9044, 0x029c6b9007da31bd, 0x0a3d8808071ce0cc, 0x02d9d1a303b00f25
        .quad   0x0cff877b025aebd3, 0x09407d980bccb2dd, 0x057553e6057b6d35, 0x0937d98f0229cfa7
        .quad   0x00be850102718080, 0x05716df10c22c98e, 0x01406ed00ff83019, 0x049c7e37095fd86b
        .quad   0x03f4577502e5ad62, 0x0a50c7520c0dfcb8, 0x08390bc30c5bcde9, 0x04735b810f5bd00f
        .quad   0x0400a266066c8f4c, 0x0dd98c7c0c9d5521, 0x09b6cc730bb35762, 0x0ec5eeb201061cb1
        .quad   0x0302a9b50b5b0dcf, 0x03e4d1a90e683384, 0x019618330ff054e8, 0x047f489e04a1d248
        .quad   0x0b35cc8301f6225b, 0x007c58960a12d7f2, 0x038ae46603df4a5b, 0x06c7c4bb0d01c885
        .quad   0x029c6cc90b5abbbb, 0x0d88d15b02b51701, 0x0fa8a0a2068ecbf0, 0x06ae551f03143de0
        .quad   0x0fb7bfa705d0614e, 0x090ae76c091ff866, 0x0c67345a0db12ba0, 0x00d29924023f64dc
        .quad   0x0f8f3f4c0fd6e572, 0x0da06fe60e0438c5, 0x0dfbcad4048d54d6, 0x00e563810b5ced2c
        .quad   0x00aac2770955cbe0, 0x0d8041b50a8f741b, 0x060868c6088d0878, 0x043aa555085a1967
        .quad   0x04c3036406d5d053, 0x0077d44101458910, 0x05403a53067c7321, 0x0134aeb70bd9bd8c
        .quad   0x083d836e00d2d15f, 0x038c837e0c329fcb, 0x01db766a034e178a, 0x03e96be40b8c3064
        .quad   0x0d8a5c5c0509a8fa, 0x06dfe54001ec7db9, 0x085d6bff06d4aff1, 0x0df352f10bb10d22
        .quad   0x03a07c4c0cbe1790, 0x0bac66d00d22e6aa, 0x04de64950650814b, 0x07c674b5091486f5
        .quad   0x0d63911f07a149ab, 0x020398350e84e943, 0x0249f009011c5c6d, 0x05af0cd7080b2513
        .quad   0x0af3bd97008fd15d, 0x000c2d9b0f610651, 0x07c8aa420c3681aa, 0x0b85e9c005914483
        .quad   0x04a176ae01bf705b, 0x081b70910f74318a, 0x072677a90f920424, 0x056dbee2022f9efc
        .quad   0x0973d78d0f3b2ed1, 0x0ea451930bf79326, 0x0d0f58d500e6e656, 0x0425bec9056d2dd5
        .quad   0x0d8609f50320b136, 0x0b8aacec07b0c733, 0x0a5f49880cb2cf35, 0x03494470016fdca1
        .quad   0x0fffffff0fff6756, 0x0fffffff0fffffff, 0x0fffffff0fffffff, 0x0fffffff0fffffff
        .quad   0x0fffffff0ffffffe, 0x0fffffff0fffffff, 0x0fffffff0fffffff, 0x0fffffff0fffffff

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif
