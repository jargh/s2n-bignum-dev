// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Double scalar multiplication for P-521, variable time, scalar * point +
// bscalar * G for the standard generator G
// Inputs scalar[9], point[27], bscalar[9]; output res[27]
//
// extern void p521_jscalarmuldouble_VARIABLE_TIME_alt
//   (uint64_t res[static 27],
//    const uint64_t scalar[static 9],
//    const uint64_t point[static 27],
//    const uint64_t bscalar[static 9]);
//
// Input and output points are assumed to be in Jacobian form, as for
// p521_jscalarmul_alt: each point argument is a triple (x,y,z) representing
// the affine point (x/z^2,y/z^3) when z is nonzero or the point at infinity
// (group identity) if z = 0. The coordinates of the input point are
// assumed to be fully reduced modulo p_521.
//
// Given scalar = n, point = P and bscalar = m, with P assumed to be on the
// NIST elliptic curve P-521, returns a representation of n * P + m * G,
// where G is the standard generator. The scalars can be any 576-bit numbers
// (they are reduced modulo n_521 first). If the result is the point at
// infinity, the output is guaranteed to represent it, i.e. to have its z
// coordinate zero.
//
// This function is NOT constant-time: its run time and its memory access
// pattern depend on all the inputs. It is intended for public data only,
// as in ECDSA signature verification.
//
// Standard ARM ABI: X0 = res, X1 = scalar, X2 = point, X3 = bscalar
// ----------------------------------------------------------------------------

// The two products are computed separately and then added. n * P is
// computed by the local subroutine "kpvt" from a signed-digit recoding of
// k = n mod n_521 made by the local subroutine "recode", and m * G by the
// local subroutine "base", a local copy of p521_jscalarmulbase_alt (a
// constant-time comb with a precomputed table, of which this file's table
// is a copy).
// Both use the same kind of field multiplication, which does part of the
// work in the integer unit and part in the SIMD unit, in radix 2^58. The
// final addition is done by a local copy of p521_jadd_alt, which is
// correct unless one of the inputs is the point at infinity or they
// represent the same or opposite points; those cases are detected first,
// with local copies of bignum_mul_p521_alt and bignum_sqr_p521_alt. If
// the points are the same, the result is 2 * P1, computed by kpvt with
// the recoding of 2.

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p521_jscalarmuldouble_VARIABLE_TIME_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p521_jscalarmuldouble_VARIABLE_TIME_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p521_jscalarmuldouble_VARIABLE_TIME_alt)

        .text
        .balign 4

// Variables kept in callee-saved registers across the local subroutine
// calls

#define res x19
#define point x20
#define bscalar x21

// Stack frame: the recoding of k and the workspace of the recoder
// (at the bottom: the stack pointer is moved above them while the comb
// runs), the two products P1 = n * P and P2 = m * G, the reduced scalar
// k and temporaries for the comparison of P1 and P2

#define PROG 0
#define WORK 2200
#define P1 2992
#define P2 3208
#define KK 3424
#define ZZ1 3496
#define ZZ2 3568
#define TA 3640
#define TB 3712

#define Y1 3064
#define Z1 3136
#define Y2 3280
#define Z2 3352

#define LOWSPACE 2992
#define NSPACE 3792

S2N_BN_SYMBOL(p521_jscalarmuldouble_VARIABLE_TIME_alt):
        CFI_START
        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x30)
        CFI_DEC_SP(NSPACE)

// Preserve the input arguments other than the scalar

        mov     res, x0
        mov     point, x2
        mov     bscalar, x3

// Reduce the scalar modulo n_521 (X1 still points at it)

        add     x0, sp, #KK
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mod_n521_9)

// If k = 0 or the point is the point at infinity (z = 0), P1 is the
// point at infinity, represented by z1 = 0

        add     x9, sp, #KK
        ldp     x0, x1, [x9]
        ldp     x2, x3, [x9, #16]
        orr     x0, x0, x1
        orr     x2, x2, x3
        ldp     x4, x5, [x9, #32]
        ldp     x6, x7, [x9, #48]
        orr     x4, x4, x5
        orr     x6, x6, x7
        ldr     x8, [x9, #64]
        orr     x0, x0, x2
        orr     x4, x4, x6
        orr     x0, x0, x8
        orr     x0, x0, x4
        cbz     x0, Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p1inf

        ldp     x0, x1, [point, #144]
        ldp     x2, x3, [point, #160]
        orr     x0, x0, x1
        orr     x2, x2, x3
        ldp     x4, x5, [point, #176]
        ldp     x6, x7, [point, #192]
        orr     x4, x4, x5
        orr     x6, x6, x7
        ldr     x8, [point, #208]
        orr     x0, x0, x2
        orr     x4, x4, x6
        orr     x0, x0, x8
        orr     x0, x0, x4
        cbz     x0, Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p1inf

// Otherwise recode k and compute P1 = k * point

        add     x0, sp, #PROG
        add     x1, sp, #KK
        add     x2, sp, #WORK
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode)
        add     x0, sp, #P1
        add     x1, sp, #PROG
        mov     x2, point
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kpvt)
        b       Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p2

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p1inf:
        add     x9, sp, #Z1
        stp     xzr, xzr, [x9]
        stp     xzr, xzr, [x9, #16]
        stp     xzr, xzr, [x9, #32]
        stp     xzr, xzr, [x9, #48]
        str     xzr, [x9, #64]

// P2 := m * G (with the stack pointer moved above PROG and WORK, which
// are not needed again until the recoding of 2 below)

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p2:
        add     x0, sp, #P2
        mov     x1, bscalar
        CFI_INC_SP(LOWSPACE)
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_base)
        CFI_DEC_SP(LOWSPACE)

// If z1 = 0 the result is P2, and if z2 = 0 it is P1

        add     x9, sp, #Z1
        ldp     x0, x1, [x9]
        ldp     x2, x3, [x9, #16]
        orr     x0, x0, x1
        orr     x2, x2, x3
        ldp     x4, x5, [x9, #32]
        ldp     x6, x7, [x9, #48]
        orr     x4, x4, x5
        orr     x6, x6, x7
        ldr     x8, [x9, #64]
        orr     x0, x0, x2
        orr     x4, x4, x6
        orr     x0, x0, x8
        orr     x0, x0, x4
        cbz     x0, Lp521_jscalarmuldouble_VARIABLE_TIME_alt_copy2

        add     x9, sp, #Z2
        ldp     x0, x1, [x9]
        ldp     x2, x3, [x9, #16]
        orr     x0, x0, x1
        orr     x2, x2, x3
        ldp     x4, x5, [x9, #32]
        ldp     x6, x7, [x9, #48]
        orr     x4, x4, x5
        orr     x6, x6, x7
        ldr     x8, [x9, #64]
        orr     x0, x0, x2
        orr     x4, x4, x6
        orr     x0, x0, x8
        orr     x0, x0, x4
        cbz     x0, Lp521_jscalarmuldouble_VARIABLE_TIME_alt_copy1

// Otherwise compare x1 * z2^2 with x2 * z1^2: if they differ, P1 and
// P2 are not the same or opposite points and p521_jadd_alt gives the
// sum

        add     x0, sp, #ZZ1
        add     x1, sp, #Z1
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_sqr_p521)
        add     x0, sp, #ZZ2
        add     x1, sp, #Z2
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_sqr_p521)
        add     x0, sp, #TA
        add     x1, sp, #P1
        add     x2, sp, #ZZ2
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul_p521)
        add     x0, sp, #TB
        add     x1, sp, #P2
        add     x2, sp, #ZZ1
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul_p521)

        add     x9, sp, #TA
        add     x10, sp, #TB
        ldp     x0, x1, [x9]
        ldp     x2, x3, [x10]
        eor     x0, x0, x2
        eor     x1, x1, x3
        orr     x4, x0, x1
        ldp     x0, x1, [x9, #16]
        ldp     x2, x3, [x10, #16]
        eor     x0, x0, x2
        eor     x1, x1, x3
        orr     x0, x0, x1
        orr     x4, x4, x0
        ldp     x0, x1, [x9, #32]
        ldp     x2, x3, [x10, #32]
        eor     x0, x0, x2
        eor     x1, x1, x3
        orr     x0, x0, x1
        orr     x4, x4, x0
        ldp     x0, x1, [x9, #48]
        ldp     x2, x3, [x10, #48]
        eor     x0, x0, x2
        eor     x1, x1, x3
        orr     x0, x0, x1
        orr     x4, x4, x0
        ldr     x0, [x9, #64]
        ldr     x2, [x10, #64]
        eor     x0, x0, x2
        orr     x4, x4, x0
        cbnz    x4, Lp521_jscalarmuldouble_VARIABLE_TIME_alt_add

// Now P1 = +/- P2. Compare y1 * z2^3 with y2 * z1^3: if they differ,
// P1 = -P2 and the result is the point at infinity

        add     x0, sp, #ZZ1
        add     x1, sp, #ZZ1
        add     x2, sp, #Z1
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul_p521)
        add     x0, sp, #ZZ2
        add     x1, sp, #ZZ2
        add     x2, sp, #Z2
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul_p521)
        add     x0, sp, #TA
        add     x1, sp, #Y1
        add     x2, sp, #ZZ2
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul_p521)
        add     x0, sp, #TB
        add     x1, sp, #Y2
        add     x2, sp, #ZZ1
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul_p521)

        add     x9, sp, #TA
        add     x10, sp, #TB
        ldp     x0, x1, [x9]
        ldp     x2, x3, [x10]
        eor     x0, x0, x2
        eor     x1, x1, x3
        orr     x4, x0, x1
        ldp     x0, x1, [x9, #16]
        ldp     x2, x3, [x10, #16]
        eor     x0, x0, x2
        eor     x1, x1, x3
        orr     x0, x0, x1
        orr     x4, x4, x0
        ldp     x0, x1, [x9, #32]
        ldp     x2, x3, [x10, #32]
        eor     x0, x0, x2
        eor     x1, x1, x3
        orr     x0, x0, x1
        orr     x4, x4, x0
        ldp     x0, x1, [x9, #48]
        ldp     x2, x3, [x10, #48]
        eor     x0, x0, x2
        eor     x1, x1, x3
        orr     x0, x0, x1
        orr     x4, x4, x0
        ldr     x0, [x9, #64]
        ldr     x2, [x10, #64]
        eor     x0, x0, x2
        orr     x4, x4, x0
        cbnz    x4, Lp521_jscalarmuldouble_VARIABLE_TIME_alt_inf

// P1 = P2: the result is 2 * P1, computed by kpvt from the recoding
// of 2

        add     x9, sp, #KK
        mov     x0, #2
        stp     x0, xzr, [x9]
        stp     xzr, xzr, [x9, #16]
        stp     xzr, xzr, [x9, #32]
        stp     xzr, xzr, [x9, #48]
        str     xzr, [x9, #64]
        add     x0, sp, #PROG
        add     x1, sp, #KK
        add     x2, sp, #WORK
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode)
        mov     x0, res
        add     x1, sp, #PROG
        add     x2, sp, #P1
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kpvt)
        b       Lp521_jscalarmuldouble_VARIABLE_TIME_alt_end

// The point at infinity (all zeros)

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_inf:
        stp     xzr, xzr, [res]
        stp     xzr, xzr, [res, #16]
        stp     xzr, xzr, [res, #32]
        stp     xzr, xzr, [res, #48]
        stp     xzr, xzr, [res, #64]
        stp     xzr, xzr, [res, #80]
        stp     xzr, xzr, [res, #96]
        stp     xzr, xzr, [res, #112]
        stp     xzr, xzr, [res, #128]
        stp     xzr, xzr, [res, #144]
        stp     xzr, xzr, [res, #160]
        stp     xzr, xzr, [res, #176]
        stp     xzr, xzr, [res, #192]
        str     xzr, [res, #208]
        b       Lp521_jscalarmuldouble_VARIABLE_TIME_alt_end

// The generic case P1 + P2

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_add:
        mov     x0, res
        add     x1, sp, #P1
        add     x2, sp, #P2
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_jadd)
        b       Lp521_jscalarmuldouble_VARIABLE_TIME_alt_end

// Copy P1 or P2 to the output

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_copy1:
        add     x1, sp, #P1
        b       Lp521_jscalarmuldouble_VARIABLE_TIME_alt_copy
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_copy2:
        add     x1, sp, #P2
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_copy:
        ldp     x2, x3, [x1]
        stp     x2, x3, [res]
        ldp     x2, x3, [x1, #16]
        stp     x2, x3, [res, #16]
        ldp     x2, x3, [x1, #32]
        stp     x2, x3, [res, #32]
        ldp     x2, x3, [x1, #48]
        stp     x2, x3, [res, #48]
        ldp     x2, x3, [x1, #64]
        stp     x2, x3, [res, #64]
        ldp     x2, x3, [x1, #80]
        stp     x2, x3, [res, #80]
        ldp     x2, x3, [x1, #96]
        stp     x2, x3, [res, #96]
        ldp     x2, x3, [x1, #112]
        stp     x2, x3, [res, #112]
        ldp     x2, x3, [x1, #128]
        stp     x2, x3, [res, #128]
        ldp     x2, x3, [x1, #144]
        stp     x2, x3, [res, #144]
        ldp     x2, x3, [x1, #160]
        stp     x2, x3, [res, #160]
        ldp     x2, x3, [x1, #176]
        stp     x2, x3, [res, #176]
        ldp     x2, x3, [x1, #192]
        stp     x2, x3, [res, #192]
        ldr     x2, [x1, #208]
        str     x2, [res, #208]

// Restore stack and registers and return

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_end:
        CFI_INC_SP(NSPACE)
        CFI_POP2(x21,x30)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(p521_jscalarmuldouble_VARIABLE_TIME_alt)

// ----------------------------------------------------------------------------
// Local subroutine: recoding of a scalar 0 < k < n_521 for kpvt. X0 points
// at the output (5 + 3 * 87 words at most), X1 at k (9 words) and X2 at a
// workspace of 784 bytes. Let k' = min(k, n_521 - k), so k' < 2^520, and
// flip = (k' != k). The width-6 NAF of k' is k' = sum_j d_j * 2^p_j
// (j = 0, ..., m - 1) with p_0 < ... < p_(m-1), each d_j odd, |d_j| <= 31
// and p_(j+1) >= p_j + 6, made from the bottom (the pairs (p_j, d_j)
// are written to the workspace). The output is then made from the top:
// words 0 and 1 are the table offsets for d_(m-1), word 2 is m - 1,
// word 3 is p_0 and word 4 the final negation flag, followed by one
// record of 3 words for each j = m - 2, ..., 0: p_(j+1) - p_j - 1 and
// the table offsets for d_j. The offsets of a digit d are 320 * i for
// x and 320 * i + 80 or 320 * i + 160 for y, where i = (|d| - 1) / 2,
// the choice of y offset depending on the sign of d, the parity of i
// and a running sign s, which changes with each doubling and each
// addition by kpvt; the negation flag is the final s, changed if flip.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode)

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode:
        CFI_START

// Load k and set flip = (k >= (n_521 + 1) / 2) in X1

        ldp     x3, x4, [x1]
        ldp     x5, x6, [x1, #16]
        ldp     x7, x8, [x1, #32]
        ldp     x9, x10, [x1, #48]
        ldr     x11, [x1, #64]
        movz    x12, #0x3205
        movk    x12, #0x489c, lsl #16
        movk    x12, #0xdb8f, lsl #32
        movk    x12, #0x5db7, lsl #48
        cmp     x3, x12
        movz    x12, #0x23d7
        movk    x12, #0x44ce, lsl #16
        movk    x12, #0xe4dc, lsl #32
        movk    x12, #0x1dda, lsl #48
        sbcs    xzr, x4, x12
        movz    x12, #0xd2e8
        movk    x12, #0x7b84, lsl #16
        movk    x12, #0xa4, lsl #32
        movk    x12, #0xbfe6, lsl #48
        sbcs    xzr, x5, x12
        movz    x12, #0xcb35
        movk    x12, #0xdf97, lsl #16
        movk    x12, #0x43c1, lsl #32
        movk    x12, #0x28c3, lsl #48
        sbcs    xzr, x6, x12
        mov     x12, #-3
        sbcs    xzr, x7, x12
        mov     x12, #-1
        sbcs    xzr, x8, x12
        mov     x12, #-1
        sbcs    xzr, x9, x12
        mov     x12, #-1
        sbcs    xzr, x10, x12
        mov     x12, #0xff
        sbcs    xzr, x11, x12
        cset    x1, hs
        b.lo    Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode_store

// If flip, replace k by n_521 - k

        movz    x12, #0x6409
        movk    x12, #0x9138, lsl #16
        movk    x12, #0xb71e, lsl #32
        movk    x12, #0xbb6f, lsl #48
        subs    x3, x12, x3
        movz    x12, #0x47ae
        movk    x12, #0x899c, lsl #16
        movk    x12, #0xc9b8, lsl #32
        movk    x12, #0x3bb5, lsl #48
        sbcs    x4, x12, x4
        movz    x12, #0xa5d0
        movk    x12, #0xf709, lsl #16
        movk    x12, #0x148, lsl #32
        movk    x12, #0x7fcc, lsl #48
        sbcs    x5, x12, x5
        movz    x12, #0x966b
        movk    x12, #0xbf2f, lsl #16
        movk    x12, #0x8783, lsl #32
        movk    x12, #0x5186, lsl #48
        sbcs    x6, x12, x6
        mov     x12, #-6
        sbcs    x7, x12, x7
        mov     x12, #-1
        sbcs    x8, x12, x8
        mov     x12, #-1
        sbcs    x9, x12, x9
        mov     x12, #-1
        sbcs    x10, x12, x10
        mov     x12, #0x1ff
        sbc     x11, x12, x11

// Store k' in the workspace, followed by a zero word

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode_store:
        stp     x3, x4, [x2]
        stp     x5, x6, [x2, #16]
        stp     x7, x8, [x2, #32]
        stp     x9, x10, [x2, #48]
        stp     x11, xzr, [x2, #64]

// NAF digits from the bottom: X3 = current bit position, X4 = carry as a
// mask (0 or -1), X5 = pointer to the next (position, digit) pair
// (32-bit words) in the workspace

        mov     x3, xzr
        mov     x4, xzr
        add     x5, x2, #80
        mov     x16, #64

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode_skip:

// Skip the bits equal to the carry, using X10 = 64 bits of k' from X3
// on (zero beyond the top): X9 = number of bits skipped (64 if all),
// the number of trailing zeros of w = X10 XOR carry, computed as
// 64 - clz(~w & (w - 1)), which is also right for w = 0

        lsr     x6, x3, #6
        and     x7, x3, #63
        add     x8, x2, x6, lsl #3
        ldp     x9, x10, [x8]
        lsr     x9, x9, x7
        lsl     x10, x10, #1
        mvn     x7, x7
        lsl     x10, x10, x7
        orr     x10, x9, x10
        eor     x9, x10, x4
        sub     x6, x9, #1
        bic     x6, x6, x9
        clz     x6, x6
        sub     x9, x16, x6
        add     x3, x3, x9
        cmp     x3, #521
        b.hs    Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode_top
        cmp     x9, #58
        b.hi    Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode_far
        lsr     x10, x10, x9

// A digit at position X3, where X10 holds at least the next 6 bits:
// those bits plus the carry give an odd w in [1, 63], and the digit is
// w - 64 if w >= 32 (then the carry is 1)

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode_digit:
        and     x9, x10, #63
        sub     x9, x9, x4
        sbfx    x4, x9, #5, #1
        add     x9, x9, x4, lsl #6
        stp     w3, w9, [x5], #8
        add     x3, x3, #6
        cmp     x3, #521
        b.lo    Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode_skip
        b       Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode_top

// If the 64 bits were all equal to the carry, carry on skipping;
// otherwise reload the bits from the new position

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode_far:
        cmp     x9, #64
        b.eq    Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode_skip
        lsr     x6, x3, #6
        and     x7, x3, #63
        add     x8, x2, x6, lsl #3
        ldp     x9, x10, [x8]
        lsr     x9, x9, x7
        lsl     x10, x10, #1
        mvn     x7, x7
        lsl     x10, x10, x7
        orr     x10, x9, x10
        b       Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode_digit

// A final carry gives a digit 1 at position 521 (this does not happen
// for k' < 2^520, but costs nothing)

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode_top:
        cbz     x4, Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode_build
        mov     x3, #521
        mov     x9, #1
        stp     w3, w9, [x5], #8

// Make the output from the top digit down. X6 = position, X7 = digit,
// X8 = running sign as a mask (0 or -1), X11 = output pointer,
// X12 = start of the pairs, X13 = number of records, X16 = 80

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode_build:
        mov     x16, #80
        ldp     w6, w7, [x5, #-8]!
        sxtw    x7, w7
        mov     x8, xzr
        cmp     x7, xzr
        cneg    x9, x7, mi
        lsr     x9, x9, #1
        asr     x10, x7, #63
        eor     x10, x10, x8
        sbfx    x14, x9, #0, #1
        eor     x10, x10, x14
        and     x10, x10, x16
        add     x9, x9, x9, lsl #2
        lsl     x9, x9, #6
        add     x10, x10, x9
        add     x10, x10, #80
        stp     x9, x10, [x0]
        add     x11, x0, #40
        add     x12, x2, #80
        mov     x13, xzr

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode_rec:
        cmp     x5, x12
        b.eq    Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode_done
        mov     x15, x6
        ldp     w6, w7, [x5, #-8]!
        sxtw    x7, w7
        sub     x15, x15, x6
        sbfx    x14, x15, #0, #1
        eor     x8, x8, x14
        sub     x15, x15, #1
        cmp     x7, xzr
        cneg    x9, x7, mi
        lsr     x9, x9, #1
        asr     x10, x7, #63
        eor     x10, x10, x8
        sbfx    x14, x9, #0, #1
        eor     x10, x10, x14
        and     x10, x10, x16
        add     x9, x9, x9, lsl #2
        lsl     x9, x9, #6
        add     x10, x10, x9
        add     x10, x10, #80
        stp     x15, x9, [x11]
        str     x10, [x11, #16]
        add     x11, x11, #24
        mvn     x8, x8
        add     x13, x13, #1
        b       Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode_rec

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode_done:
        sbfx    x14, x6, #0, #1
        eor     x8, x8, x14
        and     x8, x8, #1
        eor     x8, x8, x1
        stp     x13, x6, [x0, #16]
        str     x8, [x0, #32]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode)

// ----------------------------------------------------------------------------
// Local copy of bignum_mod_n521_9, identical except for the labels
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mod_n521_9)

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mod_n521_9:
        CFI_START
        ldr     x14, [x1, #64]
        lsr     x15, x14, #9
        add     x15, x15, #1
        mov     x2, #39927
        movk    x2, #28359, lsl #16
        movk    x2, #18657, lsl #32
        movk    x2, #17552, lsl #48
        mul     x6, x2, x15
        mov     x3, #47185
        movk    x3, #30307, lsl #16
        movk    x3, #13895, lsl #32
        movk    x3, #50250, lsl #48
        mul     x7, x3, x15
        mov     x4, #23087
        movk    x4, #2294, lsl #16
        movk    x4, #65207, lsl #32
        movk    x4, #32819, lsl #48
        mul     x8, x4, x15
        mov     x5, #27028
        movk    x5, #16592, lsl #16
        movk    x5, #30844, lsl #32
        movk    x5, #44665, lsl #48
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
        csetm   x15, lo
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
        stp     x6, x7, [x0]
        stp     x8, x9, [x0, #16]
        stp     x10, x11, [x0, #32]
        stp     x12, x13, [x0, #48]
        str     x14, [x0, #64]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mod_n521_9)

// ----------------------------------------------------------------------------
// Local subroutine kpvt: X0 = output, X1 = recoding of k made by "recode",
// X2 = input point (fully reduced, z nonzero); computes k * point. The
// leaf routines do the field multiplications (radix 2^58); the Z flag
// selects their tails, and is set by tst xzr, xzr and cleared by
// cmp sp, #1 (SP is a multiple of 2048 there, so it is not 1). The
// top limb of the input R-forms takes only bits 464-520, so they are
// carried for any input (and exact for reduced coordinates).
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr:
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
        b.ne    Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_n1_1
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
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_n1_1:
        eor     x2, x2, #1024
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_ss)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_ss:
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
        b.ne    Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_n1_2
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
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_n1_2:
        eor     x2, x2, #1024
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_ss)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_lin_uv)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_lin_uv:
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

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_lin_uv)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_linA)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_linA:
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

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_linA)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_linB)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_linB:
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

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_linB)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_vlin_sub)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_vlin_sub:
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

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_vlin_sub)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_vlin_add)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_vlin_add:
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

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_vlin_add)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_vlin_uv0)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_vlin_uv0:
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

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_vlin_uv0)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_vlin_24)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_vlin_24:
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

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_vlin_24)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_vlin_neg)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_vlin_neg:
        CFI_START
        shl     v5.2d, v31.2d, #4
        shl     v6.2d, v30.2d, #4
        ldr     q7, [x0, #0]
        sub     v7.2d, v5.2d, v7.2d
        ldr     q8, [x0, #16]
        sub     v8.2d, v5.2d, v8.2d
        ldr     q9, [x0, #32]
        sub     v9.2d, v5.2d, v9.2d
        ldr     q10, [x0, #48]
        sub     v6.2d, v6.2d, v10.2d
        ldr     q10, [x0, #64]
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
        stp     q5, q13, [x4, #0]
        stp     q14, q11, [x4, #32]
        str     q7, [x4, #64]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_vlin_neg)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kpvt)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kpvt:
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
        sub     x10, x9, #3, lsl #12
        sub     x10, x10, #2048
        and     sp, x10, #0xfffffffffffff800
        add     x10, sp, #720
        str     x0, [x10]
        add     x8, sp, #1, lsl #12
        add     x8, x8, #2368
        add     x9, sp, #2, lsl #12
        add     x9, x9, #3392
        ldp     x5, x6, [x1, #16]
        ldr     x7, [x1, #32]
        str     x5, [x10, #32]
        str     x6, [x10, #24]
        neg     x7, x7
        str     x7, [x10, #40]
        str     x9, [x10, #16]
        ldp     x6, x7, [x1]
        add     x6, x6, x8
        add     x7, x7, x8
        stp     x6, x7, [x10, #48]
        add     x1, x1, #40
        cbz     x5, Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_n2_1
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_n1_3:
        ldp     x6, x7, [x1]
        ldr     x11, [x1, #16]
        add     x7, x7, x8
        add     x11, x11, x8
        stp     x6, x7, [x9]
        str     x11, [x9, #16]
        add     x1, x1, #24
        add     x9, x9, #24
        subs    x5, x5, #1
        b.ne    Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_n1_3
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_n2_1:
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
        add     x10, sp, #2, lsl #12
        add     x10, x10, #3232
        stp     q6, q5, [x10]
        stp     q5, q5, [x10, #32]
        str     q5, [x10, #64]
        add     x10, sp, #2, lsl #12
        add     x10, x10, #3312
        stp     q6, q5, [x10]
        stp     q5, q5, [x10, #32]
        str     q5, [x10, #64]
        add     x2, sp, #368
        cmp     sp, #1
        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x1, sp, #4064
        add     x4, sp, #896
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_ss)
        add     x1, sp, #3984
        add     x4, sp, #1, lsl #12
        add     x4, x4, #48
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_ss)
        add     x0, sp, #3904
        add     x1, sp, #1, lsl #12
        add     x1, x1, #48
        add     x4, sp, #1, lsl #12
        add     x4, x4, #128
        add     x5, sp, #1, lsl #12
        add     x5, x5, #208
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_vlin_uv0)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #128
        add     x1, sp, #1, lsl #12
        add     x1, x1, #208
        add     x4, sp, #1, lsl #12
        add     x4, x4, #288
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #288
        add     x4, sp, #1, lsl #12
        add     x4, x4, #368
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_vlin_24)
        add     x0, sp, #3984
        add     x4, sp, #1, lsl #12
        add     x4, x4, #1408
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_vlin_24)
        add     x0, sp, #3904
        add     x1, sp, #1, lsl #12
        add     x1, x1, #448
        add     x4, sp, #1, lsl #12
        add     x4, x4, #528
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        add     x1, sp, #1, lsl #12
        add     x1, x1, #528
        add     x4, sp, #1, lsl #12
        add     x4, x4, #2368
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_ss)
        add     x9, sp, #1, lsl #12
        add     x9, x9, #2368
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
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x0, sp, #1, lsl #12
        add     x0, x0, #2368
        add     x1, sp, #1, lsl #12
        add     x1, x1, #608
        add     x4, sp, #1, lsl #12
        add     x4, x4, #928
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_vlin_sub)
        add     x1, sp, #1, lsl #12
        add     x1, x1, #928
        add     x4, sp, #1, lsl #12
        add     x4, x4, #2448
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_ss)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #528
        add     x1, sp, #1, lsl #12
        add     x1, x1, #928
        add     x4, sp, #1, lsl #12
        add     x4, x4, #2528
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        add     x9, sp, #1, lsl #12
        add     x9, x9, #2448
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
        add     x1, x1, #2528
        add     x4, sp, #1, lsl #12
        add     x4, x4, #768
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x0, sp, #1, lsl #12
        add     x0, x0, #2448
        add     x1, sp, #1, lsl #12
        add     x1, x1, #768
        add     x4, sp, #1, lsl #12
        add     x4, x4, #848
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_vlin_sub)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #2368
        add     x1, sp, #1, lsl #12
        add     x1, x1, #2528
        add     x4, sp, #1, lsl #12
        add     x4, x4, #608
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        add     x1, sp, #1, lsl #12
        add     x1, x1, #848
        add     x4, sp, #1, lsl #12
        add     x4, x4, #688
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_ss)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #688
        add     x1, sp, #1, lsl #12
        add     x1, x1, #608
        add     x4, sp, #1, lsl #12
        add     x4, x4, #2608
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_vlin_sub)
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
        add     x1, x1, #2608
        add     x4, sp, #1, lsl #12
        add     x4, x4, #2688
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x0, sp, #1, lsl #12
        add     x0, x0, #2688
        add     x1, sp, #1, lsl #12
        add     x1, x1, #608
        add     x4, sp, #1, lsl #12
        add     x4, x4, #928
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_vlin_sub)
        add     x28, sp, #1, lsl #12
        add     x28, x28, #2688
        .balign 16
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_vt_fwd:
        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x1, sp, #1, lsl #12
        add     x1, x1, #928
        add     x4, sp, #1, lsl #12
        add     x4, x4, #768
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_ss)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #848
        add     x1, sp, #1, lsl #12
        add     x1, x1, #928
        add     x4, x28, #160
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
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
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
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
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_vlin_add)
        add     x0, x28, #0
        add     x1, x28, #160
        add     x4, sp, #1, lsl #12
        add     x4, x4, #608
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        add     x1, sp, #1, lsl #12
        add     x1, x1, #848
        add     x4, sp, #1, lsl #12
        add     x4, x4, #688
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_ss)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #688
        add     x1, sp, #1, lsl #12
        add     x1, x1, #608
        add     x4, x28, #240
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_vlin_sub)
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
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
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
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_vlin_sub)
        add     x28, x28, #320
        add     x1, sp, #1, lsl #12
        add     x1, x1, #928
        add     x4, sp, #1, lsl #12
        add     x4, x4, #768
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_ss)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #848
        add     x1, sp, #1, lsl #12
        add     x1, x1, #928
        add     x4, x28, #160
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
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
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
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
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_vlin_sub)
        add     x0, x28, #0
        add     x1, x28, #160
        add     x4, sp, #1, lsl #12
        add     x4, x4, #608
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        add     x1, sp, #1, lsl #12
        add     x1, x1, #848
        add     x4, sp, #1, lsl #12
        add     x4, x4, #688
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_ss)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #688
        add     x1, sp, #1, lsl #12
        add     x1, x1, #608
        add     x4, x28, #240
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_vlin_sub)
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
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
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
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_vlin_sub)
        add     x28, x28, #320
        add     x9, sp, #2, lsl #12
        add     x9, x9, #3072
        cmp     x28, x9
        b.ne    Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_vt_fwd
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
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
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
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        .balign 16
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_vt_bwd:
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
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        add     x27, sp, #816
        tst     xzr, xzr
        add     x0, x28, #0
        add     x1, sp, #1, lsl #12
        add     x1, x1, #1008
        add     x4, sp, #1, lsl #12
        add     x4, x4, #1088
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        cmp     sp, #1
        add     x0, x28, #80
        add     x1, sp, #1, lsl #12
        add     x1, x1, #1168
        add     x4, x28, #0
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #1008
        sub     x1, x28, #160
        add     x4, x28, #80
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        add     x0, x28, #80
        add     x4, x28, #160
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_vlin_neg)
        sub     x28, x28, #320
        add     x9, sp, #1, lsl #12
        add     x9, x9, #2048
        cmp     x28, x9
        b.ne    Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_vt_bwd
        cmp     sp, #1
        add     x0, sp, #1, lsl #12
        add     x0, x0, #48
        add     x1, sp, #1, lsl #12
        add     x1, x1, #448
        add     x4, sp, #896
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        add     x0, sp, #4064
        add     x1, sp, #1, lsl #12
        add     x1, x1, #1408
        add     x4, sp, #1, lsl #12
        add     x4, x4, #1248
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #1248
        add     x1, sp, #1, lsl #12
        add     x1, x1, #1008
        add     x4, sp, #1, lsl #12
        add     x4, x4, #1328
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #1328
        add     x1, sp, #1, lsl #12
        add     x1, x1, #1248
        add     x4, sp, #1, lsl #12
        add     x4, x4, #1568
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        add     x10, sp, #720
        ldr     x0, [x10, #48]
        add     x1, sp, #1, lsl #12
        add     x1, x1, #1568
        add     x4, sp, #2064
        add     x5, sp, #2144
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_vlin_uv0)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #1568
        add     x4, sp, #1, lsl #12
        add     x4, x4, #1648
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_vlin_24)
        add     x10, sp, #720
        ldr     x0, [x10, #56]
        mov     x1, x0
        add     x4, sp, #1, lsl #12
        add     x4, x4, #2048
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #2048
        add     x1, sp, #1, lsl #12
        add     x1, x1, #1088
        add     x4, sp, #1824
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        add     x10, sp, #720
        ldr     x9, [x10, #48]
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
        add     x10, sp, #720
        ldr     x9, [x10, #56]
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
        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x1, sp, #1904
        add     x4, sp, #1, lsl #12
        add     x4, x4, #1808
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_ss)
        add     x0, sp, #1, lsl #12
        add     x0, x0, #1808
        add     x4, sp, #1, lsl #12
        add     x4, x4, #1888
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_vlin_24)
        add     x10, sp, #720
        ldr     x11, [x10, #32]
        cbz     x11, Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_wend
        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_win:
        add     x10, sp, #720
        ldr     x11, [x10, #16]
        ldr     x28, [x11]
        .balign 16
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_dbl:
        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x0, sp, #2064
        add     x1, sp, #2144
        add     x4, sp, #2224
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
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
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x1, sp, #2304
        add     x4, sp, #2384
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_ss)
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
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_ss)
        cmp     sp, #1
        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x0, sp, #2304
        add     x1, sp, #2464
        add     x4, sp, #2544
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        add     x27, sp, #2544
        tst     xzr, xzr
        add     x0, sp, #1904
        add     x1, sp, #1984
        add     x4, sp, #1824
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        cmp     sp, #1
        add     x1, sp, #1904
        add     x4, sp, #1984
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_ss)
        add     x0, sp, #2464
        add     x1, sp, #1904
        add     x3, sp, #2304
        add     x4, sp, #2064
        add     x5, sp, #2144
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_lin_uv)
        subs    x28, x28, #1
        b.ne    Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_dbl
        cmp     sp, #1
        add     x0, sp, #2064
        add     x1, sp, #2144
        add     x4, sp, #2224
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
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
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x1, sp, #2304
        add     x4, sp, #2384
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_ss)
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
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_ss)
        cmp     sp, #1
        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x0, sp, #1904
        add     x1, sp, #1984
        add     x4, sp, #2544
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        add     x0, sp, #2304
        add     x1, sp, #2464
        add     x4, sp, #1984
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        add     x27, sp, #2544
        tst     xzr, xzr
        add     x0, sp, #1984
        add     x1, sp, #1984
        add     x4, sp, #1824
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        cmp     sp, #1
        add     x10, sp, #720
        ldr     x10, [x10, #16]
        ldr     x0, [x10, #16]
        add     x1, sp, #1984
        add     x4, sp, #2624
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        add     x10, sp, #720
        ldr     x10, [x10, #16]
        ldr     x0, [x10, #8]
        add     x1, sp, #2624
        add     x4, sp, #2704
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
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
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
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
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_ss)
        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x1, sp, #2944
        add     x4, sp, #3024
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_ss)
        add     x0, sp, #2784
        add     x1, sp, #3024
        add     x4, sp, #3104
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        add     x0, sp, #1744
        add     x1, sp, #3024
        add     x4, sp, #3184
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        add     x0, sp, #3184
        add     x1, sp, #1904
        add     x4, sp, #3264
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_linA)
        add     x0, sp, #3424
        add     x1, sp, #2944
        add     x4, sp, #3344
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        add     x9, sp, #3344
        ldp     q0, q1, [x9]
        ldp     q2, q3, [x9, #32]
        ldr     q4, [x9, #64]
        add     x27, sp, #816
        tst     xzr, xzr
        add     x0, sp, #3424
        add     x1, sp, #3584
        add     x4, sp, #1824
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        cmp     sp, #1
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_linB)
        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x0, sp, #1984
        add     x1, sp, #2864
        add     x4, sp, #1824
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        add     x1, sp, #1904
        add     x4, sp, #1984
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_ss)
        add     x10, sp, #720
        ldr     x11, [x10, #16]
        add     x11, x11, #24
        str     x11, [x10, #16]
        ldr     x11, [x10, #32]
        subs    x11, x11, #1
        str     x11, [x10, #32]
        b.ne    Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_win
        cmp     sp, #1
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_wend:
        add     x10, sp, #720
        ldr     x28, [x10, #24]
        cbz     x28, Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_tend
        .balign 16
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_tr:
        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x0, sp, #2064
        add     x1, sp, #2144
        add     x4, sp, #2224
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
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
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x1, sp, #2304
        add     x4, sp, #2384
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_ss)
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
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_ss)
        cmp     sp, #1
        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x0, sp, #2304
        add     x1, sp, #2464
        add     x4, sp, #2544
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        add     x27, sp, #2544
        tst     xzr, xzr
        add     x0, sp, #1904
        add     x1, sp, #1984
        add     x4, sp, #1824
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        cmp     sp, #1
        add     x1, sp, #1904
        add     x4, sp, #1984
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_ss)
        add     x0, sp, #2464
        add     x1, sp, #1904
        add     x3, sp, #2304
        add     x4, sp, #2064
        add     x5, sp, #2144
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_lin_uv)
        subs    x28, x28, #1
        b.ne    Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_tr
        cmp     sp, #1
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_tend:
        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        add     x0, sp, #1744
        add     x1, sp, #1, lsl #12
        add     x1, x1, #1728
        add     x4, sp, #896
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        add     x0, sp, #1904
        add     x1, sp, #1, lsl #12
        add     x1, x1, #1968
        add     x4, sp, #1, lsl #12
        add     x4, x4, #2128
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        add     x0, sp, #1984
        add     x1, sp, #1, lsl #12
        add     x1, x1, #1648
        add     x4, sp, #1, lsl #12
        add     x4, x4, #2208
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
        add     x0, sp, #896
        add     x1, sp, #896
        add     x4, sp, #1, lsl #12
        add     x4, x4, #2288
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kp_leaf_rr)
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

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_kpvt)

// ----------------------------------------------------------------------------
// Local copy of p521_jscalarmulbase_alt (with its local subroutines),
// identical except for the labels; this file's table is a copy of its
// table
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_base)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_base:
        CFI_START
        CFI_PUSH2N(x19,x20,48)
        CFI_STACKSAVE2X(x21,x22,16,24)
        CFI_STACKSAVE2X(x29,x30,32,40)
        mov     x29, sp
        .cfi_def_cfa_register x29
        sub     x9, sp, #2, lsl #12
        sub     x9, x9, #2560
        and     sp, x9, #0xffffffffffffffc0
        mov     x19, x0
        add     x20, sp, #2, lsl #12
        add     x20, x20, #2048

// Reduce the scalar modulo n_521 to k (in X6..X14)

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

// K = k if k is odd, else K = n_521 - k (and then X21 = all ones: the
// result is negated at the end); store B = K DIV 2 + 2^527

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
        csetm   x21, eq
        csel    x6, x1, x6, eq
        csel    x7, x2, x7, eq
        csel    x8, x3, x8, eq
        csel    x9, x4, x9, eq
        csel    x10, x5, x10, eq
        csel    x11, x15, x11, eq
        csel    x12, x16, x12, eq
        csel    x13, x17, x13, eq
        csel    x14, x0, x14, eq
        extr    x1, x7, x6, #1
        extr    x2, x8, x7, #1
        extr    x3, x9, x8, #1
        extr    x4, x10, x9, #1
        extr    x5, x11, x10, #1
        extr    x15, x12, x11, #1
        extr    x16, x13, x12, #1
        extr    x17, x14, x13, #1
        lsr     x0, x14, #1
        orr     x0, x0, #0x8000
        stp     x1, x2, [x20, #368]
        stp     x3, x4, [x20, #384]
        stp     x5, x15, [x20, #400]
        stp     x16, x17, [x20, #416]
        stp     x0, xzr, [x20, #432]

// Recode B into the lookup controls: for table m and lane c (column
// 15 - c), the entry index and the negation mask (0 or 0xff)

        add     x9, x20, #368
        ldp     q0, q1, [x9]
        ldp     q2, q3, [x9, #32]
        ldr     q4, [x9, #64]
#if defined(__ELF__)
        adrp    x22, S2N_BN_SYMBOL(p521_jscalarmuldouble_VARIABLE_TIME_alt_table)
        add     x22, x22, :lo12:S2N_BN_SYMBOL(p521_jscalarmuldouble_VARIABLE_TIME_alt_table)
#else
        adrp    x22, S2N_BN_SYMBOL(p521_jscalarmuldouble_VARIABLE_TIME_alt_table)@PAGE
        add     x22, x22, S2N_BN_SYMBOL(p521_jscalarmuldouble_VARIABLE_TIME_alt_table)@PAGEOFF
#endif
        add     x10, x22, #480
        ldp     q5, q6, [x10]
        ldr     q16, [x10, #32]
        movi    v7.16b, #2
        movi    v17.16b, #0x7f
        movi    v18.16b, #34
        add     v18.16b, v18.16b, v6.16b
        tbl     v19.16b, {v1.16b, v2.16b, v3.16b, v4.16b}, v18.16b
        add     v18.16b, v18.16b, v7.16b
        cmtst   v20.16b, v19.16b, v5.16b
        tbl     v19.16b, {v1.16b, v2.16b, v3.16b, v4.16b}, v18.16b
        add     v18.16b, v18.16b, v7.16b
        cmtst   v21.16b, v19.16b, v5.16b
        sli     v20.16b, v21.16b, #1
        tbl     v19.16b, {v1.16b, v2.16b, v3.16b, v4.16b}, v18.16b
        add     v18.16b, v18.16b, v7.16b
        cmtst   v21.16b, v19.16b, v5.16b
        sli     v20.16b, v21.16b, #2
        tbl     v19.16b, {v1.16b, v2.16b, v3.16b, v4.16b}, v18.16b
        add     v18.16b, v18.16b, v7.16b
        cmtst   v21.16b, v19.16b, v5.16b
        sli     v20.16b, v21.16b, #3
        tbl     v19.16b, {v1.16b, v2.16b, v3.16b, v4.16b}, v18.16b
        add     v18.16b, v18.16b, v7.16b
        cmtst   v21.16b, v19.16b, v5.16b
        sli     v20.16b, v21.16b, #4
        tbl     v19.16b, {v1.16b, v2.16b, v3.16b, v4.16b}, v18.16b
        add     v18.16b, v18.16b, v7.16b
        cmtst   v21.16b, v19.16b, v5.16b
        sli     v20.16b, v21.16b, #5
        tbl     v19.16b, {v1.16b, v2.16b, v3.16b, v4.16b}, v18.16b
        add     v18.16b, v18.16b, v7.16b
        cmtst   v21.16b, v19.16b, v5.16b
        sli     v20.16b, v21.16b, #6
        tbl     v19.16b, {v1.16b, v2.16b, v3.16b, v4.16b}, v18.16b
        cmtst   v21.16b, v19.16b, v5.16b
        eor     v20.16b, v20.16b, v21.16b
        bic     v20.16b, v17.16b, v20.16b
        eor     v21.16b, v21.16b, v16.16b
        str     q20, [x20, #240]
        str     q21, [x20, #304]
        movi    v22.16b, #34
        add     v22.16b, v22.16b, v6.16b
        tbl     v23.16b, {v0.16b, v1.16b, v2.16b, v3.16b}, v22.16b
        add     v22.16b, v22.16b, v7.16b
        cmtst   v24.16b, v23.16b, v5.16b
        tbl     v23.16b, {v0.16b, v1.16b, v2.16b, v3.16b}, v22.16b
        add     v22.16b, v22.16b, v7.16b
        cmtst   v25.16b, v23.16b, v5.16b
        sli     v24.16b, v25.16b, #1
        tbl     v23.16b, {v0.16b, v1.16b, v2.16b, v3.16b}, v22.16b
        add     v22.16b, v22.16b, v7.16b
        cmtst   v25.16b, v23.16b, v5.16b
        sli     v24.16b, v25.16b, #2
        tbl     v23.16b, {v0.16b, v1.16b, v2.16b, v3.16b}, v22.16b
        add     v22.16b, v22.16b, v7.16b
        cmtst   v25.16b, v23.16b, v5.16b
        sli     v24.16b, v25.16b, #3
        tbl     v23.16b, {v0.16b, v1.16b, v2.16b, v3.16b}, v22.16b
        add     v22.16b, v22.16b, v7.16b
        cmtst   v25.16b, v23.16b, v5.16b
        sli     v24.16b, v25.16b, #4
        tbl     v23.16b, {v0.16b, v1.16b, v2.16b, v3.16b}, v22.16b
        add     v22.16b, v22.16b, v7.16b
        cmtst   v25.16b, v23.16b, v5.16b
        sli     v24.16b, v25.16b, #5
        tbl     v23.16b, {v0.16b, v1.16b, v2.16b, v3.16b}, v22.16b
        add     v22.16b, v22.16b, v7.16b
        cmtst   v25.16b, v23.16b, v5.16b
        sli     v24.16b, v25.16b, #6
        tbl     v23.16b, {v0.16b, v1.16b, v2.16b, v3.16b}, v22.16b
        cmtst   v25.16b, v23.16b, v5.16b
        eor     v24.16b, v24.16b, v25.16b
        bic     v24.16b, v17.16b, v24.16b
        eor     v25.16b, v25.16b, v16.16b
        str     q24, [x20, #256]
        str     q25, [x20, #320]
        movi    v26.16b, #18
        add     v26.16b, v26.16b, v6.16b
        tbl     v27.16b, {v0.16b, v1.16b, v2.16b, v3.16b}, v26.16b
        add     v26.16b, v26.16b, v7.16b
        cmtst   v28.16b, v27.16b, v5.16b
        tbl     v27.16b, {v0.16b, v1.16b, v2.16b, v3.16b}, v26.16b
        add     v26.16b, v26.16b, v7.16b
        cmtst   v29.16b, v27.16b, v5.16b
        sli     v28.16b, v29.16b, #1
        tbl     v27.16b, {v0.16b, v1.16b, v2.16b, v3.16b}, v26.16b
        add     v26.16b, v26.16b, v7.16b
        cmtst   v29.16b, v27.16b, v5.16b
        sli     v28.16b, v29.16b, #2
        tbl     v27.16b, {v0.16b, v1.16b, v2.16b, v3.16b}, v26.16b
        add     v26.16b, v26.16b, v7.16b
        cmtst   v29.16b, v27.16b, v5.16b
        sli     v28.16b, v29.16b, #3
        tbl     v27.16b, {v0.16b, v1.16b, v2.16b, v3.16b}, v26.16b
        add     v26.16b, v26.16b, v7.16b
        cmtst   v29.16b, v27.16b, v5.16b
        sli     v28.16b, v29.16b, #4
        tbl     v27.16b, {v0.16b, v1.16b, v2.16b, v3.16b}, v26.16b
        add     v26.16b, v26.16b, v7.16b
        cmtst   v29.16b, v27.16b, v5.16b
        sli     v28.16b, v29.16b, #5
        tbl     v27.16b, {v0.16b, v1.16b, v2.16b, v3.16b}, v26.16b
        add     v26.16b, v26.16b, v7.16b
        cmtst   v29.16b, v27.16b, v5.16b
        sli     v28.16b, v29.16b, #6
        tbl     v27.16b, {v0.16b, v1.16b, v2.16b, v3.16b}, v26.16b
        cmtst   v29.16b, v27.16b, v5.16b
        eor     v28.16b, v28.16b, v29.16b
        bic     v28.16b, v17.16b, v28.16b
        eor     v29.16b, v29.16b, v16.16b
        str     q28, [x20, #272]
        str     q29, [x20, #336]
        movi    v18.16b, #0
        add     v18.16b, v18.16b, v6.16b
        tbl     v19.16b, {v0.16b, v1.16b, v2.16b, v3.16b}, v18.16b
        add     v18.16b, v18.16b, v7.16b
        cmtst   v20.16b, v19.16b, v5.16b
        tbl     v19.16b, {v0.16b, v1.16b, v2.16b, v3.16b}, v18.16b
        add     v18.16b, v18.16b, v7.16b
        cmtst   v21.16b, v19.16b, v5.16b
        sli     v20.16b, v21.16b, #1
        tbl     v19.16b, {v0.16b, v1.16b, v2.16b, v3.16b}, v18.16b
        add     v18.16b, v18.16b, v7.16b
        cmtst   v21.16b, v19.16b, v5.16b
        sli     v20.16b, v21.16b, #2
        tbl     v19.16b, {v0.16b, v1.16b, v2.16b, v3.16b}, v18.16b
        add     v18.16b, v18.16b, v7.16b
        cmtst   v21.16b, v19.16b, v5.16b
        sli     v20.16b, v21.16b, #3
        tbl     v19.16b, {v0.16b, v1.16b, v2.16b, v3.16b}, v18.16b
        add     v18.16b, v18.16b, v7.16b
        cmtst   v21.16b, v19.16b, v5.16b
        sli     v20.16b, v21.16b, #4
        tbl     v19.16b, {v0.16b, v1.16b, v2.16b, v3.16b}, v18.16b
        add     v18.16b, v18.16b, v7.16b
        cmtst   v21.16b, v19.16b, v5.16b
        sli     v20.16b, v21.16b, #5
        tbl     v19.16b, {v0.16b, v1.16b, v2.16b, v3.16b}, v18.16b
        add     v18.16b, v18.16b, v7.16b
        cmtst   v21.16b, v19.16b, v5.16b
        sli     v20.16b, v21.16b, #6
        tbl     v19.16b, {v0.16b, v1.16b, v2.16b, v3.16b}, v18.16b
        add     v18.16b, v18.16b, v7.16b
        cmtst   v21.16b, v19.16b, v5.16b
        sli     v20.16b, v21.16b, #7
        tbl     v19.16b, {v0.16b, v1.16b, v2.16b, v3.16b}, v18.16b
        cmtst   v21.16b, v19.16b, v5.16b
        eor     v20.16b, v20.16b, v21.16b
        mvn     v20.16b, v20.16b
        eor     v21.16b, v21.16b, v16.16b
        str     q20, [x20, #288]
        str     q21, [x20, #352]

// Look up the table entries of all tables and columns: each pass reads
// a whole table, so the memory accesses do not depend on the scalar

        mov     x0, sp
        add     x1, x20, #240
        add     x2, x22, #576
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lookup)

// The columns, giving K * G = (X, Y, Z) as (X, N, Z) with N = -2 * Y

        mov     x0, x20
        mov     x1, sp
        mov     x2, x22
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_main)

// Fully reduce X, Y = N / 2 if k was even, else -N / 2, and Z into the
// output

        ldp     x2, x3, [x20, #0]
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
        stp     x11, x12, [x19, #0]
        stp     x13, x14, [x19, #16]
        stp     x15, x16, [x19, #32]
        stp     x17, x1, [x19, #48]
        str     x0, [x19, #64]
        ldp     x2, x3, [x20, #80]
        ldp     x4, x5, [x20, #96]
        ldp     x6, x7, [x20, #112]
        ldp     x8, x9, [x20, #128]
        ldr     x10, [x20, #144]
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
        extr    x2, x12, x11, #1
        extr    x3, x13, x12, #1
        extr    x4, x14, x13, #1
        extr    x5, x15, x14, #1
        extr    x6, x16, x15, #1
        extr    x7, x17, x16, #1
        extr    x8, x1, x17, #1
        extr    x9, x0, x1, #1
        lsr     x10, x0, #1
        bfi     x10, x11, #8, #1
        orr     x11, x2, x3
        orr     x12, x4, x5
        orr     x13, x6, x7
        orr     x14, x8, x9
        orr     x11, x11, x12
        orr     x13, x13, x14
        orr     x11, x11, x10
        orr     x11, x11, x13
        cmp     x11, xzr
        csetm   x11, ne
        bic     x11, x11, x21
        and     x12, x11, #0x1ff
        eor     x2, x2, x11
        eor     x3, x3, x11
        eor     x4, x4, x11
        eor     x5, x5, x11
        eor     x6, x6, x11
        eor     x7, x7, x11
        eor     x8, x8, x11
        eor     x9, x9, x11
        eor     x10, x10, x12
        stp     x2, x3, [x19, #72]
        stp     x4, x5, [x19, #88]
        stp     x6, x7, [x19, #104]
        stp     x8, x9, [x19, #120]
        str     x10, [x19, #136]
        ldp     x2, x3, [x20, #160]
        ldp     x4, x5, [x20, #176]
        ldp     x6, x7, [x20, #192]
        ldp     x8, x9, [x20, #208]
        ldr     x10, [x20, #224]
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
        stp     x11, x12, [x19, #144]
        stp     x13, x14, [x19, #160]
        stp     x15, x16, [x19, #176]
        stp     x17, x1, [x19, #192]
        str     x0, [x19, #208]

        mov     sp, x29
        .cfi_def_cfa_register sp
        CFI_STACKLOAD2(x29,x30,32)
        CFI_STACKLOAD2(x21,x22,16)
        CFI_POP2N(x19,x20,48)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_base)

// ----------------------------------------------------------------------------
// Local subroutines cb_leaf_m, cb_leaf_m0 and cb_leaf_mL: the integer
// part of one field multiplication (left factor L-form at X0, right
// factor R-form at X1, product words to the room around X2) and the
// SIMD part of the previous one (its words in the room around
// X2 XOR 1024, result R-form to X4; cb_leaf_mL also writes the rest
// of the L-form there). X2 is switched to the other room on return.
// cb_leaf_m also adds the R-form in V0-V4 to the previous product.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m:
        CFI_START
        eor     x3, x2, #1024
        ldp     x5, x6, [x1]
        ldp     q5, q6, [x3, #-368]
        ldp     x7, x8, [x1, #16]
        ldp     q7, q8, [x3, #-336]
        ldp     x9, x10, [x1, #32]
        ldp     x11, x12, [x1, #48]
        ldp     q9, q10, [x3, #-304]
        ldr     x13, [x1, #64]
        ldp     x14, x15, [x0]
        ldp     q11, q12, [x3, #-272]
        mul     x16, x14, x5
        ldur    q13, [x3, #-240]
        umulh   x14, x14, x5
        mul     x17, x15, x6
        ushr    v5.2d, v5.2d, #6
        umulh   x15, x15, x6
        add     v5.2d, v5.2d, v6.2d
        stp     x16, x17, [x2, #-368]
        stp     x14, x15, [x2, #-352]
        ushr    v7.2d, v7.2d, #6
        ldp     x14, x15, [x0, #16]
        mul     x16, x14, x7
        add     v7.2d, v7.2d, v8.2d
        umulh   x14, x14, x7
        ushr    v9.2d, v9.2d, #6
        mul     x17, x15, x8
        umulh   x15, x15, x8
        add     v9.2d, v9.2d, v10.2d
        stp     x16, x17, [x2, #-336]
        ushr    v11.2d, v11.2d, #6
        stp     x14, x15, [x2, #-320]
        ldp     x14, x15, [x0, #32]
        add     v11.2d, v11.2d, v12.2d
        mul     x16, x14, x9
        ushl    v14.2d, v13.2d, v23.2d
        umulh   x14, x14, x9
        mul     x17, x15, x10
        addp    v14.2d, v14.2d, v25.2d
        umulh   x15, x15, x10
        stp     x16, x17, [x2, #-304]
        zip2    v13.2d, v13.2d, v25.2d
        stp     x14, x15, [x2, #-288]
        add     v11.2d, v11.2d, v14.2d
        ldp     x14, x15, [x0, #48]
        mul     x16, x14, x11
        add     v15.2d, v9.2d, v11.2d
        umulh   x14, x14, x11
        add     v7.2d, v7.2d, v9.2d
        mul     x17, x15, x12
        umulh   x15, x15, x12
        add     v7.2d, v7.2d, v11.2d
        stp     x16, x17, [x2, #-272]
        stp     x14, x15, [x2, #-256]
        add     v5.2d, v5.2d, v7.2d
        ldr     x14, [x0, #64]
        addp    v9.2d, v5.2d, v5.2d
        mul     x15, x14, x13
        umulh   x14, x14, x13
        ext     v5.16b, v5.16b, v25.16b, #8
        stp     x15, x14, [x2, #-240]
        add     v5.2d, v9.2d, v5.2d
        ldp     x14, x15, [x0, #80]
        sub     x16, x7, x5
        add     v5.2d, v5.2d, v27.2d
        mul     x17, x14, x16
        smulh   x14, x14, x16
        add     v7.2d, v5.2d, v7.2d
        sub     x16, x8, x6
        add     v6.2d, v7.2d, v6.2d
        mul     x19, x15, x16
        smulh   x15, x15, x16
        add     v7.2d, v5.2d, v15.2d
        ldp     x16, x20, [x0, #160]
        add     v7.2d, v7.2d, v8.2d
        sub     x21, x11, x9
        mul     x22, x16, x21
        add     v8.2d, v5.2d, v11.2d
        smulh   x16, x16, x21
        sub     x21, x12, x10
        add     v8.2d, v8.2d, v10.2d
        mul     x23, x20, x21
        add     v9.2d, v5.2d, v14.2d
        smulh   x20, x20, x21
        stp     x17, x23, [x2, #-224]
        add     v9.2d, v9.2d, v12.2d
        stp     x14, x20, [x2, #-208]
        add     v9.2d, v9.2d, v26.2d
        ldp     x14, x17, [x0, #176]
        sub     x20, x13, x5
        zip1    v5.2d, v5.2d, v25.2d
        mul     x21, x14, x20
        smulh   x14, x14, x20
        add     v5.2d, v5.2d, v13.2d
        sub     x20, x13, x6
        usra    v6.2d, v0.2d, #3
        mul     x23, x17, x20
        smulh   x17, x17, x20
        usra    v7.2d, v1.2d, #3
        stp     x23, x22, [x2, #-192]
        usra    v8.2d, v2.2d, #3
        stp     x17, x16, [x2, #-176]
        ldp     x16, x17, [x0, #112]
        usra    v9.2d, v3.2d, #3
        sub     x20, x11, x5
        usra    v5.2d, v4.2d, #3
        mul     x22, x16, x20
        smulh   x16, x16, x20
        ldp     q10, q11, [x3, #-160]
        sub     x20, x12, x6
        mul     x23, x17, x20
        ldp     q12, q13, [x3, #128]
        smulh   x17, x17, x20
        ushr    v10.2d, v10.2d, #6
        stp     x21, x23, [x2, #-160]
        stp     x14, x17, [x2, #-144]
        usra    v10.2d, v12.2d, #6
        ldp     x14, x17, [x0, #224]
        add     v11.2d, v11.2d, v13.2d
        sub     x20, x13, x11
        mul     x21, x14, x20
        addp    v10.2d, v10.2d, v11.2d
        smulh   x14, x14, x20
        stp     x19, x21, [x2, #-128]
        ldp     q11, q12, [x3, #-192]
        stp     x15, x14, [x2, #-112]
        ushr    v11.2d, v11.2d, #6
        sub     x14, x13, x12
        mul     x15, x17, x14
        ldp     q13, q14, [x3, #160]
        smulh   x14, x17, x14
        usra    v11.2d, v13.2d, #6
        ldp     x17, x19, [x0, #272]
        sub     x20, x12, x5
        add     v6.2d, v6.2d, v11.2d
        mul     x21, x17, x20
        smulh   x17, x17, x20
        ldp     q11, q13, [x3, #192]
        stp     x22, x21, [x2, #-96]
        ushr    v11.2d, v11.2d, #6
        stp     x16, x17, [x2, #-80]
        sub     x16, x11, x6
        ldp     q15, q16, [x3, #288]
        mul     x17, x19, x16
        usra    v11.2d, v15.2d, #6
        smulh   x16, x19, x16
        stp     x15, x17, [x2, #-64]
        add     v6.2d, v6.2d, v11.2d
        stp     x14, x16, [x2, #-48]
        ldp     x14, x15, [x0, #96]
        ldp     q11, q15, [x3, #-224]
        sub     x16, x9, x5
        usra    v12.2d, v11.2d, #6
        mul     x17, x14, x16
        smulh   x14, x14, x16
        ldp     q11, q17, [x3, #32]
        sub     x16, x10, x6
        usra    v14.2d, v11.2d, #6
        mul     x19, x15, x16
        smulh   x15, x15, x16
        add     v11.2d, v12.2d, v14.2d
        ldp     x16, x20, [x0, #256]
        sub     x21, x10, x5
        add     v7.2d, v7.2d, v11.2d
        mul     x22, x16, x21
        ldp     q11, q12, [x3, #224]
        smulh   x16, x16, x21
        stp     x17, x22, [x2, #-32]
        usra    v13.2d, v11.2d, #6
        stp     x14, x16, [x2, #-16]
        ldp     q11, q14, [x3, #256]
        sub     x14, x9, x6
        mul     x16, x20, x14
        usra    v16.2d, v11.2d, #6
        smulh   x14, x20, x14
        add     v11.2d, v13.2d, v16.2d
        ldp     x17, x20, [x0, #208]
        sub     x21, x13, x9
        add     v7.2d, v7.2d, v11.2d
        mul     x22, x17, x21
        smulh   x17, x17, x21
        ldp     q11, q13, [x3, #-128]
        sub     x21, x13, x10
        usra    v15.2d, v11.2d, #6
        mul     x23, x20, x21
        smulh   x20, x20, x21
        ldp     q11, q16, [x3, #-32]
        stp     x23, x16, [x2]
        usra    v17.2d, v11.2d, #6
        stp     x20, x14, [x2, #16]
        ldp     x14, x16, [x0, #192]
        add     v11.2d, v15.2d, v17.2d
        sub     x20, x13, x7
        mul     x21, x14, x20
        add     v8.2d, v8.2d, v11.2d
        smulh   x14, x14, x20
        ldp     q11, q15, [x3, #0]
        sub     x13, x13, x8
        mul     x20, x16, x13
        usra    v12.2d, v11.2d, #6
        smulh   x13, x16, x13
        ldp     q11, q17, [x3, #320]
        stp     x20, x22, [x2, #32]
        stp     x13, x17, [x2, #48]
        usra    v14.2d, v11.2d, #6
        ldp     x13, x16, [x0, #288]
        sub     x17, x10, x7
        add     v11.2d, v12.2d, v14.2d
        mul     x20, x13, x17
        add     v8.2d, v8.2d, v11.2d
        smulh   x13, x13, x17
        stp     x19, x20, [x2, #64]
        ldp     q11, q12, [x3, #-96]
        stp     x15, x13, [x2, #80]
        usra    v13.2d, v11.2d, #6
        sub     x13, x9, x8
        mul     x15, x16, x13
        ldp     q11, q14, [x3, #-64]
        smulh   x13, x16, x13
        ldp     x16, x17, [x0, #128]
        usra    v16.2d, v11.2d, #6
        sub     x19, x9, x7
        add     v11.2d, v12.2d, v14.2d
        mul     x20, x16, x19
        smulh   x16, x16, x19
        add     v12.2d, v13.2d, v16.2d
        stp     x20, x15, [x2, #96]
        add     v9.2d, v9.2d, v12.2d
        stp     x16, x13, [x2, #112]
        sub     x13, x10, x8
        ldp     q12, q13, [x3, #64]
        mul     x15, x17, x13
        usra    v15.2d, v12.2d, #6
        smulh   x13, x17, x13
        ldp     x16, x17, [x0, #144]
        add     v11.2d, v11.2d, v13.2d
        sub     x19, x11, x7
        mul     x20, x16, x19
        ldp     q12, q13, [x3, #96]
        smulh   x16, x16, x19
        usra    v17.2d, v12.2d, #6
        stp     x15, x20, [x2, #128]
        stp     x13, x16, [x2, #144]
        add     v11.2d, v11.2d, v13.2d
        sub     x13, x12, x8
        add     v12.2d, v15.2d, v17.2d
        mul     x15, x17, x13
        smulh   x13, x17, x13
        add     v9.2d, v9.2d, v12.2d
        ldp     x16, x17, [x0, #304]
        sub     x19, x12, x7
        zip2    v12.2d, v11.2d, v10.2d
        mul     x20, x16, x19
        ushl    v12.2d, v12.2d, v24.2d
        smulh   x16, x16, x19
        stp     x20, x21, [x2, #160]
        add     v6.2d, v6.2d, v12.2d
        stp     x16, x14, [x2, #176]
        add     v10.2d, v11.2d, v10.2d
        sub     x14, x11, x8
        mul     x16, x17, x14
        add     v5.2d, v10.2d, v5.2d
        smulh   x14, x17, x14
        stp     x16, x15, [x2, #192]
        and     v10.16b, v6.16b, v31.16b
        stp     x14, x13, [x2, #208]
        and     v11.16b, v7.16b, v31.16b
        ldp     x13, x14, [x0, #240]
        sub     x15, x8, x5
        and     v12.16b, v8.16b, v31.16b
        mul     x16, x13, x15
        and     v13.16b, v9.16b, v30.16b
        smulh   x13, x13, x15
        sub     x15, x7, x6
        and     v14.16b, v5.16b, v29.16b
        mul     x17, x14, x15
        smulh   x14, x14, x15
        ushr    v6.2d, v6.2d, #58
        ldp     x15, x19, [x0, #320]
        ushr    v7.2d, v7.2d, #58
        sub     x20, x12, x9
        mul     x21, x15, x20
        ushr    v8.2d, v8.2d, #58
        smulh   x15, x15, x20
        ushl    v9.2d, v9.2d, v28.2d
        stp     x21, x16, [x2, #224]
        stp     x15, x13, [x2, #240]
        ushr    v5.2d, v5.2d, #58
        sub     x13, x11, x10
        mul     x15, x19, x13
        ext     v5.16b, v9.16b, v5.16b, #8
        smulh   x13, x19, x13
        add     v5.2d, v10.2d, v5.2d
        stp     x15, x17, [x2, #256]
        stp     x13, x14, [x2, #272]
        add     v6.2d, v11.2d, v6.2d
        ldp     x13, x14, [x0, #336]
        add     v7.2d, v12.2d, v7.2d
        sub     x5, x6, x5
        mul     x6, x13, x5
        add     v8.2d, v13.2d, v8.2d
        smulh   x5, x13, x5
        add     v9.2d, v14.2d, v9.2d
        sub     x7, x8, x7
        mul     x8, x14, x7
        shl     v5.2d, v5.2d, #3
        smulh   x7, x14, x7
        ldp     x13, x14, [x0, #352]
        shl     v6.2d, v6.2d, #3
        sub     x9, x10, x9
        shl     v7.2d, v7.2d, #3
        mul     x10, x13, x9
        smulh   x9, x13, x9
        shl     v8.2d, v8.2d, #3
        stp     x10, x6, [x2, #288]
        shl     v9.2d, v9.2d, #3
        stp     x9, x5, [x2, #304]
        sub     x5, x12, x11
        stp     q5, q6, [x4, #0]
        mul     x6, x14, x5
        smulh   x5, x14, x5
        stp     q7, q8, [x4, #32]
        stp     x6, x8, [x2, #320]
        str     q9, [x4, #64]
        stp     x5, x7, [x2, #336]
        eor     x2, x2, #1024
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0:
        CFI_START
        eor     x3, x2, #1024
        ldp     x5, x6, [x1]
        ldp     q5, q6, [x3, #-368]
        ldp     x7, x8, [x1, #16]
        ldp     q7, q8, [x3, #-336]
        ldp     x9, x10, [x1, #32]
        ldp     x11, x12, [x1, #48]
        ldp     q9, q10, [x3, #-304]
        ldr     x13, [x1, #64]
        ldp     x14, x15, [x0]
        ldp     q11, q12, [x3, #-272]
        mul     x16, x14, x5
        ldur    q13, [x3, #-240]
        umulh   x14, x14, x5
        mul     x17, x15, x6
        ushr    v5.2d, v5.2d, #6
        umulh   x15, x15, x6
        stp     x16, x17, [x2, #-368]
        add     v5.2d, v5.2d, v6.2d
        stp     x14, x15, [x2, #-352]
        ushr    v7.2d, v7.2d, #6
        ldp     x14, x15, [x0, #16]
        mul     x16, x14, x7
        add     v7.2d, v7.2d, v8.2d
        umulh   x14, x14, x7
        mul     x17, x15, x8
        ushr    v9.2d, v9.2d, #6
        umulh   x15, x15, x8
        add     v9.2d, v9.2d, v10.2d
        stp     x16, x17, [x2, #-336]
        stp     x14, x15, [x2, #-320]
        ushr    v11.2d, v11.2d, #6
        ldp     x14, x15, [x0, #32]
        mul     x16, x14, x9
        add     v11.2d, v11.2d, v12.2d
        umulh   x14, x14, x9
        ushl    v14.2d, v13.2d, v23.2d
        mul     x17, x15, x10
        umulh   x15, x15, x10
        addp    v14.2d, v14.2d, v25.2d
        stp     x16, x17, [x2, #-304]
        stp     x14, x15, [x2, #-288]
        zip2    v13.2d, v13.2d, v25.2d
        ldp     x14, x15, [x0, #48]
        add     v11.2d, v11.2d, v14.2d
        mul     x16, x14, x11
        umulh   x14, x14, x11
        add     v15.2d, v9.2d, v11.2d
        mul     x17, x15, x12
        umulh   x15, x15, x12
        add     v7.2d, v7.2d, v9.2d
        stp     x16, x17, [x2, #-272]
        add     v7.2d, v7.2d, v11.2d
        stp     x14, x15, [x2, #-256]
        ldr     x14, [x0, #64]
        add     v5.2d, v5.2d, v7.2d
        mul     x15, x14, x13
        umulh   x14, x14, x13
        addp    v9.2d, v5.2d, v5.2d
        stp     x15, x14, [x2, #-240]
        ext     v5.16b, v5.16b, v25.16b, #8
        ldp     x14, x15, [x0, #80]
        sub     x16, x7, x5
        add     v5.2d, v9.2d, v5.2d
        mul     x17, x14, x16
        smulh   x14, x14, x16
        add     v5.2d, v5.2d, v27.2d
        sub     x16, x8, x6
        add     v7.2d, v5.2d, v7.2d
        mul     x19, x15, x16
        smulh   x15, x15, x16
        add     v6.2d, v7.2d, v6.2d
        ldp     x16, x20, [x0, #160]
        sub     x21, x11, x9
        add     v7.2d, v5.2d, v15.2d
        mul     x22, x16, x21
        add     v7.2d, v7.2d, v8.2d
        smulh   x16, x16, x21
        sub     x21, x12, x10
        add     v8.2d, v5.2d, v11.2d
        mul     x23, x20, x21
        smulh   x20, x20, x21
        add     v8.2d, v8.2d, v10.2d
        stp     x17, x23, [x2, #-224]
        add     v9.2d, v5.2d, v14.2d
        stp     x14, x20, [x2, #-208]
        ldp     x14, x17, [x0, #176]
        add     v9.2d, v9.2d, v12.2d
        sub     x20, x13, x5
        mul     x21, x14, x20
        add     v9.2d, v9.2d, v26.2d
        smulh   x14, x14, x20
        zip1    v5.2d, v5.2d, v25.2d
        sub     x20, x13, x6
        mul     x23, x17, x20
        add     v5.2d, v5.2d, v13.2d
        smulh   x17, x17, x20
        stp     x23, x22, [x2, #-192]
        ldp     q10, q11, [x3, #-160]
        stp     x17, x16, [x2, #-176]
        ldp     q12, q13, [x3, #128]
        ldp     x16, x17, [x0, #112]
        sub     x20, x11, x5
        ushr    v10.2d, v10.2d, #6
        mul     x22, x16, x20
        smulh   x16, x16, x20
        usra    v10.2d, v12.2d, #6
        sub     x20, x12, x6
        add     v11.2d, v11.2d, v13.2d
        mul     x23, x17, x20
        smulh   x17, x17, x20
        addp    v10.2d, v10.2d, v11.2d
        stp     x21, x23, [x2, #-160]
        ldp     q11, q12, [x3, #-192]
        stp     x14, x17, [x2, #-144]
        ldp     x14, x17, [x0, #224]
        ushr    v11.2d, v11.2d, #6
        sub     x20, x13, x11
        mul     x21, x14, x20
        ldp     q13, q14, [x3, #160]
        smulh   x14, x14, x20
        usra    v11.2d, v13.2d, #6
        stp     x19, x21, [x2, #-128]
        stp     x15, x14, [x2, #-112]
        add     v6.2d, v6.2d, v11.2d
        sub     x14, x13, x12
        mul     x15, x17, x14
        ldp     q11, q13, [x3, #192]
        smulh   x14, x17, x14
        ushr    v11.2d, v11.2d, #6
        ldp     x17, x19, [x0, #272]
        sub     x20, x12, x5
        ldp     q15, q16, [x3, #288]
        mul     x21, x17, x20
        smulh   x17, x17, x20
        usra    v11.2d, v15.2d, #6
        stp     x22, x21, [x2, #-96]
        add     v6.2d, v6.2d, v11.2d
        stp     x16, x17, [x2, #-80]
        sub     x16, x11, x6
        ldp     q11, q15, [x3, #-224]
        mul     x17, x19, x16
        smulh   x16, x19, x16
        usra    v12.2d, v11.2d, #6
        stp     x15, x17, [x2, #-64]
        ldp     q11, q17, [x3, #32]
        stp     x14, x16, [x2, #-48]
        ldp     x14, x15, [x0, #96]
        usra    v14.2d, v11.2d, #6
        sub     x16, x9, x5
        mul     x17, x14, x16
        add     v11.2d, v12.2d, v14.2d
        smulh   x14, x14, x16
        add     v7.2d, v7.2d, v11.2d
        sub     x16, x10, x6
        mul     x19, x15, x16
        ldp     q11, q12, [x3, #224]
        smulh   x15, x15, x16
        ldp     x16, x20, [x0, #256]
        usra    v13.2d, v11.2d, #6
        sub     x21, x10, x5
        ldp     q11, q14, [x3, #256]
        mul     x22, x16, x21
        smulh   x16, x16, x21
        usra    v16.2d, v11.2d, #6
        stp     x17, x22, [x2, #-32]
        stp     x14, x16, [x2, #-16]
        add     v11.2d, v13.2d, v16.2d
        sub     x14, x9, x6
        add     v7.2d, v7.2d, v11.2d
        mul     x16, x20, x14
        smulh   x14, x20, x14
        ldp     q11, q13, [x3, #-128]
        ldp     x17, x20, [x0, #208]
        sub     x21, x13, x9
        usra    v15.2d, v11.2d, #6
        mul     x22, x17, x21
        ldp     q11, q16, [x3, #-32]
        smulh   x17, x17, x21
        sub     x21, x13, x10
        usra    v17.2d, v11.2d, #6
        mul     x23, x20, x21
        smulh   x20, x20, x21
        add     v11.2d, v15.2d, v17.2d
        stp     x23, x16, [x2]
        add     v8.2d, v8.2d, v11.2d
        stp     x20, x14, [x2, #16]
        ldp     x14, x16, [x0, #192]
        ldp     q11, q15, [x3, #0]
        sub     x20, x13, x7
        mul     x21, x14, x20
        usra    v12.2d, v11.2d, #6
        smulh   x14, x14, x20
        ldp     q11, q17, [x3, #320]
        sub     x13, x13, x8
        mul     x20, x16, x13
        usra    v14.2d, v11.2d, #6
        smulh   x13, x16, x13
        stp     x20, x22, [x2, #32]
        add     v11.2d, v12.2d, v14.2d
        stp     x13, x17, [x2, #48]
        add     v8.2d, v8.2d, v11.2d
        ldp     x13, x16, [x0, #288]
        sub     x17, x10, x7
        ldp     q11, q12, [x3, #-96]
        mul     x20, x13, x17
        smulh   x13, x13, x17
        usra    v13.2d, v11.2d, #6
        stp     x19, x20, [x2, #64]
        ldp     q11, q14, [x3, #-64]
        stp     x15, x13, [x2, #80]
        sub     x13, x9, x8
        usra    v16.2d, v11.2d, #6
        mul     x15, x16, x13
        add     v11.2d, v12.2d, v14.2d
        smulh   x13, x16, x13
        ldp     x16, x17, [x0, #128]
        add     v12.2d, v13.2d, v16.2d
        sub     x19, x9, x7
        mul     x20, x16, x19
        add     v9.2d, v9.2d, v12.2d
        smulh   x16, x16, x19
        ldp     q12, q13, [x3, #64]
        stp     x20, x15, [x2, #96]
        stp     x16, x13, [x2, #112]
        usra    v15.2d, v12.2d, #6
        sub     x13, x10, x8
        mul     x15, x17, x13
        add     v11.2d, v11.2d, v13.2d
        smulh   x13, x17, x13
        ldp     q12, q13, [x3, #96]
        ldp     x16, x17, [x0, #144]
        sub     x19, x11, x7
        usra    v17.2d, v12.2d, #6
        mul     x20, x16, x19
        smulh   x16, x16, x19
        add     v11.2d, v11.2d, v13.2d
        stp     x15, x20, [x2, #128]
        add     v12.2d, v15.2d, v17.2d
        stp     x13, x16, [x2, #144]
        sub     x13, x12, x8
        add     v9.2d, v9.2d, v12.2d
        mul     x15, x17, x13
        smulh   x13, x17, x13
        zip2    v12.2d, v11.2d, v10.2d
        ldp     x16, x17, [x0, #304]
        ushl    v12.2d, v12.2d, v24.2d
        sub     x19, x12, x7
        mul     x20, x16, x19
        add     v6.2d, v6.2d, v12.2d
        smulh   x16, x16, x19
        stp     x20, x21, [x2, #160]
        add     v10.2d, v11.2d, v10.2d
        stp     x16, x14, [x2, #176]
        add     v5.2d, v10.2d, v5.2d
        sub     x14, x11, x8
        mul     x16, x17, x14
        and     v10.16b, v6.16b, v31.16b
        smulh   x14, x17, x14
        stp     x16, x15, [x2, #192]
        and     v11.16b, v7.16b, v31.16b
        stp     x14, x13, [x2, #208]
        and     v12.16b, v8.16b, v31.16b
        ldp     x13, x14, [x0, #240]
        sub     x15, x8, x5
        and     v13.16b, v9.16b, v30.16b
        mul     x16, x13, x15
        smulh   x13, x13, x15
        and     v14.16b, v5.16b, v29.16b
        sub     x15, x7, x6
        ushr    v6.2d, v6.2d, #58
        mul     x17, x14, x15
        smulh   x14, x14, x15
        ushr    v7.2d, v7.2d, #58
        ldp     x15, x19, [x0, #320]
        sub     x20, x12, x9
        ushr    v8.2d, v8.2d, #58
        mul     x21, x15, x20
        ushl    v9.2d, v9.2d, v28.2d
        smulh   x15, x15, x20
        stp     x21, x16, [x2, #224]
        ushr    v5.2d, v5.2d, #58
        stp     x15, x13, [x2, #240]
        sub     x13, x11, x10
        ext     v5.16b, v9.16b, v5.16b, #8
        mul     x15, x19, x13
        add     v5.2d, v10.2d, v5.2d
        smulh   x13, x19, x13
        stp     x15, x17, [x2, #256]
        add     v6.2d, v11.2d, v6.2d
        stp     x13, x14, [x2, #272]
        ldp     x13, x14, [x0, #336]
        add     v7.2d, v12.2d, v7.2d
        sub     x5, x6, x5
        add     v8.2d, v13.2d, v8.2d
        mul     x6, x13, x5
        smulh   x5, x13, x5
        add     v9.2d, v14.2d, v9.2d
        sub     x7, x8, x7
        mul     x8, x14, x7
        shl     v5.2d, v5.2d, #3
        smulh   x7, x14, x7
        shl     v6.2d, v6.2d, #3
        ldp     x13, x14, [x0, #352]
        sub     x9, x10, x9
        shl     v7.2d, v7.2d, #3
        mul     x10, x13, x9
        smulh   x9, x13, x9
        shl     v8.2d, v8.2d, #3
        stp     x10, x6, [x2, #288]
        shl     v9.2d, v9.2d, #3
        stp     x9, x5, [x2, #304]
        sub     x5, x12, x11
        stp     q5, q6, [x4, #0]
        mul     x6, x14, x5
        smulh   x5, x14, x5
        stp     q7, q8, [x4, #32]
        stp     x6, x8, [x2, #320]
        str     q9, [x4, #64]
        stp     x5, x7, [x2, #336]
        eor     x2, x2, #1024
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL:
        CFI_START
        eor     x3, x2, #1024
        ldp     x5, x6, [x1]
        ldp     x7, x8, [x1, #16]
        ldp     x9, x10, [x1, #32]
        ldp     x11, x12, [x1, #48]
        ldr     x13, [x1, #64]
        ldp     x14, x15, [x0]
        mul     x16, x14, x5
        umulh   x14, x14, x5
        mul     x17, x15, x6
        umulh   x15, x15, x6
        stp     x16, x17, [x2, #-368]
        stp     x14, x15, [x2, #-352]
        ldp     x14, x15, [x0, #16]
        mul     x16, x14, x7
        umulh   x14, x14, x7
        mul     x17, x15, x8
        umulh   x15, x15, x8
        stp     x16, x17, [x2, #-336]
        stp     x14, x15, [x2, #-320]
        ldp     x14, x15, [x0, #32]
        ldp     q5, q6, [x3, #-368]
        mul     x16, x14, x9
        ldp     q7, q8, [x3, #-336]
        umulh   x14, x14, x9
        ldp     q9, q10, [x3, #-304]
        mul     x17, x15, x10
        ldp     q11, q12, [x3, #-272]
        umulh   x15, x15, x10
        ldur    q13, [x3, #-240]
        stp     x16, x17, [x2, #-304]
        ushr    v5.2d, v5.2d, #6
        stp     x14, x15, [x2, #-288]
        add     v5.2d, v5.2d, v6.2d
        ldp     x14, x15, [x0, #48]
        ushr    v7.2d, v7.2d, #6
        mul     x16, x14, x11
        add     v7.2d, v7.2d, v8.2d
        umulh   x14, x14, x11
        ushr    v9.2d, v9.2d, #6
        mul     x17, x15, x12
        add     v9.2d, v9.2d, v10.2d
        umulh   x15, x15, x12
        ushr    v11.2d, v11.2d, #6
        stp     x16, x17, [x2, #-272]
        add     v11.2d, v11.2d, v12.2d
        stp     x14, x15, [x2, #-256]
        ushl    v14.2d, v13.2d, v23.2d
        ldr     x14, [x0, #64]
        addp    v14.2d, v14.2d, v25.2d
        mul     x15, x14, x13
        zip2    v13.2d, v13.2d, v25.2d
        umulh   x14, x14, x13
        add     v11.2d, v11.2d, v14.2d
        stp     x15, x14, [x2, #-240]
        add     v15.2d, v9.2d, v11.2d
        ldp     x14, x15, [x0, #80]
        add     v7.2d, v7.2d, v9.2d
        sub     x16, x7, x5
        add     v7.2d, v7.2d, v11.2d
        mul     x17, x14, x16
        add     v5.2d, v5.2d, v7.2d
        smulh   x14, x14, x16
        addp    v9.2d, v5.2d, v5.2d
        sub     x16, x8, x6
        ext     v5.16b, v5.16b, v25.16b, #8
        mul     x19, x15, x16
        add     v5.2d, v9.2d, v5.2d
        smulh   x15, x15, x16
        add     v5.2d, v5.2d, v27.2d
        ldp     x16, x20, [x0, #160]
        add     v7.2d, v5.2d, v7.2d
        sub     x21, x11, x9
        add     v6.2d, v7.2d, v6.2d
        mul     x22, x16, x21
        add     v7.2d, v5.2d, v15.2d
        smulh   x16, x16, x21
        add     v7.2d, v7.2d, v8.2d
        sub     x21, x12, x10
        add     v8.2d, v5.2d, v11.2d
        mul     x23, x20, x21
        add     v8.2d, v8.2d, v10.2d
        smulh   x20, x20, x21
        add     v9.2d, v5.2d, v14.2d
        stp     x17, x23, [x2, #-224]
        add     v9.2d, v9.2d, v12.2d
        stp     x14, x20, [x2, #-208]
        add     v9.2d, v9.2d, v26.2d
        ldp     x14, x17, [x0, #176]
        zip1    v5.2d, v5.2d, v25.2d
        sub     x20, x13, x5
        add     v5.2d, v5.2d, v13.2d
        mul     x21, x14, x20
        ldp     q10, q11, [x3, #-160]
        smulh   x14, x14, x20
        ldp     q12, q13, [x3, #128]
        sub     x20, x13, x6
        ushr    v10.2d, v10.2d, #6
        usra    v10.2d, v12.2d, #6
        mul     x23, x17, x20
        add     v11.2d, v11.2d, v13.2d
        smulh   x17, x17, x20
        addp    v10.2d, v10.2d, v11.2d
        stp     x23, x22, [x2, #-192]
        ldp     q11, q12, [x3, #-192]
        stp     x17, x16, [x2, #-176]
        ushr    v11.2d, v11.2d, #6
        ldp     x16, x17, [x0, #112]
        ldp     q13, q14, [x3, #160]
        sub     x20, x11, x5
        usra    v11.2d, v13.2d, #6
        mul     x22, x16, x20
        add     v6.2d, v6.2d, v11.2d
        smulh   x16, x16, x20
        ldp     q11, q13, [x3, #192]
        sub     x20, x12, x6
        ushr    v11.2d, v11.2d, #6
        mul     x23, x17, x20
        ldp     q15, q16, [x3, #288]
        smulh   x17, x17, x20
        usra    v11.2d, v15.2d, #6
        stp     x21, x23, [x2, #-160]
        add     v6.2d, v6.2d, v11.2d
        stp     x14, x17, [x2, #-144]
        ldp     q11, q15, [x3, #-224]
        ldp     x14, x17, [x0, #224]
        usra    v12.2d, v11.2d, #6
        sub     x20, x13, x11
        ldp     q11, q17, [x3, #32]
        mul     x21, x14, x20
        usra    v14.2d, v11.2d, #6
        smulh   x14, x14, x20
        add     v11.2d, v12.2d, v14.2d
        stp     x19, x21, [x2, #-128]
        add     v7.2d, v7.2d, v11.2d
        stp     x15, x14, [x2, #-112]
        ldp     q11, q12, [x3, #224]
        sub     x14, x13, x12
        usra    v13.2d, v11.2d, #6
        mul     x15, x17, x14
        ldp     q11, q14, [x3, #256]
        smulh   x14, x17, x14
        usra    v16.2d, v11.2d, #6
        ldp     x17, x19, [x0, #272]
        add     v11.2d, v13.2d, v16.2d
        sub     x20, x12, x5
        add     v7.2d, v7.2d, v11.2d
        mul     x21, x17, x20
        ldp     q11, q13, [x3, #-128]
        smulh   x17, x17, x20
        usra    v15.2d, v11.2d, #6
        stp     x22, x21, [x2, #-96]
        ldp     q11, q16, [x3, #-32]
        stp     x16, x17, [x2, #-80]
        usra    v17.2d, v11.2d, #6
        sub     x16, x11, x6
        add     v11.2d, v15.2d, v17.2d
        mul     x17, x19, x16
        add     v8.2d, v8.2d, v11.2d
        smulh   x16, x19, x16
        ldp     q11, q15, [x3, #0]
        stp     x15, x17, [x2, #-64]
        usra    v12.2d, v11.2d, #6
        stp     x14, x16, [x2, #-48]
        ldp     q11, q17, [x3, #320]
        ldp     x14, x15, [x0, #96]
        usra    v14.2d, v11.2d, #6
        sub     x16, x9, x5
        add     v11.2d, v12.2d, v14.2d
        mul     x17, x14, x16
        add     v8.2d, v8.2d, v11.2d
        smulh   x14, x14, x16
        ldp     q11, q12, [x3, #-96]
        sub     x16, x10, x6
        usra    v13.2d, v11.2d, #6
        mul     x19, x15, x16
        ldp     q11, q14, [x3, #-64]
        smulh   x15, x15, x16
        usra    v16.2d, v11.2d, #6
        ldp     x16, x20, [x0, #256]
        add     v11.2d, v12.2d, v14.2d
        sub     x21, x10, x5
        add     v12.2d, v13.2d, v16.2d
        add     v9.2d, v9.2d, v12.2d
        mul     x22, x16, x21
        ldp     q12, q13, [x3, #64]
        smulh   x16, x16, x21
        usra    v15.2d, v12.2d, #6
        stp     x17, x22, [x2, #-32]
        add     v11.2d, v11.2d, v13.2d
        stp     x14, x16, [x2, #-16]
        ldp     q12, q13, [x3, #96]
        sub     x14, x9, x6
        usra    v17.2d, v12.2d, #6
        mul     x16, x20, x14
        add     v11.2d, v11.2d, v13.2d
        smulh   x14, x20, x14
        add     v12.2d, v15.2d, v17.2d
        ldp     x17, x20, [x0, #208]
        add     v9.2d, v9.2d, v12.2d
        sub     x21, x13, x9
        zip2    v12.2d, v11.2d, v10.2d
        mul     x22, x17, x21
        ushl    v12.2d, v12.2d, v24.2d
        smulh   x17, x17, x21
        add     v6.2d, v6.2d, v12.2d
        sub     x21, x13, x10
        add     v10.2d, v11.2d, v10.2d
        mul     x23, x20, x21
        add     v5.2d, v10.2d, v5.2d
        smulh   x20, x20, x21
        and     v10.16b, v6.16b, v31.16b
        stp     x23, x16, [x2]
        and     v11.16b, v7.16b, v31.16b
        stp     x20, x14, [x2, #16]
        and     v12.16b, v8.16b, v31.16b
        ldp     x14, x16, [x0, #192]
        and     v13.16b, v9.16b, v30.16b
        sub     x20, x13, x7
        and     v14.16b, v5.16b, v29.16b
        mul     x21, x14, x20
        ushr    v6.2d, v6.2d, #58
        smulh   x14, x14, x20
        ushr    v7.2d, v7.2d, #58
        sub     x13, x13, x8
        ushr    v8.2d, v8.2d, #58
        mul     x20, x16, x13
        ushl    v9.2d, v9.2d, v28.2d
        smulh   x13, x16, x13
        ushr    v5.2d, v5.2d, #58
        stp     x20, x22, [x2, #32]
        ext     v5.16b, v9.16b, v5.16b, #8
        stp     x13, x17, [x2, #48]
        add     v5.2d, v10.2d, v5.2d
        ldp     x13, x16, [x0, #288]
        add     v6.2d, v11.2d, v6.2d
        sub     x17, x10, x7
        add     v7.2d, v12.2d, v7.2d
        mul     x20, x13, x17
        add     v8.2d, v13.2d, v8.2d
        smulh   x13, x13, x17
        add     v9.2d, v14.2d, v9.2d
        stp     x19, x20, [x2, #64]
        shl     v5.2d, v5.2d, #3
        stp     x15, x13, [x2, #80]
        shl     v6.2d, v6.2d, #3
        sub     x13, x9, x8
        shl     v7.2d, v7.2d, #3
        mul     x15, x16, x13
        shl     v8.2d, v8.2d, #3
        smulh   x13, x16, x13
        shl     v9.2d, v9.2d, #3
        ldp     x16, x17, [x0, #128]
        stp     q5, q6, [x4, #0]
        sub     x19, x9, x7
        stp     q7, q8, [x4, #32]
        mul     x20, x16, x19
        str     q9, [x4, #64]
        smulh   x16, x16, x19
        ushl    v10.2d, v5.2d, v22.2d
        stp     x20, x15, [x2, #96]
        ushl    v11.2d, v6.2d, v22.2d
        stp     x16, x13, [x2, #112]
        ushl    v12.2d, v7.2d, v22.2d
        sub     x13, x10, x8
        ushl    v13.2d, v8.2d, v22.2d
        dup     v9.2d, v9.d[0]
        mul     x15, x17, x13
        ushl    v9.2d, v9.2d, v22.2d
        smulh   x13, x17, x13
        sub     v14.2d, v10.2d, v11.2d
        ldp     x16, x17, [x0, #144]
        sub     v15.2d, v10.2d, v12.2d
        sub     x19, x11, x7
        stp     q14, q15, [x4, #80]
        mul     x20, x16, x19
        sub     v14.2d, v10.2d, v13.2d
        smulh   x16, x16, x19
        sub     v15.2d, v11.2d, v12.2d
        stp     x15, x20, [x2, #128]
        stp     q14, q15, [x4, #112]
        stp     x13, x16, [x2, #144]
        sub     v14.2d, v11.2d, v13.2d
        sub     x13, x12, x8
        sub     v15.2d, v12.2d, v13.2d
        mul     x15, x17, x13
        stp     q14, q15, [x4, #144]
        smulh   x13, x17, x13
        sub     v10.2d, v10.2d, v9.2d
        ldp     x16, x17, [x0, #304]
        sub     v11.2d, v11.2d, v9.2d
        sub     x19, x12, x7
        stp     q10, q11, [x4, #176]
        mul     x20, x16, x19
        sub     v10.2d, v12.2d, v9.2d
        smulh   x16, x16, x19
        sub     v9.2d, v13.2d, v9.2d
        stp     x20, x21, [x2, #160]
        stp     q10, q9, [x4, #208]
        stp     x16, x14, [x2, #176]
        ext     v9.16b, v6.16b, v6.16b, #8
        sub     x14, x11, x8
        sub     v9.2d, v5.2d, v9.2d
        mul     x16, x17, x14
        ext     v10.16b, v7.16b, v7.16b, #8
        smulh   x14, x17, x14
        sub     v11.2d, v5.2d, v10.2d
        stp     x16, x15, [x2, #192]
        stp     q9, q11, [x4, #240]
        stp     x14, x13, [x2, #208]
        ext     v9.16b, v8.16b, v8.16b, #8
        ldp     x13, x14, [x0, #240]
        sub     v11.2d, v5.2d, v9.2d
        sub     x15, x8, x5
        sub     v10.2d, v6.2d, v10.2d
        mul     x16, x13, x15
        stp     q11, q10, [x4, #272]
        smulh   x13, x13, x15
        sub     v10.2d, v6.2d, v9.2d
        sub     x15, x7, x6
        shl     v10.2d, v10.2d, #1
        mul     x17, x14, x15
        sub     v9.2d, v7.2d, v9.2d
        smulh   x14, x14, x15
        shl     v9.2d, v9.2d, #1
        ldp     x15, x19, [x0, #320]
        stp     q10, q9, [x4, #304]
        sub     x20, x12, x9
        trn1    v9.2d, v5.2d, v6.2d
        mul     x21, x15, x20
        trn2    v5.2d, v5.2d, v6.2d
        smulh   x15, x15, x20
        sub     v5.2d, v9.2d, v5.2d
        stp     x21, x16, [x2, #224]
        trn1    v6.2d, v7.2d, v8.2d
        stp     x15, x13, [x2, #240]
        trn2    v7.2d, v7.2d, v8.2d
        sub     x13, x11, x10
        sub     v6.2d, v6.2d, v7.2d
        mul     x15, x19, x13
        shl     v6.2d, v6.2d, #1
        smulh   x13, x19, x13
        stp     q5, q6, [x4, #336]
        stp     x15, x17, [x2, #256]
        stp     x13, x14, [x2, #272]
        ldp     x13, x14, [x0, #336]
        sub     x5, x6, x5
        mul     x6, x13, x5
        smulh   x5, x13, x5
        sub     x7, x8, x7
        mul     x8, x14, x7
        smulh   x7, x14, x7
        ldp     x13, x14, [x0, #352]
        sub     x9, x10, x9
        mul     x10, x13, x9
        smulh   x9, x13, x9
        stp     x10, x6, [x2, #288]
        stp     x9, x5, [x2, #304]
        sub     x5, x12, x11
        mul     x6, x14, x5
        smulh   x5, x14, x5
        stp     x6, x8, [x2, #320]
        stp     x5, x7, [x2, #336]
        eor     x2, x2, #1024
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)

// ----------------------------------------------------------------------------
// Local subroutines for linear combinations of R-forms: cb_lin_bf
// computes X0 + X1 (to X4) and X0 - X1 (to X5), cb_lin1 the
// combination 2^s * X0 + X1 or 2^s * X0 - X1 (s = 0, 1 or 2)
// described by the record at X3 (to X4), and cb_lform extends the
// R-form at X5 to an L-form.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin_bf)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin_bf:
        CFI_START
        ldp     q0, q1, [x0, #0]
        ldp     q2, q3, [x0, #32]
        ldr     q4, [x0, #64]
        ldp     q5, q6, [x1, #0]
        ldp     q7, q8, [x1, #32]
        ldr     q9, [x1, #64]
        shl     v10.2d, v31.2d, #4
        shl     v11.2d, v30.2d, #4
        add     v12.2d, v0.2d, v5.2d
        sub     v0.2d, v0.2d, v5.2d
        add     v0.2d, v0.2d, v10.2d
        add     v5.2d, v1.2d, v6.2d
        sub     v1.2d, v1.2d, v6.2d
        add     v1.2d, v1.2d, v10.2d
        add     v6.2d, v2.2d, v7.2d
        sub     v2.2d, v2.2d, v7.2d
        add     v2.2d, v2.2d, v10.2d
        add     v7.2d, v3.2d, v8.2d
        sub     v3.2d, v3.2d, v8.2d
        add     v3.2d, v3.2d, v11.2d
        add     v8.2d, v4.2d, v9.2d
        sub     v4.2d, v4.2d, v9.2d
        add     v4.2d, v4.2d, v10.2d
        shl     v9.2d, v31.2d, #3
        shl     v10.2d, v30.2d, #3
        and     v11.16b, v12.16b, v9.16b
        and     v13.16b, v5.16b, v9.16b
        and     v14.16b, v6.16b, v9.16b
        and     v15.16b, v7.16b, v10.16b
        and     v16.16b, v8.16b, v9.16b
        sub     v12.2d, v12.2d, v11.2d
        sub     v5.2d, v5.2d, v13.2d
        sub     v6.2d, v6.2d, v14.2d
        sub     v7.2d, v7.2d, v15.2d
        sub     v8.2d, v8.2d, v16.2d
        usra    v13.2d, v12.2d, #58
        usra    v14.2d, v5.2d, #58
        usra    v15.2d, v6.2d, #58
        ushl    v5.2d, v7.2d, v28.2d
        ushr    v6.2d, v8.2d, #58
        add     v7.2d, v16.2d, v5.2d
        ext     v5.16b, v5.16b, v6.16b, #8
        add     v5.2d, v11.2d, v5.2d
        stp     q5, q13, [x4, #0]
        stp     q14, q15, [x4, #32]
        str     q7, [x4, #64]
        and     v5.16b, v0.16b, v9.16b
        and     v6.16b, v1.16b, v9.16b
        and     v7.16b, v2.16b, v9.16b
        and     v8.16b, v3.16b, v10.16b
        and     v9.16b, v4.16b, v9.16b
        sub     v0.2d, v0.2d, v5.2d
        sub     v1.2d, v1.2d, v6.2d
        sub     v2.2d, v2.2d, v7.2d
        sub     v3.2d, v3.2d, v8.2d
        sub     v4.2d, v4.2d, v9.2d
        usra    v6.2d, v0.2d, #58
        usra    v7.2d, v1.2d, #58
        usra    v8.2d, v2.2d, #58
        ushl    v0.2d, v3.2d, v28.2d
        ushr    v1.2d, v4.2d, #58
        add     v2.2d, v9.2d, v0.2d
        ext     v0.16b, v0.16b, v1.16b, #8
        add     v0.2d, v5.2d, v0.2d
        stp     q0, q6, [x5, #0]
        stp     q7, q8, [x5, #32]
        str     q2, [x5, #64]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin_bf)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin1)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin1:
        CFI_START
        ldp     q0, q1, [x3, #0]
        ldp     q2, q3, [x3, #32]
        ldp     q4, q5, [x0, #0]
        ldp     q6, q7, [x0, #32]
        ldr     q8, [x0, #64]
        ldp     q9, q10, [x1, #0]
        ldp     q11, q12, [x1, #32]
        ldr     q13, [x1, #64]
        ushl    v4.2d, v4.2d, v0.2d
        eor     v9.16b, v9.16b, v1.16b
        add     v4.2d, v4.2d, v9.2d
        add     v4.2d, v4.2d, v2.2d
        ushl    v5.2d, v5.2d, v0.2d
        eor     v9.16b, v10.16b, v1.16b
        add     v5.2d, v5.2d, v9.2d
        add     v5.2d, v5.2d, v2.2d
        ushl    v6.2d, v6.2d, v0.2d
        eor     v9.16b, v11.16b, v1.16b
        add     v6.2d, v6.2d, v9.2d
        add     v6.2d, v6.2d, v2.2d
        ushl    v7.2d, v7.2d, v0.2d
        eor     v9.16b, v12.16b, v1.16b
        add     v7.2d, v7.2d, v9.2d
        add     v3.2d, v7.2d, v3.2d
        ushl    v0.2d, v8.2d, v0.2d
        eor     v1.16b, v13.16b, v1.16b
        add     v0.2d, v0.2d, v1.2d
        add     v0.2d, v0.2d, v2.2d
        shl     v1.2d, v31.2d, #3
        shl     v2.2d, v30.2d, #3
        and     v7.16b, v4.16b, v1.16b
        and     v8.16b, v5.16b, v1.16b
        and     v9.16b, v6.16b, v1.16b
        and     v2.16b, v3.16b, v2.16b
        and     v1.16b, v0.16b, v1.16b
        sub     v4.2d, v4.2d, v7.2d
        sub     v5.2d, v5.2d, v8.2d
        sub     v6.2d, v6.2d, v9.2d
        sub     v3.2d, v3.2d, v2.2d
        sub     v0.2d, v0.2d, v1.2d
        usra    v8.2d, v4.2d, #58
        usra    v9.2d, v5.2d, #58
        usra    v2.2d, v6.2d, #58
        ushl    v3.2d, v3.2d, v28.2d
        ushr    v0.2d, v0.2d, #58
        add     v1.2d, v1.2d, v3.2d
        ext     v0.16b, v3.16b, v0.16b, #8
        add     v0.2d, v7.2d, v0.2d
        stp     q0, q8, [x4, #0]
        stp     q9, q2, [x4, #32]
        str     q1, [x4, #64]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin1)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lform)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lform:
        CFI_START
        ldp     q5, q6, [x5, #0]
        ldp     q7, q8, [x5, #32]
        ldr     q9, [x5, #64]
        ushl    v10.2d, v5.2d, v22.2d
        ushl    v11.2d, v6.2d, v22.2d
        ushl    v12.2d, v7.2d, v22.2d
        ushl    v13.2d, v8.2d, v22.2d
        dup     v9.2d, v9.d[0]
        ushl    v9.2d, v9.2d, v22.2d
        sub     v14.2d, v10.2d, v11.2d
        sub     v15.2d, v10.2d, v12.2d
        stp     q14, q15, [x5, #80]
        sub     v14.2d, v10.2d, v13.2d
        sub     v15.2d, v11.2d, v12.2d
        stp     q14, q15, [x5, #112]
        sub     v14.2d, v11.2d, v13.2d
        sub     v15.2d, v12.2d, v13.2d
        stp     q14, q15, [x5, #144]
        sub     v10.2d, v10.2d, v9.2d
        sub     v11.2d, v11.2d, v9.2d
        stp     q10, q11, [x5, #176]
        sub     v10.2d, v12.2d, v9.2d
        sub     v9.2d, v13.2d, v9.2d
        stp     q10, q9, [x5, #208]
        ext     v9.16b, v6.16b, v6.16b, #8
        sub     v9.2d, v5.2d, v9.2d
        ext     v10.16b, v7.16b, v7.16b, #8
        sub     v11.2d, v5.2d, v10.2d
        stp     q9, q11, [x5, #240]
        ext     v9.16b, v8.16b, v8.16b, #8
        sub     v11.2d, v5.2d, v9.2d
        sub     v10.2d, v6.2d, v10.2d
        stp     q11, q10, [x5, #272]
        sub     v10.2d, v6.2d, v9.2d
        shl     v10.2d, v10.2d, #1
        sub     v9.2d, v7.2d, v9.2d
        shl     v9.2d, v9.2d, #1
        stp     q10, q9, [x5, #304]
        trn1    v9.2d, v5.2d, v6.2d
        trn2    v5.2d, v5.2d, v6.2d
        sub     v5.2d, v9.2d, v5.2d
        trn1    v6.2d, v7.2d, v8.2d
        trn2    v7.2d, v7.2d, v8.2d
        sub     v6.2d, v6.2d, v7.2d
        shl     v6.2d, v6.2d, #1
        stp     q5, q6, [x5, #336]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lform)

// ----------------------------------------------------------------------------
// Local subroutine cb_main: X0 = output (X, N, Z) as R-forms, X1 =
// the looked-up table entries (16 columns of 8 R-forms, column j at
// X1 + 640 * (15 - j)), X2 = the read-only table; computes the
// columns of the comb.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_main)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_main:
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
        sub     x10, x9, #2, lsl #12
        sub     x10, x10, #384
        and     sp, x10, #0xfffffffffffff800
        add     x10, sp, #800
        str     x0, [x10]
        str     x2, [x10, #16]
        add     x9, sp, #720
        movi    v5.2d, #0
        stp     q5, q5, [x9]
        stp     q5, q5, [x9, #32]
        str     q5, [x9, #64]
        add     x10, x2, #160
        ldp     q5, q6, [x10, #0]
        ldp     q7, q16, [x10, #32]
        add     x9, sp, #864
        stp     q5, q6, [x9]
        stp     q7, q16, [x9, #32]
        ldp     q5, q6, [x10, #64]
        ldp     q7, q16, [x10, #96]
        add     x9, sp, #928
        stp     q5, q6, [x9]
        stp     q7, q16, [x9, #32]
        ldp     q5, q6, [x10, #128]
        ldp     q7, q16, [x10, #160]
        add     x9, sp, #1744
        stp     q5, q6, [x9]
        stp     q7, q16, [x9, #32]
        ldp     q5, q6, [x10, #192]
        ldp     q7, q16, [x10, #224]
        add     x9, sp, #1808
        stp     q5, q6, [x9]
        stp     q7, q16, [x9, #32]
        ldp     q5, q6, [x10, #256]
        ldp     q7, q16, [x10, #288]
        add     x9, sp, #1872
        stp     q5, q6, [x9]
        stp     q7, q16, [x9, #32]
        mov     x9, x2
        ldp     q22, q23, [x9, #0]
        ldp     q24, q25, [x9, #32]
        ldp     q26, q27, [x9, #64]
        ldp     q28, q29, [x9, #96]
        ldp     q30, q31, [x9, #128]
        movi    v0.2d, #0
        movi    v1.2d, #0
        movi    v2.2d, #0
        movi    v3.2d, #0
        movi    v4.2d, #0
        mov     x27, x1
        add     x28, sp, #1, lsl #12
        add     x28, x28, #2048
        mov     x26, #2
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_n1_1:
        add     x0, x27, #0
        add     x1, x27, #160
        add     x4, x28, #0
        add     x5, x28, #80
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin_bf)
        add     x5, x28, #80
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lform)
        add     x0, x27, #320
        add     x1, x27, #480
        add     x4, x28, #448
        add     x5, x28, #528
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin_bf)
        add     x5, x28, #528
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lform)
        add     x0, x27, #80
        add     x1, x27, #240
        add     x4, x28, #896
        add     x5, x28, #976
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin_bf)
        add     x0, x27, #400
        add     x1, x27, #560
        add     x4, x28, #1056
        add     x5, x28, #1136
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin_bf)
        add     x27, x27, #640
        add     x28, x28, #1216
        subs    x26, x26, #1
        b.ne    Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_n1_1
        mov     x24, x27
        add     x28, sp, #1, lsl #12
        add     x28, x28, #2048
        add     x27, sp, #2, lsl #12
        add     x25, sp, #1, lsl #12
        add     x25, x25, #3264
        add     x2, sp, #368
        add     x0, x28, #80
        add     x1, x28, #528
        add     x4, sp, #1936
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        add     x0, x28, #528
        add     x1, x28, #976
        add     x4, sp, #3568
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)
        add     x0, sp, #3568
        add     x1, sp, #3568
        add     x4, sp, #3936
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)
        add     x0, x28, #80
        add     x1, x28, #1136
        sub     x4, x27, #3888
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)
        sub     x0, x27, #3888
        add     x1, x28, #0
        sub     x4, x27, #3520
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)
        sub     x0, x27, #3888
        add     x1, x28, #448
        sub     x4, x27, #3152
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        add     x0, sp, #3936
        add     x1, sp, #3936
        sub     x4, x27, #3072
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        sub     x9, x27, #3152
        ldp     q5, q6, [x9]
        ldp     q7, q16, [x9, #32]
        ldr     q17, [x9, #64]
        shl     v18.2d, v31.2d, #4
        shl     v19.2d, v30.2d, #4
        sub     v0.2d, v18.2d, v5.2d
        sub     v1.2d, v18.2d, v6.2d
        sub     v2.2d, v18.2d, v7.2d
        sub     v3.2d, v19.2d, v16.2d
        sub     v4.2d, v18.2d, v17.2d
        sub     x0, x27, #3520
        sub     x1, x27, #3520
        sub     x4, x27, #2992
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m)
        sub     x9, x27, #3072
        ldp     q5, q6, [x9]
        ldp     q7, q16, [x9, #32]
        ldr     q17, [x9, #64]
        shl     v18.2d, v31.2d, #4
        shl     v19.2d, v30.2d, #4
        sub     v0.2d, v18.2d, v5.2d
        sub     v1.2d, v18.2d, v6.2d
        sub     v2.2d, v18.2d, v7.2d
        sub     v3.2d, v19.2d, v16.2d
        sub     v4.2d, v18.2d, v17.2d
        sub     x0, x27, #3888
        add     x1, sp, #3568
        sub     x4, x27, #2912
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m)
        sub     x0, x27, #2992
        sub     x1, x27, #3152
        add     x3, sp, #1744
        sub     x4, x27, #3888
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin1)
        add     x0, x25, #80
        add     x1, x25, #528
        sub     x4, x27, #2832
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)
        sub     x0, x27, #2912
        sub     x1, x27, #3072
        add     x3, sp, #1744
        sub     x4, x27, #3808
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin1)
        sub     x0, x27, #2992
        sub     x1, x27, #2912
        sub     x4, x27, #3728
        sub     x5, x27, #3648
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin_bf)
        sub     x0, x27, #2832
        add     x1, x28, #896
        sub     x4, x27, #2464
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)
        sub     x0, x27, #2832
        add     x1, x28, #1056
        sub     x4, x27, #3152
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        sub     x0, x27, #2464
        sub     x1, x27, #3648
        sub     x4, x27, #3072
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        add     x0, sp, #3936
        sub     x1, x27, #3888
        sub     x4, x27, #2992
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)
        sub     x9, x27, #3152
        ldp     q0, q1, [x9]
        ldp     q2, q3, [x9, #32]
        ldr     q4, [x9, #64]
        sub     x0, x27, #3520
        sub     x1, x27, #3808
        add     x4, sp, #3936
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m)
        sub     x9, x27, #3072
        ldp     q0, q1, [x9]
        ldp     q2, q3, [x9, #32]
        ldr     q4, [x9, #64]
        sub     x0, x27, #2992
        sub     x1, x27, #2992
        add     x4, sp, #4016
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m)
        add     x0, sp, #3568
        sub     x1, x27, #3648
        sub     x4, x27, #4096
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        add     x0, sp, #3936
        add     x1, sp, #4016
        add     x4, sp, #3568
        add     x5, sp, #3648
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin_bf)
        sub     x0, x27, #2464
        add     x1, sp, #3648
        add     x4, sp, #3728
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        sub     x0, x27, #4096
        add     x1, sp, #720
        add     x3, sp, #1872
        sub     x4, x27, #3648
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin1)
        sub     x5, x27, #3648
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lform)
        sub     x0, x27, #3648
        sub     x1, x27, #3728
        add     x4, sp, #3808
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)
        add     x0, sp, #3728
        add     x1, sp, #720
        add     x3, sp, #1808
        sub     x4, x27, #4016
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin1)
        sub     x5, x27, #4016
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lform)
        sub     x0, x27, #3648
        sub     x1, x27, #2992
        add     x4, sp, #3648
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        add     x0, sp, #3808
        add     x1, sp, #3808
        sub     x4, x27, #3648
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)
        add     x9, sp, #3648
        ldp     q5, q6, [x9]
        ldp     q7, q16, [x9, #32]
        ldr     q17, [x9, #64]
        shl     v18.2d, v31.2d, #4
        shl     v19.2d, v30.2d, #4
        sub     v0.2d, v18.2d, v5.2d
        sub     v1.2d, v18.2d, v6.2d
        sub     v2.2d, v18.2d, v7.2d
        sub     v3.2d, v19.2d, v16.2d
        sub     v4.2d, v18.2d, v17.2d
        sub     x0, x27, #4016
        add     x1, x25, #528
        add     x4, sp, #2304
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m)
        sub     x0, x27, #3648
        add     x1, sp, #3568
        add     x4, sp, #2832
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)
        add     x0, sp, #2304
        add     x1, sp, #3648
        add     x3, sp, #1744
        add     x4, sp, #3568
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin1)
        add     x0, x25, #80
        sub     x1, x27, #4016
        add     x4, sp, #3648
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        add     x0, x25, #80
        add     x1, sp, #2832
        add     x4, sp, #3200
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)
        add     x0, sp, #3808
        add     x1, sp, #3568
        add     x4, sp, #2464
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)
        add     x9, sp, #3648
        ldp     q0, q1, [x9]
        ldp     q2, q3, [x9, #32]
        ldr     q4, [x9, #64]
        mov     x26, #14
        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_n2_1:
        mov     x9, x28
        mov     x28, x25
        mov     x25, x9
        str     x26, [sp, #808]
        add     x0, sp, #2464
        add     x1, sp, #2464
        add     x4, sp, #2384
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m)
        add     x0, sp, #2832
        add     x1, x28, #976
        add     x4, sp, #3568
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)
        add     x0, x24, #0
        add     x1, x24, #160
        add     x4, x25, #0
        add     x5, x25, #80
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin_bf)
        add     x0, sp, #3200
        add     x1, x28, #1136
        add     x4, sp, #3936
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)
        add     x5, x25, #80
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lform)
        add     x0, sp, #3568
        add     x1, x28, #0
        sub     x4, x27, #3888
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)
        add     x0, x24, #320
        add     x1, x24, #480
        add     x4, x25, #448
        add     x5, x25, #528
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin_bf)
        add     x0, sp, #3568
        add     x1, x28, #448
        sub     x4, x27, #3520
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        add     x0, x24, #80
        add     x1, x24, #240
        add     x4, x25, #896
        add     x5, x25, #976
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin_bf)
        add     x0, sp, #3936
        add     x1, sp, #3936
        sub     x4, x27, #3440
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        add     x0, x24, #400
        add     x1, x24, #560
        add     x4, x25, #1056
        add     x5, x25, #1136
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin_bf)
        add     x24, x24, #640
        sub     x9, x27, #3520
        ldp     q5, q6, [x9]
        ldp     q7, q16, [x9, #32]
        ldr     q17, [x9, #64]
        shl     v18.2d, v31.2d, #4
        shl     v19.2d, v30.2d, #4
        sub     v0.2d, v18.2d, v5.2d
        sub     v1.2d, v18.2d, v6.2d
        sub     v2.2d, v18.2d, v7.2d
        sub     v3.2d, v19.2d, v16.2d
        sub     v4.2d, v18.2d, v17.2d
        sub     x0, x27, #3888
        sub     x1, x27, #3888
        sub     x4, x27, #3360
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m)
        sub     x9, x27, #3440
        ldp     q5, q6, [x9]
        ldp     q7, q16, [x9, #32]
        ldr     q17, [x9, #64]
        shl     v18.2d, v31.2d, #4
        shl     v19.2d, v30.2d, #4
        sub     v0.2d, v18.2d, v5.2d
        sub     v1.2d, v18.2d, v6.2d
        sub     v2.2d, v18.2d, v7.2d
        sub     v3.2d, v19.2d, v16.2d
        sub     v4.2d, v18.2d, v17.2d
        add     x0, sp, #3568
        add     x1, sp, #2464
        sub     x4, x27, #3280
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m)
        sub     x0, x27, #3360
        sub     x1, x27, #3520
        add     x3, sp, #1744
        add     x4, sp, #3568
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin1)
        sub     x0, x27, #3360
        add     x1, sp, #2304
        add     x4, sp, #3648
        sub     x5, x27, #3200
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin_bf)
        sub     x5, x27, #3200
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lform)
        add     x0, x25, #80
        add     x1, x25, #528
        sub     x4, x27, #2832
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)
        sub     x0, x27, #3280
        sub     x1, x27, #3440
        add     x3, sp, #1744
        add     x4, sp, #3728
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin1)
        sub     x0, x27, #3280
        add     x1, sp, #2304
        add     x4, sp, #3808
        sub     x5, x27, #3520
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin_bf)
        sub     x0, x27, #2832
        add     x1, x28, #896
        sub     x4, x27, #2464
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)
        sub     x0, x27, #2832
        add     x1, x28, #1056
        sub     x4, x27, #3440
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        sub     x0, x27, #3200
        sub     x1, x27, #3520
        sub     x4, x27, #3360
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        add     x0, sp, #3936
        add     x1, sp, #3568
        sub     x4, x27, #2832
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)
        sub     x9, x27, #3440
        ldp     q0, q1, [x9]
        ldp     q2, q3, [x9, #32]
        ldr     q4, [x9, #64]
        sub     x0, x27, #3888
        add     x1, sp, #3728
        add     x4, sp, #3568
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m)
        sub     x9, x27, #3360
        ldp     q0, q1, [x9]
        ldp     q2, q3, [x9, #32]
        ldr     q4, [x9, #64]
        sub     x0, x27, #2832
        sub     x1, x27, #2832
        add     x4, sp, #3728
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m)
        add     x0, sp, #3568
        add     x1, sp, #2384
        add     x4, sp, #3888
        add     x5, sp, #3968
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin_bf)
        add     x5, sp, #3968
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lform)
        add     x0, sp, #3968
        sub     x1, x27, #3520
        add     x4, sp, #3568
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        add     x0, sp, #3728
        add     x1, sp, #2384
        add     x4, sp, #3968
        add     x5, sp, #4048
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin_bf)
        sub     x0, x27, #3200
        add     x1, sp, #4048
        sub     x4, x27, #4064
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)
        add     x0, sp, #3568
        add     x1, sp, #720
        add     x3, sp, #1872
        sub     x4, x27, #3696
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin1)
        sub     x5, x27, #3696
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lform)
        sub     x0, x27, #3696
        add     x1, sp, #3648
        sub     x4, x27, #3328
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)
        sub     x0, x27, #3696
        add     x1, sp, #3808
        add     x4, sp, #3568
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        sub     x0, x27, #4064
        sub     x1, x27, #4064
        add     x4, sp, #3648
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        add     x9, sp, #3568
        ldp     q5, q6, [x9]
        ldp     q7, q16, [x9, #32]
        ldr     q17, [x9, #64]
        shl     v18.2d, v31.2d, #4
        shl     v19.2d, v30.2d, #4
        sub     v0.2d, v18.2d, v5.2d
        sub     v1.2d, v18.2d, v6.2d
        sub     v2.2d, v18.2d, v7.2d
        sub     v3.2d, v19.2d, v16.2d
        sub     v4.2d, v18.2d, v17.2d
        sub     x0, x27, #3328
        sub     x1, x27, #3328
        add     x4, sp, #3728
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m)
        add     x9, sp, #3648
        ldp     q5, q6, [x9]
        ldp     q7, q16, [x9, #32]
        ldr     q17, [x9, #64]
        shl     v18.2d, v31.2d, #4
        shl     v19.2d, v30.2d, #4
        sub     v0.2d, v18.2d, v5.2d
        sub     v1.2d, v18.2d, v6.2d
        sub     v2.2d, v18.2d, v7.2d
        sub     v3.2d, v19.2d, v16.2d
        sub     v4.2d, v18.2d, v17.2d
        sub     x0, x27, #3696
        sub     x1, x27, #2832
        add     x4, sp, #3808
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m)
        add     x0, sp, #3728
        add     x1, sp, #3568
        add     x3, sp, #1744
        add     x4, sp, #4048
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin1)
        add     x0, sp, #2464
        sub     x1, x27, #2832
        sub     x4, x27, #3696
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)
        add     x0, sp, #3808
        add     x1, sp, #3648
        add     x3, sp, #1744
        add     x4, sp, #3568
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin1)
        add     x0, sp, #3728
        add     x1, sp, #3808
        add     x4, sp, #3648
        sub     x5, x27, #2960
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin_bf)
        sub     x5, x27, #2960
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lform)
        sub     x0, x27, #3696
        add     x1, sp, #3888
        add     x4, sp, #3728
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        sub     x0, x27, #3696
        add     x1, sp, #3968
        add     x4, sp, #3808
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        sub     x0, x27, #2960
        sub     x1, x27, #2464
        add     x4, sp, #3888
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        sub     x0, x27, #4064
        add     x1, sp, #4048
        sub     x4, x27, #3696
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)
        add     x9, sp, #3808
        ldp     q0, q1, [x9]
        ldp     q2, q3, [x9, #32]
        ldr     q4, [x9, #64]
        sub     x0, x27, #3328
        add     x1, sp, #3568
        add     x4, sp, #3968
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m)
        add     x9, sp, #3888
        ldp     q0, q1, [x9]
        ldp     q2, q3, [x9, #32]
        ldr     q4, [x9, #64]
        sub     x0, x27, #3696
        sub     x1, x27, #3696
        add     x4, sp, #3568
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m)
        sub     x0, x27, #2960
        add     x1, sp, #3728
        add     x4, sp, #3808
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        add     x0, sp, #3968
        add     x1, sp, #3568
        add     x4, sp, #3728
        add     x5, sp, #3888
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin_bf)
        sub     x0, x27, #2464
        add     x1, sp, #3888
        add     x4, sp, #3568
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        add     x0, sp, #3808
        add     x1, sp, #720
        add     x3, sp, #1872
        add     x4, sp, #3888
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin1)
        add     x5, sp, #3888
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lform)
        add     x0, sp, #3888
        add     x1, sp, #3648
        sub     x4, x27, #3328
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)
        add     x0, sp, #3568
        add     x1, sp, #720
        add     x3, sp, #1872
        sub     x4, x27, #2960
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin1)
        sub     x5, x27, #2960
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lform)
        add     x0, sp, #3888
        sub     x1, x27, #3696
        add     x4, sp, #3568
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        sub     x0, x27, #3328
        sub     x1, x27, #3328
        add     x4, sp, #3808
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)
        add     x9, sp, #3568
        ldp     q5, q6, [x9]
        ldp     q7, q16, [x9, #32]
        ldr     q17, [x9, #64]
        shl     v18.2d, v31.2d, #4
        shl     v19.2d, v30.2d, #4
        sub     v0.2d, v18.2d, v5.2d
        sub     v1.2d, v18.2d, v6.2d
        sub     v2.2d, v18.2d, v7.2d
        sub     v3.2d, v19.2d, v16.2d
        sub     v4.2d, v18.2d, v17.2d
        sub     x0, x27, #2960
        add     x1, x25, #528
        add     x4, sp, #2304
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m)
        add     x0, sp, #3808
        add     x1, sp, #3728
        add     x4, sp, #2832
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)
        add     x0, sp, #2304
        add     x1, sp, #3568
        add     x3, sp, #1744
        add     x4, sp, #3648
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin1)
        add     x0, x25, #80
        sub     x1, x27, #2960
        add     x4, sp, #3568
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        add     x0, x25, #80
        add     x1, sp, #2832
        add     x4, sp, #3200
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)
        sub     x0, x27, #3328
        add     x1, sp, #3648
        add     x4, sp, #2464
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)
        add     x9, sp, #3568
        ldp     q0, q1, [x9]
        ldp     q2, q3, [x9, #32]
        ldr     q4, [x9, #64]
        ldr     x26, [sp, #808]
        subs    x26, x26, #1
        b.ne    Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_n2_1
        mov     x9, x28
        mov     x28, x25
        mov     x25, x9
        add     x0, sp, #2464
        add     x1, sp, #2464
        add     x4, sp, #2384
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m)
        add     x0, sp, #2832
        add     x1, x28, #976
        add     x4, sp, #3568
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)
        add     x0, sp, #3200
        add     x1, x28, #1136
        add     x4, sp, #3936
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)
        add     x0, sp, #3568
        add     x1, x28, #0
        sub     x4, x27, #3888
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)
        add     x0, sp, #3568
        add     x1, x28, #448
        sub     x4, x27, #3520
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        add     x0, sp, #3936
        add     x1, sp, #3936
        sub     x4, x27, #3440
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        sub     x9, x27, #3520
        ldp     q5, q6, [x9]
        ldp     q7, q16, [x9, #32]
        ldr     q17, [x9, #64]
        shl     v18.2d, v31.2d, #4
        shl     v19.2d, v30.2d, #4
        sub     v0.2d, v18.2d, v5.2d
        sub     v1.2d, v18.2d, v6.2d
        sub     v2.2d, v18.2d, v7.2d
        sub     v3.2d, v19.2d, v16.2d
        sub     v4.2d, v18.2d, v17.2d
        sub     x0, x27, #3888
        sub     x1, x27, #3888
        sub     x4, x27, #3360
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m)
        sub     x9, x27, #3440
        ldp     q5, q6, [x9]
        ldp     q7, q16, [x9, #32]
        ldr     q17, [x9, #64]
        shl     v18.2d, v31.2d, #4
        shl     v19.2d, v30.2d, #4
        sub     v0.2d, v18.2d, v5.2d
        sub     v1.2d, v18.2d, v6.2d
        sub     v2.2d, v18.2d, v7.2d
        sub     v3.2d, v19.2d, v16.2d
        sub     v4.2d, v18.2d, v17.2d
        add     x0, sp, #3568
        add     x1, sp, #2464
        sub     x4, x27, #3280
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m)
        sub     x0, x27, #3360
        sub     x1, x27, #3520
        add     x3, sp, #1744
        add     x4, sp, #3568
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin1)
        sub     x0, x27, #3360
        add     x1, sp, #2304
        add     x4, sp, #3648
        sub     x5, x27, #3200
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin_bf)
        sub     x5, x27, #3200
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lform)
        add     x0, sp, #1936
        add     x1, sp, #1936
        sub     x4, x27, #2832
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)
        sub     x0, x27, #3280
        sub     x1, x27, #3440
        add     x3, sp, #1744
        add     x4, sp, #3728
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin1)
        sub     x0, x27, #3280
        add     x1, sp, #2304
        add     x4, sp, #3808
        sub     x5, x27, #3520
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin_bf)
        sub     x0, x27, #2832
        add     x1, x28, #896
        add     x4, sp, #1936
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        sub     x0, x27, #2832
        add     x1, x28, #1056
        sub     x4, x27, #3440
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        sub     x0, x27, #3200
        sub     x1, x27, #3520
        sub     x4, x27, #3360
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        add     x0, sp, #3936
        add     x1, sp, #3568
        sub     x4, x27, #2832
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)
        sub     x9, x27, #3440
        ldp     q0, q1, [x9]
        ldp     q2, q3, [x9, #32]
        ldr     q4, [x9, #64]
        sub     x0, x27, #3888
        add     x1, sp, #3728
        add     x4, sp, #3568
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m)
        sub     x9, x27, #3360
        ldp     q0, q1, [x9]
        ldp     q2, q3, [x9, #32]
        ldr     q4, [x9, #64]
        sub     x0, x27, #2832
        sub     x1, x27, #2832
        add     x4, sp, #3728
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m)
        add     x0, sp, #3568
        add     x1, sp, #2384
        add     x4, sp, #3888
        add     x5, sp, #3968
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin_bf)
        add     x5, sp, #3968
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lform)
        add     x0, sp, #3968
        sub     x1, x27, #3520
        add     x4, sp, #3568
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        add     x0, sp, #3728
        add     x1, sp, #2384
        add     x4, sp, #3968
        add     x5, sp, #4048
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin_bf)
        sub     x0, x27, #3200
        add     x1, sp, #4048
        sub     x4, x27, #4064
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)
        add     x0, sp, #3568
        add     x1, sp, #720
        add     x3, sp, #1872
        sub     x4, x27, #3696
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin1)
        sub     x5, x27, #3696
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lform)
        sub     x0, x27, #3696
        add     x1, sp, #3648
        sub     x4, x27, #3328
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)
        sub     x0, x27, #3696
        add     x1, sp, #3808
        add     x4, sp, #3568
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        sub     x0, x27, #4064
        sub     x1, x27, #4064
        add     x4, sp, #3648
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        add     x9, sp, #3568
        ldp     q5, q6, [x9]
        ldp     q7, q16, [x9, #32]
        ldr     q17, [x9, #64]
        shl     v18.2d, v31.2d, #4
        shl     v19.2d, v30.2d, #4
        sub     v0.2d, v18.2d, v5.2d
        sub     v1.2d, v18.2d, v6.2d
        sub     v2.2d, v18.2d, v7.2d
        sub     v3.2d, v19.2d, v16.2d
        sub     v4.2d, v18.2d, v17.2d
        sub     x0, x27, #3328
        sub     x1, x27, #3328
        add     x4, sp, #3728
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m)
        add     x9, sp, #3648
        ldp     q5, q6, [x9]
        ldp     q7, q16, [x9, #32]
        ldr     q17, [x9, #64]
        shl     v18.2d, v31.2d, #4
        shl     v19.2d, v30.2d, #4
        sub     v0.2d, v18.2d, v5.2d
        sub     v1.2d, v18.2d, v6.2d
        sub     v2.2d, v18.2d, v7.2d
        sub     v3.2d, v19.2d, v16.2d
        sub     v4.2d, v18.2d, v17.2d
        sub     x0, x27, #3696
        sub     x1, x27, #2832
        add     x4, sp, #3808
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m)
        add     x0, sp, #3728
        add     x1, sp, #3568
        add     x3, sp, #1744
        add     x4, sp, #4048
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin1)
        add     x0, sp, #2464
        sub     x1, x27, #2832
        sub     x4, x27, #3696
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)
        add     x0, sp, #3808
        add     x1, sp, #3648
        add     x3, sp, #1744
        add     x4, sp, #3568
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin1)
        add     x0, sp, #3728
        add     x1, sp, #3808
        add     x4, sp, #3648
        sub     x5, x27, #2960
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin_bf)
        sub     x5, x27, #2960
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lform)
        sub     x0, x27, #3696
        add     x1, sp, #3888
        add     x4, sp, #3728
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        sub     x0, x27, #3696
        add     x1, sp, #3968
        add     x4, sp, #3808
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        sub     x0, x27, #2960
        sub     x1, x27, #2960
        add     x4, sp, #3888
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        sub     x0, x27, #4064
        add     x1, sp, #4048
        add     x4, sp, #3968
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        add     x9, sp, #3808
        ldp     q0, q1, [x9]
        ldp     q2, q3, [x9, #32]
        ldr     q4, [x9, #64]
        sub     x0, x27, #3328
        add     x1, sp, #3568
        add     x4, sp, #4048
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m)
        add     x0, sp, #3968
        add     x1, sp, #720
        add     x3, sp, #1872
        sub     x4, x27, #4064
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin1)
        sub     x5, x27, #4064
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lform)
        add     x9, sp, #3888
        ldp     q0, q1, [x9]
        ldp     q2, q3, [x9, #32]
        ldr     q4, [x9, #64]
        sub     x0, x27, #4064
        add     x1, sp, #3648
        add     x4, sp, #3568
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m)
        sub     x0, x27, #4064
        sub     x1, x27, #2960
        add     x4, sp, #3648
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        add     x0, sp, #4048
        add     x1, sp, #3568
        add     x4, sp, #3808
        sub     x5, x27, #4064
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin_bf)
        sub     x5, x27, #4064
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lform)
        sub     x0, x27, #4064
        sub     x1, x27, #4064
        sub     x4, x27, #3696
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_mL)
        add     x9, sp, #3648
        ldp     q5, q6, [x9]
        ldp     q7, q16, [x9, #32]
        ldr     q17, [x9, #64]
        shl     v18.2d, v31.2d, #4
        shl     v19.2d, v30.2d, #4
        sub     v0.2d, v18.2d, v5.2d
        sub     v1.2d, v18.2d, v6.2d
        sub     v2.2d, v18.2d, v7.2d
        sub     v3.2d, v19.2d, v16.2d
        sub     v4.2d, v18.2d, v17.2d
        sub     x0, x27, #3696
        add     x1, sp, #3808
        add     x4, sp, #2304
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m)
        sub     x0, x27, #2960
        add     x1, sp, #3728
        add     x4, sp, #3568
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        add     x0, sp, #2304
        add     x1, sp, #3648
        add     x3, sp, #1744
        add     x4, sp, #3728
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin1)
        sub     x0, x27, #4064
        add     x1, sp, #3728
        add     x4, sp, #3648
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m0)
        add     x0, sp, #3648
        add     x1, sp, #720
        add     x3, sp, #1872
        add     x4, sp, #3728
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lin1)
        add     x9, sp, #3568
        ldp     q0, q1, [x9]
        ldp     q2, q3, [x9, #32]
        ldr     q4, [x9, #64]
        add     x0, sp, #1936
        add     x1, sp, #1936
        add     x4, sp, #2384
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_leaf_m)
        add     x9, sp, #800
        ldr     x0, [x9]
        add     x10, sp, #2304
        ldp     q5, q6, [x10]
        ldp     q7, q16, [x10, #32]
        ldr     q17, [x10, #64]
        stp     q5, q6, [x0, #0]
        stp     q7, q16, [x0, #32]
        str     q17, [x0, #64]
        add     x10, sp, #2384
        ldp     q5, q6, [x10]
        ldp     q7, q16, [x10, #32]
        ldr     q17, [x10, #64]
        stp     q5, q6, [x0, #80]
        stp     q7, q16, [x0, #112]
        str     q17, [x0, #144]
        add     x10, sp, #3728
        ldp     q5, q6, [x10]
        ldp     q7, q16, [x10, #32]
        ldr     q17, [x10, #64]
        stp     q5, q6, [x0, #160]
        stp     q7, q16, [x0, #192]
        str     q17, [x0, #224]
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

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_main)

// ----------------------------------------------------------------------------
// Local subroutine cb_lookup: X0 = output (as for the input of
// cb_main), X1 = the lookup controls, X2 = the byte-plane table.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lookup)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lookup:
        CFI_START
        CFI_PUSH2N(d8,d9,64)
        CFI_STACKSAVE2X(d10,d11,16,24)
        CFI_STACKSAVE2X(d12,d13,32,40)
        CFI_STACKSAVE2X(d14,d15,48,56)
        mov     x6, x0
        mov     x7, x1
        mov     x5, #3
        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_c4l_tab:
        ldr     q8, [x7]
        ldr     q5, [x7, #64]
        movi    v4.16b, #32
        sub     v9.16b, v8.16b, v4.16b
        sub     v10.16b, v9.16b, v4.16b
        sub     v11.16b, v10.16b, v4.16b
        movi    v6.16b, #0xf8
        movi    v7.16b, #0x1f
        and     v6.16b, v6.16b, v5.16b
        and     v7.16b, v7.16b, v5.16b
        mov     x3, x6
        mov     x4, #4
        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_c4l_a_x:
        ldp     q0, q1, [x2, #0]
        tbl     v16.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #32]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v16.16b, v16.16b, v4.16b
        ldp     q0, q1, [x2, #64]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v16.16b, v16.16b, v4.16b
        ldp     q2, q3, [x2, #96]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v16.16b, v16.16b, v4.16b
        ldp     q0, q1, [x2, #128]
        tbl     v17.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #160]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v17.16b, v17.16b, v4.16b
        ldp     q0, q1, [x2, #192]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v17.16b, v17.16b, v4.16b
        ldp     q2, q3, [x2, #224]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v17.16b, v17.16b, v4.16b
        ldp     q0, q1, [x2, #256]
        tbl     v18.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #288]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v18.16b, v18.16b, v4.16b
        ldp     q0, q1, [x2, #320]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v18.16b, v18.16b, v4.16b
        ldp     q2, q3, [x2, #352]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v18.16b, v18.16b, v4.16b
        ldp     q0, q1, [x2, #384]
        tbl     v19.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #416]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v19.16b, v19.16b, v4.16b
        ldp     q0, q1, [x2, #448]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v19.16b, v19.16b, v4.16b
        ldp     q2, q3, [x2, #480]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v19.16b, v19.16b, v4.16b
        ldp     q0, q1, [x2, #512]
        tbl     v20.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #544]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v20.16b, v20.16b, v4.16b
        ldp     q0, q1, [x2, #576]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v20.16b, v20.16b, v4.16b
        ldp     q2, q3, [x2, #608]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v20.16b, v20.16b, v4.16b
        ldp     q0, q1, [x2, #640]
        tbl     v21.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #672]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v21.16b, v21.16b, v4.16b
        ldp     q0, q1, [x2, #704]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v21.16b, v21.16b, v4.16b
        ldp     q2, q3, [x2, #736]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v21.16b, v21.16b, v4.16b
        ldp     q0, q1, [x2, #768]
        tbl     v22.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #800]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v22.16b, v22.16b, v4.16b
        ldp     q0, q1, [x2, #832]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v22.16b, v22.16b, v4.16b
        ldp     q2, q3, [x2, #864]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v22.16b, v22.16b, v4.16b
        ldp     q0, q1, [x2, #896]
        tbl     v23.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #928]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v23.16b, v23.16b, v4.16b
        ldp     q0, q1, [x2, #960]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v23.16b, v23.16b, v4.16b
        ldp     q2, q3, [x2, #992]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v23.16b, v23.16b, v4.16b
        add     x2, x2, #1024
        ldp     q0, q1, [x2, #0]
        tbl     v24.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #32]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v24.16b, v24.16b, v4.16b
        ldp     q0, q1, [x2, #64]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v24.16b, v24.16b, v4.16b
        ldp     q2, q3, [x2, #96]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v24.16b, v24.16b, v4.16b
        ldp     q0, q1, [x2, #128]
        tbl     v25.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #160]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v25.16b, v25.16b, v4.16b
        ldp     q0, q1, [x2, #192]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v25.16b, v25.16b, v4.16b
        ldp     q2, q3, [x2, #224]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v25.16b, v25.16b, v4.16b
        ldp     q0, q1, [x2, #256]
        tbl     v26.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #288]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v26.16b, v26.16b, v4.16b
        ldp     q0, q1, [x2, #320]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v26.16b, v26.16b, v4.16b
        ldp     q2, q3, [x2, #352]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v26.16b, v26.16b, v4.16b
        ldp     q0, q1, [x2, #384]
        tbl     v27.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #416]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v27.16b, v27.16b, v4.16b
        ldp     q0, q1, [x2, #448]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v27.16b, v27.16b, v4.16b
        ldp     q2, q3, [x2, #480]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v27.16b, v27.16b, v4.16b
        ldp     q0, q1, [x2, #512]
        tbl     v28.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #544]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v28.16b, v28.16b, v4.16b
        ldp     q0, q1, [x2, #576]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v28.16b, v28.16b, v4.16b
        ldp     q2, q3, [x2, #608]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v28.16b, v28.16b, v4.16b
        ldp     q0, q1, [x2, #640]
        tbl     v29.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #672]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v29.16b, v29.16b, v4.16b
        ldp     q0, q1, [x2, #704]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v29.16b, v29.16b, v4.16b
        ldp     q2, q3, [x2, #736]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v29.16b, v29.16b, v4.16b
        ldp     q0, q1, [x2, #768]
        tbl     v30.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #800]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v30.16b, v30.16b, v4.16b
        ldp     q0, q1, [x2, #832]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v30.16b, v30.16b, v4.16b
        ldp     q2, q3, [x2, #864]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v30.16b, v30.16b, v4.16b
        ldp     q0, q1, [x2, #896]
        tbl     v31.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #928]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v31.16b, v31.16b, v4.16b
        ldp     q0, q1, [x2, #960]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v31.16b, v31.16b, v4.16b
        ldp     q2, q3, [x2, #992]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v31.16b, v31.16b, v4.16b
        add     x2, x2, #1024
        zip1    v4.16b, v16.16b, v17.16b
        zip2    v17.16b, v16.16b, v17.16b
        zip1    v16.16b, v18.16b, v19.16b
        zip2    v19.16b, v18.16b, v19.16b
        zip1    v18.16b, v20.16b, v21.16b
        zip2    v21.16b, v20.16b, v21.16b
        zip1    v20.16b, v22.16b, v23.16b
        zip2    v23.16b, v22.16b, v23.16b
        zip1    v22.16b, v24.16b, v25.16b
        zip2    v25.16b, v24.16b, v25.16b
        zip1    v24.16b, v26.16b, v27.16b
        zip2    v27.16b, v26.16b, v27.16b
        zip1    v26.16b, v28.16b, v29.16b
        zip2    v29.16b, v28.16b, v29.16b
        zip1    v28.16b, v30.16b, v31.16b
        zip2    v31.16b, v30.16b, v31.16b
        zip1    v30.8h, v4.8h, v16.8h
        zip2    v16.8h, v4.8h, v16.8h
        zip1    v4.8h, v18.8h, v20.8h
        zip2    v20.8h, v18.8h, v20.8h
        zip1    v18.8h, v22.8h, v24.8h
        zip2    v24.8h, v22.8h, v24.8h
        zip1    v22.8h, v26.8h, v28.8h
        zip2    v28.8h, v26.8h, v28.8h
        zip1    v26.8h, v17.8h, v19.8h
        zip2    v19.8h, v17.8h, v19.8h
        zip1    v17.8h, v21.8h, v23.8h
        zip2    v23.8h, v21.8h, v23.8h
        zip1    v21.8h, v25.8h, v27.8h
        zip2    v27.8h, v25.8h, v27.8h
        zip1    v25.8h, v29.8h, v31.8h
        zip2    v31.8h, v29.8h, v31.8h
        zip1    v29.4s, v30.4s, v4.4s
        zip2    v4.4s, v30.4s, v4.4s
        zip1    v30.4s, v18.4s, v22.4s
        zip2    v22.4s, v18.4s, v22.4s
        zip1    v18.4s, v16.4s, v20.4s
        zip2    v20.4s, v16.4s, v20.4s
        zip1    v16.4s, v24.4s, v28.4s
        zip2    v28.4s, v24.4s, v28.4s
        zip1    v24.4s, v26.4s, v17.4s
        zip2    v17.4s, v26.4s, v17.4s
        zip1    v26.4s, v21.4s, v25.4s
        zip2    v25.4s, v21.4s, v25.4s
        zip1    v21.4s, v19.4s, v23.4s
        zip2    v23.4s, v19.4s, v23.4s
        zip1    v19.4s, v27.4s, v31.4s
        zip2    v31.4s, v27.4s, v31.4s
        zip1    v27.2d, v29.2d, v30.2d
        zip2    v30.2d, v29.2d, v30.2d
        zip1    v29.2d, v4.2d, v22.2d
        zip2    v22.2d, v4.2d, v22.2d
        zip1    v4.2d, v18.2d, v16.2d
        zip2    v16.2d, v18.2d, v16.2d
        zip1    v18.2d, v20.2d, v28.2d
        zip2    v28.2d, v20.2d, v28.2d
        zip1    v20.2d, v24.2d, v26.2d
        zip2    v26.2d, v24.2d, v26.2d
        zip1    v24.2d, v17.2d, v25.2d
        zip2    v25.2d, v17.2d, v25.2d
        zip1    v17.2d, v21.2d, v19.2d
        zip2    v19.2d, v21.2d, v19.2d
        zip1    v21.2d, v23.2d, v31.2d
        zip2    v31.2d, v23.2d, v31.2d
        str     q27, [x3, #0]
        str     q30, [x3, #640]
        str     q29, [x3, #1280]
        str     q22, [x3, #1920]
        str     q4, [x3, #2560]
        str     q16, [x3, #3200]
        str     q18, [x3, #3840]
        str     q28, [x3, #4480]
        str     q20, [x3, #5120]
        str     q26, [x3, #5760]
        str     q24, [x3, #6400]
        str     q25, [x3, #7040]
        str     q17, [x3, #7680]
        str     q19, [x3, #8320]
        str     q21, [x3, #8960]
        str     q31, [x3, #9600]
        add     x3, x3, #16
        subs    x4, x4, #1
        bne     Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_c4l_a_x
        ldp     q0, q1, [x2, #0]
        tbl     v16.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #32]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v16.16b, v16.16b, v4.16b
        ldp     q0, q1, [x2, #64]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v16.16b, v16.16b, v4.16b
        ldp     q2, q3, [x2, #96]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v16.16b, v16.16b, v4.16b
        ldp     q0, q1, [x2, #128]
        tbl     v17.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #160]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v17.16b, v17.16b, v4.16b
        ldp     q0, q1, [x2, #192]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v17.16b, v17.16b, v4.16b
        ldp     q2, q3, [x2, #224]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v17.16b, v17.16b, v4.16b
        ldp     q0, q1, [x2, #256]
        tbl     v18.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #288]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v18.16b, v18.16b, v4.16b
        ldp     q0, q1, [x2, #320]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v18.16b, v18.16b, v4.16b
        ldp     q2, q3, [x2, #352]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v18.16b, v18.16b, v4.16b
        ldp     q0, q1, [x2, #384]
        tbl     v19.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #416]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v19.16b, v19.16b, v4.16b
        ldp     q0, q1, [x2, #448]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v19.16b, v19.16b, v4.16b
        ldp     q2, q3, [x2, #480]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v19.16b, v19.16b, v4.16b
        ldp     q0, q1, [x2, #512]
        tbl     v20.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #544]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v20.16b, v20.16b, v4.16b
        ldp     q0, q1, [x2, #576]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v20.16b, v20.16b, v4.16b
        ldp     q2, q3, [x2, #608]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v20.16b, v20.16b, v4.16b
        ldp     q0, q1, [x2, #640]
        tbl     v21.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #672]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v21.16b, v21.16b, v4.16b
        ldp     q0, q1, [x2, #704]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v21.16b, v21.16b, v4.16b
        ldp     q2, q3, [x2, #736]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v21.16b, v21.16b, v4.16b
        ldp     q0, q1, [x2, #768]
        tbl     v22.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #800]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v22.16b, v22.16b, v4.16b
        ldp     q0, q1, [x2, #832]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v22.16b, v22.16b, v4.16b
        ldp     q2, q3, [x2, #864]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v22.16b, v22.16b, v4.16b
        ldp     q0, q1, [x2, #896]
        tbl     v23.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #928]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v23.16b, v23.16b, v4.16b
        ldp     q0, q1, [x2, #960]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v23.16b, v23.16b, v4.16b
        ldp     q2, q3, [x2, #992]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v23.16b, v23.16b, v4.16b
        add     x2, x2, #1024
        ldp     q0, q1, [x2, #0]
        tbl     v24.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #32]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v24.16b, v24.16b, v4.16b
        ldp     q0, q1, [x2, #64]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v24.16b, v24.16b, v4.16b
        ldp     q2, q3, [x2, #96]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v24.16b, v24.16b, v4.16b
        eor     v24.16b, v24.16b, v6.16b
        ldp     q0, q1, [x2, #128]
        tbl     v25.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #160]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v25.16b, v25.16b, v4.16b
        ldp     q0, q1, [x2, #192]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v25.16b, v25.16b, v4.16b
        ldp     q2, q3, [x2, #224]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v25.16b, v25.16b, v4.16b
        eor     v25.16b, v25.16b, v5.16b
        ldp     q0, q1, [x2, #256]
        tbl     v26.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #288]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v26.16b, v26.16b, v4.16b
        ldp     q0, q1, [x2, #320]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v26.16b, v26.16b, v4.16b
        ldp     q2, q3, [x2, #352]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v26.16b, v26.16b, v4.16b
        eor     v26.16b, v26.16b, v5.16b
        ldp     q0, q1, [x2, #384]
        tbl     v27.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #416]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v27.16b, v27.16b, v4.16b
        ldp     q0, q1, [x2, #448]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v27.16b, v27.16b, v4.16b
        ldp     q2, q3, [x2, #480]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v27.16b, v27.16b, v4.16b
        eor     v27.16b, v27.16b, v5.16b
        ldp     q0, q1, [x2, #512]
        tbl     v28.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #544]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v28.16b, v28.16b, v4.16b
        ldp     q0, q1, [x2, #576]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v28.16b, v28.16b, v4.16b
        ldp     q2, q3, [x2, #608]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v28.16b, v28.16b, v4.16b
        eor     v28.16b, v28.16b, v5.16b
        ldp     q0, q1, [x2, #640]
        tbl     v29.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #672]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v29.16b, v29.16b, v4.16b
        ldp     q0, q1, [x2, #704]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v29.16b, v29.16b, v4.16b
        ldp     q2, q3, [x2, #736]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v29.16b, v29.16b, v4.16b
        eor     v29.16b, v29.16b, v5.16b
        ldp     q0, q1, [x2, #768]
        tbl     v30.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #800]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v30.16b, v30.16b, v4.16b
        ldp     q0, q1, [x2, #832]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v30.16b, v30.16b, v4.16b
        ldp     q2, q3, [x2, #864]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v30.16b, v30.16b, v4.16b
        eor     v30.16b, v30.16b, v5.16b
        ldp     q0, q1, [x2, #896]
        tbl     v31.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #928]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v31.16b, v31.16b, v4.16b
        ldp     q0, q1, [x2, #960]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v31.16b, v31.16b, v4.16b
        ldp     q2, q3, [x2, #992]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v31.16b, v31.16b, v4.16b
        eor     v31.16b, v31.16b, v7.16b
        add     x2, x2, #1024
        zip1    v4.16b, v16.16b, v17.16b
        zip2    v17.16b, v16.16b, v17.16b
        zip1    v16.16b, v18.16b, v19.16b
        zip2    v19.16b, v18.16b, v19.16b
        zip1    v18.16b, v20.16b, v21.16b
        zip2    v21.16b, v20.16b, v21.16b
        zip1    v20.16b, v22.16b, v23.16b
        zip2    v23.16b, v22.16b, v23.16b
        zip1    v22.16b, v24.16b, v25.16b
        zip2    v25.16b, v24.16b, v25.16b
        zip1    v24.16b, v26.16b, v27.16b
        zip2    v27.16b, v26.16b, v27.16b
        zip1    v26.16b, v28.16b, v29.16b
        zip2    v29.16b, v28.16b, v29.16b
        zip1    v28.16b, v30.16b, v31.16b
        zip2    v31.16b, v30.16b, v31.16b
        zip1    v30.8h, v4.8h, v16.8h
        zip2    v16.8h, v4.8h, v16.8h
        zip1    v4.8h, v18.8h, v20.8h
        zip2    v20.8h, v18.8h, v20.8h
        zip1    v18.8h, v22.8h, v24.8h
        zip2    v24.8h, v22.8h, v24.8h
        zip1    v22.8h, v26.8h, v28.8h
        zip2    v28.8h, v26.8h, v28.8h
        zip1    v26.8h, v17.8h, v19.8h
        zip2    v19.8h, v17.8h, v19.8h
        zip1    v17.8h, v21.8h, v23.8h
        zip2    v23.8h, v21.8h, v23.8h
        zip1    v21.8h, v25.8h, v27.8h
        zip2    v27.8h, v25.8h, v27.8h
        zip1    v25.8h, v29.8h, v31.8h
        zip2    v31.8h, v29.8h, v31.8h
        zip1    v29.4s, v30.4s, v4.4s
        zip2    v4.4s, v30.4s, v4.4s
        zip1    v30.4s, v18.4s, v22.4s
        zip2    v22.4s, v18.4s, v22.4s
        zip1    v18.4s, v16.4s, v20.4s
        zip2    v20.4s, v16.4s, v20.4s
        zip1    v16.4s, v24.4s, v28.4s
        zip2    v28.4s, v24.4s, v28.4s
        zip1    v24.4s, v26.4s, v17.4s
        zip2    v17.4s, v26.4s, v17.4s
        zip1    v26.4s, v21.4s, v25.4s
        zip2    v25.4s, v21.4s, v25.4s
        zip1    v21.4s, v19.4s, v23.4s
        zip2    v23.4s, v19.4s, v23.4s
        zip1    v19.4s, v27.4s, v31.4s
        zip2    v31.4s, v27.4s, v31.4s
        zip1    v27.2d, v29.2d, v30.2d
        zip2    v30.2d, v29.2d, v30.2d
        zip1    v29.2d, v4.2d, v22.2d
        zip2    v22.2d, v4.2d, v22.2d
        zip1    v4.2d, v18.2d, v16.2d
        zip2    v16.2d, v18.2d, v16.2d
        zip1    v18.2d, v20.2d, v28.2d
        zip2    v28.2d, v20.2d, v28.2d
        zip1    v20.2d, v24.2d, v26.2d
        zip2    v26.2d, v24.2d, v26.2d
        zip1    v24.2d, v17.2d, v25.2d
        zip2    v25.2d, v17.2d, v25.2d
        zip1    v17.2d, v21.2d, v19.2d
        zip2    v19.2d, v21.2d, v19.2d
        zip1    v21.2d, v23.2d, v31.2d
        zip2    v31.2d, v23.2d, v31.2d
        str     q27, [x6, #64]
        mov     d23, v27.d[1]
        str     d23, [x6, #144]
        str     q30, [x6, #704]
        mov     d23, v30.d[1]
        str     d23, [x6, #784]
        str     q29, [x6, #1344]
        mov     d23, v29.d[1]
        str     d23, [x6, #1424]
        str     q22, [x6, #1984]
        mov     d23, v22.d[1]
        str     d23, [x6, #2064]
        str     q4, [x6, #2624]
        mov     d23, v4.d[1]
        str     d23, [x6, #2704]
        str     q16, [x6, #3264]
        mov     d23, v16.d[1]
        str     d23, [x6, #3344]
        str     q18, [x6, #3904]
        mov     d23, v18.d[1]
        str     d23, [x6, #3984]
        str     q28, [x6, #4544]
        mov     d23, v28.d[1]
        str     d23, [x6, #4624]
        str     q20, [x6, #5184]
        mov     d23, v20.d[1]
        str     d23, [x6, #5264]
        str     q26, [x6, #5824]
        mov     d23, v26.d[1]
        str     d23, [x6, #5904]
        str     q24, [x6, #6464]
        mov     d23, v24.d[1]
        str     d23, [x6, #6544]
        str     q25, [x6, #7104]
        mov     d23, v25.d[1]
        str     d23, [x6, #7184]
        str     q17, [x6, #7744]
        mov     d23, v17.d[1]
        str     d23, [x6, #7824]
        str     q19, [x6, #8384]
        mov     d23, v19.d[1]
        str     d23, [x6, #8464]
        str     q21, [x6, #9024]
        mov     d23, v21.d[1]
        str     d23, [x6, #9104]
        str     q31, [x6, #9664]
        mov     d23, v31.d[1]
        str     d23, [x6, #9744]
        add     x3, x6, #80
        mov     x4, #3
        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_c4l_a_y:
        ldp     q0, q1, [x2, #0]
        tbl     v16.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #32]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v16.16b, v16.16b, v4.16b
        ldp     q0, q1, [x2, #64]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v16.16b, v16.16b, v4.16b
        ldp     q2, q3, [x2, #96]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v16.16b, v16.16b, v4.16b
        eor     v16.16b, v16.16b, v6.16b
        ldp     q0, q1, [x2, #128]
        tbl     v17.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #160]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v17.16b, v17.16b, v4.16b
        ldp     q0, q1, [x2, #192]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v17.16b, v17.16b, v4.16b
        ldp     q2, q3, [x2, #224]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v17.16b, v17.16b, v4.16b
        eor     v17.16b, v17.16b, v5.16b
        ldp     q0, q1, [x2, #256]
        tbl     v18.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #288]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v18.16b, v18.16b, v4.16b
        ldp     q0, q1, [x2, #320]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v18.16b, v18.16b, v4.16b
        ldp     q2, q3, [x2, #352]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v18.16b, v18.16b, v4.16b
        eor     v18.16b, v18.16b, v5.16b
        ldp     q0, q1, [x2, #384]
        tbl     v19.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #416]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v19.16b, v19.16b, v4.16b
        ldp     q0, q1, [x2, #448]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v19.16b, v19.16b, v4.16b
        ldp     q2, q3, [x2, #480]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v19.16b, v19.16b, v4.16b
        eor     v19.16b, v19.16b, v5.16b
        ldp     q0, q1, [x2, #512]
        tbl     v20.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #544]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v20.16b, v20.16b, v4.16b
        ldp     q0, q1, [x2, #576]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v20.16b, v20.16b, v4.16b
        ldp     q2, q3, [x2, #608]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v20.16b, v20.16b, v4.16b
        eor     v20.16b, v20.16b, v5.16b
        ldp     q0, q1, [x2, #640]
        tbl     v21.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #672]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v21.16b, v21.16b, v4.16b
        ldp     q0, q1, [x2, #704]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v21.16b, v21.16b, v4.16b
        ldp     q2, q3, [x2, #736]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v21.16b, v21.16b, v4.16b
        eor     v21.16b, v21.16b, v5.16b
        ldp     q0, q1, [x2, #768]
        tbl     v22.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #800]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v22.16b, v22.16b, v4.16b
        ldp     q0, q1, [x2, #832]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v22.16b, v22.16b, v4.16b
        ldp     q2, q3, [x2, #864]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v22.16b, v22.16b, v4.16b
        eor     v22.16b, v22.16b, v5.16b
        ldp     q0, q1, [x2, #896]
        tbl     v23.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #928]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v23.16b, v23.16b, v4.16b
        ldp     q0, q1, [x2, #960]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v23.16b, v23.16b, v4.16b
        ldp     q2, q3, [x2, #992]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v23.16b, v23.16b, v4.16b
        eor     v23.16b, v23.16b, v7.16b
        add     x2, x2, #1024
        ldp     q0, q1, [x2, #0]
        tbl     v24.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #32]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v24.16b, v24.16b, v4.16b
        ldp     q0, q1, [x2, #64]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v24.16b, v24.16b, v4.16b
        ldp     q2, q3, [x2, #96]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v24.16b, v24.16b, v4.16b
        eor     v24.16b, v24.16b, v6.16b
        ldp     q0, q1, [x2, #128]
        tbl     v25.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #160]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v25.16b, v25.16b, v4.16b
        ldp     q0, q1, [x2, #192]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v25.16b, v25.16b, v4.16b
        ldp     q2, q3, [x2, #224]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v25.16b, v25.16b, v4.16b
        eor     v25.16b, v25.16b, v5.16b
        ldp     q0, q1, [x2, #256]
        tbl     v26.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #288]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v26.16b, v26.16b, v4.16b
        ldp     q0, q1, [x2, #320]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v26.16b, v26.16b, v4.16b
        ldp     q2, q3, [x2, #352]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v26.16b, v26.16b, v4.16b
        eor     v26.16b, v26.16b, v5.16b
        ldp     q0, q1, [x2, #384]
        tbl     v27.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #416]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v27.16b, v27.16b, v4.16b
        ldp     q0, q1, [x2, #448]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v27.16b, v27.16b, v4.16b
        ldp     q2, q3, [x2, #480]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v27.16b, v27.16b, v4.16b
        eor     v27.16b, v27.16b, v5.16b
        ldp     q0, q1, [x2, #512]
        tbl     v28.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #544]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v28.16b, v28.16b, v4.16b
        ldp     q0, q1, [x2, #576]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v28.16b, v28.16b, v4.16b
        ldp     q2, q3, [x2, #608]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v28.16b, v28.16b, v4.16b
        eor     v28.16b, v28.16b, v5.16b
        ldp     q0, q1, [x2, #640]
        tbl     v29.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #672]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v29.16b, v29.16b, v4.16b
        ldp     q0, q1, [x2, #704]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v29.16b, v29.16b, v4.16b
        ldp     q2, q3, [x2, #736]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v29.16b, v29.16b, v4.16b
        eor     v29.16b, v29.16b, v5.16b
        ldp     q0, q1, [x2, #768]
        tbl     v30.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #800]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v30.16b, v30.16b, v4.16b
        ldp     q0, q1, [x2, #832]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v30.16b, v30.16b, v4.16b
        ldp     q2, q3, [x2, #864]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v30.16b, v30.16b, v4.16b
        eor     v30.16b, v30.16b, v5.16b
        ldp     q0, q1, [x2, #896]
        tbl     v31.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #928]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v31.16b, v31.16b, v4.16b
        ldp     q0, q1, [x2, #960]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v31.16b, v31.16b, v4.16b
        ldp     q2, q3, [x2, #992]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v31.16b, v31.16b, v4.16b
        eor     v31.16b, v31.16b, v7.16b
        add     x2, x2, #1024
        zip1    v4.16b, v16.16b, v17.16b
        zip2    v17.16b, v16.16b, v17.16b
        zip1    v16.16b, v18.16b, v19.16b
        zip2    v19.16b, v18.16b, v19.16b
        zip1    v18.16b, v20.16b, v21.16b
        zip2    v21.16b, v20.16b, v21.16b
        zip1    v20.16b, v22.16b, v23.16b
        zip2    v23.16b, v22.16b, v23.16b
        zip1    v22.16b, v24.16b, v25.16b
        zip2    v25.16b, v24.16b, v25.16b
        zip1    v24.16b, v26.16b, v27.16b
        zip2    v27.16b, v26.16b, v27.16b
        zip1    v26.16b, v28.16b, v29.16b
        zip2    v29.16b, v28.16b, v29.16b
        zip1    v28.16b, v30.16b, v31.16b
        zip2    v31.16b, v30.16b, v31.16b
        zip1    v30.8h, v4.8h, v16.8h
        zip2    v16.8h, v4.8h, v16.8h
        zip1    v4.8h, v18.8h, v20.8h
        zip2    v20.8h, v18.8h, v20.8h
        zip1    v18.8h, v22.8h, v24.8h
        zip2    v24.8h, v22.8h, v24.8h
        zip1    v22.8h, v26.8h, v28.8h
        zip2    v28.8h, v26.8h, v28.8h
        zip1    v26.8h, v17.8h, v19.8h
        zip2    v19.8h, v17.8h, v19.8h
        zip1    v17.8h, v21.8h, v23.8h
        zip2    v23.8h, v21.8h, v23.8h
        zip1    v21.8h, v25.8h, v27.8h
        zip2    v27.8h, v25.8h, v27.8h
        zip1    v25.8h, v29.8h, v31.8h
        zip2    v31.8h, v29.8h, v31.8h
        zip1    v29.4s, v30.4s, v4.4s
        zip2    v4.4s, v30.4s, v4.4s
        zip1    v30.4s, v18.4s, v22.4s
        zip2    v22.4s, v18.4s, v22.4s
        zip1    v18.4s, v16.4s, v20.4s
        zip2    v20.4s, v16.4s, v20.4s
        zip1    v16.4s, v24.4s, v28.4s
        zip2    v28.4s, v24.4s, v28.4s
        zip1    v24.4s, v26.4s, v17.4s
        zip2    v17.4s, v26.4s, v17.4s
        zip1    v26.4s, v21.4s, v25.4s
        zip2    v25.4s, v21.4s, v25.4s
        zip1    v21.4s, v19.4s, v23.4s
        zip2    v23.4s, v19.4s, v23.4s
        zip1    v19.4s, v27.4s, v31.4s
        zip2    v31.4s, v27.4s, v31.4s
        zip1    v27.2d, v29.2d, v30.2d
        zip2    v30.2d, v29.2d, v30.2d
        zip1    v29.2d, v4.2d, v22.2d
        zip2    v22.2d, v4.2d, v22.2d
        zip1    v4.2d, v18.2d, v16.2d
        zip2    v16.2d, v18.2d, v16.2d
        zip1    v18.2d, v20.2d, v28.2d
        zip2    v28.2d, v20.2d, v28.2d
        zip1    v20.2d, v24.2d, v26.2d
        zip2    v26.2d, v24.2d, v26.2d
        zip1    v24.2d, v17.2d, v25.2d
        zip2    v25.2d, v17.2d, v25.2d
        zip1    v17.2d, v21.2d, v19.2d
        zip2    v19.2d, v21.2d, v19.2d
        zip1    v21.2d, v23.2d, v31.2d
        zip2    v31.2d, v23.2d, v31.2d
        str     q27, [x3, #0]
        str     q30, [x3, #640]
        str     q29, [x3, #1280]
        str     q22, [x3, #1920]
        str     q4, [x3, #2560]
        str     q16, [x3, #3200]
        str     q18, [x3, #3840]
        str     q28, [x3, #4480]
        str     q20, [x3, #5120]
        str     q26, [x3, #5760]
        str     q24, [x3, #6400]
        str     q25, [x3, #7040]
        str     q17, [x3, #7680]
        str     q19, [x3, #8320]
        str     q21, [x3, #8960]
        str     q31, [x3, #9600]
        add     x3, x3, #16
        subs    x4, x4, #1
        bne     Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_c4l_a_y
        ldp     q0, q1, [x2, #0]
        tbl     v16.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #32]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v16.16b, v16.16b, v4.16b
        ldp     q0, q1, [x2, #64]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v16.16b, v16.16b, v4.16b
        ldp     q2, q3, [x2, #96]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v16.16b, v16.16b, v4.16b
        eor     v16.16b, v16.16b, v6.16b
        ldp     q0, q1, [x2, #128]
        tbl     v17.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #160]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v17.16b, v17.16b, v4.16b
        ldp     q0, q1, [x2, #192]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v17.16b, v17.16b, v4.16b
        ldp     q2, q3, [x2, #224]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v17.16b, v17.16b, v4.16b
        eor     v17.16b, v17.16b, v5.16b
        ldp     q0, q1, [x2, #256]
        tbl     v18.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #288]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v18.16b, v18.16b, v4.16b
        ldp     q0, q1, [x2, #320]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v18.16b, v18.16b, v4.16b
        ldp     q2, q3, [x2, #352]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v18.16b, v18.16b, v4.16b
        eor     v18.16b, v18.16b, v5.16b
        ldp     q0, q1, [x2, #384]
        tbl     v19.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #416]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v19.16b, v19.16b, v4.16b
        ldp     q0, q1, [x2, #448]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v19.16b, v19.16b, v4.16b
        ldp     q2, q3, [x2, #480]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v19.16b, v19.16b, v4.16b
        eor     v19.16b, v19.16b, v5.16b
        ldp     q0, q1, [x2, #512]
        tbl     v20.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #544]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v20.16b, v20.16b, v4.16b
        ldp     q0, q1, [x2, #576]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v20.16b, v20.16b, v4.16b
        ldp     q2, q3, [x2, #608]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v20.16b, v20.16b, v4.16b
        eor     v20.16b, v20.16b, v5.16b
        ldp     q0, q1, [x2, #640]
        tbl     v21.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #672]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v21.16b, v21.16b, v4.16b
        ldp     q0, q1, [x2, #704]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v21.16b, v21.16b, v4.16b
        ldp     q2, q3, [x2, #736]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v21.16b, v21.16b, v4.16b
        eor     v21.16b, v21.16b, v5.16b
        ldp     q0, q1, [x2, #768]
        tbl     v22.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #800]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v22.16b, v22.16b, v4.16b
        ldp     q0, q1, [x2, #832]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v22.16b, v22.16b, v4.16b
        ldp     q2, q3, [x2, #864]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v22.16b, v22.16b, v4.16b
        eor     v22.16b, v22.16b, v5.16b
        ldp     q0, q1, [x2, #896]
        tbl     v23.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #928]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v23.16b, v23.16b, v4.16b
        ldp     q0, q1, [x2, #960]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v23.16b, v23.16b, v4.16b
        ldp     q2, q3, [x2, #992]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v23.16b, v23.16b, v4.16b
        eor     v23.16b, v23.16b, v7.16b
        add     x2, x2, #1024
        ldp     q0, q1, [x2, #0]
        tbl     v24.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #32]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v24.16b, v24.16b, v4.16b
        ldp     q0, q1, [x2, #64]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v24.16b, v24.16b, v4.16b
        ldp     q2, q3, [x2, #96]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v24.16b, v24.16b, v4.16b
        eor     v24.16b, v24.16b, v6.16b
        ldp     q0, q1, [x2, #128]
        tbl     v25.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #160]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v25.16b, v25.16b, v4.16b
        ldp     q0, q1, [x2, #192]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v25.16b, v25.16b, v4.16b
        ldp     q2, q3, [x2, #224]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v25.16b, v25.16b, v4.16b
        eor     v25.16b, v25.16b, v5.16b
        ldp     q0, q1, [x2, #256]
        tbl     v26.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #288]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v26.16b, v26.16b, v4.16b
        ldp     q0, q1, [x2, #320]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v26.16b, v26.16b, v4.16b
        ldp     q2, q3, [x2, #352]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v26.16b, v26.16b, v4.16b
        eor     v26.16b, v26.16b, v5.16b
        ldp     q0, q1, [x2, #384]
        tbl     v27.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #416]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v27.16b, v27.16b, v4.16b
        ldp     q0, q1, [x2, #448]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v27.16b, v27.16b, v4.16b
        ldp     q2, q3, [x2, #480]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v27.16b, v27.16b, v4.16b
        eor     v27.16b, v27.16b, v5.16b
        ldp     q0, q1, [x2, #512]
        tbl     v28.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #544]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v28.16b, v28.16b, v4.16b
        ldp     q0, q1, [x2, #576]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v28.16b, v28.16b, v4.16b
        ldp     q2, q3, [x2, #608]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v28.16b, v28.16b, v4.16b
        eor     v28.16b, v28.16b, v5.16b
        ldp     q0, q1, [x2, #640]
        tbl     v29.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #672]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v29.16b, v29.16b, v4.16b
        ldp     q0, q1, [x2, #704]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v29.16b, v29.16b, v4.16b
        ldp     q2, q3, [x2, #736]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v29.16b, v29.16b, v4.16b
        eor     v29.16b, v29.16b, v5.16b
        ldp     q0, q1, [x2, #768]
        tbl     v30.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #800]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v30.16b, v30.16b, v4.16b
        ldp     q0, q1, [x2, #832]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v30.16b, v30.16b, v4.16b
        ldp     q2, q3, [x2, #864]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v30.16b, v30.16b, v4.16b
        eor     v30.16b, v30.16b, v5.16b
        ldp     q0, q1, [x2, #896]
        tbl     v31.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #928]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v31.16b, v31.16b, v4.16b
        ldp     q0, q1, [x2, #960]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v31.16b, v31.16b, v4.16b
        ldp     q2, q3, [x2, #992]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v31.16b, v31.16b, v4.16b
        movi    v4.16b, #0x0f
        and     v4.16b, v4.16b, v5.16b
        eor     v31.16b, v31.16b, v4.16b
        add     x2, x2, #1024
        zip1    v4.16b, v16.16b, v17.16b
        zip2    v17.16b, v16.16b, v17.16b
        zip1    v16.16b, v18.16b, v19.16b
        zip2    v19.16b, v18.16b, v19.16b
        zip1    v18.16b, v20.16b, v21.16b
        zip2    v21.16b, v20.16b, v21.16b
        zip1    v20.16b, v22.16b, v23.16b
        zip2    v23.16b, v22.16b, v23.16b
        zip1    v22.16b, v24.16b, v25.16b
        zip2    v25.16b, v24.16b, v25.16b
        zip1    v24.16b, v26.16b, v27.16b
        zip2    v27.16b, v26.16b, v27.16b
        zip1    v26.16b, v28.16b, v29.16b
        zip2    v29.16b, v28.16b, v29.16b
        zip1    v28.16b, v30.16b, v31.16b
        zip2    v31.16b, v30.16b, v31.16b
        zip1    v30.8h, v4.8h, v16.8h
        zip2    v16.8h, v4.8h, v16.8h
        zip1    v4.8h, v18.8h, v20.8h
        zip2    v20.8h, v18.8h, v20.8h
        zip1    v18.8h, v22.8h, v24.8h
        zip2    v24.8h, v22.8h, v24.8h
        zip1    v22.8h, v26.8h, v28.8h
        zip2    v28.8h, v26.8h, v28.8h
        zip1    v26.8h, v17.8h, v19.8h
        zip2    v19.8h, v17.8h, v19.8h
        zip1    v17.8h, v21.8h, v23.8h
        zip2    v23.8h, v21.8h, v23.8h
        zip1    v21.8h, v25.8h, v27.8h
        zip2    v27.8h, v25.8h, v27.8h
        zip1    v25.8h, v29.8h, v31.8h
        zip2    v31.8h, v29.8h, v31.8h
        zip1    v29.4s, v30.4s, v4.4s
        zip2    v4.4s, v30.4s, v4.4s
        zip1    v30.4s, v18.4s, v22.4s
        zip2    v22.4s, v18.4s, v22.4s
        zip1    v18.4s, v16.4s, v20.4s
        zip2    v20.4s, v16.4s, v20.4s
        zip1    v16.4s, v24.4s, v28.4s
        zip2    v28.4s, v24.4s, v28.4s
        zip1    v24.4s, v26.4s, v17.4s
        zip2    v17.4s, v26.4s, v17.4s
        zip1    v26.4s, v21.4s, v25.4s
        zip2    v25.4s, v21.4s, v25.4s
        zip1    v21.4s, v19.4s, v23.4s
        zip2    v23.4s, v19.4s, v23.4s
        zip1    v19.4s, v27.4s, v31.4s
        zip2    v31.4s, v27.4s, v31.4s
        zip1    v27.2d, v29.2d, v30.2d
        zip2    v30.2d, v29.2d, v30.2d
        zip1    v29.2d, v4.2d, v22.2d
        zip2    v22.2d, v4.2d, v22.2d
        zip1    v4.2d, v18.2d, v16.2d
        zip2    v16.2d, v18.2d, v16.2d
        zip1    v18.2d, v20.2d, v28.2d
        zip2    v28.2d, v20.2d, v28.2d
        zip1    v20.2d, v24.2d, v26.2d
        zip2    v26.2d, v24.2d, v26.2d
        zip1    v24.2d, v17.2d, v25.2d
        zip2    v25.2d, v17.2d, v25.2d
        zip1    v17.2d, v21.2d, v19.2d
        zip2    v19.2d, v21.2d, v19.2d
        zip1    v21.2d, v23.2d, v31.2d
        zip2    v31.2d, v23.2d, v31.2d
        str     q27, [x3, #0]
        str     q30, [x3, #640]
        str     q29, [x3, #1280]
        str     q22, [x3, #1920]
        str     q4, [x3, #2560]
        str     q16, [x3, #3200]
        str     q18, [x3, #3840]
        str     q28, [x3, #4480]
        str     q20, [x3, #5120]
        str     q26, [x3, #5760]
        str     q24, [x3, #6400]
        str     q25, [x3, #7040]
        str     q17, [x3, #7680]
        str     q19, [x3, #8320]
        str     q21, [x3, #8960]
        str     q31, [x3, #9600]
        add     x6, x6, #160
        add     x7, x7, #16
        subs    x5, x5, #1
        bne     Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_c4l_tab
        ldr     q8, [x7]
        ldr     q5, [x7, #64]
        movi    v4.16b, #32
        sub     v9.16b, v8.16b, v4.16b
        sub     v10.16b, v9.16b, v4.16b
        sub     v11.16b, v10.16b, v4.16b
        sub     v12.16b, v11.16b, v4.16b
        sub     v13.16b, v12.16b, v4.16b
        sub     v14.16b, v13.16b, v4.16b
        sub     v15.16b, v14.16b, v4.16b
        movi    v6.16b, #0xf8
        movi    v7.16b, #0x1f
        and     v6.16b, v6.16b, v5.16b
        and     v7.16b, v7.16b, v5.16b
        mov     x3, x6
        mov     x4, #4
        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_c4l_b_x:
        ldp     q0, q1, [x2, #0]
        tbl     v16.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #32]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v16.16b, v16.16b, v4.16b
        ldp     q0, q1, [x2, #64]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v16.16b, v16.16b, v4.16b
        ldp     q2, q3, [x2, #96]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v16.16b, v16.16b, v4.16b
        ldp     q0, q1, [x2, #128]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v16.16b, v16.16b, v4.16b
        ldp     q2, q3, [x2, #160]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v16.16b, v16.16b, v4.16b
        ldp     q0, q1, [x2, #192]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v16.16b, v16.16b, v4.16b
        ldp     q2, q3, [x2, #224]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v16.16b, v16.16b, v4.16b
        ldp     q0, q1, [x2, #256]
        tbl     v17.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #288]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v17.16b, v17.16b, v4.16b
        ldp     q0, q1, [x2, #320]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v17.16b, v17.16b, v4.16b
        ldp     q2, q3, [x2, #352]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v17.16b, v17.16b, v4.16b
        ldp     q0, q1, [x2, #384]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v17.16b, v17.16b, v4.16b
        ldp     q2, q3, [x2, #416]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v17.16b, v17.16b, v4.16b
        ldp     q0, q1, [x2, #448]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v17.16b, v17.16b, v4.16b
        ldp     q2, q3, [x2, #480]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v17.16b, v17.16b, v4.16b
        ldp     q0, q1, [x2, #512]
        tbl     v18.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #544]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v18.16b, v18.16b, v4.16b
        ldp     q0, q1, [x2, #576]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v18.16b, v18.16b, v4.16b
        ldp     q2, q3, [x2, #608]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v18.16b, v18.16b, v4.16b
        ldp     q0, q1, [x2, #640]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v18.16b, v18.16b, v4.16b
        ldp     q2, q3, [x2, #672]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v18.16b, v18.16b, v4.16b
        ldp     q0, q1, [x2, #704]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v18.16b, v18.16b, v4.16b
        ldp     q2, q3, [x2, #736]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v18.16b, v18.16b, v4.16b
        ldp     q0, q1, [x2, #768]
        tbl     v19.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #800]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v19.16b, v19.16b, v4.16b
        ldp     q0, q1, [x2, #832]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v19.16b, v19.16b, v4.16b
        ldp     q2, q3, [x2, #864]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v19.16b, v19.16b, v4.16b
        ldp     q0, q1, [x2, #896]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v19.16b, v19.16b, v4.16b
        ldp     q2, q3, [x2, #928]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v19.16b, v19.16b, v4.16b
        ldp     q0, q1, [x2, #960]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v19.16b, v19.16b, v4.16b
        ldp     q2, q3, [x2, #992]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v19.16b, v19.16b, v4.16b
        add     x2, x2, #1024
        ldp     q0, q1, [x2, #0]
        tbl     v20.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #32]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v20.16b, v20.16b, v4.16b
        ldp     q0, q1, [x2, #64]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v20.16b, v20.16b, v4.16b
        ldp     q2, q3, [x2, #96]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v20.16b, v20.16b, v4.16b
        ldp     q0, q1, [x2, #128]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v20.16b, v20.16b, v4.16b
        ldp     q2, q3, [x2, #160]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v20.16b, v20.16b, v4.16b
        ldp     q0, q1, [x2, #192]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v20.16b, v20.16b, v4.16b
        ldp     q2, q3, [x2, #224]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v20.16b, v20.16b, v4.16b
        ldp     q0, q1, [x2, #256]
        tbl     v21.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #288]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v21.16b, v21.16b, v4.16b
        ldp     q0, q1, [x2, #320]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v21.16b, v21.16b, v4.16b
        ldp     q2, q3, [x2, #352]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v21.16b, v21.16b, v4.16b
        ldp     q0, q1, [x2, #384]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v21.16b, v21.16b, v4.16b
        ldp     q2, q3, [x2, #416]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v21.16b, v21.16b, v4.16b
        ldp     q0, q1, [x2, #448]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v21.16b, v21.16b, v4.16b
        ldp     q2, q3, [x2, #480]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v21.16b, v21.16b, v4.16b
        ldp     q0, q1, [x2, #512]
        tbl     v22.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #544]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v22.16b, v22.16b, v4.16b
        ldp     q0, q1, [x2, #576]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v22.16b, v22.16b, v4.16b
        ldp     q2, q3, [x2, #608]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v22.16b, v22.16b, v4.16b
        ldp     q0, q1, [x2, #640]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v22.16b, v22.16b, v4.16b
        ldp     q2, q3, [x2, #672]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v22.16b, v22.16b, v4.16b
        ldp     q0, q1, [x2, #704]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v22.16b, v22.16b, v4.16b
        ldp     q2, q3, [x2, #736]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v22.16b, v22.16b, v4.16b
        ldp     q0, q1, [x2, #768]
        tbl     v23.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #800]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v23.16b, v23.16b, v4.16b
        ldp     q0, q1, [x2, #832]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v23.16b, v23.16b, v4.16b
        ldp     q2, q3, [x2, #864]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v23.16b, v23.16b, v4.16b
        ldp     q0, q1, [x2, #896]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v23.16b, v23.16b, v4.16b
        ldp     q2, q3, [x2, #928]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v23.16b, v23.16b, v4.16b
        ldp     q0, q1, [x2, #960]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v23.16b, v23.16b, v4.16b
        ldp     q2, q3, [x2, #992]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v23.16b, v23.16b, v4.16b
        add     x2, x2, #1024
        ldp     q0, q1, [x2, #0]
        tbl     v24.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #32]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v24.16b, v24.16b, v4.16b
        ldp     q0, q1, [x2, #64]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v24.16b, v24.16b, v4.16b
        ldp     q2, q3, [x2, #96]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v24.16b, v24.16b, v4.16b
        ldp     q0, q1, [x2, #128]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v24.16b, v24.16b, v4.16b
        ldp     q2, q3, [x2, #160]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v24.16b, v24.16b, v4.16b
        ldp     q0, q1, [x2, #192]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v24.16b, v24.16b, v4.16b
        ldp     q2, q3, [x2, #224]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v24.16b, v24.16b, v4.16b
        ldp     q0, q1, [x2, #256]
        tbl     v25.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #288]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v25.16b, v25.16b, v4.16b
        ldp     q0, q1, [x2, #320]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v25.16b, v25.16b, v4.16b
        ldp     q2, q3, [x2, #352]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v25.16b, v25.16b, v4.16b
        ldp     q0, q1, [x2, #384]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v25.16b, v25.16b, v4.16b
        ldp     q2, q3, [x2, #416]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v25.16b, v25.16b, v4.16b
        ldp     q0, q1, [x2, #448]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v25.16b, v25.16b, v4.16b
        ldp     q2, q3, [x2, #480]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v25.16b, v25.16b, v4.16b
        ldp     q0, q1, [x2, #512]
        tbl     v26.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #544]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v26.16b, v26.16b, v4.16b
        ldp     q0, q1, [x2, #576]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v26.16b, v26.16b, v4.16b
        ldp     q2, q3, [x2, #608]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v26.16b, v26.16b, v4.16b
        ldp     q0, q1, [x2, #640]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v26.16b, v26.16b, v4.16b
        ldp     q2, q3, [x2, #672]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v26.16b, v26.16b, v4.16b
        ldp     q0, q1, [x2, #704]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v26.16b, v26.16b, v4.16b
        ldp     q2, q3, [x2, #736]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v26.16b, v26.16b, v4.16b
        ldp     q0, q1, [x2, #768]
        tbl     v27.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #800]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v27.16b, v27.16b, v4.16b
        ldp     q0, q1, [x2, #832]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v27.16b, v27.16b, v4.16b
        ldp     q2, q3, [x2, #864]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v27.16b, v27.16b, v4.16b
        ldp     q0, q1, [x2, #896]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v27.16b, v27.16b, v4.16b
        ldp     q2, q3, [x2, #928]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v27.16b, v27.16b, v4.16b
        ldp     q0, q1, [x2, #960]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v27.16b, v27.16b, v4.16b
        ldp     q2, q3, [x2, #992]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v27.16b, v27.16b, v4.16b
        add     x2, x2, #1024
        ldp     q0, q1, [x2, #0]
        tbl     v28.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #32]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v28.16b, v28.16b, v4.16b
        ldp     q0, q1, [x2, #64]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v28.16b, v28.16b, v4.16b
        ldp     q2, q3, [x2, #96]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v28.16b, v28.16b, v4.16b
        ldp     q0, q1, [x2, #128]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v28.16b, v28.16b, v4.16b
        ldp     q2, q3, [x2, #160]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v28.16b, v28.16b, v4.16b
        ldp     q0, q1, [x2, #192]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v28.16b, v28.16b, v4.16b
        ldp     q2, q3, [x2, #224]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v28.16b, v28.16b, v4.16b
        ldp     q0, q1, [x2, #256]
        tbl     v29.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #288]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v29.16b, v29.16b, v4.16b
        ldp     q0, q1, [x2, #320]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v29.16b, v29.16b, v4.16b
        ldp     q2, q3, [x2, #352]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v29.16b, v29.16b, v4.16b
        ldp     q0, q1, [x2, #384]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v29.16b, v29.16b, v4.16b
        ldp     q2, q3, [x2, #416]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v29.16b, v29.16b, v4.16b
        ldp     q0, q1, [x2, #448]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v29.16b, v29.16b, v4.16b
        ldp     q2, q3, [x2, #480]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v29.16b, v29.16b, v4.16b
        ldp     q0, q1, [x2, #512]
        tbl     v30.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #544]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v30.16b, v30.16b, v4.16b
        ldp     q0, q1, [x2, #576]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v30.16b, v30.16b, v4.16b
        ldp     q2, q3, [x2, #608]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v30.16b, v30.16b, v4.16b
        ldp     q0, q1, [x2, #640]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v30.16b, v30.16b, v4.16b
        ldp     q2, q3, [x2, #672]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v30.16b, v30.16b, v4.16b
        ldp     q0, q1, [x2, #704]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v30.16b, v30.16b, v4.16b
        ldp     q2, q3, [x2, #736]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v30.16b, v30.16b, v4.16b
        ldp     q0, q1, [x2, #768]
        tbl     v31.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #800]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v31.16b, v31.16b, v4.16b
        ldp     q0, q1, [x2, #832]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v31.16b, v31.16b, v4.16b
        ldp     q2, q3, [x2, #864]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v31.16b, v31.16b, v4.16b
        ldp     q0, q1, [x2, #896]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v31.16b, v31.16b, v4.16b
        ldp     q2, q3, [x2, #928]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v31.16b, v31.16b, v4.16b
        ldp     q0, q1, [x2, #960]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v31.16b, v31.16b, v4.16b
        ldp     q2, q3, [x2, #992]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v31.16b, v31.16b, v4.16b
        add     x2, x2, #1024
        zip1    v4.16b, v16.16b, v17.16b
        zip2    v17.16b, v16.16b, v17.16b
        zip1    v16.16b, v18.16b, v19.16b
        zip2    v19.16b, v18.16b, v19.16b
        zip1    v18.16b, v20.16b, v21.16b
        zip2    v21.16b, v20.16b, v21.16b
        zip1    v20.16b, v22.16b, v23.16b
        zip2    v23.16b, v22.16b, v23.16b
        zip1    v22.16b, v24.16b, v25.16b
        zip2    v25.16b, v24.16b, v25.16b
        zip1    v24.16b, v26.16b, v27.16b
        zip2    v27.16b, v26.16b, v27.16b
        zip1    v26.16b, v28.16b, v29.16b
        zip2    v29.16b, v28.16b, v29.16b
        zip1    v28.16b, v30.16b, v31.16b
        zip2    v31.16b, v30.16b, v31.16b
        zip1    v30.8h, v4.8h, v16.8h
        zip2    v16.8h, v4.8h, v16.8h
        zip1    v4.8h, v18.8h, v20.8h
        zip2    v20.8h, v18.8h, v20.8h
        zip1    v18.8h, v22.8h, v24.8h
        zip2    v24.8h, v22.8h, v24.8h
        zip1    v22.8h, v26.8h, v28.8h
        zip2    v28.8h, v26.8h, v28.8h
        zip1    v26.8h, v17.8h, v19.8h
        zip2    v19.8h, v17.8h, v19.8h
        zip1    v17.8h, v21.8h, v23.8h
        zip2    v23.8h, v21.8h, v23.8h
        zip1    v21.8h, v25.8h, v27.8h
        zip2    v27.8h, v25.8h, v27.8h
        zip1    v25.8h, v29.8h, v31.8h
        zip2    v31.8h, v29.8h, v31.8h
        zip1    v29.4s, v30.4s, v4.4s
        zip2    v4.4s, v30.4s, v4.4s
        zip1    v30.4s, v18.4s, v22.4s
        zip2    v22.4s, v18.4s, v22.4s
        zip1    v18.4s, v16.4s, v20.4s
        zip2    v20.4s, v16.4s, v20.4s
        zip1    v16.4s, v24.4s, v28.4s
        zip2    v28.4s, v24.4s, v28.4s
        zip1    v24.4s, v26.4s, v17.4s
        zip2    v17.4s, v26.4s, v17.4s
        zip1    v26.4s, v21.4s, v25.4s
        zip2    v25.4s, v21.4s, v25.4s
        zip1    v21.4s, v19.4s, v23.4s
        zip2    v23.4s, v19.4s, v23.4s
        zip1    v19.4s, v27.4s, v31.4s
        zip2    v31.4s, v27.4s, v31.4s
        zip1    v27.2d, v29.2d, v30.2d
        zip2    v30.2d, v29.2d, v30.2d
        zip1    v29.2d, v4.2d, v22.2d
        zip2    v22.2d, v4.2d, v22.2d
        zip1    v4.2d, v18.2d, v16.2d
        zip2    v16.2d, v18.2d, v16.2d
        zip1    v18.2d, v20.2d, v28.2d
        zip2    v28.2d, v20.2d, v28.2d
        zip1    v20.2d, v24.2d, v26.2d
        zip2    v26.2d, v24.2d, v26.2d
        zip1    v24.2d, v17.2d, v25.2d
        zip2    v25.2d, v17.2d, v25.2d
        zip1    v17.2d, v21.2d, v19.2d
        zip2    v19.2d, v21.2d, v19.2d
        zip1    v21.2d, v23.2d, v31.2d
        zip2    v31.2d, v23.2d, v31.2d
        str     q27, [x3, #0]
        str     q30, [x3, #640]
        str     q29, [x3, #1280]
        str     q22, [x3, #1920]
        str     q4, [x3, #2560]
        str     q16, [x3, #3200]
        str     q18, [x3, #3840]
        str     q28, [x3, #4480]
        str     q20, [x3, #5120]
        str     q26, [x3, #5760]
        str     q24, [x3, #6400]
        str     q25, [x3, #7040]
        str     q17, [x3, #7680]
        str     q19, [x3, #8320]
        str     q21, [x3, #8960]
        str     q31, [x3, #9600]
        add     x3, x3, #16
        subs    x4, x4, #1
        bne     Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_c4l_b_x
        ldp     q0, q1, [x2, #0]
        tbl     v16.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #32]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v16.16b, v16.16b, v4.16b
        ldp     q0, q1, [x2, #64]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v16.16b, v16.16b, v4.16b
        ldp     q2, q3, [x2, #96]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v16.16b, v16.16b, v4.16b
        ldp     q0, q1, [x2, #128]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v16.16b, v16.16b, v4.16b
        ldp     q2, q3, [x2, #160]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v16.16b, v16.16b, v4.16b
        ldp     q0, q1, [x2, #192]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v16.16b, v16.16b, v4.16b
        ldp     q2, q3, [x2, #224]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v16.16b, v16.16b, v4.16b
        ldp     q0, q1, [x2, #256]
        tbl     v17.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #288]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v17.16b, v17.16b, v4.16b
        ldp     q0, q1, [x2, #320]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v17.16b, v17.16b, v4.16b
        ldp     q2, q3, [x2, #352]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v17.16b, v17.16b, v4.16b
        ldp     q0, q1, [x2, #384]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v17.16b, v17.16b, v4.16b
        ldp     q2, q3, [x2, #416]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v17.16b, v17.16b, v4.16b
        ldp     q0, q1, [x2, #448]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v17.16b, v17.16b, v4.16b
        ldp     q2, q3, [x2, #480]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v17.16b, v17.16b, v4.16b
        ldp     q0, q1, [x2, #512]
        tbl     v18.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #544]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v18.16b, v18.16b, v4.16b
        ldp     q0, q1, [x2, #576]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v18.16b, v18.16b, v4.16b
        ldp     q2, q3, [x2, #608]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v18.16b, v18.16b, v4.16b
        ldp     q0, q1, [x2, #640]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v18.16b, v18.16b, v4.16b
        ldp     q2, q3, [x2, #672]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v18.16b, v18.16b, v4.16b
        ldp     q0, q1, [x2, #704]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v18.16b, v18.16b, v4.16b
        ldp     q2, q3, [x2, #736]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v18.16b, v18.16b, v4.16b
        ldp     q0, q1, [x2, #768]
        tbl     v19.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #800]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v19.16b, v19.16b, v4.16b
        ldp     q0, q1, [x2, #832]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v19.16b, v19.16b, v4.16b
        ldp     q2, q3, [x2, #864]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v19.16b, v19.16b, v4.16b
        ldp     q0, q1, [x2, #896]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v19.16b, v19.16b, v4.16b
        ldp     q2, q3, [x2, #928]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v19.16b, v19.16b, v4.16b
        ldp     q0, q1, [x2, #960]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v19.16b, v19.16b, v4.16b
        ldp     q2, q3, [x2, #992]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v19.16b, v19.16b, v4.16b
        add     x2, x2, #1024
        ldp     q0, q1, [x2, #0]
        tbl     v20.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #32]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v20.16b, v20.16b, v4.16b
        ldp     q0, q1, [x2, #64]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v20.16b, v20.16b, v4.16b
        ldp     q2, q3, [x2, #96]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v20.16b, v20.16b, v4.16b
        ldp     q0, q1, [x2, #128]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v20.16b, v20.16b, v4.16b
        ldp     q2, q3, [x2, #160]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v20.16b, v20.16b, v4.16b
        ldp     q0, q1, [x2, #192]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v20.16b, v20.16b, v4.16b
        ldp     q2, q3, [x2, #224]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v20.16b, v20.16b, v4.16b
        ldp     q0, q1, [x2, #256]
        tbl     v21.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #288]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v21.16b, v21.16b, v4.16b
        ldp     q0, q1, [x2, #320]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v21.16b, v21.16b, v4.16b
        ldp     q2, q3, [x2, #352]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v21.16b, v21.16b, v4.16b
        ldp     q0, q1, [x2, #384]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v21.16b, v21.16b, v4.16b
        ldp     q2, q3, [x2, #416]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v21.16b, v21.16b, v4.16b
        ldp     q0, q1, [x2, #448]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v21.16b, v21.16b, v4.16b
        ldp     q2, q3, [x2, #480]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v21.16b, v21.16b, v4.16b
        ldp     q0, q1, [x2, #512]
        tbl     v22.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #544]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v22.16b, v22.16b, v4.16b
        ldp     q0, q1, [x2, #576]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v22.16b, v22.16b, v4.16b
        ldp     q2, q3, [x2, #608]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v22.16b, v22.16b, v4.16b
        ldp     q0, q1, [x2, #640]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v22.16b, v22.16b, v4.16b
        ldp     q2, q3, [x2, #672]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v22.16b, v22.16b, v4.16b
        ldp     q0, q1, [x2, #704]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v22.16b, v22.16b, v4.16b
        ldp     q2, q3, [x2, #736]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v22.16b, v22.16b, v4.16b
        ldp     q0, q1, [x2, #768]
        tbl     v23.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #800]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v23.16b, v23.16b, v4.16b
        ldp     q0, q1, [x2, #832]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v23.16b, v23.16b, v4.16b
        ldp     q2, q3, [x2, #864]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v23.16b, v23.16b, v4.16b
        ldp     q0, q1, [x2, #896]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v23.16b, v23.16b, v4.16b
        ldp     q2, q3, [x2, #928]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v23.16b, v23.16b, v4.16b
        ldp     q0, q1, [x2, #960]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v23.16b, v23.16b, v4.16b
        ldp     q2, q3, [x2, #992]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v23.16b, v23.16b, v4.16b
        add     x2, x2, #1024
        ldp     q0, q1, [x2, #0]
        tbl     v24.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #32]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v24.16b, v24.16b, v4.16b
        ldp     q0, q1, [x2, #64]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v24.16b, v24.16b, v4.16b
        ldp     q2, q3, [x2, #96]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v24.16b, v24.16b, v4.16b
        ldp     q0, q1, [x2, #128]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v24.16b, v24.16b, v4.16b
        ldp     q2, q3, [x2, #160]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v24.16b, v24.16b, v4.16b
        ldp     q0, q1, [x2, #192]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v24.16b, v24.16b, v4.16b
        ldp     q2, q3, [x2, #224]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v24.16b, v24.16b, v4.16b
        eor     v24.16b, v24.16b, v6.16b
        ldp     q0, q1, [x2, #256]
        tbl     v25.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #288]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v25.16b, v25.16b, v4.16b
        ldp     q0, q1, [x2, #320]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v25.16b, v25.16b, v4.16b
        ldp     q2, q3, [x2, #352]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v25.16b, v25.16b, v4.16b
        ldp     q0, q1, [x2, #384]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v25.16b, v25.16b, v4.16b
        ldp     q2, q3, [x2, #416]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v25.16b, v25.16b, v4.16b
        ldp     q0, q1, [x2, #448]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v25.16b, v25.16b, v4.16b
        ldp     q2, q3, [x2, #480]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v25.16b, v25.16b, v4.16b
        eor     v25.16b, v25.16b, v5.16b
        ldp     q0, q1, [x2, #512]
        tbl     v26.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #544]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v26.16b, v26.16b, v4.16b
        ldp     q0, q1, [x2, #576]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v26.16b, v26.16b, v4.16b
        ldp     q2, q3, [x2, #608]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v26.16b, v26.16b, v4.16b
        ldp     q0, q1, [x2, #640]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v26.16b, v26.16b, v4.16b
        ldp     q2, q3, [x2, #672]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v26.16b, v26.16b, v4.16b
        ldp     q0, q1, [x2, #704]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v26.16b, v26.16b, v4.16b
        ldp     q2, q3, [x2, #736]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v26.16b, v26.16b, v4.16b
        eor     v26.16b, v26.16b, v5.16b
        ldp     q0, q1, [x2, #768]
        tbl     v27.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #800]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v27.16b, v27.16b, v4.16b
        ldp     q0, q1, [x2, #832]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v27.16b, v27.16b, v4.16b
        ldp     q2, q3, [x2, #864]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v27.16b, v27.16b, v4.16b
        ldp     q0, q1, [x2, #896]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v27.16b, v27.16b, v4.16b
        ldp     q2, q3, [x2, #928]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v27.16b, v27.16b, v4.16b
        ldp     q0, q1, [x2, #960]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v27.16b, v27.16b, v4.16b
        ldp     q2, q3, [x2, #992]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v27.16b, v27.16b, v4.16b
        eor     v27.16b, v27.16b, v5.16b
        add     x2, x2, #1024
        ldp     q0, q1, [x2, #0]
        tbl     v28.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #32]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v28.16b, v28.16b, v4.16b
        ldp     q0, q1, [x2, #64]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v28.16b, v28.16b, v4.16b
        ldp     q2, q3, [x2, #96]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v28.16b, v28.16b, v4.16b
        ldp     q0, q1, [x2, #128]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v28.16b, v28.16b, v4.16b
        ldp     q2, q3, [x2, #160]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v28.16b, v28.16b, v4.16b
        ldp     q0, q1, [x2, #192]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v28.16b, v28.16b, v4.16b
        ldp     q2, q3, [x2, #224]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v28.16b, v28.16b, v4.16b
        eor     v28.16b, v28.16b, v5.16b
        ldp     q0, q1, [x2, #256]
        tbl     v29.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #288]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v29.16b, v29.16b, v4.16b
        ldp     q0, q1, [x2, #320]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v29.16b, v29.16b, v4.16b
        ldp     q2, q3, [x2, #352]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v29.16b, v29.16b, v4.16b
        ldp     q0, q1, [x2, #384]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v29.16b, v29.16b, v4.16b
        ldp     q2, q3, [x2, #416]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v29.16b, v29.16b, v4.16b
        ldp     q0, q1, [x2, #448]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v29.16b, v29.16b, v4.16b
        ldp     q2, q3, [x2, #480]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v29.16b, v29.16b, v4.16b
        eor     v29.16b, v29.16b, v5.16b
        ldp     q0, q1, [x2, #512]
        tbl     v30.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #544]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v30.16b, v30.16b, v4.16b
        ldp     q0, q1, [x2, #576]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v30.16b, v30.16b, v4.16b
        ldp     q2, q3, [x2, #608]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v30.16b, v30.16b, v4.16b
        ldp     q0, q1, [x2, #640]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v30.16b, v30.16b, v4.16b
        ldp     q2, q3, [x2, #672]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v30.16b, v30.16b, v4.16b
        ldp     q0, q1, [x2, #704]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v30.16b, v30.16b, v4.16b
        ldp     q2, q3, [x2, #736]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v30.16b, v30.16b, v4.16b
        eor     v30.16b, v30.16b, v5.16b
        ldp     q0, q1, [x2, #768]
        tbl     v31.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #800]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v31.16b, v31.16b, v4.16b
        ldp     q0, q1, [x2, #832]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v31.16b, v31.16b, v4.16b
        ldp     q2, q3, [x2, #864]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v31.16b, v31.16b, v4.16b
        ldp     q0, q1, [x2, #896]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v31.16b, v31.16b, v4.16b
        ldp     q2, q3, [x2, #928]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v31.16b, v31.16b, v4.16b
        ldp     q0, q1, [x2, #960]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v31.16b, v31.16b, v4.16b
        ldp     q2, q3, [x2, #992]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v31.16b, v31.16b, v4.16b
        eor     v31.16b, v31.16b, v7.16b
        add     x2, x2, #1024
        zip1    v4.16b, v16.16b, v17.16b
        zip2    v17.16b, v16.16b, v17.16b
        zip1    v16.16b, v18.16b, v19.16b
        zip2    v19.16b, v18.16b, v19.16b
        zip1    v18.16b, v20.16b, v21.16b
        zip2    v21.16b, v20.16b, v21.16b
        zip1    v20.16b, v22.16b, v23.16b
        zip2    v23.16b, v22.16b, v23.16b
        zip1    v22.16b, v24.16b, v25.16b
        zip2    v25.16b, v24.16b, v25.16b
        zip1    v24.16b, v26.16b, v27.16b
        zip2    v27.16b, v26.16b, v27.16b
        zip1    v26.16b, v28.16b, v29.16b
        zip2    v29.16b, v28.16b, v29.16b
        zip1    v28.16b, v30.16b, v31.16b
        zip2    v31.16b, v30.16b, v31.16b
        zip1    v30.8h, v4.8h, v16.8h
        zip2    v16.8h, v4.8h, v16.8h
        zip1    v4.8h, v18.8h, v20.8h
        zip2    v20.8h, v18.8h, v20.8h
        zip1    v18.8h, v22.8h, v24.8h
        zip2    v24.8h, v22.8h, v24.8h
        zip1    v22.8h, v26.8h, v28.8h
        zip2    v28.8h, v26.8h, v28.8h
        zip1    v26.8h, v17.8h, v19.8h
        zip2    v19.8h, v17.8h, v19.8h
        zip1    v17.8h, v21.8h, v23.8h
        zip2    v23.8h, v21.8h, v23.8h
        zip1    v21.8h, v25.8h, v27.8h
        zip2    v27.8h, v25.8h, v27.8h
        zip1    v25.8h, v29.8h, v31.8h
        zip2    v31.8h, v29.8h, v31.8h
        zip1    v29.4s, v30.4s, v4.4s
        zip2    v4.4s, v30.4s, v4.4s
        zip1    v30.4s, v18.4s, v22.4s
        zip2    v22.4s, v18.4s, v22.4s
        zip1    v18.4s, v16.4s, v20.4s
        zip2    v20.4s, v16.4s, v20.4s
        zip1    v16.4s, v24.4s, v28.4s
        zip2    v28.4s, v24.4s, v28.4s
        zip1    v24.4s, v26.4s, v17.4s
        zip2    v17.4s, v26.4s, v17.4s
        zip1    v26.4s, v21.4s, v25.4s
        zip2    v25.4s, v21.4s, v25.4s
        zip1    v21.4s, v19.4s, v23.4s
        zip2    v23.4s, v19.4s, v23.4s
        zip1    v19.4s, v27.4s, v31.4s
        zip2    v31.4s, v27.4s, v31.4s
        zip1    v27.2d, v29.2d, v30.2d
        zip2    v30.2d, v29.2d, v30.2d
        zip1    v29.2d, v4.2d, v22.2d
        zip2    v22.2d, v4.2d, v22.2d
        zip1    v4.2d, v18.2d, v16.2d
        zip2    v16.2d, v18.2d, v16.2d
        zip1    v18.2d, v20.2d, v28.2d
        zip2    v28.2d, v20.2d, v28.2d
        zip1    v20.2d, v24.2d, v26.2d
        zip2    v26.2d, v24.2d, v26.2d
        zip1    v24.2d, v17.2d, v25.2d
        zip2    v25.2d, v17.2d, v25.2d
        zip1    v17.2d, v21.2d, v19.2d
        zip2    v19.2d, v21.2d, v19.2d
        zip1    v21.2d, v23.2d, v31.2d
        zip2    v31.2d, v23.2d, v31.2d
        str     q27, [x6, #64]
        mov     d23, v27.d[1]
        str     d23, [x6, #144]
        str     q30, [x6, #704]
        mov     d23, v30.d[1]
        str     d23, [x6, #784]
        str     q29, [x6, #1344]
        mov     d23, v29.d[1]
        str     d23, [x6, #1424]
        str     q22, [x6, #1984]
        mov     d23, v22.d[1]
        str     d23, [x6, #2064]
        str     q4, [x6, #2624]
        mov     d23, v4.d[1]
        str     d23, [x6, #2704]
        str     q16, [x6, #3264]
        mov     d23, v16.d[1]
        str     d23, [x6, #3344]
        str     q18, [x6, #3904]
        mov     d23, v18.d[1]
        str     d23, [x6, #3984]
        str     q28, [x6, #4544]
        mov     d23, v28.d[1]
        str     d23, [x6, #4624]
        str     q20, [x6, #5184]
        mov     d23, v20.d[1]
        str     d23, [x6, #5264]
        str     q26, [x6, #5824]
        mov     d23, v26.d[1]
        str     d23, [x6, #5904]
        str     q24, [x6, #6464]
        mov     d23, v24.d[1]
        str     d23, [x6, #6544]
        str     q25, [x6, #7104]
        mov     d23, v25.d[1]
        str     d23, [x6, #7184]
        str     q17, [x6, #7744]
        mov     d23, v17.d[1]
        str     d23, [x6, #7824]
        str     q19, [x6, #8384]
        mov     d23, v19.d[1]
        str     d23, [x6, #8464]
        str     q21, [x6, #9024]
        mov     d23, v21.d[1]
        str     d23, [x6, #9104]
        str     q31, [x6, #9664]
        mov     d23, v31.d[1]
        str     d23, [x6, #9744]
        add     x3, x6, #80
        mov     x4, #3
        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_c4l_b_y:
        ldp     q0, q1, [x2, #0]
        tbl     v16.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #32]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v16.16b, v16.16b, v4.16b
        ldp     q0, q1, [x2, #64]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v16.16b, v16.16b, v4.16b
        ldp     q2, q3, [x2, #96]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v16.16b, v16.16b, v4.16b
        ldp     q0, q1, [x2, #128]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v16.16b, v16.16b, v4.16b
        ldp     q2, q3, [x2, #160]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v16.16b, v16.16b, v4.16b
        ldp     q0, q1, [x2, #192]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v16.16b, v16.16b, v4.16b
        ldp     q2, q3, [x2, #224]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v16.16b, v16.16b, v4.16b
        eor     v16.16b, v16.16b, v6.16b
        ldp     q0, q1, [x2, #256]
        tbl     v17.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #288]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v17.16b, v17.16b, v4.16b
        ldp     q0, q1, [x2, #320]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v17.16b, v17.16b, v4.16b
        ldp     q2, q3, [x2, #352]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v17.16b, v17.16b, v4.16b
        ldp     q0, q1, [x2, #384]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v17.16b, v17.16b, v4.16b
        ldp     q2, q3, [x2, #416]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v17.16b, v17.16b, v4.16b
        ldp     q0, q1, [x2, #448]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v17.16b, v17.16b, v4.16b
        ldp     q2, q3, [x2, #480]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v17.16b, v17.16b, v4.16b
        eor     v17.16b, v17.16b, v5.16b
        ldp     q0, q1, [x2, #512]
        tbl     v18.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #544]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v18.16b, v18.16b, v4.16b
        ldp     q0, q1, [x2, #576]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v18.16b, v18.16b, v4.16b
        ldp     q2, q3, [x2, #608]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v18.16b, v18.16b, v4.16b
        ldp     q0, q1, [x2, #640]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v18.16b, v18.16b, v4.16b
        ldp     q2, q3, [x2, #672]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v18.16b, v18.16b, v4.16b
        ldp     q0, q1, [x2, #704]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v18.16b, v18.16b, v4.16b
        ldp     q2, q3, [x2, #736]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v18.16b, v18.16b, v4.16b
        eor     v18.16b, v18.16b, v5.16b
        ldp     q0, q1, [x2, #768]
        tbl     v19.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #800]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v19.16b, v19.16b, v4.16b
        ldp     q0, q1, [x2, #832]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v19.16b, v19.16b, v4.16b
        ldp     q2, q3, [x2, #864]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v19.16b, v19.16b, v4.16b
        ldp     q0, q1, [x2, #896]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v19.16b, v19.16b, v4.16b
        ldp     q2, q3, [x2, #928]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v19.16b, v19.16b, v4.16b
        ldp     q0, q1, [x2, #960]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v19.16b, v19.16b, v4.16b
        ldp     q2, q3, [x2, #992]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v19.16b, v19.16b, v4.16b
        eor     v19.16b, v19.16b, v5.16b
        add     x2, x2, #1024
        ldp     q0, q1, [x2, #0]
        tbl     v20.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #32]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v20.16b, v20.16b, v4.16b
        ldp     q0, q1, [x2, #64]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v20.16b, v20.16b, v4.16b
        ldp     q2, q3, [x2, #96]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v20.16b, v20.16b, v4.16b
        ldp     q0, q1, [x2, #128]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v20.16b, v20.16b, v4.16b
        ldp     q2, q3, [x2, #160]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v20.16b, v20.16b, v4.16b
        ldp     q0, q1, [x2, #192]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v20.16b, v20.16b, v4.16b
        ldp     q2, q3, [x2, #224]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v20.16b, v20.16b, v4.16b
        eor     v20.16b, v20.16b, v5.16b
        ldp     q0, q1, [x2, #256]
        tbl     v21.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #288]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v21.16b, v21.16b, v4.16b
        ldp     q0, q1, [x2, #320]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v21.16b, v21.16b, v4.16b
        ldp     q2, q3, [x2, #352]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v21.16b, v21.16b, v4.16b
        ldp     q0, q1, [x2, #384]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v21.16b, v21.16b, v4.16b
        ldp     q2, q3, [x2, #416]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v21.16b, v21.16b, v4.16b
        ldp     q0, q1, [x2, #448]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v21.16b, v21.16b, v4.16b
        ldp     q2, q3, [x2, #480]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v21.16b, v21.16b, v4.16b
        eor     v21.16b, v21.16b, v5.16b
        ldp     q0, q1, [x2, #512]
        tbl     v22.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #544]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v22.16b, v22.16b, v4.16b
        ldp     q0, q1, [x2, #576]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v22.16b, v22.16b, v4.16b
        ldp     q2, q3, [x2, #608]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v22.16b, v22.16b, v4.16b
        ldp     q0, q1, [x2, #640]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v22.16b, v22.16b, v4.16b
        ldp     q2, q3, [x2, #672]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v22.16b, v22.16b, v4.16b
        ldp     q0, q1, [x2, #704]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v22.16b, v22.16b, v4.16b
        ldp     q2, q3, [x2, #736]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v22.16b, v22.16b, v4.16b
        eor     v22.16b, v22.16b, v5.16b
        ldp     q0, q1, [x2, #768]
        tbl     v23.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #800]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v23.16b, v23.16b, v4.16b
        ldp     q0, q1, [x2, #832]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v23.16b, v23.16b, v4.16b
        ldp     q2, q3, [x2, #864]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v23.16b, v23.16b, v4.16b
        ldp     q0, q1, [x2, #896]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v23.16b, v23.16b, v4.16b
        ldp     q2, q3, [x2, #928]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v23.16b, v23.16b, v4.16b
        ldp     q0, q1, [x2, #960]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v23.16b, v23.16b, v4.16b
        ldp     q2, q3, [x2, #992]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v23.16b, v23.16b, v4.16b
        eor     v23.16b, v23.16b, v7.16b
        add     x2, x2, #1024
        ldp     q0, q1, [x2, #0]
        tbl     v24.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #32]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v24.16b, v24.16b, v4.16b
        ldp     q0, q1, [x2, #64]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v24.16b, v24.16b, v4.16b
        ldp     q2, q3, [x2, #96]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v24.16b, v24.16b, v4.16b
        ldp     q0, q1, [x2, #128]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v24.16b, v24.16b, v4.16b
        ldp     q2, q3, [x2, #160]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v24.16b, v24.16b, v4.16b
        ldp     q0, q1, [x2, #192]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v24.16b, v24.16b, v4.16b
        ldp     q2, q3, [x2, #224]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v24.16b, v24.16b, v4.16b
        eor     v24.16b, v24.16b, v6.16b
        ldp     q0, q1, [x2, #256]
        tbl     v25.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #288]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v25.16b, v25.16b, v4.16b
        ldp     q0, q1, [x2, #320]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v25.16b, v25.16b, v4.16b
        ldp     q2, q3, [x2, #352]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v25.16b, v25.16b, v4.16b
        ldp     q0, q1, [x2, #384]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v25.16b, v25.16b, v4.16b
        ldp     q2, q3, [x2, #416]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v25.16b, v25.16b, v4.16b
        ldp     q0, q1, [x2, #448]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v25.16b, v25.16b, v4.16b
        ldp     q2, q3, [x2, #480]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v25.16b, v25.16b, v4.16b
        eor     v25.16b, v25.16b, v5.16b
        ldp     q0, q1, [x2, #512]
        tbl     v26.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #544]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v26.16b, v26.16b, v4.16b
        ldp     q0, q1, [x2, #576]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v26.16b, v26.16b, v4.16b
        ldp     q2, q3, [x2, #608]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v26.16b, v26.16b, v4.16b
        ldp     q0, q1, [x2, #640]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v26.16b, v26.16b, v4.16b
        ldp     q2, q3, [x2, #672]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v26.16b, v26.16b, v4.16b
        ldp     q0, q1, [x2, #704]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v26.16b, v26.16b, v4.16b
        ldp     q2, q3, [x2, #736]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v26.16b, v26.16b, v4.16b
        eor     v26.16b, v26.16b, v5.16b
        ldp     q0, q1, [x2, #768]
        tbl     v27.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #800]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v27.16b, v27.16b, v4.16b
        ldp     q0, q1, [x2, #832]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v27.16b, v27.16b, v4.16b
        ldp     q2, q3, [x2, #864]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v27.16b, v27.16b, v4.16b
        ldp     q0, q1, [x2, #896]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v27.16b, v27.16b, v4.16b
        ldp     q2, q3, [x2, #928]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v27.16b, v27.16b, v4.16b
        ldp     q0, q1, [x2, #960]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v27.16b, v27.16b, v4.16b
        ldp     q2, q3, [x2, #992]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v27.16b, v27.16b, v4.16b
        eor     v27.16b, v27.16b, v5.16b
        add     x2, x2, #1024
        ldp     q0, q1, [x2, #0]
        tbl     v28.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #32]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v28.16b, v28.16b, v4.16b
        ldp     q0, q1, [x2, #64]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v28.16b, v28.16b, v4.16b
        ldp     q2, q3, [x2, #96]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v28.16b, v28.16b, v4.16b
        ldp     q0, q1, [x2, #128]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v28.16b, v28.16b, v4.16b
        ldp     q2, q3, [x2, #160]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v28.16b, v28.16b, v4.16b
        ldp     q0, q1, [x2, #192]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v28.16b, v28.16b, v4.16b
        ldp     q2, q3, [x2, #224]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v28.16b, v28.16b, v4.16b
        eor     v28.16b, v28.16b, v5.16b
        ldp     q0, q1, [x2, #256]
        tbl     v29.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #288]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v29.16b, v29.16b, v4.16b
        ldp     q0, q1, [x2, #320]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v29.16b, v29.16b, v4.16b
        ldp     q2, q3, [x2, #352]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v29.16b, v29.16b, v4.16b
        ldp     q0, q1, [x2, #384]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v29.16b, v29.16b, v4.16b
        ldp     q2, q3, [x2, #416]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v29.16b, v29.16b, v4.16b
        ldp     q0, q1, [x2, #448]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v29.16b, v29.16b, v4.16b
        ldp     q2, q3, [x2, #480]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v29.16b, v29.16b, v4.16b
        eor     v29.16b, v29.16b, v5.16b
        ldp     q0, q1, [x2, #512]
        tbl     v30.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #544]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v30.16b, v30.16b, v4.16b
        ldp     q0, q1, [x2, #576]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v30.16b, v30.16b, v4.16b
        ldp     q2, q3, [x2, #608]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v30.16b, v30.16b, v4.16b
        ldp     q0, q1, [x2, #640]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v30.16b, v30.16b, v4.16b
        ldp     q2, q3, [x2, #672]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v30.16b, v30.16b, v4.16b
        ldp     q0, q1, [x2, #704]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v30.16b, v30.16b, v4.16b
        ldp     q2, q3, [x2, #736]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v30.16b, v30.16b, v4.16b
        eor     v30.16b, v30.16b, v5.16b
        ldp     q0, q1, [x2, #768]
        tbl     v31.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #800]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v31.16b, v31.16b, v4.16b
        ldp     q0, q1, [x2, #832]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v31.16b, v31.16b, v4.16b
        ldp     q2, q3, [x2, #864]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v31.16b, v31.16b, v4.16b
        ldp     q0, q1, [x2, #896]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v31.16b, v31.16b, v4.16b
        ldp     q2, q3, [x2, #928]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v31.16b, v31.16b, v4.16b
        ldp     q0, q1, [x2, #960]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v31.16b, v31.16b, v4.16b
        ldp     q2, q3, [x2, #992]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v31.16b, v31.16b, v4.16b
        eor     v31.16b, v31.16b, v7.16b
        add     x2, x2, #1024
        zip1    v4.16b, v16.16b, v17.16b
        zip2    v17.16b, v16.16b, v17.16b
        zip1    v16.16b, v18.16b, v19.16b
        zip2    v19.16b, v18.16b, v19.16b
        zip1    v18.16b, v20.16b, v21.16b
        zip2    v21.16b, v20.16b, v21.16b
        zip1    v20.16b, v22.16b, v23.16b
        zip2    v23.16b, v22.16b, v23.16b
        zip1    v22.16b, v24.16b, v25.16b
        zip2    v25.16b, v24.16b, v25.16b
        zip1    v24.16b, v26.16b, v27.16b
        zip2    v27.16b, v26.16b, v27.16b
        zip1    v26.16b, v28.16b, v29.16b
        zip2    v29.16b, v28.16b, v29.16b
        zip1    v28.16b, v30.16b, v31.16b
        zip2    v31.16b, v30.16b, v31.16b
        zip1    v30.8h, v4.8h, v16.8h
        zip2    v16.8h, v4.8h, v16.8h
        zip1    v4.8h, v18.8h, v20.8h
        zip2    v20.8h, v18.8h, v20.8h
        zip1    v18.8h, v22.8h, v24.8h
        zip2    v24.8h, v22.8h, v24.8h
        zip1    v22.8h, v26.8h, v28.8h
        zip2    v28.8h, v26.8h, v28.8h
        zip1    v26.8h, v17.8h, v19.8h
        zip2    v19.8h, v17.8h, v19.8h
        zip1    v17.8h, v21.8h, v23.8h
        zip2    v23.8h, v21.8h, v23.8h
        zip1    v21.8h, v25.8h, v27.8h
        zip2    v27.8h, v25.8h, v27.8h
        zip1    v25.8h, v29.8h, v31.8h
        zip2    v31.8h, v29.8h, v31.8h
        zip1    v29.4s, v30.4s, v4.4s
        zip2    v4.4s, v30.4s, v4.4s
        zip1    v30.4s, v18.4s, v22.4s
        zip2    v22.4s, v18.4s, v22.4s
        zip1    v18.4s, v16.4s, v20.4s
        zip2    v20.4s, v16.4s, v20.4s
        zip1    v16.4s, v24.4s, v28.4s
        zip2    v28.4s, v24.4s, v28.4s
        zip1    v24.4s, v26.4s, v17.4s
        zip2    v17.4s, v26.4s, v17.4s
        zip1    v26.4s, v21.4s, v25.4s
        zip2    v25.4s, v21.4s, v25.4s
        zip1    v21.4s, v19.4s, v23.4s
        zip2    v23.4s, v19.4s, v23.4s
        zip1    v19.4s, v27.4s, v31.4s
        zip2    v31.4s, v27.4s, v31.4s
        zip1    v27.2d, v29.2d, v30.2d
        zip2    v30.2d, v29.2d, v30.2d
        zip1    v29.2d, v4.2d, v22.2d
        zip2    v22.2d, v4.2d, v22.2d
        zip1    v4.2d, v18.2d, v16.2d
        zip2    v16.2d, v18.2d, v16.2d
        zip1    v18.2d, v20.2d, v28.2d
        zip2    v28.2d, v20.2d, v28.2d
        zip1    v20.2d, v24.2d, v26.2d
        zip2    v26.2d, v24.2d, v26.2d
        zip1    v24.2d, v17.2d, v25.2d
        zip2    v25.2d, v17.2d, v25.2d
        zip1    v17.2d, v21.2d, v19.2d
        zip2    v19.2d, v21.2d, v19.2d
        zip1    v21.2d, v23.2d, v31.2d
        zip2    v31.2d, v23.2d, v31.2d
        str     q27, [x3, #0]
        str     q30, [x3, #640]
        str     q29, [x3, #1280]
        str     q22, [x3, #1920]
        str     q4, [x3, #2560]
        str     q16, [x3, #3200]
        str     q18, [x3, #3840]
        str     q28, [x3, #4480]
        str     q20, [x3, #5120]
        str     q26, [x3, #5760]
        str     q24, [x3, #6400]
        str     q25, [x3, #7040]
        str     q17, [x3, #7680]
        str     q19, [x3, #8320]
        str     q21, [x3, #8960]
        str     q31, [x3, #9600]
        add     x3, x3, #16
        subs    x4, x4, #1
        bne     Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_c4l_b_y
        ldp     q0, q1, [x2, #0]
        tbl     v16.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #32]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v16.16b, v16.16b, v4.16b
        ldp     q0, q1, [x2, #64]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v16.16b, v16.16b, v4.16b
        ldp     q2, q3, [x2, #96]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v16.16b, v16.16b, v4.16b
        ldp     q0, q1, [x2, #128]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v16.16b, v16.16b, v4.16b
        ldp     q2, q3, [x2, #160]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v16.16b, v16.16b, v4.16b
        ldp     q0, q1, [x2, #192]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v16.16b, v16.16b, v4.16b
        ldp     q2, q3, [x2, #224]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v16.16b, v16.16b, v4.16b
        eor     v16.16b, v16.16b, v6.16b
        ldp     q0, q1, [x2, #256]
        tbl     v17.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #288]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v17.16b, v17.16b, v4.16b
        ldp     q0, q1, [x2, #320]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v17.16b, v17.16b, v4.16b
        ldp     q2, q3, [x2, #352]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v17.16b, v17.16b, v4.16b
        ldp     q0, q1, [x2, #384]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v17.16b, v17.16b, v4.16b
        ldp     q2, q3, [x2, #416]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v17.16b, v17.16b, v4.16b
        ldp     q0, q1, [x2, #448]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v17.16b, v17.16b, v4.16b
        ldp     q2, q3, [x2, #480]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v17.16b, v17.16b, v4.16b
        eor     v17.16b, v17.16b, v5.16b
        ldp     q0, q1, [x2, #512]
        tbl     v18.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #544]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v18.16b, v18.16b, v4.16b
        ldp     q0, q1, [x2, #576]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v18.16b, v18.16b, v4.16b
        ldp     q2, q3, [x2, #608]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v18.16b, v18.16b, v4.16b
        ldp     q0, q1, [x2, #640]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v18.16b, v18.16b, v4.16b
        ldp     q2, q3, [x2, #672]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v18.16b, v18.16b, v4.16b
        ldp     q0, q1, [x2, #704]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v18.16b, v18.16b, v4.16b
        ldp     q2, q3, [x2, #736]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v18.16b, v18.16b, v4.16b
        eor     v18.16b, v18.16b, v5.16b
        ldp     q0, q1, [x2, #768]
        tbl     v19.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #800]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v19.16b, v19.16b, v4.16b
        ldp     q0, q1, [x2, #832]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v19.16b, v19.16b, v4.16b
        ldp     q2, q3, [x2, #864]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v19.16b, v19.16b, v4.16b
        ldp     q0, q1, [x2, #896]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v19.16b, v19.16b, v4.16b
        ldp     q2, q3, [x2, #928]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v19.16b, v19.16b, v4.16b
        ldp     q0, q1, [x2, #960]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v19.16b, v19.16b, v4.16b
        ldp     q2, q3, [x2, #992]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v19.16b, v19.16b, v4.16b
        eor     v19.16b, v19.16b, v5.16b
        add     x2, x2, #1024
        ldp     q0, q1, [x2, #0]
        tbl     v20.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #32]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v20.16b, v20.16b, v4.16b
        ldp     q0, q1, [x2, #64]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v20.16b, v20.16b, v4.16b
        ldp     q2, q3, [x2, #96]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v20.16b, v20.16b, v4.16b
        ldp     q0, q1, [x2, #128]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v20.16b, v20.16b, v4.16b
        ldp     q2, q3, [x2, #160]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v20.16b, v20.16b, v4.16b
        ldp     q0, q1, [x2, #192]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v20.16b, v20.16b, v4.16b
        ldp     q2, q3, [x2, #224]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v20.16b, v20.16b, v4.16b
        eor     v20.16b, v20.16b, v5.16b
        ldp     q0, q1, [x2, #256]
        tbl     v21.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #288]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v21.16b, v21.16b, v4.16b
        ldp     q0, q1, [x2, #320]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v21.16b, v21.16b, v4.16b
        ldp     q2, q3, [x2, #352]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v21.16b, v21.16b, v4.16b
        ldp     q0, q1, [x2, #384]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v21.16b, v21.16b, v4.16b
        ldp     q2, q3, [x2, #416]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v21.16b, v21.16b, v4.16b
        ldp     q0, q1, [x2, #448]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v21.16b, v21.16b, v4.16b
        ldp     q2, q3, [x2, #480]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v21.16b, v21.16b, v4.16b
        eor     v21.16b, v21.16b, v5.16b
        ldp     q0, q1, [x2, #512]
        tbl     v22.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #544]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v22.16b, v22.16b, v4.16b
        ldp     q0, q1, [x2, #576]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v22.16b, v22.16b, v4.16b
        ldp     q2, q3, [x2, #608]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v22.16b, v22.16b, v4.16b
        ldp     q0, q1, [x2, #640]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v22.16b, v22.16b, v4.16b
        ldp     q2, q3, [x2, #672]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v22.16b, v22.16b, v4.16b
        ldp     q0, q1, [x2, #704]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v22.16b, v22.16b, v4.16b
        ldp     q2, q3, [x2, #736]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v22.16b, v22.16b, v4.16b
        eor     v22.16b, v22.16b, v5.16b
        ldp     q0, q1, [x2, #768]
        tbl     v23.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #800]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v23.16b, v23.16b, v4.16b
        ldp     q0, q1, [x2, #832]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v23.16b, v23.16b, v4.16b
        ldp     q2, q3, [x2, #864]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v23.16b, v23.16b, v4.16b
        ldp     q0, q1, [x2, #896]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v23.16b, v23.16b, v4.16b
        ldp     q2, q3, [x2, #928]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v23.16b, v23.16b, v4.16b
        ldp     q0, q1, [x2, #960]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v23.16b, v23.16b, v4.16b
        ldp     q2, q3, [x2, #992]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v23.16b, v23.16b, v4.16b
        eor     v23.16b, v23.16b, v7.16b
        add     x2, x2, #1024
        ldp     q0, q1, [x2, #0]
        tbl     v24.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #32]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v24.16b, v24.16b, v4.16b
        ldp     q0, q1, [x2, #64]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v24.16b, v24.16b, v4.16b
        ldp     q2, q3, [x2, #96]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v24.16b, v24.16b, v4.16b
        ldp     q0, q1, [x2, #128]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v24.16b, v24.16b, v4.16b
        ldp     q2, q3, [x2, #160]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v24.16b, v24.16b, v4.16b
        ldp     q0, q1, [x2, #192]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v24.16b, v24.16b, v4.16b
        ldp     q2, q3, [x2, #224]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v24.16b, v24.16b, v4.16b
        eor     v24.16b, v24.16b, v6.16b
        ldp     q0, q1, [x2, #256]
        tbl     v25.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #288]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v25.16b, v25.16b, v4.16b
        ldp     q0, q1, [x2, #320]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v25.16b, v25.16b, v4.16b
        ldp     q2, q3, [x2, #352]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v25.16b, v25.16b, v4.16b
        ldp     q0, q1, [x2, #384]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v25.16b, v25.16b, v4.16b
        ldp     q2, q3, [x2, #416]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v25.16b, v25.16b, v4.16b
        ldp     q0, q1, [x2, #448]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v25.16b, v25.16b, v4.16b
        ldp     q2, q3, [x2, #480]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v25.16b, v25.16b, v4.16b
        eor     v25.16b, v25.16b, v5.16b
        ldp     q0, q1, [x2, #512]
        tbl     v26.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #544]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v26.16b, v26.16b, v4.16b
        ldp     q0, q1, [x2, #576]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v26.16b, v26.16b, v4.16b
        ldp     q2, q3, [x2, #608]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v26.16b, v26.16b, v4.16b
        ldp     q0, q1, [x2, #640]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v26.16b, v26.16b, v4.16b
        ldp     q2, q3, [x2, #672]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v26.16b, v26.16b, v4.16b
        ldp     q0, q1, [x2, #704]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v26.16b, v26.16b, v4.16b
        ldp     q2, q3, [x2, #736]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v26.16b, v26.16b, v4.16b
        eor     v26.16b, v26.16b, v5.16b
        ldp     q0, q1, [x2, #768]
        tbl     v27.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #800]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v27.16b, v27.16b, v4.16b
        ldp     q0, q1, [x2, #832]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v27.16b, v27.16b, v4.16b
        ldp     q2, q3, [x2, #864]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v27.16b, v27.16b, v4.16b
        ldp     q0, q1, [x2, #896]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v27.16b, v27.16b, v4.16b
        ldp     q2, q3, [x2, #928]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v27.16b, v27.16b, v4.16b
        ldp     q0, q1, [x2, #960]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v27.16b, v27.16b, v4.16b
        ldp     q2, q3, [x2, #992]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v27.16b, v27.16b, v4.16b
        eor     v27.16b, v27.16b, v5.16b
        add     x2, x2, #1024
        ldp     q0, q1, [x2, #0]
        tbl     v28.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #32]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v28.16b, v28.16b, v4.16b
        ldp     q0, q1, [x2, #64]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v28.16b, v28.16b, v4.16b
        ldp     q2, q3, [x2, #96]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v28.16b, v28.16b, v4.16b
        ldp     q0, q1, [x2, #128]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v28.16b, v28.16b, v4.16b
        ldp     q2, q3, [x2, #160]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v28.16b, v28.16b, v4.16b
        ldp     q0, q1, [x2, #192]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v28.16b, v28.16b, v4.16b
        ldp     q2, q3, [x2, #224]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v28.16b, v28.16b, v4.16b
        eor     v28.16b, v28.16b, v5.16b
        ldp     q0, q1, [x2, #256]
        tbl     v29.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #288]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v29.16b, v29.16b, v4.16b
        ldp     q0, q1, [x2, #320]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v29.16b, v29.16b, v4.16b
        ldp     q2, q3, [x2, #352]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v29.16b, v29.16b, v4.16b
        ldp     q0, q1, [x2, #384]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v29.16b, v29.16b, v4.16b
        ldp     q2, q3, [x2, #416]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v29.16b, v29.16b, v4.16b
        ldp     q0, q1, [x2, #448]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v29.16b, v29.16b, v4.16b
        ldp     q2, q3, [x2, #480]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v29.16b, v29.16b, v4.16b
        eor     v29.16b, v29.16b, v5.16b
        ldp     q0, q1, [x2, #512]
        tbl     v30.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #544]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v30.16b, v30.16b, v4.16b
        ldp     q0, q1, [x2, #576]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v30.16b, v30.16b, v4.16b
        ldp     q2, q3, [x2, #608]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v30.16b, v30.16b, v4.16b
        ldp     q0, q1, [x2, #640]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v30.16b, v30.16b, v4.16b
        ldp     q2, q3, [x2, #672]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v30.16b, v30.16b, v4.16b
        ldp     q0, q1, [x2, #704]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v30.16b, v30.16b, v4.16b
        ldp     q2, q3, [x2, #736]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v30.16b, v30.16b, v4.16b
        eor     v30.16b, v30.16b, v5.16b
        ldp     q0, q1, [x2, #768]
        tbl     v31.16b, {v0.16b, v1.16b}, v8.16b
        ldp     q2, q3, [x2, #800]
        tbl     v4.16b, {v2.16b, v3.16b}, v9.16b
        orr     v31.16b, v31.16b, v4.16b
        ldp     q0, q1, [x2, #832]
        tbl     v4.16b, {v0.16b, v1.16b}, v10.16b
        orr     v31.16b, v31.16b, v4.16b
        ldp     q2, q3, [x2, #864]
        tbl     v4.16b, {v2.16b, v3.16b}, v11.16b
        orr     v31.16b, v31.16b, v4.16b
        ldp     q0, q1, [x2, #896]
        tbl     v4.16b, {v0.16b, v1.16b}, v12.16b
        orr     v31.16b, v31.16b, v4.16b
        ldp     q2, q3, [x2, #928]
        tbl     v4.16b, {v2.16b, v3.16b}, v13.16b
        orr     v31.16b, v31.16b, v4.16b
        ldp     q0, q1, [x2, #960]
        tbl     v4.16b, {v0.16b, v1.16b}, v14.16b
        orr     v31.16b, v31.16b, v4.16b
        ldp     q2, q3, [x2, #992]
        tbl     v4.16b, {v2.16b, v3.16b}, v15.16b
        orr     v31.16b, v31.16b, v4.16b
        movi    v4.16b, #0x0f
        and     v4.16b, v4.16b, v5.16b
        eor     v31.16b, v31.16b, v4.16b
        add     x2, x2, #1024
        zip1    v4.16b, v16.16b, v17.16b
        zip2    v17.16b, v16.16b, v17.16b
        zip1    v16.16b, v18.16b, v19.16b
        zip2    v19.16b, v18.16b, v19.16b
        zip1    v18.16b, v20.16b, v21.16b
        zip2    v21.16b, v20.16b, v21.16b
        zip1    v20.16b, v22.16b, v23.16b
        zip2    v23.16b, v22.16b, v23.16b
        zip1    v22.16b, v24.16b, v25.16b
        zip2    v25.16b, v24.16b, v25.16b
        zip1    v24.16b, v26.16b, v27.16b
        zip2    v27.16b, v26.16b, v27.16b
        zip1    v26.16b, v28.16b, v29.16b
        zip2    v29.16b, v28.16b, v29.16b
        zip1    v28.16b, v30.16b, v31.16b
        zip2    v31.16b, v30.16b, v31.16b
        zip1    v30.8h, v4.8h, v16.8h
        zip2    v16.8h, v4.8h, v16.8h
        zip1    v4.8h, v18.8h, v20.8h
        zip2    v20.8h, v18.8h, v20.8h
        zip1    v18.8h, v22.8h, v24.8h
        zip2    v24.8h, v22.8h, v24.8h
        zip1    v22.8h, v26.8h, v28.8h
        zip2    v28.8h, v26.8h, v28.8h
        zip1    v26.8h, v17.8h, v19.8h
        zip2    v19.8h, v17.8h, v19.8h
        zip1    v17.8h, v21.8h, v23.8h
        zip2    v23.8h, v21.8h, v23.8h
        zip1    v21.8h, v25.8h, v27.8h
        zip2    v27.8h, v25.8h, v27.8h
        zip1    v25.8h, v29.8h, v31.8h
        zip2    v31.8h, v29.8h, v31.8h
        zip1    v29.4s, v30.4s, v4.4s
        zip2    v4.4s, v30.4s, v4.4s
        zip1    v30.4s, v18.4s, v22.4s
        zip2    v22.4s, v18.4s, v22.4s
        zip1    v18.4s, v16.4s, v20.4s
        zip2    v20.4s, v16.4s, v20.4s
        zip1    v16.4s, v24.4s, v28.4s
        zip2    v28.4s, v24.4s, v28.4s
        zip1    v24.4s, v26.4s, v17.4s
        zip2    v17.4s, v26.4s, v17.4s
        zip1    v26.4s, v21.4s, v25.4s
        zip2    v25.4s, v21.4s, v25.4s
        zip1    v21.4s, v19.4s, v23.4s
        zip2    v23.4s, v19.4s, v23.4s
        zip1    v19.4s, v27.4s, v31.4s
        zip2    v31.4s, v27.4s, v31.4s
        zip1    v27.2d, v29.2d, v30.2d
        zip2    v30.2d, v29.2d, v30.2d
        zip1    v29.2d, v4.2d, v22.2d
        zip2    v22.2d, v4.2d, v22.2d
        zip1    v4.2d, v18.2d, v16.2d
        zip2    v16.2d, v18.2d, v16.2d
        zip1    v18.2d, v20.2d, v28.2d
        zip2    v28.2d, v20.2d, v28.2d
        zip1    v20.2d, v24.2d, v26.2d
        zip2    v26.2d, v24.2d, v26.2d
        zip1    v24.2d, v17.2d, v25.2d
        zip2    v25.2d, v17.2d, v25.2d
        zip1    v17.2d, v21.2d, v19.2d
        zip2    v19.2d, v21.2d, v19.2d
        zip1    v21.2d, v23.2d, v31.2d
        zip2    v31.2d, v23.2d, v31.2d
        str     q27, [x3, #0]
        str     q30, [x3, #640]
        str     q29, [x3, #1280]
        str     q22, [x3, #1920]
        str     q4, [x3, #2560]
        str     q16, [x3, #3200]
        str     q18, [x3, #3840]
        str     q28, [x3, #4480]
        str     q20, [x3, #5120]
        str     q26, [x3, #5760]
        str     q24, [x3, #6400]
        str     q25, [x3, #7040]
        str     q17, [x3, #7680]
        str     q19, [x3, #8320]
        str     q21, [x3, #8960]
        str     q31, [x3, #9600]
        CFI_STACKLOAD2(d14,d15,48)
        CFI_STACKLOAD2(d12,d13,32)
        CFI_STACKLOAD2(d10,d11,16)
        CFI_POP2N(d8,d9,64)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_cb_lookup)

// ----------------------------------------------------------------------------
// Local copy of p521_jadd_alt, identical except for the labels
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_jadd)

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_jadd:
        CFI_START

// Save registers and make room on the stack for temporaries

        CFI_PUSH2N(x19,x20,80)
        CFI_STACKSAVE2X(x21,x22,16,24)
        CFI_STACKSAVE2X(x23,x24,32,40)
        CFI_STACKSAVE2X(x25,x26,48,56)
        CFI_STACKSAVE2X(x27,x28,64,72)
        CFI_DEC_SP(832)

// Main code. The field arithmetic is done in radix 2^58: a field element is
// held as 9 limbs x_0, ..., x_8, with value x_0 + 2^58 * x_1 + ... +
// 2^464 * x_8, each limb of about 58 bits (57 for x_8) and the value not
// necessarily fully reduced. Since 2^522 == 2 (mod p_521), a product needs
// no separate reduction: the limb products x_i * y_j with i + j >= 9 are
// added in doubled to column i + j - 9, giving 9 column sums that each fit
// in 128 bits, followed by one carry pass. The cross products use the
// difference form x_i * y_j + x_j * y_i = (x_i - x_j) * (y_j - y_i) +
// x_i * y_i + x_j * y_j, and squarings use doubled limbs. The additions,
// subtractions and small multiples in the formulas are folded into the
// operand loading or, as extra column terms, into the carry passes of the
// multiplications and squarings, with multiples of p_521 added so that all
// limbs stay nonnegative. The code was generated by a program that keeps
// exact bounds on all the limbs, the instructions are in the order generated
// and the register allocation is arbitrary.
//
// The addition formulas (12M + 4S) are:
//
//   u1 = x1 * z2^2, u2 = x2 * z1^2, s1 = y1 * z2^3, s2 = y2 * z1^3,
//   h = u2 - u1, r = s2 - s1, x3 = r^2 - h^2 * (u1 + u2),
//   y3 = r * (u1 * h^2 - x3) - s1 * h^3, z3 = h * z1 * z2.

// Save the pointer arguments on the stack

        str     x0, [sp, #144]
        str     x1, [sp, #152]
        str     x2, [sp, #160]

// Convert z1 and z2 to radix 2^58, keeping them on the stack

        ldr     x0, [sp, #152]
        ldp     x1, x2, [x0, #144]
        ldp     x3, x4, [x0, #160]
        ldp     x5, x6, [x0, #176]
        ldp     x7, x8, [x0, #192]
        ldr     x0, [x0, #208]
        and     x9, x1, #0x3ffffffffffffff
        lsr     x1, x1, #58
        orr     x1, x1, x2, lsl #6
        and     x1, x1, #0x3ffffffffffffff
        lsr     x2, x2, #52
        orr     x2, x2, x3, lsl #12
        and     x2, x2, #0x3ffffffffffffff
        lsr     x3, x3, #46
        orr     x3, x3, x4, lsl #18
        and     x3, x3, #0x3ffffffffffffff
        lsr     x4, x4, #40
        orr     x4, x4, x5, lsl #24
        and     x4, x4, #0x3ffffffffffffff
        lsr     x5, x5, #34
        orr     x5, x5, x6, lsl #30
        and     x5, x5, #0x3ffffffffffffff
        lsr     x6, x6, #28
        orr     x6, x6, x7, lsl #36
        and     x6, x6, #0x3ffffffffffffff
        lsr     x7, x7, #22
        orr     x7, x7, x8, lsl #42
        and     x7, x7, #0x3ffffffffffffff
        lsr     x8, x8, #16
        orr     x0, x8, x0, lsl #48
        add     x8, sp, #680
        stp     x9, x1, [x8]
        stp     x2, x3, [x8, #16]
        stp     x4, x5, [x8, #32]
        stp     x6, x7, [x8, #48]
        str     x0, [x8, #64]
        ldr     x0, [sp, #160]
        ldp     x1, x2, [x0, #144]
        ldp     x3, x4, [x0, #160]
        ldp     x5, x6, [x0, #176]
        ldp     x7, x8, [x0, #192]
        ldr     x0, [x0, #208]
        and     x9, x1, #0x3ffffffffffffff
        lsr     x1, x1, #58
        orr     x1, x1, x2, lsl #6
        and     x1, x1, #0x3ffffffffffffff
        lsr     x2, x2, #52
        orr     x2, x2, x3, lsl #12
        and     x2, x2, #0x3ffffffffffffff
        lsr     x3, x3, #46
        orr     x3, x3, x4, lsl #18
        and     x3, x3, #0x3ffffffffffffff
        lsr     x4, x4, #40
        orr     x4, x4, x5, lsl #24
        and     x4, x4, #0x3ffffffffffffff
        lsr     x5, x5, #34
        orr     x5, x5, x6, lsl #30
        and     x5, x5, #0x3ffffffffffffff
        lsr     x6, x6, #28
        orr     x6, x6, x7, lsl #36
        and     x6, x6, #0x3ffffffffffffff
        lsr     x7, x7, #22
        orr     x7, x7, x8, lsl #42
        and     x7, x7, #0x3ffffffffffffff
        lsr     x8, x8, #16
        orr     x0, x8, x0, lsl #48
        add     x8, sp, #752
        stp     x9, x1, [x8]
        stp     x2, x3, [x8, #16]
        stp     x4, x5, [x8, #32]
        stp     x6, x7, [x8, #48]
        str     x0, [x8, #64]

// z1sq = z1^2

        add     x0, sp, #680
        ldp     x1, x2, [x0]
        ldp     x3, x4, [x0, #16]
        ldp     x5, x6, [x0, #32]
        ldp     x7, x8, [x0, #48]
        ldr     x0, [x0, #64]
        lsl     x9, x2, #1
        lsl     x10, x3, #1
        lsl     x11, x4, #1
        lsl     x12, x5, #1
        lsl     x13, x6, #1
        lsl     x14, x7, #1
        lsl     x15, x8, #1
        lsl     x16, x0, #1
        mul     x17, x1, x1
        umulh   x19, x1, x1
        mul     x20, x9, x16
        umulh   x21, x9, x16
        adds    x17, x17, x20
        adc     x19, x19, x21
        mul     x20, x10, x15
        umulh   x21, x10, x15
        adds    x17, x17, x20
        adc     x19, x19, x21
        mul     x20, x11, x14
        umulh   x21, x11, x14
        adds    x17, x17, x20
        adc     x19, x19, x21
        mul     x20, x12, x13
        umulh   x21, x12, x13
        adds    x17, x17, x20
        adc     x19, x19, x21
        and     x20, x17, #0x3ffffffffffffff
        lsr     x17, x17, #58
        orr     x17, x17, x19, lsl #6
        mul     x19, x6, x13
        umulh   x6, x6, x13
        mul     x21, x1, x9
        umulh   x9, x1, x9
        adds    x19, x19, x21
        adc     x6, x6, x9
        mul     x9, x10, x16
        umulh   x21, x10, x16
        adds    x9, x19, x9
        adc     x6, x6, x21
        mul     x19, x11, x15
        umulh   x21, x11, x15
        adds    x9, x9, x19
        adc     x6, x6, x21
        mul     x19, x12, x14
        umulh   x21, x12, x14
        adds    x9, x9, x19
        adc     x6, x6, x21
        adds    x9, x9, x17
        adc     x6, x6, xzr
        and     x17, x9, #0x3ffffffffffffff
        lsr     x9, x9, #58
        orr     x6, x9, x6, lsl #6
        mul     x9, x2, x2
        umulh   x19, x2, x2
        mul     x21, x1, x10
        umulh   x22, x1, x10
        adds    x9, x9, x21
        adc     x19, x19, x22
        mul     x21, x11, x16
        umulh   x22, x11, x16
        adds    x9, x9, x21
        adc     x19, x19, x22
        mul     x21, x12, x15
        umulh   x22, x12, x15
        adds    x9, x9, x21
        adc     x19, x19, x22
        mul     x21, x13, x14
        umulh   x22, x13, x14
        adds    x9, x9, x21
        adc     x19, x19, x22
        adds    x6, x9, x6
        adc     x9, x19, xzr
        and     x19, x6, #0x3ffffffffffffff
        lsr     x6, x6, #58
        orr     x6, x6, x9, lsl #6
        mul     x9, x7, x14
        umulh   x7, x7, x14
        mul     x21, x1, x11
        umulh   x22, x1, x11
        adds    x9, x9, x21
        adc     x7, x7, x22
        mul     x21, x2, x10
        umulh   x10, x2, x10
        adds    x9, x9, x21
        adc     x7, x7, x10
        mul     x10, x12, x16
        umulh   x21, x12, x16
        adds    x9, x9, x10
        adc     x7, x7, x21
        mul     x10, x13, x15
        umulh   x21, x13, x15
        adds    x9, x9, x10
        adc     x7, x7, x21
        adds    x6, x9, x6
        adc     x7, x7, xzr
        and     x9, x6, #0x3ffffffffffffff
        lsr     x6, x6, #58
        orr     x6, x6, x7, lsl #6
        stp     x19, x9, [sp, #336]
        mul     x7, x3, x3
        umulh   x9, x3, x3
        mul     x10, x1, x12
        umulh   x19, x1, x12
        adds    x7, x7, x10
        adc     x9, x9, x19
        mul     x10, x2, x11
        umulh   x19, x2, x11
        adds    x7, x7, x10
        adc     x9, x9, x19
        mul     x10, x13, x16
        umulh   x19, x13, x16
        adds    x7, x7, x10
        adc     x9, x9, x19
        mul     x10, x14, x15
        umulh   x19, x14, x15
        adds    x7, x7, x10
        adc     x9, x9, x19
        adds    x6, x7, x6
        adc     x7, x9, xzr
        and     x9, x6, #0x3ffffffffffffff
        lsr     x6, x6, #58
        orr     x6, x6, x7, lsl #6
        mul     x7, x8, x15
        umulh   x8, x8, x15
        mul     x10, x1, x13
        umulh   x19, x1, x13
        adds    x7, x7, x10
        adc     x8, x8, x19
        mul     x10, x2, x12
        umulh   x19, x2, x12
        adds    x7, x7, x10
        adc     x8, x8, x19
        mul     x10, x3, x11
        umulh   x11, x3, x11
        adds    x7, x7, x10
        adc     x8, x8, x11
        mul     x10, x14, x16
        umulh   x11, x14, x16
        adds    x7, x7, x10
        adc     x8, x8, x11
        adds    x6, x7, x6
        adc     x7, x8, xzr
        and     x8, x6, #0x3ffffffffffffff
        lsr     x6, x6, #58
        orr     x6, x6, x7, lsl #6
        stp     x9, x8, [sp, #352]
        mul     x7, x4, x4
        umulh   x8, x4, x4
        mul     x9, x1, x14
        umulh   x10, x1, x14
        adds    x7, x7, x9
        adc     x8, x8, x10
        mul     x9, x2, x13
        umulh   x10, x2, x13
        adds    x7, x7, x9
        adc     x8, x8, x10
        mul     x9, x3, x12
        umulh   x10, x3, x12
        adds    x7, x7, x9
        adc     x8, x8, x10
        mul     x9, x15, x16
        umulh   x10, x15, x16
        adds    x7, x7, x9
        adc     x8, x8, x10
        adds    x6, x7, x6
        adc     x7, x8, xzr
        and     x8, x6, #0x3ffffffffffffff
        lsr     x6, x6, #58
        orr     x6, x6, x7, lsl #6
        mul     x7, x0, x16
        umulh   x0, x0, x16
        mul     x9, x1, x15
        umulh   x10, x1, x15
        adds    x7, x7, x9
        adc     x0, x0, x10
        mul     x9, x2, x14
        umulh   x10, x2, x14
        adds    x7, x7, x9
        adc     x0, x0, x10
        mul     x9, x3, x13
        umulh   x10, x3, x13
        adds    x7, x7, x9
        adc     x0, x0, x10
        mul     x9, x4, x12
        umulh   x10, x4, x12
        adds    x7, x7, x9
        adc     x0, x0, x10
        adds    x6, x7, x6
        adc     x0, x0, xzr
        and     x7, x6, #0x3ffffffffffffff
        lsr     x6, x6, #58
        orr     x0, x6, x0, lsl #6
        stp     x8, x7, [sp, #368]
        mul     x6, x5, x5
        umulh   x5, x5, x5
        mul     x7, x1, x16
        umulh   x1, x1, x16
        adds    x6, x6, x7
        adc     x1, x5, x1
        mul     x5, x2, x15
        umulh   x2, x2, x15
        adds    x5, x6, x5
        adc     x1, x1, x2
        mul     x2, x3, x14
        umulh   x3, x3, x14
        adds    x2, x5, x2
        adc     x1, x1, x3
        mul     x3, x4, x13
        umulh   x4, x4, x13
        adds    x2, x2, x3
        adc     x1, x1, x4
        adds    x0, x2, x0
        adc     x1, x1, xzr
        and     x2, x0, #0x1ffffffffffffff
        lsr     x0, x0, #57
        orr     x0, x0, x1, lsl #7
        add     x0, x20, x0
        and     x1, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        add     x0, x17, x0
        stp     x1, x0, [sp, #320]
        str     x2, [sp, #384]

// z2sq = z2^2

        add     x0, sp, #752
        ldp     x1, x2, [x0]
        ldp     x3, x4, [x0, #16]
        ldp     x5, x6, [x0, #32]
        ldp     x7, x8, [x0, #48]
        ldr     x0, [x0, #64]
        lsl     x9, x2, #1
        lsl     x10, x3, #1
        lsl     x11, x4, #1
        lsl     x12, x5, #1
        lsl     x13, x6, #1
        lsl     x14, x7, #1
        lsl     x15, x8, #1
        lsl     x16, x0, #1
        mul     x17, x1, x1
        umulh   x19, x1, x1
        mul     x20, x9, x16
        umulh   x21, x9, x16
        adds    x17, x17, x20
        adc     x19, x19, x21
        mul     x20, x10, x15
        umulh   x21, x10, x15
        adds    x17, x17, x20
        adc     x19, x19, x21
        mul     x20, x11, x14
        umulh   x21, x11, x14
        adds    x17, x17, x20
        adc     x19, x19, x21
        mul     x20, x12, x13
        umulh   x21, x12, x13
        adds    x17, x17, x20
        adc     x19, x19, x21
        and     x20, x17, #0x3ffffffffffffff
        lsr     x17, x17, #58
        orr     x17, x17, x19, lsl #6
        mul     x19, x6, x13
        umulh   x6, x6, x13
        mul     x21, x1, x9
        umulh   x9, x1, x9
        adds    x19, x19, x21
        adc     x6, x6, x9
        mul     x9, x10, x16
        umulh   x21, x10, x16
        adds    x9, x19, x9
        adc     x6, x6, x21
        mul     x19, x11, x15
        umulh   x21, x11, x15
        adds    x9, x9, x19
        adc     x6, x6, x21
        mul     x19, x12, x14
        umulh   x21, x12, x14
        adds    x9, x9, x19
        adc     x6, x6, x21
        adds    x9, x9, x17
        adc     x6, x6, xzr
        and     x17, x9, #0x3ffffffffffffff
        lsr     x9, x9, #58
        orr     x6, x9, x6, lsl #6
        mul     x9, x2, x2
        umulh   x19, x2, x2
        mul     x21, x1, x10
        umulh   x22, x1, x10
        adds    x9, x9, x21
        adc     x19, x19, x22
        mul     x21, x11, x16
        umulh   x22, x11, x16
        adds    x9, x9, x21
        adc     x19, x19, x22
        mul     x21, x12, x15
        umulh   x22, x12, x15
        adds    x9, x9, x21
        adc     x19, x19, x22
        mul     x21, x13, x14
        umulh   x22, x13, x14
        adds    x9, x9, x21
        adc     x19, x19, x22
        adds    x6, x9, x6
        adc     x9, x19, xzr
        and     x19, x6, #0x3ffffffffffffff
        lsr     x6, x6, #58
        orr     x6, x6, x9, lsl #6
        mul     x9, x7, x14
        umulh   x7, x7, x14
        mul     x21, x1, x11
        umulh   x22, x1, x11
        adds    x9, x9, x21
        adc     x7, x7, x22
        mul     x21, x2, x10
        umulh   x10, x2, x10
        adds    x9, x9, x21
        adc     x7, x7, x10
        mul     x10, x12, x16
        umulh   x21, x12, x16
        adds    x9, x9, x10
        adc     x7, x7, x21
        mul     x10, x13, x15
        umulh   x21, x13, x15
        adds    x9, x9, x10
        adc     x7, x7, x21
        adds    x6, x9, x6
        adc     x7, x7, xzr
        and     x9, x6, #0x3ffffffffffffff
        lsr     x6, x6, #58
        orr     x6, x6, x7, lsl #6
        stp     x19, x9, [sp, #192]
        mul     x7, x3, x3
        umulh   x9, x3, x3
        mul     x10, x1, x12
        umulh   x19, x1, x12
        adds    x7, x7, x10
        adc     x9, x9, x19
        mul     x10, x2, x11
        umulh   x19, x2, x11
        adds    x7, x7, x10
        adc     x9, x9, x19
        mul     x10, x13, x16
        umulh   x19, x13, x16
        adds    x7, x7, x10
        adc     x9, x9, x19
        mul     x10, x14, x15
        umulh   x19, x14, x15
        adds    x7, x7, x10
        adc     x9, x9, x19
        adds    x6, x7, x6
        adc     x7, x9, xzr
        and     x9, x6, #0x3ffffffffffffff
        lsr     x6, x6, #58
        orr     x6, x6, x7, lsl #6
        mul     x7, x8, x15
        umulh   x8, x8, x15
        mul     x10, x1, x13
        umulh   x19, x1, x13
        adds    x7, x7, x10
        adc     x8, x8, x19
        mul     x10, x2, x12
        umulh   x19, x2, x12
        adds    x7, x7, x10
        adc     x8, x8, x19
        mul     x10, x3, x11
        umulh   x11, x3, x11
        adds    x7, x7, x10
        adc     x8, x8, x11
        mul     x10, x14, x16
        umulh   x11, x14, x16
        adds    x7, x7, x10
        adc     x8, x8, x11
        adds    x6, x7, x6
        adc     x7, x8, xzr
        and     x8, x6, #0x3ffffffffffffff
        lsr     x6, x6, #58
        orr     x6, x6, x7, lsl #6
        stp     x9, x8, [sp, #208]
        mul     x7, x4, x4
        umulh   x8, x4, x4
        mul     x9, x1, x14
        umulh   x10, x1, x14
        adds    x7, x7, x9
        adc     x8, x8, x10
        mul     x9, x2, x13
        umulh   x10, x2, x13
        adds    x7, x7, x9
        adc     x8, x8, x10
        mul     x9, x3, x12
        umulh   x10, x3, x12
        adds    x7, x7, x9
        adc     x8, x8, x10
        mul     x9, x15, x16
        umulh   x10, x15, x16
        adds    x7, x7, x9
        adc     x8, x8, x10
        adds    x6, x7, x6
        adc     x7, x8, xzr
        and     x8, x6, #0x3ffffffffffffff
        lsr     x6, x6, #58
        orr     x6, x6, x7, lsl #6
        mul     x7, x0, x16
        umulh   x0, x0, x16
        mul     x9, x1, x15
        umulh   x10, x1, x15
        adds    x7, x7, x9
        adc     x0, x0, x10
        mul     x9, x2, x14
        umulh   x10, x2, x14
        adds    x7, x7, x9
        adc     x0, x0, x10
        mul     x9, x3, x13
        umulh   x10, x3, x13
        adds    x7, x7, x9
        adc     x0, x0, x10
        mul     x9, x4, x12
        umulh   x10, x4, x12
        adds    x7, x7, x9
        adc     x0, x0, x10
        adds    x6, x7, x6
        adc     x0, x0, xzr
        and     x7, x6, #0x3ffffffffffffff
        lsr     x6, x6, #58
        orr     x0, x6, x0, lsl #6
        stp     x8, x7, [sp, #224]
        mul     x6, x5, x5
        umulh   x5, x5, x5
        mul     x7, x1, x16
        umulh   x1, x1, x16
        adds    x6, x6, x7
        adc     x1, x5, x1
        mul     x5, x2, x15
        umulh   x2, x2, x15
        adds    x5, x6, x5
        adc     x1, x1, x2
        mul     x2, x3, x14
        umulh   x3, x3, x14
        adds    x2, x5, x2
        adc     x1, x1, x3
        mul     x3, x4, x13
        umulh   x4, x4, x13
        adds    x2, x2, x3
        adc     x1, x1, x4
        adds    x0, x2, x0
        adc     x1, x1, xzr
        and     x2, x0, #0x1ffffffffffffff
        lsr     x0, x0, #57
        orr     x0, x0, x1, lsl #7
        add     x0, x20, x0
        and     x1, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        add     x0, x17, x0
        stp     x1, x0, [sp, #176]
        str     x2, [sp, #240]

// y1a = z2 * y1

        add     x0, sp, #752
        ldp     x1, x2, [x0]
        ldp     x3, x4, [x0, #16]
        ldp     x5, x6, [x0, #32]
        ldp     x7, x8, [x0, #48]
        ldr     x0, [x0, #64]
        ldr     x9, [sp, #152]
        ldp     x10, x11, [x9, #72]
        ldp     x12, x13, [x9, #88]
        ldp     x14, x15, [x9, #104]
        ldp     x16, x17, [x9, #120]
        ldr     x9, [x9, #136]
        and     x19, x10, #0x3ffffffffffffff
        lsr     x10, x10, #58
        orr     x10, x10, x11, lsl #6
        and     x10, x10, #0x3ffffffffffffff
        lsr     x11, x11, #52
        orr     x11, x11, x12, lsl #12
        and     x11, x11, #0x3ffffffffffffff
        lsr     x12, x12, #46
        orr     x12, x12, x13, lsl #18
        and     x12, x12, #0x3ffffffffffffff
        lsr     x13, x13, #40
        orr     x13, x13, x14, lsl #24
        and     x13, x13, #0x3ffffffffffffff
        lsr     x14, x14, #34
        orr     x14, x14, x15, lsl #30
        and     x14, x14, #0x3ffffffffffffff
        lsr     x15, x15, #28
        orr     x15, x15, x16, lsl #36
        and     x15, x15, #0x3ffffffffffffff
        lsr     x16, x16, #22
        orr     x16, x16, x17, lsl #42
        and     x16, x16, #0x3ffffffffffffff
        lsr     x17, x17, #16
        orr     x9, x17, x9, lsl #48
        mul     x17, x2, x10
        umulh   x20, x2, x10
        stp     x17, x20, [sp, #0]
        mul     x21, x3, x11
        umulh   x22, x3, x11
        stp     x21, x22, [sp, #16]
        adds    x17, x17, x21
        adc     x20, x20, x22
        mul     x21, x4, x12
        umulh   x22, x4, x12
        stp     x21, x22, [sp, #32]
        adds    x17, x17, x21
        adc     x20, x20, x22
        mul     x21, x5, x13
        umulh   x22, x5, x13
        stp     x21, x22, [sp, #48]
        adds    x17, x17, x21
        adc     x20, x20, x22
        mul     x21, x6, x14
        umulh   x22, x6, x14
        stp     x21, x22, [sp, #64]
        adds    x17, x17, x21
        adc     x20, x20, x22
        mul     x21, x7, x15
        umulh   x22, x7, x15
        stp     x21, x22, [sp, #80]
        adds    x17, x17, x21
        adc     x20, x20, x22
        mul     x21, x8, x16
        umulh   x22, x8, x16
        stp     x21, x22, [sp, #96]
        adds    x17, x17, x21
        adc     x20, x20, x22
        mul     x21, x0, x9
        umulh   x22, x0, x9
        stp     x21, x22, [sp, #112]
        adds    x17, x17, x21
        adc     x20, x20, x22
        mul     x21, x1, x19
        umulh   x22, x1, x19
        adds    x21, x17, x21
        adc     x22, x20, x22
        adds    x17, x21, x17
        adc     x20, x22, x20
        sub     x21, x2, x0
        sub     x22, x9, x10
        mul     x23, x21, x22
        smulh   x21, x21, x22
        sub     x22, x3, x8
        sub     x24, x16, x11
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x4, x7
        sub     x24, x15, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x5, x6
        sub     x24, x14, x13
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        adds    x22, x23, x23
        adc     x21, x21, x21
        adds    x22, x22, x17
        adc     x21, x21, x20
        and     x23, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x21, x22, x21, lsl #6
        ldp     x22, x24, [sp, #0]
        subs    x17, x17, x22
        sbc     x20, x20, x24
        sub     x22, x3, x0
        sub     x24, x9, x11
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x4, x8
        sub     x26, x16, x12
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x5, x7
        sub     x26, x15, x13
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x1, x2
        sub     x26, x10, x19
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x17
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #128]
        ldp     x22, x23, [sp, #16]
        subs    x17, x17, x22
        sbc     x20, x20, x23
        sub     x22, x4, x0
        sub     x23, x9, x12
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x5, x8
        sub     x25, x16, x13
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x6, x7
        sub     x25, x15, x14
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x1, x3
        sub     x25, x11, x19
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x17
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #32]
        subs    x17, x17, x22
        sbc     x20, x20, x24
        sub     x22, x5, x0
        sub     x24, x9, x13
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x6, x8
        sub     x26, x16, x14
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x1, x4
        sub     x26, x12, x19
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x2, x3
        sub     x26, x11, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x17
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #408]
        ldp     x22, x23, [sp, #48]
        subs    x17, x17, x22
        sbc     x20, x20, x23
        sub     x22, x6, x0
        sub     x23, x9, x14
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x7, x8
        sub     x25, x16, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x1, x5
        sub     x25, x13, x19
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x2, x4
        sub     x25, x12, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x17
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #64]
        subs    x17, x17, x22
        sbc     x20, x20, x24
        sub     x22, x7, x0
        sub     x24, x9, x15
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x1, x6
        sub     x26, x14, x19
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x2, x5
        sub     x26, x13, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x3, x4
        sub     x26, x12, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x17
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #424]
        ldp     x22, x23, [sp, #80]
        subs    x17, x17, x22
        sbc     x20, x20, x23
        sub     x22, x8, x0
        sub     x23, x9, x16
        mul     x24, x22, x23
        smulh   x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x1, x7
        sub     x25, x15, x19
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x2, x6
        sub     x25, x14, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x3, x5
        sub     x25, x13, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x17
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #96]
        subs    x17, x17, x22
        sbc     x20, x20, x24
        sub     x22, x1, x8
        sub     x24, x16, x19
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x2, x7
        sub     x26, x15, x10
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x3, x6
        sub     x26, x14, x11
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x5, x4, x5
        sub     x13, x13, x12
        mul     x24, x5, x13
        smulh   x5, x5, x13
        adds    x13, x25, x24
        adc     x5, x22, x5
        adds    x13, x13, x17
        adc     x5, x5, x20
        adds    x13, x13, x21
        adc     x5, x5, xzr
        and     x21, x13, #0x3ffffffffffffff
        lsr     x13, x13, #58
        orr     x5, x13, x5, lsl #6
        stp     x23, x21, [sp, #440]
        ldp     x13, x21, [sp, #112]
        subs    x13, x17, x13
        sbc     x17, x20, x21
        sub     x0, x1, x0
        sub     x1, x9, x19
        mul     x9, x0, x1
        smulh   x0, x0, x1
        sub     x1, x2, x8
        sub     x2, x16, x10
        mul     x8, x1, x2
        smulh   x1, x1, x2
        adds    x2, x9, x8
        adc     x0, x0, x1
        sub     x1, x3, x7
        sub     x3, x15, x11
        mul     x7, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x7
        adc     x0, x0, x1
        sub     x1, x4, x6
        sub     x3, x14, x12
        mul     x4, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x4
        adc     x0, x0, x1
        adds    x1, x2, x13
        adc     x0, x0, x17
        adds    x1, x1, x5
        adc     x0, x0, xzr
        and     x2, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        orr     x0, x1, x0, lsl #7
        ldp     x1, x3, [sp, #128]
        add     x0, x1, x0
        and     x1, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        add     x0, x3, x0
        stp     x1, x0, [sp, #392]
        str     x2, [sp, #456]

// y2a = z1 * y2

        add     x0, sp, #680
        ldp     x1, x2, [x0]
        ldp     x3, x4, [x0, #16]
        ldp     x5, x6, [x0, #32]
        ldp     x7, x8, [x0, #48]
        ldr     x0, [x0, #64]
        ldr     x9, [sp, #160]
        ldp     x10, x11, [x9, #72]
        ldp     x12, x13, [x9, #88]
        ldp     x14, x15, [x9, #104]
        ldp     x16, x17, [x9, #120]
        ldr     x9, [x9, #136]
        and     x19, x10, #0x3ffffffffffffff
        lsr     x10, x10, #58
        orr     x10, x10, x11, lsl #6
        and     x10, x10, #0x3ffffffffffffff
        lsr     x11, x11, #52
        orr     x11, x11, x12, lsl #12
        and     x11, x11, #0x3ffffffffffffff
        lsr     x12, x12, #46
        orr     x12, x12, x13, lsl #18
        and     x12, x12, #0x3ffffffffffffff
        lsr     x13, x13, #40
        orr     x13, x13, x14, lsl #24
        and     x13, x13, #0x3ffffffffffffff
        lsr     x14, x14, #34
        orr     x14, x14, x15, lsl #30
        and     x14, x14, #0x3ffffffffffffff
        lsr     x15, x15, #28
        orr     x15, x15, x16, lsl #36
        and     x15, x15, #0x3ffffffffffffff
        lsr     x16, x16, #22
        orr     x16, x16, x17, lsl #42
        and     x16, x16, #0x3ffffffffffffff
        lsr     x17, x17, #16
        orr     x9, x17, x9, lsl #48
        mul     x17, x2, x10
        umulh   x20, x2, x10
        stp     x17, x20, [sp, #0]
        mul     x21, x3, x11
        umulh   x22, x3, x11
        stp     x21, x22, [sp, #16]
        adds    x17, x17, x21
        adc     x20, x20, x22
        mul     x21, x4, x12
        umulh   x22, x4, x12
        stp     x21, x22, [sp, #32]
        adds    x17, x17, x21
        adc     x20, x20, x22
        mul     x21, x5, x13
        umulh   x22, x5, x13
        stp     x21, x22, [sp, #48]
        adds    x17, x17, x21
        adc     x20, x20, x22
        mul     x21, x6, x14
        umulh   x22, x6, x14
        stp     x21, x22, [sp, #64]
        adds    x17, x17, x21
        adc     x20, x20, x22
        mul     x21, x7, x15
        umulh   x22, x7, x15
        stp     x21, x22, [sp, #80]
        adds    x17, x17, x21
        adc     x20, x20, x22
        mul     x21, x8, x16
        umulh   x22, x8, x16
        stp     x21, x22, [sp, #96]
        adds    x17, x17, x21
        adc     x20, x20, x22
        mul     x21, x0, x9
        umulh   x22, x0, x9
        stp     x21, x22, [sp, #112]
        adds    x17, x17, x21
        adc     x20, x20, x22
        mul     x21, x1, x19
        umulh   x22, x1, x19
        adds    x21, x17, x21
        adc     x22, x20, x22
        adds    x17, x21, x17
        adc     x20, x22, x20
        sub     x21, x2, x0
        sub     x22, x9, x10
        mul     x23, x21, x22
        smulh   x21, x21, x22
        sub     x22, x3, x8
        sub     x24, x16, x11
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x4, x7
        sub     x24, x15, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x5, x6
        sub     x24, x14, x13
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        adds    x22, x23, x23
        adc     x21, x21, x21
        adds    x22, x22, x17
        adc     x21, x21, x20
        and     x23, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x21, x22, x21, lsl #6
        ldp     x22, x24, [sp, #0]
        subs    x17, x17, x22
        sbc     x20, x20, x24
        sub     x22, x3, x0
        sub     x24, x9, x11
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x4, x8
        sub     x26, x16, x12
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x5, x7
        sub     x26, x15, x13
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x1, x2
        sub     x26, x10, x19
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x17
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #128]
        ldp     x22, x23, [sp, #16]
        subs    x17, x17, x22
        sbc     x20, x20, x23
        sub     x22, x4, x0
        sub     x23, x9, x12
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x5, x8
        sub     x25, x16, x13
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x6, x7
        sub     x25, x15, x14
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x1, x3
        sub     x25, x11, x19
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x17
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #32]
        subs    x17, x17, x22
        sbc     x20, x20, x24
        sub     x22, x5, x0
        sub     x24, x9, x13
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x6, x8
        sub     x26, x16, x14
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x1, x4
        sub     x26, x12, x19
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x2, x3
        sub     x26, x11, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x17
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        add     x22, sp, #464
        stp     x23, x24, [x22, #16]
        ldp     x22, x23, [sp, #48]
        subs    x17, x17, x22
        sbc     x20, x20, x23
        sub     x22, x6, x0
        sub     x23, x9, x14
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x7, x8
        sub     x25, x16, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x1, x5
        sub     x25, x13, x19
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x2, x4
        sub     x25, x12, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x17
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #64]
        subs    x17, x17, x22
        sbc     x20, x20, x24
        sub     x22, x7, x0
        sub     x24, x9, x15
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x1, x6
        sub     x26, x14, x19
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x2, x5
        sub     x26, x13, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x3, x4
        sub     x26, x12, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x17
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        add     x22, sp, #464
        stp     x23, x24, [x22, #32]
        ldp     x22, x23, [sp, #80]
        subs    x17, x17, x22
        sbc     x20, x20, x23
        sub     x22, x8, x0
        sub     x23, x9, x16
        mul     x24, x22, x23
        smulh   x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x1, x7
        sub     x25, x15, x19
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x2, x6
        sub     x25, x14, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x3, x5
        sub     x25, x13, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x17
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #96]
        subs    x17, x17, x22
        sbc     x20, x20, x24
        sub     x22, x1, x8
        sub     x24, x16, x19
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x2, x7
        sub     x26, x15, x10
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x3, x6
        sub     x26, x14, x11
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x5, x4, x5
        sub     x13, x13, x12
        mul     x24, x5, x13
        smulh   x5, x5, x13
        adds    x13, x25, x24
        adc     x5, x22, x5
        adds    x13, x13, x17
        adc     x5, x5, x20
        adds    x13, x13, x21
        adc     x5, x5, xzr
        and     x21, x13, #0x3ffffffffffffff
        lsr     x13, x13, #58
        orr     x5, x13, x5, lsl #6
        add     x13, sp, #464
        stp     x23, x21, [x13, #48]
        ldp     x13, x21, [sp, #112]
        subs    x13, x17, x13
        sbc     x17, x20, x21
        sub     x0, x1, x0
        sub     x1, x9, x19
        mul     x9, x0, x1
        smulh   x0, x0, x1
        sub     x1, x2, x8
        sub     x2, x16, x10
        mul     x8, x1, x2
        smulh   x1, x1, x2
        adds    x2, x9, x8
        adc     x0, x0, x1
        sub     x1, x3, x7
        sub     x3, x15, x11
        mul     x7, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x7
        adc     x0, x0, x1
        sub     x1, x4, x6
        sub     x3, x14, x12
        mul     x4, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x4
        adc     x0, x0, x1
        adds    x1, x2, x13
        adc     x0, x0, x17
        adds    x1, x1, x5
        adc     x0, x0, xzr
        and     x2, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        orr     x0, x1, x0, lsl #7
        ldp     x1, x3, [sp, #128]
        add     x0, x1, x0
        and     x1, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        add     x0, x3, x0
        add     x3, sp, #464
        stp     x1, x0, [x3]
        str     x2, [x3, #64]

// u2 = z1sq * x2

        ldp     x0, x1, [sp, #320]
        ldp     x2, x3, [sp, #336]
        ldp     x4, x5, [sp, #352]
        ldp     x6, x7, [sp, #368]
        ldr     x8, [sp, #384]
        ldr     x9, [sp, #160]
        ldp     x10, x11, [x9]
        ldp     x12, x13, [x9, #16]
        ldp     x14, x15, [x9, #32]
        ldp     x16, x17, [x9, #48]
        ldr     x9, [x9, #64]
        and     x19, x10, #0x3ffffffffffffff
        lsr     x10, x10, #58
        orr     x10, x10, x11, lsl #6
        and     x10, x10, #0x3ffffffffffffff
        lsr     x11, x11, #52
        orr     x11, x11, x12, lsl #12
        and     x11, x11, #0x3ffffffffffffff
        lsr     x12, x12, #46
        orr     x12, x12, x13, lsl #18
        and     x12, x12, #0x3ffffffffffffff
        lsr     x13, x13, #40
        orr     x13, x13, x14, lsl #24
        and     x13, x13, #0x3ffffffffffffff
        lsr     x14, x14, #34
        orr     x14, x14, x15, lsl #30
        and     x14, x14, #0x3ffffffffffffff
        lsr     x15, x15, #28
        orr     x15, x15, x16, lsl #36
        and     x15, x15, #0x3ffffffffffffff
        lsr     x16, x16, #22
        orr     x16, x16, x17, lsl #42
        and     x16, x16, #0x3ffffffffffffff
        lsr     x17, x17, #16
        orr     x9, x17, x9, lsl #48
        mul     x17, x1, x10
        umulh   x20, x1, x10
        stp     x17, x20, [sp, #0]
        mul     x21, x2, x11
        umulh   x22, x2, x11
        stp     x21, x22, [sp, #16]
        adds    x17, x17, x21
        adc     x20, x20, x22
        mul     x21, x3, x12
        umulh   x22, x3, x12
        stp     x21, x22, [sp, #32]
        adds    x17, x17, x21
        adc     x20, x20, x22
        mul     x21, x4, x13
        umulh   x22, x4, x13
        stp     x21, x22, [sp, #48]
        adds    x17, x17, x21
        adc     x20, x20, x22
        mul     x21, x5, x14
        umulh   x22, x5, x14
        stp     x21, x22, [sp, #64]
        adds    x17, x17, x21
        adc     x20, x20, x22
        mul     x21, x6, x15
        umulh   x22, x6, x15
        stp     x21, x22, [sp, #80]
        adds    x17, x17, x21
        adc     x20, x20, x22
        mul     x21, x7, x16
        umulh   x22, x7, x16
        stp     x21, x22, [sp, #96]
        adds    x17, x17, x21
        adc     x20, x20, x22
        mul     x21, x8, x9
        umulh   x22, x8, x9
        stp     x21, x22, [sp, #112]
        adds    x17, x17, x21
        adc     x20, x20, x22
        mul     x21, x0, x19
        umulh   x22, x0, x19
        adds    x21, x17, x21
        adc     x22, x20, x22
        adds    x17, x21, x17
        adc     x20, x22, x20
        sub     x21, x1, x8
        sub     x22, x9, x10
        mul     x23, x21, x22
        smulh   x21, x21, x22
        sub     x22, x2, x7
        sub     x24, x16, x11
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x3, x6
        sub     x24, x15, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x4, x5
        sub     x24, x14, x13
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        adds    x22, x23, x23
        adc     x21, x21, x21
        adds    x22, x22, x17
        adc     x21, x21, x20
        and     x23, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x21, x22, x21, lsl #6
        ldp     x22, x24, [sp, #0]
        subs    x17, x17, x22
        sbc     x20, x20, x24
        sub     x22, x2, x8
        sub     x24, x9, x11
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x3, x7
        sub     x26, x16, x12
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x4, x6
        sub     x26, x15, x13
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x0, x1
        sub     x26, x10, x19
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x17
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #128]
        ldp     x22, x23, [sp, #16]
        subs    x17, x17, x22
        sbc     x20, x20, x23
        sub     x22, x3, x8
        sub     x23, x9, x12
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x4, x7
        sub     x25, x16, x13
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x5, x6
        sub     x25, x15, x14
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x0, x2
        sub     x25, x11, x19
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x17
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #32]
        subs    x17, x17, x22
        sbc     x20, x20, x24
        sub     x22, x4, x8
        sub     x24, x9, x13
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x5, x7
        sub     x26, x16, x14
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x0, x3
        sub     x26, x12, x19
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x1, x2
        sub     x26, x11, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x17
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        add     x22, sp, #536
        stp     x23, x24, [x22, #16]
        ldp     x22, x23, [sp, #48]
        subs    x17, x17, x22
        sbc     x20, x20, x23
        sub     x22, x5, x8
        sub     x23, x9, x14
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x6, x7
        sub     x25, x16, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x0, x4
        sub     x25, x13, x19
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x1, x3
        sub     x25, x12, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x17
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #64]
        subs    x17, x17, x22
        sbc     x20, x20, x24
        sub     x22, x6, x8
        sub     x24, x9, x15
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x0, x5
        sub     x26, x14, x19
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x1, x4
        sub     x26, x13, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x2, x3
        sub     x26, x12, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x17
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        add     x22, sp, #536
        stp     x23, x24, [x22, #32]
        ldp     x22, x23, [sp, #80]
        subs    x17, x17, x22
        sbc     x20, x20, x23
        sub     x22, x7, x8
        sub     x23, x9, x16
        mul     x24, x22, x23
        smulh   x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x0, x6
        sub     x25, x15, x19
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x1, x5
        sub     x25, x14, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x2, x4
        sub     x25, x13, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x17
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #96]
        subs    x17, x17, x22
        sbc     x20, x20, x24
        sub     x22, x0, x7
        sub     x24, x16, x19
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x1, x6
        sub     x26, x15, x10
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x2, x5
        sub     x26, x14, x11
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x4, x3, x4
        sub     x13, x13, x12
        mul     x24, x4, x13
        smulh   x4, x4, x13
        adds    x13, x25, x24
        adc     x4, x22, x4
        adds    x13, x13, x17
        adc     x4, x4, x20
        adds    x13, x13, x21
        adc     x4, x4, xzr
        and     x21, x13, #0x3ffffffffffffff
        lsr     x13, x13, #58
        orr     x4, x13, x4, lsl #6
        add     x13, sp, #536
        stp     x23, x21, [x13, #48]
        ldp     x13, x21, [sp, #112]
        subs    x13, x17, x13
        sbc     x17, x20, x21
        sub     x0, x0, x8
        sub     x8, x9, x19
        mul     x9, x0, x8
        smulh   x0, x0, x8
        sub     x1, x1, x7
        sub     x7, x16, x10
        mul     x8, x1, x7
        smulh   x1, x1, x7
        adds    x7, x9, x8
        adc     x0, x0, x1
        sub     x1, x2, x6
        sub     x2, x15, x11
        mul     x6, x1, x2
        smulh   x1, x1, x2
        adds    x2, x7, x6
        adc     x0, x0, x1
        sub     x1, x3, x5
        sub     x3, x14, x12
        mul     x5, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x5
        adc     x0, x0, x1
        adds    x1, x2, x13
        adc     x0, x0, x17
        adds    x1, x1, x4
        adc     x0, x0, xzr
        and     x2, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        orr     x0, x1, x0, lsl #7
        ldp     x1, x3, [sp, #128]
        add     x0, x1, x0
        and     x1, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        add     x0, x3, x0
        add     x3, sp, #536
        stp     x1, x0, [x3]
        str     x2, [x3, #64]

// u1 = z2sq * x1

        ldp     x0, x1, [sp, #176]
        ldp     x2, x3, [sp, #192]
        ldp     x4, x5, [sp, #208]
        ldp     x6, x7, [sp, #224]
        ldr     x8, [sp, #240]
        ldr     x9, [sp, #152]
        ldp     x10, x11, [x9]
        ldp     x12, x13, [x9, #16]
        ldp     x14, x15, [x9, #32]
        ldp     x16, x17, [x9, #48]
        ldr     x9, [x9, #64]
        and     x19, x10, #0x3ffffffffffffff
        lsr     x10, x10, #58
        orr     x10, x10, x11, lsl #6
        and     x10, x10, #0x3ffffffffffffff
        lsr     x11, x11, #52
        orr     x11, x11, x12, lsl #12
        and     x11, x11, #0x3ffffffffffffff
        lsr     x12, x12, #46
        orr     x12, x12, x13, lsl #18
        and     x12, x12, #0x3ffffffffffffff
        lsr     x13, x13, #40
        orr     x13, x13, x14, lsl #24
        and     x13, x13, #0x3ffffffffffffff
        lsr     x14, x14, #34
        orr     x14, x14, x15, lsl #30
        and     x14, x14, #0x3ffffffffffffff
        lsr     x15, x15, #28
        orr     x15, x15, x16, lsl #36
        and     x15, x15, #0x3ffffffffffffff
        lsr     x16, x16, #22
        orr     x16, x16, x17, lsl #42
        and     x16, x16, #0x3ffffffffffffff
        lsr     x17, x17, #16
        orr     x9, x17, x9, lsl #48
        mul     x17, x1, x10
        umulh   x20, x1, x10
        stp     x17, x20, [sp, #0]
        mul     x21, x2, x11
        umulh   x22, x2, x11
        stp     x21, x22, [sp, #16]
        adds    x17, x17, x21
        adc     x20, x20, x22
        mul     x21, x3, x12
        umulh   x22, x3, x12
        stp     x21, x22, [sp, #32]
        adds    x17, x17, x21
        adc     x20, x20, x22
        mul     x21, x4, x13
        umulh   x22, x4, x13
        stp     x21, x22, [sp, #48]
        adds    x17, x17, x21
        adc     x20, x20, x22
        mul     x21, x5, x14
        umulh   x22, x5, x14
        stp     x21, x22, [sp, #64]
        adds    x17, x17, x21
        adc     x20, x20, x22
        mul     x21, x6, x15
        umulh   x22, x6, x15
        stp     x21, x22, [sp, #80]
        adds    x17, x17, x21
        adc     x20, x20, x22
        mul     x21, x7, x16
        umulh   x22, x7, x16
        stp     x21, x22, [sp, #96]
        adds    x17, x17, x21
        adc     x20, x20, x22
        mul     x21, x8, x9
        umulh   x22, x8, x9
        stp     x21, x22, [sp, #112]
        adds    x17, x17, x21
        adc     x20, x20, x22
        mul     x21, x0, x19
        umulh   x22, x0, x19
        adds    x21, x17, x21
        adc     x22, x20, x22
        adds    x17, x21, x17
        adc     x20, x22, x20
        sub     x21, x1, x8
        sub     x22, x9, x10
        mul     x23, x21, x22
        smulh   x21, x21, x22
        sub     x22, x2, x7
        sub     x24, x16, x11
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x3, x6
        sub     x24, x15, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x4, x5
        sub     x24, x14, x13
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        adds    x22, x23, x23
        adc     x21, x21, x21
        adds    x22, x22, x17
        adc     x21, x21, x20
        and     x23, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x21, x22, x21, lsl #6
        ldp     x22, x24, [sp, #0]
        subs    x17, x17, x22
        sbc     x20, x20, x24
        sub     x22, x2, x8
        sub     x24, x9, x11
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x3, x7
        sub     x26, x16, x12
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x4, x6
        sub     x26, x15, x13
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x0, x1
        sub     x26, x10, x19
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x17
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #128]
        ldp     x22, x23, [sp, #16]
        subs    x17, x17, x22
        sbc     x20, x20, x23
        sub     x22, x3, x8
        sub     x23, x9, x12
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x4, x7
        sub     x25, x16, x13
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x5, x6
        sub     x25, x15, x14
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x0, x2
        sub     x25, x11, x19
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x17
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #32]
        subs    x17, x17, x22
        sbc     x20, x20, x24
        sub     x22, x4, x8
        sub     x24, x9, x13
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x5, x7
        sub     x26, x16, x14
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x0, x3
        sub     x26, x12, x19
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x1, x2
        sub     x26, x11, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x17
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        add     x22, sp, #608
        stp     x23, x24, [x22, #16]
        ldp     x22, x23, [sp, #48]
        subs    x17, x17, x22
        sbc     x20, x20, x23
        sub     x22, x5, x8
        sub     x23, x9, x14
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x6, x7
        sub     x25, x16, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x0, x4
        sub     x25, x13, x19
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x1, x3
        sub     x25, x12, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x17
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #64]
        subs    x17, x17, x22
        sbc     x20, x20, x24
        sub     x22, x6, x8
        sub     x24, x9, x15
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x0, x5
        sub     x26, x14, x19
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x1, x4
        sub     x26, x13, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x2, x3
        sub     x26, x12, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x17
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        add     x22, sp, #608
        stp     x23, x24, [x22, #32]
        ldp     x22, x23, [sp, #80]
        subs    x17, x17, x22
        sbc     x20, x20, x23
        sub     x22, x7, x8
        sub     x23, x9, x16
        mul     x24, x22, x23
        smulh   x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x0, x6
        sub     x25, x15, x19
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x1, x5
        sub     x25, x14, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x2, x4
        sub     x25, x13, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x17
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #96]
        subs    x17, x17, x22
        sbc     x20, x20, x24
        sub     x22, x0, x7
        sub     x24, x16, x19
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x1, x6
        sub     x26, x15, x10
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x2, x5
        sub     x26, x14, x11
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x4, x3, x4
        sub     x13, x13, x12
        mul     x24, x4, x13
        smulh   x4, x4, x13
        adds    x13, x25, x24
        adc     x4, x22, x4
        adds    x13, x13, x17
        adc     x4, x4, x20
        adds    x13, x13, x21
        adc     x4, x4, xzr
        and     x21, x13, #0x3ffffffffffffff
        lsr     x13, x13, #58
        orr     x4, x13, x4, lsl #6
        add     x13, sp, #608
        stp     x23, x21, [x13, #48]
        ldp     x13, x21, [sp, #112]
        subs    x13, x17, x13
        sbc     x17, x20, x21
        sub     x0, x0, x8
        sub     x8, x9, x19
        mul     x9, x0, x8
        smulh   x0, x0, x8
        sub     x1, x1, x7
        sub     x7, x16, x10
        mul     x8, x1, x7
        smulh   x1, x1, x7
        adds    x7, x9, x8
        adc     x0, x0, x1
        sub     x1, x2, x6
        sub     x2, x15, x11
        mul     x6, x1, x2
        smulh   x1, x1, x2
        adds    x2, x7, x6
        adc     x0, x0, x1
        sub     x1, x3, x5
        sub     x3, x14, x12
        mul     x5, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x5
        adc     x0, x0, x1
        adds    x1, x2, x13
        adc     x0, x0, x17
        adds    x1, x1, x4
        adc     x0, x0, xzr
        and     x2, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        orr     x0, x1, x0, lsl #7
        ldp     x1, x3, [sp, #128]
        add     x0, x1, x0
        and     x1, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        add     x0, x3, x0
        add     x3, sp, #608
        stp     x1, x0, [x3]
        str     x2, [x3, #64]

// s2 = z1sq * y2a

        ldp     x0, x1, [sp, #320]
        ldp     x2, x3, [sp, #336]
        ldp     x4, x5, [sp, #352]
        ldp     x6, x7, [sp, #368]
        ldr     x8, [sp, #384]
        add     x9, sp, #464
        ldp     x10, x11, [x9]
        ldp     x12, x13, [x9, #16]
        ldp     x14, x15, [x9, #32]
        ldp     x16, x17, [x9, #48]
        ldr     x9, [x9, #64]
        mul     x19, x1, x11
        umulh   x20, x1, x11
        stp     x19, x20, [sp, #0]
        mul     x21, x2, x12
        umulh   x22, x2, x12
        stp     x21, x22, [sp, #16]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x3, x13
        umulh   x22, x3, x13
        stp     x21, x22, [sp, #32]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x4, x14
        umulh   x22, x4, x14
        stp     x21, x22, [sp, #48]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x5, x15
        umulh   x22, x5, x15
        stp     x21, x22, [sp, #64]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x6, x16
        umulh   x22, x6, x16
        stp     x21, x22, [sp, #80]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x7, x17
        umulh   x22, x7, x17
        stp     x21, x22, [sp, #96]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x8, x9
        umulh   x22, x8, x9
        stp     x21, x22, [sp, #112]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x0, x10
        umulh   x22, x0, x10
        adds    x21, x19, x21
        adc     x22, x20, x22
        adds    x19, x21, x19
        adc     x20, x22, x20
        sub     x21, x1, x8
        sub     x22, x9, x11
        mul     x23, x21, x22
        smulh   x21, x21, x22
        sub     x22, x2, x7
        sub     x24, x17, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x3, x6
        sub     x24, x16, x13
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x4, x5
        sub     x24, x15, x14
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        adds    x22, x23, x23
        adc     x21, x21, x21
        adds    x22, x22, x19
        adc     x21, x21, x20
        and     x23, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x21, x22, x21, lsl #6
        ldp     x22, x24, [sp, #0]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x2, x8
        sub     x24, x9, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x3, x7
        sub     x26, x17, x13
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x4, x6
        sub     x26, x16, x14
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x0, x1
        sub     x26, x11, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #128]
        ldp     x22, x23, [sp, #16]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x3, x8
        sub     x23, x9, x13
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x4, x7
        sub     x25, x17, x14
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x5, x6
        sub     x25, x16, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x0, x2
        sub     x25, x12, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #32]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x4, x8
        sub     x24, x9, x14
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x5, x7
        sub     x26, x17, x15
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x0, x3
        sub     x26, x13, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x1, x2
        sub     x26, x12, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        add     x22, sp, #464
        stp     x23, x24, [x22, #16]
        ldp     x22, x23, [sp, #48]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x5, x8
        sub     x23, x9, x15
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x6, x7
        sub     x25, x17, x16
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x0, x4
        sub     x25, x14, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x1, x3
        sub     x25, x13, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #64]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x6, x8
        sub     x24, x9, x16
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x0, x5
        sub     x26, x15, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x1, x4
        sub     x26, x14, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x2, x3
        sub     x26, x13, x12
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        add     x22, sp, #464
        stp     x23, x24, [x22, #32]
        ldp     x22, x23, [sp, #80]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x7, x8
        sub     x23, x9, x17
        mul     x24, x22, x23
        smulh   x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x0, x6
        sub     x25, x16, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x1, x5
        sub     x25, x15, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x2, x4
        sub     x25, x14, x12
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #96]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x0, x7
        sub     x24, x17, x10
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x1, x6
        sub     x26, x16, x11
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x2, x5
        sub     x26, x15, x12
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x4, x3, x4
        sub     x14, x14, x13
        mul     x24, x4, x14
        smulh   x4, x4, x14
        adds    x14, x25, x24
        adc     x4, x22, x4
        adds    x14, x14, x19
        adc     x4, x4, x20
        adds    x14, x14, x21
        adc     x4, x4, xzr
        and     x21, x14, #0x3ffffffffffffff
        lsr     x14, x14, #58
        orr     x4, x14, x4, lsl #6
        add     x14, sp, #464
        stp     x23, x21, [x14, #48]
        ldp     x14, x21, [sp, #112]
        subs    x14, x19, x14
        sbc     x19, x20, x21
        sub     x0, x0, x8
        sub     x8, x9, x10
        mul     x9, x0, x8
        smulh   x0, x0, x8
        sub     x1, x1, x7
        sub     x7, x17, x11
        mul     x8, x1, x7
        smulh   x1, x1, x7
        adds    x7, x9, x8
        adc     x0, x0, x1
        sub     x1, x2, x6
        sub     x2, x16, x12
        mul     x6, x1, x2
        smulh   x1, x1, x2
        adds    x2, x7, x6
        adc     x0, x0, x1
        sub     x1, x3, x5
        sub     x3, x15, x13
        mul     x5, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x5
        adc     x0, x0, x1
        adds    x1, x2, x14
        adc     x0, x0, x19
        adds    x1, x1, x4
        adc     x0, x0, xzr
        and     x2, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        orr     x0, x1, x0, lsl #7
        ldp     x1, x3, [sp, #128]
        add     x0, x1, x0
        and     x1, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        add     x0, x3, x0
        add     x3, sp, #464
        stp     x1, x0, [x3]
        str     x2, [x3, #64]

// s1 = z2sq * y1a

        ldp     x0, x1, [sp, #176]
        ldp     x2, x3, [sp, #192]
        ldp     x4, x5, [sp, #208]
        ldp     x6, x7, [sp, #224]
        ldr     x8, [sp, #240]
        ldp     x9, x10, [sp, #392]
        ldp     x11, x12, [sp, #408]
        ldp     x13, x14, [sp, #424]
        ldp     x15, x16, [sp, #440]
        ldr     x17, [sp, #456]
        mul     x19, x1, x10
        umulh   x20, x1, x10
        stp     x19, x20, [sp, #0]
        mul     x21, x2, x11
        umulh   x22, x2, x11
        stp     x21, x22, [sp, #16]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x3, x12
        umulh   x22, x3, x12
        stp     x21, x22, [sp, #32]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x4, x13
        umulh   x22, x4, x13
        stp     x21, x22, [sp, #48]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x5, x14
        umulh   x22, x5, x14
        stp     x21, x22, [sp, #64]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x6, x15
        umulh   x22, x6, x15
        stp     x21, x22, [sp, #80]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x7, x16
        umulh   x22, x7, x16
        stp     x21, x22, [sp, #96]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x8, x17
        umulh   x22, x8, x17
        stp     x21, x22, [sp, #112]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x0, x9
        umulh   x22, x0, x9
        adds    x21, x19, x21
        adc     x22, x20, x22
        adds    x19, x21, x19
        adc     x20, x22, x20
        sub     x21, x1, x8
        sub     x22, x17, x10
        mul     x23, x21, x22
        smulh   x21, x21, x22
        sub     x22, x2, x7
        sub     x24, x16, x11
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x3, x6
        sub     x24, x15, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x4, x5
        sub     x24, x14, x13
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        adds    x22, x23, x23
        adc     x21, x21, x21
        adds    x22, x22, x19
        adc     x21, x21, x20
        and     x23, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x21, x22, x21, lsl #6
        ldp     x22, x24, [sp, #0]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x2, x8
        sub     x24, x17, x11
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x3, x7
        sub     x26, x16, x12
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x4, x6
        sub     x26, x15, x13
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x0, x1
        sub     x26, x10, x9
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #128]
        ldp     x22, x23, [sp, #16]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x3, x8
        sub     x23, x17, x12
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x4, x7
        sub     x25, x16, x13
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x5, x6
        sub     x25, x15, x14
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x0, x2
        sub     x25, x11, x9
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #32]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x4, x8
        sub     x24, x17, x13
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x5, x7
        sub     x26, x16, x14
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x0, x3
        sub     x26, x12, x9
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x1, x2
        sub     x26, x11, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #408]
        ldp     x22, x23, [sp, #48]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x5, x8
        sub     x23, x17, x14
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x6, x7
        sub     x25, x16, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x0, x4
        sub     x25, x13, x9
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x1, x3
        sub     x25, x12, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #64]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x6, x8
        sub     x24, x17, x15
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x0, x5
        sub     x26, x14, x9
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x1, x4
        sub     x26, x13, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x2, x3
        sub     x26, x12, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #424]
        ldp     x22, x23, [sp, #80]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x7, x8
        sub     x23, x17, x16
        mul     x24, x22, x23
        smulh   x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x0, x6
        sub     x25, x15, x9
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x1, x5
        sub     x25, x14, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x2, x4
        sub     x25, x13, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #96]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x0, x7
        sub     x24, x16, x9
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x1, x6
        sub     x26, x15, x10
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x2, x5
        sub     x26, x14, x11
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x4, x3, x4
        sub     x13, x13, x12
        mul     x24, x4, x13
        smulh   x4, x4, x13
        adds    x13, x25, x24
        adc     x4, x22, x4
        adds    x13, x13, x19
        adc     x4, x4, x20
        adds    x13, x13, x21
        adc     x4, x4, xzr
        and     x21, x13, #0x3ffffffffffffff
        lsr     x13, x13, #58
        orr     x4, x13, x4, lsl #6
        stp     x23, x21, [sp, #440]
        ldp     x13, x21, [sp, #112]
        subs    x13, x19, x13
        sbc     x19, x20, x21
        sub     x0, x0, x8
        sub     x8, x17, x9
        mul     x9, x0, x8
        smulh   x0, x0, x8
        sub     x1, x1, x7
        sub     x7, x16, x10
        mul     x8, x1, x7
        smulh   x1, x1, x7
        adds    x7, x9, x8
        adc     x0, x0, x1
        sub     x1, x2, x6
        sub     x2, x15, x11
        mul     x6, x1, x2
        smulh   x1, x1, x2
        adds    x2, x7, x6
        adc     x0, x0, x1
        sub     x1, x3, x5
        sub     x3, x14, x12
        mul     x5, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x5
        adc     x0, x0, x1
        adds    x1, x2, x13
        adc     x0, x0, x19
        adds    x1, x1, x4
        adc     x0, x0, xzr
        and     x2, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        orr     x0, x1, x0, lsl #7
        ldp     x1, x3, [sp, #128]
        add     x0, x1, x0
        and     x1, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        add     x0, x3, x0
        stp     x1, x0, [sp, #392]
        str     x2, [sp, #456]

// zz = h^2 where h = u2 - u1

        mov     x0, #0x7fffffffffffffe
        mov     x1, #0x3fffffffffffffe
        add     x2, sp, #536
        add     x3, sp, #608
        ldp     x4, x5, [x2]
        ldp     x6, x7, [x3]
        add     x4, x4, x0
        sub     x4, x4, x6
        add     x5, x5, x0
        sub     x5, x5, x7
        ldp     x6, x7, [x2, #16]
        ldp     x8, x9, [x3, #16]
        add     x6, x6, x0
        sub     x6, x6, x8
        add     x7, x7, x0
        sub     x7, x7, x9
        ldp     x8, x9, [x2, #32]
        ldp     x10, x11, [x3, #32]
        add     x8, x8, x0
        sub     x8, x8, x10
        add     x9, x9, x0
        sub     x9, x9, x11
        ldp     x10, x11, [x2, #48]
        ldp     x12, x13, [x3, #48]
        add     x10, x10, x0
        sub     x10, x10, x12
        add     x0, x11, x0
        sub     x0, x0, x13
        ldr     x2, [x2, #64]
        ldr     x3, [x3, #64]
        add     x1, x2, x1
        sub     x1, x1, x3
        lsl     x2, x5, #1
        lsl     x3, x6, #1
        lsl     x11, x7, #1
        lsl     x12, x8, #1
        lsl     x13, x9, #1
        lsl     x14, x10, #1
        lsl     x15, x0, #1
        lsl     x16, x1, #1
        mul     x17, x4, x4
        umulh   x19, x4, x4
        mul     x20, x2, x16
        umulh   x21, x2, x16
        adds    x17, x17, x20
        adc     x19, x19, x21
        mul     x20, x3, x15
        umulh   x21, x3, x15
        adds    x17, x17, x20
        adc     x19, x19, x21
        mul     x20, x11, x14
        umulh   x21, x11, x14
        adds    x17, x17, x20
        adc     x19, x19, x21
        mul     x20, x12, x13
        umulh   x21, x12, x13
        adds    x17, x17, x20
        adc     x19, x19, x21
        and     x20, x17, #0x3ffffffffffffff
        lsr     x17, x17, #58
        orr     x17, x17, x19, lsl #6
        lsr     x19, x19, #58
        mul     x21, x9, x13
        umulh   x9, x9, x13
        mul     x22, x4, x2
        umulh   x2, x4, x2
        adds    x21, x21, x22
        adc     x2, x9, x2
        mul     x9, x3, x16
        umulh   x22, x3, x16
        adds    x9, x21, x9
        adc     x2, x2, x22
        mul     x21, x11, x15
        umulh   x22, x11, x15
        adds    x9, x9, x21
        adc     x2, x2, x22
        mul     x21, x12, x14
        umulh   x22, x12, x14
        adds    x9, x9, x21
        adc     x2, x2, x22
        adds    x9, x9, x17
        adc     x2, x2, x19
        and     x17, x9, #0x3ffffffffffffff
        lsr     x9, x9, #58
        orr     x9, x9, x2, lsl #6
        lsr     x2, x2, #58
        mul     x19, x5, x5
        umulh   x21, x5, x5
        mul     x22, x4, x3
        umulh   x23, x4, x3
        adds    x19, x19, x22
        adc     x21, x21, x23
        mul     x22, x11, x16
        umulh   x23, x11, x16
        adds    x19, x19, x22
        adc     x21, x21, x23
        mul     x22, x12, x15
        umulh   x23, x12, x15
        adds    x19, x19, x22
        adc     x21, x21, x23
        mul     x22, x13, x14
        umulh   x23, x13, x14
        adds    x19, x19, x22
        adc     x21, x21, x23
        adds    x9, x19, x9
        adc     x2, x21, x2
        and     x19, x9, #0x3ffffffffffffff
        lsr     x9, x9, #58
        orr     x9, x9, x2, lsl #6
        lsr     x2, x2, #58
        mul     x21, x10, x14
        umulh   x10, x10, x14
        mul     x22, x4, x11
        umulh   x23, x4, x11
        adds    x21, x21, x22
        adc     x10, x10, x23
        mul     x22, x5, x3
        umulh   x3, x5, x3
        adds    x21, x21, x22
        adc     x3, x10, x3
        mul     x10, x12, x16
        umulh   x22, x12, x16
        adds    x10, x21, x10
        adc     x3, x3, x22
        mul     x21, x13, x15
        umulh   x22, x13, x15
        adds    x10, x10, x21
        adc     x3, x3, x22
        adds    x9, x10, x9
        adc     x2, x3, x2
        and     x3, x9, #0x3ffffffffffffff
        lsr     x9, x9, #58
        orr     x9, x9, x2, lsl #6
        lsr     x2, x2, #58
        stp     x19, x3, [sp, #336]
        mul     x3, x6, x6
        umulh   x10, x6, x6
        mul     x19, x4, x12
        umulh   x21, x4, x12
        adds    x3, x3, x19
        adc     x10, x10, x21
        mul     x19, x5, x11
        umulh   x21, x5, x11
        adds    x3, x3, x19
        adc     x10, x10, x21
        mul     x19, x13, x16
        umulh   x21, x13, x16
        adds    x3, x3, x19
        adc     x10, x10, x21
        mul     x19, x14, x15
        umulh   x21, x14, x15
        adds    x3, x3, x19
        adc     x10, x10, x21
        adds    x3, x3, x9
        adc     x2, x10, x2
        and     x9, x3, #0x3ffffffffffffff
        lsr     x3, x3, #58
        orr     x3, x3, x2, lsl #6
        lsr     x2, x2, #58
        mul     x10, x0, x15
        umulh   x0, x0, x15
        mul     x19, x4, x13
        umulh   x21, x4, x13
        adds    x10, x10, x19
        adc     x0, x0, x21
        mul     x19, x5, x12
        umulh   x21, x5, x12
        adds    x10, x10, x19
        adc     x0, x0, x21
        mul     x19, x6, x11
        umulh   x11, x6, x11
        adds    x10, x10, x19
        adc     x0, x0, x11
        mul     x11, x14, x16
        umulh   x19, x14, x16
        adds    x10, x10, x11
        adc     x0, x0, x19
        adds    x3, x10, x3
        adc     x0, x0, x2
        and     x2, x3, #0x3ffffffffffffff
        lsr     x3, x3, #58
        orr     x3, x3, x0, lsl #6
        lsr     x0, x0, #58
        stp     x9, x2, [sp, #352]
        mul     x2, x7, x7
        umulh   x9, x7, x7
        mul     x10, x4, x14
        umulh   x11, x4, x14
        adds    x2, x2, x10
        adc     x9, x9, x11
        mul     x10, x5, x13
        umulh   x11, x5, x13
        adds    x2, x2, x10
        adc     x9, x9, x11
        mul     x10, x6, x12
        umulh   x11, x6, x12
        adds    x2, x2, x10
        adc     x9, x9, x11
        mul     x10, x15, x16
        umulh   x11, x15, x16
        adds    x2, x2, x10
        adc     x9, x9, x11
        adds    x2, x2, x3
        adc     x0, x9, x0
        and     x3, x2, #0x3ffffffffffffff
        lsr     x2, x2, #58
        orr     x2, x2, x0, lsl #6
        lsr     x0, x0, #58
        mul     x9, x1, x16
        umulh   x1, x1, x16
        mul     x10, x4, x15
        umulh   x11, x4, x15
        adds    x9, x9, x10
        adc     x1, x1, x11
        mul     x10, x5, x14
        umulh   x11, x5, x14
        adds    x9, x9, x10
        adc     x1, x1, x11
        mul     x10, x6, x13
        umulh   x11, x6, x13
        adds    x9, x9, x10
        adc     x1, x1, x11
        mul     x10, x7, x12
        umulh   x11, x7, x12
        adds    x9, x9, x10
        adc     x1, x1, x11
        adds    x2, x9, x2
        adc     x0, x1, x0
        and     x1, x2, #0x3ffffffffffffff
        lsr     x2, x2, #58
        orr     x2, x2, x0, lsl #6
        lsr     x0, x0, #58
        stp     x3, x1, [sp, #368]
        mul     x1, x8, x8
        umulh   x3, x8, x8
        mul     x8, x4, x16
        umulh   x4, x4, x16
        adds    x1, x1, x8
        adc     x3, x3, x4
        mul     x4, x5, x15
        umulh   x5, x5, x15
        adds    x1, x1, x4
        adc     x3, x3, x5
        mul     x4, x6, x14
        umulh   x5, x6, x14
        adds    x1, x1, x4
        adc     x3, x3, x5
        mul     x4, x7, x13
        umulh   x5, x7, x13
        adds    x1, x1, x4
        adc     x3, x3, x5
        adds    x1, x1, x2
        adc     x0, x3, x0
        and     x2, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        orr     x1, x1, x0, lsl #7
        lsr     x0, x0, #57
        adds    x1, x20, x1
        adc     x0, xzr, x0
        and     x3, x1, #0x3ffffffffffffff
        lsr     x1, x1, #58
        orr     x0, x1, x0, lsl #6
        add     x0, x17, x0
        stp     x3, x0, [sp, #320]
        str     x2, [sp, #384]

// zzx1 = zz * u1

        ldp     x0, x1, [sp, #320]
        ldp     x2, x3, [sp, #336]
        ldp     x4, x5, [sp, #352]
        ldp     x6, x7, [sp, #368]
        ldr     x8, [sp, #384]
        add     x9, sp, #608
        ldp     x10, x11, [x9]
        ldp     x12, x13, [x9, #16]
        ldp     x14, x15, [x9, #32]
        ldp     x16, x17, [x9, #48]
        ldr     x9, [x9, #64]
        mul     x19, x1, x11
        umulh   x20, x1, x11
        stp     x19, x20, [sp, #0]
        mul     x21, x2, x12
        umulh   x22, x2, x12
        stp     x21, x22, [sp, #16]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x3, x13
        umulh   x22, x3, x13
        stp     x21, x22, [sp, #32]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x4, x14
        umulh   x22, x4, x14
        stp     x21, x22, [sp, #48]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x5, x15
        umulh   x22, x5, x15
        stp     x21, x22, [sp, #64]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x6, x16
        umulh   x22, x6, x16
        stp     x21, x22, [sp, #80]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x7, x17
        umulh   x22, x7, x17
        stp     x21, x22, [sp, #96]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x8, x9
        umulh   x22, x8, x9
        stp     x21, x22, [sp, #112]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x0, x10
        umulh   x22, x0, x10
        adds    x21, x19, x21
        adc     x22, x20, x22
        adds    x19, x21, x19
        adc     x20, x22, x20
        sub     x21, x1, x8
        sub     x22, x9, x11
        mul     x23, x21, x22
        smulh   x21, x21, x22
        sub     x22, x2, x7
        sub     x24, x17, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x3, x6
        sub     x24, x16, x13
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x4, x5
        sub     x24, x15, x14
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        adds    x22, x23, x23
        adc     x21, x21, x21
        adds    x22, x22, x19
        adc     x21, x21, x20
        and     x23, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x21, x22, x21, lsl #6
        ldp     x22, x24, [sp, #0]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x2, x8
        sub     x24, x9, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x3, x7
        sub     x26, x17, x13
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x4, x6
        sub     x26, x16, x14
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x0, x1
        sub     x26, x11, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #128]
        ldp     x22, x23, [sp, #16]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x3, x8
        sub     x23, x9, x13
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x4, x7
        sub     x25, x17, x14
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x5, x6
        sub     x25, x16, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x0, x2
        sub     x25, x12, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #32]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x4, x8
        sub     x24, x9, x14
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x5, x7
        sub     x26, x17, x15
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x0, x3
        sub     x26, x13, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x1, x2
        sub     x26, x12, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #192]
        ldp     x22, x23, [sp, #48]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x5, x8
        sub     x23, x9, x15
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x6, x7
        sub     x25, x17, x16
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x0, x4
        sub     x25, x14, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x1, x3
        sub     x25, x13, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #64]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x6, x8
        sub     x24, x9, x16
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x0, x5
        sub     x26, x15, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x1, x4
        sub     x26, x14, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x2, x3
        sub     x26, x13, x12
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #208]
        ldp     x22, x23, [sp, #80]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x7, x8
        sub     x23, x9, x17
        mul     x24, x22, x23
        smulh   x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x0, x6
        sub     x25, x16, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x1, x5
        sub     x25, x15, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x2, x4
        sub     x25, x14, x12
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #96]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x0, x7
        sub     x24, x17, x10
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x1, x6
        sub     x26, x16, x11
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x2, x5
        sub     x26, x15, x12
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x4, x3, x4
        sub     x14, x14, x13
        mul     x24, x4, x14
        smulh   x4, x4, x14
        adds    x14, x25, x24
        adc     x4, x22, x4
        adds    x14, x14, x19
        adc     x4, x4, x20
        adds    x14, x14, x21
        adc     x4, x4, xzr
        and     x21, x14, #0x3ffffffffffffff
        lsr     x14, x14, #58
        orr     x4, x14, x4, lsl #6
        stp     x23, x21, [sp, #224]
        ldp     x14, x21, [sp, #112]
        subs    x14, x19, x14
        sbc     x19, x20, x21
        sub     x0, x0, x8
        sub     x8, x9, x10
        mul     x9, x0, x8
        smulh   x0, x0, x8
        sub     x1, x1, x7
        sub     x7, x17, x11
        mul     x8, x1, x7
        smulh   x1, x1, x7
        adds    x7, x9, x8
        adc     x0, x0, x1
        sub     x1, x2, x6
        sub     x2, x16, x12
        mul     x6, x1, x2
        smulh   x1, x1, x2
        adds    x2, x7, x6
        adc     x0, x0, x1
        sub     x1, x3, x5
        sub     x3, x15, x13
        mul     x5, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x5
        adc     x0, x0, x1
        adds    x1, x2, x14
        adc     x0, x0, x19
        adds    x1, x1, x4
        adc     x0, x0, xzr
        and     x2, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        orr     x0, x1, x0, lsl #7
        ldp     x1, x3, [sp, #128]
        add     x0, x1, x0
        and     x1, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        add     x0, x3, x0
        stp     x1, x0, [sp, #176]
        str     x2, [sp, #240]

// zzx2 = zz * u2

        ldp     x0, x1, [sp, #320]
        ldp     x2, x3, [sp, #336]
        ldp     x4, x5, [sp, #352]
        ldp     x6, x7, [sp, #368]
        ldr     x8, [sp, #384]
        add     x9, sp, #536
        ldp     x10, x11, [x9]
        ldp     x12, x13, [x9, #16]
        ldp     x14, x15, [x9, #32]
        ldp     x16, x17, [x9, #48]
        ldr     x9, [x9, #64]
        mul     x19, x1, x11
        umulh   x20, x1, x11
        stp     x19, x20, [sp, #0]
        mul     x21, x2, x12
        umulh   x22, x2, x12
        stp     x21, x22, [sp, #16]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x3, x13
        umulh   x22, x3, x13
        stp     x21, x22, [sp, #32]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x4, x14
        umulh   x22, x4, x14
        stp     x21, x22, [sp, #48]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x5, x15
        umulh   x22, x5, x15
        stp     x21, x22, [sp, #64]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x6, x16
        umulh   x22, x6, x16
        stp     x21, x22, [sp, #80]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x7, x17
        umulh   x22, x7, x17
        stp     x21, x22, [sp, #96]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x8, x9
        umulh   x22, x8, x9
        stp     x21, x22, [sp, #112]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x0, x10
        umulh   x22, x0, x10
        adds    x21, x19, x21
        adc     x22, x20, x22
        adds    x19, x21, x19
        adc     x20, x22, x20
        sub     x21, x1, x8
        sub     x22, x9, x11
        mul     x23, x21, x22
        smulh   x21, x21, x22
        sub     x22, x2, x7
        sub     x24, x17, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x3, x6
        sub     x24, x16, x13
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x4, x5
        sub     x24, x15, x14
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        adds    x22, x23, x23
        adc     x21, x21, x21
        adds    x22, x22, x19
        adc     x21, x21, x20
        and     x23, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x21, x22, x21, lsl #6
        ldp     x22, x24, [sp, #0]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x2, x8
        sub     x24, x9, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x3, x7
        sub     x26, x17, x13
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x4, x6
        sub     x26, x16, x14
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x0, x1
        sub     x26, x11, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #128]
        ldp     x22, x23, [sp, #16]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x3, x8
        sub     x23, x9, x13
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x4, x7
        sub     x25, x17, x14
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x5, x6
        sub     x25, x16, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x0, x2
        sub     x25, x12, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #32]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x4, x8
        sub     x24, x9, x14
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x5, x7
        sub     x26, x17, x15
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x0, x3
        sub     x26, x13, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x1, x2
        sub     x26, x12, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #264]
        ldp     x22, x23, [sp, #48]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x5, x8
        sub     x23, x9, x15
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x6, x7
        sub     x25, x17, x16
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x0, x4
        sub     x25, x14, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x1, x3
        sub     x25, x13, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #64]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x6, x8
        sub     x24, x9, x16
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x0, x5
        sub     x26, x15, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x1, x4
        sub     x26, x14, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x2, x3
        sub     x26, x13, x12
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #280]
        ldp     x22, x23, [sp, #80]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x7, x8
        sub     x23, x9, x17
        mul     x24, x22, x23
        smulh   x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x0, x6
        sub     x25, x16, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x1, x5
        sub     x25, x15, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x2, x4
        sub     x25, x14, x12
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #96]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x0, x7
        sub     x24, x17, x10
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x1, x6
        sub     x26, x16, x11
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x2, x5
        sub     x26, x15, x12
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x4, x3, x4
        sub     x14, x14, x13
        mul     x24, x4, x14
        smulh   x4, x4, x14
        adds    x14, x25, x24
        adc     x4, x22, x4
        adds    x14, x14, x19
        adc     x4, x4, x20
        adds    x14, x14, x21
        adc     x4, x4, xzr
        and     x21, x14, #0x3ffffffffffffff
        lsr     x14, x14, #58
        orr     x4, x14, x4, lsl #6
        stp     x23, x21, [sp, #296]
        ldp     x14, x21, [sp, #112]
        subs    x14, x19, x14
        sbc     x19, x20, x21
        sub     x0, x0, x8
        sub     x8, x9, x10
        mul     x9, x0, x8
        smulh   x0, x0, x8
        sub     x1, x1, x7
        sub     x7, x17, x11
        mul     x8, x1, x7
        smulh   x1, x1, x7
        adds    x7, x9, x8
        adc     x0, x0, x1
        sub     x1, x2, x6
        sub     x2, x16, x12
        mul     x6, x1, x2
        smulh   x1, x1, x2
        adds    x2, x7, x6
        adc     x0, x0, x1
        sub     x1, x3, x5
        sub     x3, x15, x13
        mul     x5, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x5
        adc     x0, x0, x1
        adds    x1, x2, x14
        adc     x0, x0, x19
        adds    x1, x1, x4
        adc     x0, x0, xzr
        and     x2, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        orr     x0, x1, x0, lsl #7
        ldp     x1, x3, [sp, #128]
        add     x0, x1, x0
        and     x1, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        add     x0, x3, x0
        stp     x1, x0, [sp, #248]
        str     x2, [sp, #312]

// x3 = r^2 - zzx1 - zzx2 where r = s2 - s1

        mov     x0, #0x7fffffffffffffe
        mov     x1, #0x3fffffffffffffe
        add     x2, sp, #464
        ldp     x3, x4, [x2]
        ldp     x5, x6, [sp, #392]
        add     x3, x3, x0
        sub     x3, x3, x5
        add     x4, x4, x0
        sub     x4, x4, x6
        ldp     x5, x6, [x2, #16]
        ldp     x7, x8, [sp, #408]
        add     x5, x5, x0
        sub     x5, x5, x7
        add     x6, x6, x0
        sub     x6, x6, x8
        ldp     x7, x8, [x2, #32]
        ldp     x9, x10, [sp, #424]
        add     x7, x7, x0
        sub     x7, x7, x9
        add     x8, x8, x0
        sub     x8, x8, x10
        ldp     x9, x10, [x2, #48]
        ldp     x11, x12, [sp, #440]
        add     x9, x9, x0
        sub     x9, x9, x11
        add     x0, x10, x0
        sub     x0, x0, x12
        ldr     x2, [x2, #64]
        ldr     x10, [sp, #456]
        add     x1, x2, x1
        sub     x1, x1, x10
        lsl     x2, x4, #1
        lsl     x10, x5, #1
        lsl     x11, x6, #1
        lsl     x12, x7, #1
        lsl     x13, x8, #1
        lsl     x14, x9, #1
        lsl     x15, x0, #1
        lsl     x16, x1, #1
        mul     x17, x3, x3
        umulh   x19, x3, x3
        mul     x20, x2, x16
        umulh   x21, x2, x16
        adds    x17, x17, x20
        adc     x19, x19, x21
        mul     x20, x10, x15
        umulh   x21, x10, x15
        adds    x17, x17, x20
        adc     x19, x19, x21
        mul     x20, x11, x14
        umulh   x21, x11, x14
        adds    x17, x17, x20
        adc     x19, x19, x21
        mul     x20, x12, x13
        umulh   x21, x12, x13
        adds    x17, x17, x20
        adc     x19, x19, x21
        ldr     x20, [sp, #176]
        mov     x21, #0xffffffffffffffc
        sub     x20, x21, x20
        ldr     x21, [sp, #248]
        sub     x20, x20, x21
        adds    x17, x17, x20
        adc     x19, x19, xzr
        and     x20, x17, #0x3ffffffffffffff
        lsr     x17, x17, #58
        orr     x17, x17, x19, lsl #6
        lsr     x19, x19, #58
        mul     x21, x8, x13
        umulh   x8, x8, x13
        mul     x22, x3, x2
        umulh   x2, x3, x2
        adds    x21, x21, x22
        adc     x2, x8, x2
        mul     x8, x10, x16
        umulh   x22, x10, x16
        adds    x8, x21, x8
        adc     x2, x2, x22
        mul     x21, x11, x15
        umulh   x22, x11, x15
        adds    x8, x8, x21
        adc     x2, x2, x22
        mul     x21, x12, x14
        umulh   x22, x12, x14
        adds    x8, x8, x21
        adc     x2, x2, x22
        ldr     x21, [sp, #184]
        mov     x22, #0xffffffffffffffc
        sub     x21, x22, x21
        ldr     x22, [sp, #256]
        sub     x21, x21, x22
        adds    x8, x8, x17
        adc     x2, x2, x19
        adds    x8, x8, x21
        adc     x2, x2, xzr
        and     x17, x8, #0x3ffffffffffffff
        lsr     x8, x8, #58
        orr     x8, x8, x2, lsl #6
        lsr     x2, x2, #58
        mul     x19, x4, x4
        umulh   x21, x4, x4
        mul     x22, x3, x10
        umulh   x23, x3, x10
        adds    x19, x19, x22
        adc     x21, x21, x23
        mul     x22, x11, x16
        umulh   x23, x11, x16
        adds    x19, x19, x22
        adc     x21, x21, x23
        mul     x22, x12, x15
        umulh   x23, x12, x15
        adds    x19, x19, x22
        adc     x21, x21, x23
        mul     x22, x13, x14
        umulh   x23, x13, x14
        adds    x19, x19, x22
        adc     x21, x21, x23
        ldr     x22, [sp, #192]
        mov     x23, #0xffffffffffffffc
        sub     x22, x23, x22
        ldr     x23, [sp, #264]
        sub     x22, x22, x23
        adds    x8, x19, x8
        adc     x2, x21, x2
        adds    x8, x8, x22
        adc     x2, x2, xzr
        and     x19, x8, #0x3ffffffffffffff
        lsr     x8, x8, #58
        orr     x8, x8, x2, lsl #6
        lsr     x2, x2, #58
        mul     x21, x9, x14
        umulh   x9, x9, x14
        mul     x22, x3, x11
        umulh   x23, x3, x11
        adds    x21, x21, x22
        adc     x9, x9, x23
        mul     x22, x4, x10
        umulh   x10, x4, x10
        adds    x21, x21, x22
        adc     x9, x9, x10
        mul     x10, x12, x16
        umulh   x22, x12, x16
        adds    x10, x21, x10
        adc     x9, x9, x22
        mul     x21, x13, x15
        umulh   x22, x13, x15
        adds    x10, x10, x21
        adc     x9, x9, x22
        ldr     x21, [sp, #200]
        mov     x22, #0xffffffffffffffc
        sub     x21, x22, x21
        ldr     x22, [sp, #272]
        sub     x21, x21, x22
        adds    x8, x10, x8
        adc     x2, x9, x2
        adds    x8, x8, x21
        adc     x2, x2, xzr
        and     x9, x8, #0x3ffffffffffffff
        lsr     x8, x8, #58
        orr     x8, x8, x2, lsl #6
        lsr     x2, x2, #58
        stp     x19, x9, [sp, #336]
        mul     x9, x5, x5
        umulh   x10, x5, x5
        mul     x19, x3, x12
        umulh   x21, x3, x12
        adds    x9, x9, x19
        adc     x10, x10, x21
        mul     x19, x4, x11
        umulh   x21, x4, x11
        adds    x9, x9, x19
        adc     x10, x10, x21
        mul     x19, x13, x16
        umulh   x21, x13, x16
        adds    x9, x9, x19
        adc     x10, x10, x21
        mul     x19, x14, x15
        umulh   x21, x14, x15
        adds    x9, x9, x19
        adc     x10, x10, x21
        ldr     x19, [sp, #208]
        mov     x21, #0xffffffffffffffc
        sub     x19, x21, x19
        ldr     x21, [sp, #280]
        sub     x19, x19, x21
        adds    x8, x9, x8
        adc     x2, x10, x2
        adds    x8, x8, x19
        adc     x2, x2, xzr
        and     x9, x8, #0x3ffffffffffffff
        lsr     x8, x8, #58
        orr     x8, x8, x2, lsl #6
        lsr     x2, x2, #58
        mul     x10, x0, x15
        umulh   x0, x0, x15
        mul     x19, x3, x13
        umulh   x21, x3, x13
        adds    x10, x10, x19
        adc     x0, x0, x21
        mul     x19, x4, x12
        umulh   x21, x4, x12
        adds    x10, x10, x19
        adc     x0, x0, x21
        mul     x19, x5, x11
        umulh   x11, x5, x11
        adds    x10, x10, x19
        adc     x0, x0, x11
        mul     x11, x14, x16
        umulh   x19, x14, x16
        adds    x10, x10, x11
        adc     x0, x0, x19
        ldr     x11, [sp, #216]
        mov     x19, #0xffffffffffffffc
        sub     x11, x19, x11
        ldr     x19, [sp, #288]
        sub     x11, x11, x19
        adds    x8, x10, x8
        adc     x0, x0, x2
        adds    x2, x8, x11
        adc     x0, x0, xzr
        and     x8, x2, #0x3ffffffffffffff
        lsr     x2, x2, #58
        orr     x2, x2, x0, lsl #6
        lsr     x0, x0, #58
        stp     x9, x8, [sp, #352]
        mul     x8, x6, x6
        umulh   x9, x6, x6
        mul     x10, x3, x14
        umulh   x11, x3, x14
        adds    x8, x8, x10
        adc     x9, x9, x11
        mul     x10, x4, x13
        umulh   x11, x4, x13
        adds    x8, x8, x10
        adc     x9, x9, x11
        mul     x10, x5, x12
        umulh   x11, x5, x12
        adds    x8, x8, x10
        adc     x9, x9, x11
        mul     x10, x15, x16
        umulh   x11, x15, x16
        adds    x8, x8, x10
        adc     x9, x9, x11
        ldr     x10, [sp, #224]
        mov     x11, #0xffffffffffffffc
        sub     x10, x11, x10
        ldr     x11, [sp, #296]
        sub     x10, x10, x11
        adds    x2, x8, x2
        adc     x0, x9, x0
        adds    x2, x2, x10
        adc     x0, x0, xzr
        and     x8, x2, #0x3ffffffffffffff
        lsr     x2, x2, #58
        orr     x2, x2, x0, lsl #6
        lsr     x0, x0, #58
        mul     x9, x1, x16
        umulh   x1, x1, x16
        mul     x10, x3, x15
        umulh   x11, x3, x15
        adds    x9, x9, x10
        adc     x1, x1, x11
        mul     x10, x4, x14
        umulh   x11, x4, x14
        adds    x9, x9, x10
        adc     x1, x1, x11
        mul     x10, x5, x13
        umulh   x11, x5, x13
        adds    x9, x9, x10
        adc     x1, x1, x11
        mul     x10, x6, x12
        umulh   x11, x6, x12
        adds    x9, x9, x10
        adc     x1, x1, x11
        ldr     x10, [sp, #232]
        mov     x11, #0xffffffffffffffc
        sub     x10, x11, x10
        ldr     x11, [sp, #304]
        sub     x10, x10, x11
        adds    x2, x9, x2
        adc     x0, x1, x0
        adds    x1, x2, x10
        adc     x0, x0, xzr
        and     x2, x1, #0x3ffffffffffffff
        lsr     x1, x1, #58
        orr     x1, x1, x0, lsl #6
        lsr     x0, x0, #58
        stp     x8, x2, [sp, #368]
        mul     x2, x7, x7
        umulh   x7, x7, x7
        mul     x8, x3, x16
        umulh   x3, x3, x16
        adds    x2, x2, x8
        adc     x3, x7, x3
        mul     x7, x4, x15
        umulh   x4, x4, x15
        adds    x2, x2, x7
        adc     x3, x3, x4
        mul     x4, x5, x14
        umulh   x5, x5, x14
        adds    x2, x2, x4
        adc     x3, x3, x5
        mul     x4, x6, x13
        umulh   x5, x6, x13
        adds    x2, x2, x4
        adc     x3, x3, x5
        ldr     x4, [sp, #240]
        mov     x5, #0x7fffffffffffffc
        sub     x4, x5, x4
        ldr     x5, [sp, #312]
        sub     x4, x4, x5
        adds    x1, x2, x1
        adc     x0, x3, x0
        adds    x1, x1, x4
        adc     x0, x0, xzr
        and     x2, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        orr     x1, x1, x0, lsl #7
        lsr     x0, x0, #57
        adds    x1, x20, x1
        adc     x0, xzr, x0
        and     x3, x1, #0x3ffffffffffffff
        lsr     x1, x1, #58
        orr     x0, x1, x0, lsl #6
        add     x0, x17, x0
        stp     x3, x0, [sp, #320]
        str     x2, [sp, #384]

// t1 = (zzx2 - zzx1) * s1 = h^3 * s1

        mov     x0, #0x7fffffffffffffe
        mov     x1, #0x3fffffffffffffe
        ldp     x2, x3, [sp, #248]
        ldp     x4, x5, [sp, #176]
        add     x2, x2, x0
        sub     x2, x2, x4
        add     x3, x3, x0
        sub     x3, x3, x5
        ldp     x4, x5, [sp, #264]
        ldp     x6, x7, [sp, #192]
        add     x4, x4, x0
        sub     x4, x4, x6
        add     x5, x5, x0
        sub     x5, x5, x7
        ldp     x6, x7, [sp, #280]
        ldp     x8, x9, [sp, #208]
        add     x6, x6, x0
        sub     x6, x6, x8
        add     x7, x7, x0
        sub     x7, x7, x9
        ldp     x8, x9, [sp, #296]
        ldp     x10, x11, [sp, #224]
        add     x8, x8, x0
        sub     x8, x8, x10
        add     x0, x9, x0
        sub     x0, x0, x11
        ldr     x9, [sp, #312]
        ldr     x10, [sp, #240]
        add     x1, x9, x1
        sub     x1, x1, x10
        ldp     x9, x10, [sp, #392]
        ldp     x11, x12, [sp, #408]
        ldp     x13, x14, [sp, #424]
        ldp     x15, x16, [sp, #440]
        ldr     x17, [sp, #456]
        mul     x19, x3, x10
        umulh   x20, x3, x10
        stp     x19, x20, [sp, #0]
        mul     x21, x4, x11
        umulh   x22, x4, x11
        stp     x21, x22, [sp, #16]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x5, x12
        umulh   x22, x5, x12
        stp     x21, x22, [sp, #32]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x6, x13
        umulh   x22, x6, x13
        stp     x21, x22, [sp, #48]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x7, x14
        umulh   x22, x7, x14
        stp     x21, x22, [sp, #64]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x8, x15
        umulh   x22, x8, x15
        stp     x21, x22, [sp, #80]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x0, x16
        umulh   x22, x0, x16
        stp     x21, x22, [sp, #96]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x1, x17
        umulh   x22, x1, x17
        stp     x21, x22, [sp, #112]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x2, x9
        umulh   x22, x2, x9
        adds    x21, x19, x21
        adc     x22, x20, x22
        adds    x19, x21, x19
        adc     x20, x22, x20
        sub     x21, x3, x1
        sub     x22, x17, x10
        mul     x23, x21, x22
        smulh   x21, x21, x22
        sub     x22, x4, x0
        sub     x24, x16, x11
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x5, x8
        sub     x24, x15, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x6, x7
        sub     x24, x14, x13
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        adds    x22, x23, x23
        adc     x21, x21, x21
        adds    x22, x22, x19
        adc     x21, x21, x20
        and     x23, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x21, x22, x21, lsl #6
        ldp     x22, x24, [sp, #0]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x4, x1
        sub     x24, x17, x11
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x5, x0
        sub     x26, x16, x12
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x6, x8
        sub     x26, x15, x13
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x2, x3
        sub     x26, x10, x9
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #128]
        ldp     x22, x23, [sp, #16]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x5, x1
        sub     x23, x17, x12
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x6, x0
        sub     x25, x16, x13
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x7, x8
        sub     x25, x15, x14
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x2, x4
        sub     x25, x11, x9
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #32]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x6, x1
        sub     x24, x17, x13
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x7, x0
        sub     x26, x16, x14
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x2, x5
        sub     x26, x12, x9
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x3, x4
        sub     x26, x11, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #264]
        ldp     x22, x23, [sp, #48]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x7, x1
        sub     x23, x17, x14
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x8, x0
        sub     x25, x16, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x2, x6
        sub     x25, x13, x9
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x3, x5
        sub     x25, x12, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #64]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x8, x1
        sub     x24, x17, x15
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x2, x7
        sub     x26, x14, x9
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x3, x6
        sub     x26, x13, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x4, x5
        sub     x26, x12, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #280]
        ldp     x22, x23, [sp, #80]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x0, x1
        sub     x23, x17, x16
        mul     x24, x22, x23
        smulh   x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x2, x8
        sub     x25, x15, x9
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x3, x7
        sub     x25, x14, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x4, x6
        sub     x25, x13, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #96]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x2, x0
        sub     x24, x16, x9
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x3, x8
        sub     x26, x15, x10
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x4, x7
        sub     x26, x14, x11
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x6, x5, x6
        sub     x13, x13, x12
        mul     x24, x6, x13
        smulh   x6, x6, x13
        adds    x13, x25, x24
        adc     x6, x22, x6
        adds    x13, x13, x19
        adc     x6, x6, x20
        adds    x13, x13, x21
        adc     x6, x6, xzr
        and     x21, x13, #0x3ffffffffffffff
        lsr     x13, x13, #58
        orr     x6, x13, x6, lsl #6
        stp     x23, x21, [sp, #296]
        ldp     x13, x21, [sp, #112]
        subs    x13, x19, x13
        sbc     x19, x20, x21
        sub     x1, x2, x1
        sub     x2, x17, x9
        mul     x9, x1, x2
        smulh   x1, x1, x2
        sub     x0, x3, x0
        sub     x2, x16, x10
        mul     x3, x0, x2
        smulh   x0, x0, x2
        adds    x2, x9, x3
        adc     x0, x1, x0
        sub     x1, x4, x8
        sub     x3, x15, x11
        mul     x4, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x4
        adc     x0, x0, x1
        sub     x1, x5, x7
        sub     x3, x14, x12
        mul     x4, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x4
        adc     x0, x0, x1
        adds    x1, x2, x13
        adc     x0, x0, x19
        adds    x1, x1, x6
        adc     x0, x0, xzr
        and     x2, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        orr     x0, x1, x0, lsl #7
        ldp     x1, x3, [sp, #128]
        add     x0, x1, x0
        and     x1, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        add     x0, x3, x0
        stp     x1, x0, [sp, #248]
        str     x2, [sp, #312]

// hz1 = h * z1

        mov     x0, #0x7fffffffffffffe
        mov     x1, #0x3fffffffffffffe
        add     x2, sp, #536
        add     x3, sp, #608
        ldp     x4, x5, [x2]
        ldp     x6, x7, [x3]
        add     x4, x4, x0
        sub     x4, x4, x6
        add     x5, x5, x0
        sub     x5, x5, x7
        ldp     x6, x7, [x2, #16]
        ldp     x8, x9, [x3, #16]
        add     x6, x6, x0
        sub     x6, x6, x8
        add     x7, x7, x0
        sub     x7, x7, x9
        ldp     x8, x9, [x2, #32]
        ldp     x10, x11, [x3, #32]
        add     x8, x8, x0
        sub     x8, x8, x10
        add     x9, x9, x0
        sub     x9, x9, x11
        ldp     x10, x11, [x2, #48]
        ldp     x12, x13, [x3, #48]
        add     x10, x10, x0
        sub     x10, x10, x12
        add     x0, x11, x0
        sub     x0, x0, x13
        ldr     x2, [x2, #64]
        ldr     x3, [x3, #64]
        add     x1, x2, x1
        sub     x1, x1, x3
        add     x2, sp, #680
        ldp     x3, x11, [x2]
        ldp     x12, x13, [x2, #16]
        ldp     x14, x15, [x2, #32]
        ldp     x16, x17, [x2, #48]
        ldr     x2, [x2, #64]
        mul     x19, x5, x11
        umulh   x20, x5, x11
        stp     x19, x20, [sp, #0]
        mul     x21, x6, x12
        umulh   x22, x6, x12
        stp     x21, x22, [sp, #16]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x7, x13
        umulh   x22, x7, x13
        stp     x21, x22, [sp, #32]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x8, x14
        umulh   x22, x8, x14
        stp     x21, x22, [sp, #48]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x9, x15
        umulh   x22, x9, x15
        stp     x21, x22, [sp, #64]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x10, x16
        umulh   x22, x10, x16
        stp     x21, x22, [sp, #80]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x0, x17
        umulh   x22, x0, x17
        stp     x21, x22, [sp, #96]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x1, x2
        umulh   x22, x1, x2
        stp     x21, x22, [sp, #112]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x4, x3
        umulh   x22, x4, x3
        adds    x21, x19, x21
        adc     x22, x20, x22
        adds    x19, x21, x19
        adc     x20, x22, x20
        sub     x21, x5, x1
        sub     x22, x2, x11
        mul     x23, x21, x22
        smulh   x21, x21, x22
        sub     x22, x6, x0
        sub     x24, x17, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x7, x10
        sub     x24, x16, x13
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x8, x9
        sub     x24, x15, x14
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        adds    x22, x23, x23
        adc     x21, x21, x21
        adds    x22, x22, x19
        adc     x21, x21, x20
        and     x23, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x21, x22, x21, lsl #6
        ldp     x22, x24, [sp, #0]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x6, x1
        sub     x24, x2, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x7, x0
        sub     x26, x17, x13
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x8, x10
        sub     x26, x16, x14
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x4, x5
        sub     x26, x11, x3
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #128]
        ldp     x22, x23, [sp, #16]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x7, x1
        sub     x23, x2, x13
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x8, x0
        sub     x25, x17, x14
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x9, x10
        sub     x25, x16, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x4, x6
        sub     x25, x12, x3
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #32]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x8, x1
        sub     x24, x2, x14
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x9, x0
        sub     x26, x17, x15
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x4, x7
        sub     x26, x13, x3
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x5, x6
        sub     x26, x12, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        add     x22, sp, #536
        stp     x23, x24, [x22, #16]
        ldp     x22, x23, [sp, #48]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x9, x1
        sub     x23, x2, x15
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x10, x0
        sub     x25, x17, x16
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x4, x8
        sub     x25, x14, x3
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x5, x7
        sub     x25, x13, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #64]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x10, x1
        sub     x24, x2, x16
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x4, x9
        sub     x26, x15, x3
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x5, x8
        sub     x26, x14, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x6, x7
        sub     x26, x13, x12
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        add     x22, sp, #536
        stp     x23, x24, [x22, #32]
        ldp     x22, x23, [sp, #80]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x0, x1
        sub     x23, x2, x17
        mul     x24, x22, x23
        smulh   x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x4, x10
        sub     x25, x16, x3
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x5, x9
        sub     x25, x15, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x6, x8
        sub     x25, x14, x12
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #96]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x4, x0
        sub     x24, x17, x3
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x5, x10
        sub     x26, x16, x11
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x6, x9
        sub     x26, x15, x12
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x8, x7, x8
        sub     x14, x14, x13
        mul     x24, x8, x14
        smulh   x8, x8, x14
        adds    x14, x25, x24
        adc     x8, x22, x8
        adds    x14, x14, x19
        adc     x8, x8, x20
        adds    x14, x14, x21
        adc     x8, x8, xzr
        and     x21, x14, #0x3ffffffffffffff
        lsr     x14, x14, #58
        orr     x8, x14, x8, lsl #6
        add     x14, sp, #536
        stp     x23, x21, [x14, #48]
        ldp     x14, x21, [sp, #112]
        subs    x14, x19, x14
        sbc     x19, x20, x21
        sub     x1, x4, x1
        sub     x2, x2, x3
        mul     x3, x1, x2
        smulh   x1, x1, x2
        sub     x0, x5, x0
        sub     x2, x17, x11
        mul     x4, x0, x2
        smulh   x0, x0, x2
        adds    x2, x3, x4
        adc     x0, x1, x0
        sub     x1, x6, x10
        sub     x3, x16, x12
        mul     x4, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x4
        adc     x0, x0, x1
        sub     x1, x7, x9
        sub     x3, x15, x13
        mul     x4, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x4
        adc     x0, x0, x1
        adds    x1, x2, x14
        adc     x0, x0, x19
        adds    x1, x1, x8
        adc     x0, x0, xzr
        and     x2, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        orr     x0, x1, x0, lsl #7
        ldp     x1, x3, [sp, #128]
        add     x0, x1, x0
        and     x1, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        add     x0, x3, x0
        add     x3, sp, #536
        stp     x1, x0, [x3]
        str     x2, [x3, #64]

// z3 = hz1 * z2

        add     x0, sp, #536
        ldp     x1, x2, [x0]
        ldp     x3, x4, [x0, #16]
        ldp     x5, x6, [x0, #32]
        ldp     x7, x8, [x0, #48]
        ldr     x0, [x0, #64]
        add     x9, sp, #752
        ldp     x10, x11, [x9]
        ldp     x12, x13, [x9, #16]
        ldp     x14, x15, [x9, #32]
        ldp     x16, x17, [x9, #48]
        ldr     x9, [x9, #64]
        mul     x19, x2, x11
        umulh   x20, x2, x11
        stp     x19, x20, [sp, #0]
        mul     x21, x3, x12
        umulh   x22, x3, x12
        stp     x21, x22, [sp, #16]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x4, x13
        umulh   x22, x4, x13
        stp     x21, x22, [sp, #32]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x5, x14
        umulh   x22, x5, x14
        stp     x21, x22, [sp, #48]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x6, x15
        umulh   x22, x6, x15
        stp     x21, x22, [sp, #64]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x7, x16
        umulh   x22, x7, x16
        stp     x21, x22, [sp, #80]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x8, x17
        umulh   x22, x8, x17
        stp     x21, x22, [sp, #96]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x0, x9
        umulh   x22, x0, x9
        stp     x21, x22, [sp, #112]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x1, x10
        umulh   x22, x1, x10
        adds    x21, x19, x21
        adc     x22, x20, x22
        adds    x19, x21, x19
        adc     x20, x22, x20
        sub     x21, x2, x0
        sub     x22, x9, x11
        mul     x23, x21, x22
        smulh   x21, x21, x22
        sub     x22, x3, x8
        sub     x24, x17, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x4, x7
        sub     x24, x16, x13
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x5, x6
        sub     x24, x15, x14
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        adds    x22, x23, x23
        adc     x21, x21, x21
        adds    x22, x22, x19
        adc     x21, x21, x20
        and     x23, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x21, x22, x21, lsl #6
        ldp     x22, x24, [sp, #0]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x3, x0
        sub     x24, x9, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x4, x8
        sub     x26, x17, x13
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x5, x7
        sub     x26, x16, x14
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x1, x2
        sub     x26, x11, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        stp     x23, x24, [sp, #128]
        ldp     x22, x23, [sp, #16]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x4, x0
        sub     x23, x9, x13
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x5, x8
        sub     x25, x17, x14
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x6, x7
        sub     x25, x16, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x1, x3
        sub     x25, x12, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #32]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x5, x0
        sub     x24, x9, x14
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x6, x8
        sub     x26, x17, x15
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x1, x4
        sub     x26, x13, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x2, x3
        sub     x26, x12, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        add     x22, sp, #608
        stp     x23, x24, [x22, #16]
        ldp     x22, x23, [sp, #48]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x6, x0
        sub     x23, x9, x15
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x7, x8
        sub     x25, x17, x16
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x1, x5
        sub     x25, x14, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x2, x4
        sub     x25, x13, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #64]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x7, x0
        sub     x24, x9, x16
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x1, x6
        sub     x26, x15, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x2, x5
        sub     x26, x14, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x3, x4
        sub     x26, x13, x12
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        adds    x24, x24, x19
        adc     x22, x22, x20
        adds    x21, x24, x21
        adc     x22, x22, xzr
        and     x24, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        add     x22, sp, #608
        stp     x23, x24, [x22, #32]
        ldp     x22, x23, [sp, #80]
        subs    x19, x19, x22
        sbc     x20, x20, x23
        sub     x22, x8, x0
        sub     x23, x9, x17
        mul     x24, x22, x23
        smulh   x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x1, x7
        sub     x25, x16, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x2, x6
        sub     x25, x15, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x3, x5
        sub     x25, x14, x12
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        adds    x23, x23, x19
        adc     x22, x22, x20
        adds    x21, x23, x21
        adc     x22, x22, xzr
        and     x23, x21, #0x3ffffffffffffff
        lsr     x21, x21, #58
        orr     x21, x21, x22, lsl #6
        ldp     x22, x24, [sp, #96]
        subs    x19, x19, x22
        sbc     x20, x20, x24
        sub     x22, x1, x8
        sub     x24, x17, x10
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x2, x7
        sub     x26, x16, x11
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x3, x6
        sub     x26, x15, x12
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x5, x4, x5
        sub     x14, x14, x13
        mul     x24, x5, x14
        smulh   x5, x5, x14
        adds    x14, x25, x24
        adc     x5, x22, x5
        adds    x14, x14, x19
        adc     x5, x5, x20
        adds    x14, x14, x21
        adc     x5, x5, xzr
        and     x21, x14, #0x3ffffffffffffff
        lsr     x14, x14, #58
        orr     x5, x14, x5, lsl #6
        add     x14, sp, #608
        stp     x23, x21, [x14, #48]
        ldp     x14, x21, [sp, #112]
        subs    x14, x19, x14
        sbc     x19, x20, x21
        sub     x0, x1, x0
        sub     x1, x9, x10
        mul     x9, x0, x1
        smulh   x0, x0, x1
        sub     x1, x2, x8
        sub     x2, x17, x11
        mul     x8, x1, x2
        smulh   x1, x1, x2
        adds    x2, x9, x8
        adc     x0, x0, x1
        sub     x1, x3, x7
        sub     x3, x16, x12
        mul     x7, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x7
        adc     x0, x0, x1
        sub     x1, x4, x6
        sub     x3, x15, x13
        mul     x4, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x4
        adc     x0, x0, x1
        adds    x1, x2, x14
        adc     x0, x0, x19
        adds    x1, x1, x5
        adc     x0, x0, xzr
        and     x2, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        orr     x0, x1, x0, lsl #7
        ldp     x1, x3, [sp, #128]
        add     x0, x1, x0
        and     x1, x0, #0x3ffffffffffffff
        lsr     x0, x0, #58
        add     x0, x3, x0
        add     x3, sp, #608
        stp     x1, x0, [x3]
        str     x2, [x3, #64]

// y3 = r * (zzx1 - x3) - t1

        mov     x0, #0x7fffffffffffffe
        mov     x1, #0x3fffffffffffffe
        add     x2, sp, #464
        ldp     x3, x4, [x2]
        ldp     x5, x6, [sp, #392]
        add     x3, x3, x0
        sub     x3, x3, x5
        add     x4, x4, x0
        sub     x4, x4, x6
        ldp     x5, x6, [x2, #16]
        ldp     x7, x8, [sp, #408]
        add     x5, x5, x0
        sub     x5, x5, x7
        add     x6, x6, x0
        sub     x6, x6, x8
        ldp     x7, x8, [x2, #32]
        ldp     x9, x10, [sp, #424]
        add     x7, x7, x0
        sub     x7, x7, x9
        add     x8, x8, x0
        sub     x8, x8, x10
        ldp     x9, x10, [x2, #48]
        ldp     x11, x12, [sp, #440]
        add     x9, x9, x0
        sub     x9, x9, x11
        add     x0, x10, x0
        sub     x0, x0, x12
        ldr     x2, [x2, #64]
        ldr     x10, [sp, #456]
        add     x1, x2, x1
        sub     x1, x1, x10
        mov     x2, #0x7fffffffffffffe
        mov     x10, #0x3fffffffffffffe
        ldp     x11, x12, [sp, #176]
        ldp     x13, x14, [sp, #320]
        add     x11, x11, x2
        sub     x11, x11, x13
        add     x12, x12, x2
        sub     x12, x12, x14
        ldp     x13, x14, [sp, #192]
        ldp     x15, x16, [sp, #336]
        add     x13, x13, x2
        sub     x13, x13, x15
        add     x14, x14, x2
        sub     x14, x14, x16
        ldp     x15, x16, [sp, #208]
        ldp     x17, x19, [sp, #352]
        add     x15, x15, x2
        sub     x15, x15, x17
        add     x16, x16, x2
        sub     x16, x16, x19
        ldp     x17, x19, [sp, #224]
        ldp     x20, x21, [sp, #368]
        add     x17, x17, x2
        sub     x17, x17, x20
        add     x2, x19, x2
        sub     x2, x2, x21
        ldr     x19, [sp, #240]
        ldr     x20, [sp, #384]
        add     x10, x19, x10
        sub     x10, x10, x20
        mul     x19, x4, x12
        umulh   x20, x4, x12
        stp     x19, x20, [sp, #0]
        mul     x21, x5, x13
        umulh   x22, x5, x13
        stp     x21, x22, [sp, #16]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x6, x14
        umulh   x22, x6, x14
        stp     x21, x22, [sp, #32]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x7, x15
        umulh   x22, x7, x15
        stp     x21, x22, [sp, #48]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x8, x16
        umulh   x22, x8, x16
        stp     x21, x22, [sp, #64]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x9, x17
        umulh   x22, x9, x17
        stp     x21, x22, [sp, #80]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x0, x2
        umulh   x22, x0, x2
        stp     x21, x22, [sp, #96]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x1, x10
        umulh   x22, x1, x10
        stp     x21, x22, [sp, #112]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x3, x11
        umulh   x22, x3, x11
        adds    x21, x19, x21
        adc     x22, x20, x22
        adds    x19, x21, x19
        adc     x20, x22, x20
        sub     x21, x4, x1
        sub     x22, x10, x12
        mul     x23, x21, x22
        smulh   x21, x21, x22
        sub     x22, x5, x0
        sub     x24, x2, x13
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x6, x9
        sub     x24, x17, x14
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x7, x8
        sub     x24, x16, x15
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        adds    x22, x23, x23
        adc     x21, x21, x21
        adds    x22, x22, x19
        adc     x21, x21, x20
        ldr     x23, [sp, #248]
        mov     x24, #0x7fffffffffffffe
        sub     x23, x24, x23
        adds    x22, x22, x23
        adc     x21, x21, xzr
        and     x23, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x21, lsl #6
        lsr     x21, x21, #58
        ldp     x24, x25, [sp, #0]
        subs    x19, x19, x24
        sbc     x20, x20, x25
        sub     x24, x5, x1
        sub     x25, x10, x13
        mul     x26, x24, x25
        smulh   x24, x24, x25
        sub     x25, x6, x0
        sub     x27, x2, x14
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x24, x24, x25
        sub     x25, x7, x9
        sub     x27, x17, x15
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x24, x24, x25
        adds    x25, x26, x26
        adc     x24, x24, x24
        sub     x26, x3, x4
        sub     x27, x12, x11
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x24, x24, x26
        adds    x25, x25, x19
        adc     x24, x24, x20
        ldr     x26, [sp, #256]
        mov     x27, #0x7fffffffffffffe
        sub     x26, x27, x26
        adds    x22, x25, x22
        adc     x21, x24, x21
        adds    x22, x22, x26
        adc     x21, x21, xzr
        and     x24, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x21, lsl #6
        lsr     x21, x21, #58
        stp     x23, x24, [sp, #128]
        ldp     x23, x24, [sp, #16]
        subs    x19, x19, x23
        sbc     x20, x20, x24
        sub     x23, x6, x1
        sub     x24, x10, x14
        mul     x25, x23, x24
        smulh   x23, x23, x24
        sub     x24, x7, x0
        sub     x26, x2, x15
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x23, x23, x24
        sub     x24, x8, x9
        sub     x26, x17, x16
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x23, x23, x24
        adds    x24, x25, x25
        adc     x23, x23, x23
        sub     x25, x3, x5
        sub     x26, x13, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        adds    x24, x24, x19
        adc     x23, x23, x20
        ldr     x25, [sp, #264]
        mov     x26, #0x7fffffffffffffe
        sub     x25, x26, x25
        adds    x22, x24, x22
        adc     x21, x23, x21
        adds    x22, x22, x25
        adc     x21, x21, xzr
        and     x23, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x21, lsl #6
        lsr     x21, x21, #58
        ldp     x24, x25, [sp, #32]
        subs    x19, x19, x24
        sbc     x20, x20, x25
        sub     x24, x7, x1
        sub     x25, x10, x15
        mul     x26, x24, x25
        smulh   x24, x24, x25
        sub     x25, x8, x0
        sub     x27, x2, x16
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x24, x24, x25
        adds    x25, x26, x26
        adc     x24, x24, x24
        sub     x26, x3, x6
        sub     x27, x14, x11
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x24, x24, x26
        sub     x26, x4, x5
        sub     x27, x13, x12
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x24, x24, x26
        adds    x25, x25, x19
        adc     x24, x24, x20
        ldr     x26, [sp, #272]
        mov     x27, #0x7fffffffffffffe
        sub     x26, x27, x26
        adds    x22, x25, x22
        adc     x21, x24, x21
        adds    x22, x22, x26
        adc     x21, x21, xzr
        and     x24, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x21, lsl #6
        lsr     x21, x21, #58
        add     x25, sp, #536
        stp     x23, x24, [x25, #16]
        ldp     x23, x24, [sp, #48]
        subs    x19, x19, x23
        sbc     x20, x20, x24
        sub     x23, x8, x1
        sub     x24, x10, x16
        mul     x25, x23, x24
        smulh   x23, x23, x24
        sub     x24, x9, x0
        sub     x26, x2, x17
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x23, x23, x24
        adds    x24, x25, x25
        adc     x23, x23, x23
        sub     x25, x3, x7
        sub     x26, x15, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        sub     x25, x4, x6
        sub     x26, x14, x12
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        adds    x24, x24, x19
        adc     x23, x23, x20
        ldr     x25, [sp, #280]
        mov     x26, #0x7fffffffffffffe
        sub     x25, x26, x25
        adds    x22, x24, x22
        adc     x21, x23, x21
        adds    x22, x22, x25
        adc     x21, x21, xzr
        and     x23, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x21, lsl #6
        lsr     x21, x21, #58
        ldp     x24, x25, [sp, #64]
        subs    x19, x19, x24
        sbc     x20, x20, x25
        sub     x24, x9, x1
        sub     x25, x10, x17
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x25, x26, x26
        adc     x24, x24, x24
        sub     x26, x3, x8
        sub     x27, x16, x11
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x24, x24, x26
        sub     x26, x4, x7
        sub     x27, x15, x12
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x24, x24, x26
        sub     x26, x5, x6
        sub     x27, x14, x13
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x24, x24, x26
        adds    x25, x25, x19
        adc     x24, x24, x20
        ldr     x26, [sp, #288]
        mov     x27, #0x7fffffffffffffe
        sub     x26, x27, x26
        adds    x22, x25, x22
        adc     x21, x24, x21
        adds    x22, x22, x26
        adc     x21, x21, xzr
        and     x24, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x21, lsl #6
        lsr     x21, x21, #58
        add     x25, sp, #536
        stp     x23, x24, [x25, #32]
        ldp     x23, x24, [sp, #80]
        subs    x19, x19, x23
        sbc     x20, x20, x24
        sub     x23, x0, x1
        sub     x24, x10, x2
        mul     x25, x23, x24
        smulh   x23, x23, x24
        adds    x24, x25, x25
        adc     x23, x23, x23
        sub     x25, x3, x9
        sub     x26, x17, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        sub     x25, x4, x8
        sub     x26, x16, x12
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        sub     x25, x5, x7
        sub     x26, x15, x13
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x23, x23, x25
        adds    x24, x24, x19
        adc     x23, x23, x20
        ldr     x25, [sp, #296]
        mov     x26, #0x7fffffffffffffe
        sub     x25, x26, x25
        adds    x22, x24, x22
        adc     x21, x23, x21
        adds    x22, x22, x25
        adc     x21, x21, xzr
        and     x23, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x21, lsl #6
        lsr     x21, x21, #58
        ldp     x24, x25, [sp, #96]
        subs    x19, x19, x24
        sbc     x20, x20, x25
        sub     x24, x3, x0
        sub     x25, x2, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        sub     x25, x4, x9
        sub     x27, x17, x12
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x24, x24, x25
        sub     x25, x5, x8
        sub     x27, x16, x13
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x24, x24, x25
        sub     x7, x6, x7
        sub     x15, x15, x14
        mul     x25, x7, x15
        smulh   x7, x7, x15
        adds    x15, x26, x25
        adc     x7, x24, x7
        adds    x15, x15, x19
        adc     x7, x7, x20
        ldr     x24, [sp, #304]
        mov     x25, #0x7fffffffffffffe
        sub     x24, x25, x24
        adds    x15, x15, x22
        adc     x7, x7, x21
        adds    x15, x15, x24
        adc     x7, x7, xzr
        and     x21, x15, #0x3ffffffffffffff
        lsr     x15, x15, #58
        orr     x15, x15, x7, lsl #6
        lsr     x7, x7, #58
        add     x22, sp, #536
        stp     x23, x21, [x22, #48]
        ldp     x21, x22, [sp, #112]
        subs    x19, x19, x21
        sbc     x20, x20, x22
        sub     x1, x3, x1
        sub     x3, x10, x11
        mul     x10, x1, x3
        smulh   x1, x1, x3
        sub     x0, x4, x0
        sub     x2, x2, x12
        mul     x3, x0, x2
        smulh   x0, x0, x2
        adds    x2, x10, x3
        adc     x0, x1, x0
        sub     x1, x5, x9
        sub     x3, x17, x13
        mul     x4, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x4
        adc     x0, x0, x1
        sub     x1, x6, x8
        sub     x3, x16, x14
        mul     x4, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x4
        adc     x0, x0, x1
        adds    x1, x2, x19
        adc     x0, x0, x20
        ldr     x2, [sp, #312]
        mov     x3, #0x3fffffffffffffe
        sub     x2, x3, x2
        adds    x1, x1, x15
        adc     x0, x0, x7
        adds    x1, x1, x2
        adc     x0, x0, xzr
        and     x2, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        orr     x1, x1, x0, lsl #7
        lsr     x0, x0, #57
        ldp     x3, x4, [sp, #128]
        adds    x1, x3, x1
        adc     x0, xzr, x0
        and     x3, x1, #0x3ffffffffffffff
        lsr     x1, x1, #58
        orr     x0, x1, x0, lsl #6
        add     x0, x4, x0
        add     x1, sp, #536
        stp     x3, x0, [x1]
        str     x2, [x1, #64]

// Test whether z1 = 0 and whether z2 = 0, keeping the results on the stack

        ldr     x0, [sp, #152]
        ldp     x1, x2, [x0, #144]
        ldp     x3, x4, [x0, #160]
        ldp     x5, x6, [x0, #176]
        ldp     x7, x8, [x0, #192]
        ldr     x0, [x0, #208]
        orr     x1, x1, x2
        orr     x2, x3, x4
        orr     x3, x5, x6
        orr     x4, x7, x8
        orr     x1, x1, x2
        orr     x2, x3, x4
        orr     x1, x1, x2
        orr     x0, x1, x0
        cmp     x0, #0
        cset    x0, ne
        ldr     x1, [sp, #160]
        ldp     x2, x3, [x1, #144]
        ldp     x4, x5, [x1, #160]
        ldp     x6, x7, [x1, #176]
        ldp     x8, x9, [x1, #192]
        ldr     x1, [x1, #208]
        orr     x2, x2, x3
        orr     x3, x4, x5
        orr     x4, x6, x7
        orr     x5, x8, x9
        orr     x2, x2, x3
        orr     x3, x4, x5
        orr     x2, x2, x3
        orr     x1, x2, x1
        cmp     x1, #0
        cset    x1, ne
        str     x0, [sp, #128]
        str     x1, [sp, #136]

// Convert x3, y3 and z3 back to saturated form, fully reduced mod p_521,
// and multiplex them with p1 and p2 into the stack: the result is p1 if
// z2 = 0 and z1 != 0, p2 if z1 = 0 and z2 != 0, else the computed sum

        ldp     x0, x1, [sp, #320]
        ldp     x2, x3, [sp, #336]
        ldp     x4, x5, [sp, #352]
        ldp     x6, x7, [sp, #368]
        ldr     x8, [sp, #384]
        add     x0, x0, #1
        lsl     x9, x2, #52
        lsr     x2, x2, #12
        lsl     x10, x4, #40
        lsr     x4, x4, #24
        lsl     x11, x6, #28
        lsr     x6, x6, #36
        lsl     x12, x8, #16
        lsr     x13, x1, #6
        lsl     x14, x3, #46
        lsr     x3, x3, #18
        lsl     x15, x5, #34
        lsr     x5, x5, #30
        lsl     x16, x7, #22
        lsr     x7, x7, #42
        lsr     x8, x8, #48
        orr     x8, x8, #0xfffffffffffffe00
        adds    x0, x0, x1, lsl #58
        adcs    x1, x9, x13
        adcs    x2, x2, x14
        adcs    x3, x10, x3
        adcs    x4, x4, x15
        adcs    x5, x11, x5
        adcs    x6, x6, x16
        adcs    x7, x12, x7
        adcs    x8, x8, xzr
        sbcs    x0, x0, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbcs    x3, x3, xzr
        sbcs    x4, x4, xzr
        sbcs    x5, x5, xzr
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbc     x8, x8, xzr
        and     x8, x8, #0x1ff
        ldr     x9, [sp, #128]
        ldr     x10, [sp, #136]
        cmp     x10, x9
        ldr     x9, [sp, #152]
        ldr     x10, [sp, #160]
        ldp     x11, x12, [x9]
        ldp     x13, x14, [x10]
        csel    x0, x11, x0, lo
        csel    x0, x13, x0, hi
        csel    x1, x12, x1, lo
        csel    x1, x14, x1, hi
        stp     x0, x1, [sp, #320]
        ldp     x0, x1, [x9, #16]
        ldp     x11, x12, [x10, #16]
        csel    x0, x0, x2, lo
        csel    x0, x11, x0, hi
        csel    x1, x1, x3, lo
        csel    x1, x12, x1, hi
        stp     x0, x1, [sp, #336]
        ldp     x0, x1, [x9, #32]
        ldp     x2, x3, [x10, #32]
        csel    x0, x0, x4, lo
        csel    x0, x2, x0, hi
        csel    x1, x1, x5, lo
        csel    x1, x3, x1, hi
        stp     x0, x1, [sp, #352]
        ldp     x0, x1, [x9, #48]
        ldp     x2, x3, [x10, #48]
        csel    x0, x0, x6, lo
        csel    x0, x2, x0, hi
        csel    x1, x1, x7, lo
        csel    x1, x3, x1, hi
        stp     x0, x1, [sp, #368]
        ldr     x0, [x9, #64]
        ldr     x1, [x10, #64]
        csel    x0, x0, x8, lo
        csel    x0, x1, x0, hi
        str     x0, [sp, #384]
        add     x0, sp, #536
        ldp     x1, x2, [x0]
        ldp     x3, x4, [x0, #16]
        ldp     x5, x6, [x0, #32]
        ldp     x7, x8, [x0, #48]
        ldr     x0, [x0, #64]
        add     x1, x1, #1
        lsl     x9, x3, #52
        lsr     x3, x3, #12
        lsl     x10, x5, #40
        lsr     x5, x5, #24
        lsl     x11, x7, #28
        lsr     x7, x7, #36
        lsl     x12, x0, #16
        lsr     x13, x2, #6
        lsl     x14, x4, #46
        lsr     x4, x4, #18
        lsl     x15, x6, #34
        lsr     x6, x6, #30
        lsl     x16, x8, #22
        lsr     x8, x8, #42
        lsr     x0, x0, #48
        orr     x0, x0, #0xfffffffffffffe00
        adds    x1, x1, x2, lsl #58
        adcs    x2, x9, x13
        adcs    x3, x3, x14
        adcs    x4, x10, x4
        adcs    x5, x5, x15
        adcs    x6, x11, x6
        adcs    x7, x7, x16
        adcs    x8, x12, x8
        adcs    x0, x0, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbcs    x3, x3, xzr
        sbcs    x4, x4, xzr
        sbcs    x5, x5, xzr
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbcs    x8, x8, xzr
        sbc     x0, x0, xzr
        and     x0, x0, #0x1ff
        ldr     x9, [sp, #128]
        ldr     x10, [sp, #136]
        cmp     x10, x9
        ldr     x9, [sp, #152]
        ldr     x10, [sp, #160]
        add     x11, sp, #536
        ldp     x12, x13, [x9, #72]
        ldp     x14, x15, [x10, #72]
        csel    x1, x12, x1, lo
        csel    x1, x14, x1, hi
        csel    x2, x13, x2, lo
        csel    x2, x15, x2, hi
        stp     x1, x2, [x11]
        ldp     x1, x2, [x9, #88]
        ldp     x12, x13, [x10, #88]
        csel    x1, x1, x3, lo
        csel    x1, x12, x1, hi
        csel    x2, x2, x4, lo
        csel    x2, x13, x2, hi
        stp     x1, x2, [x11, #16]
        ldp     x1, x2, [x9, #104]
        ldp     x3, x4, [x10, #104]
        csel    x1, x1, x5, lo
        csel    x1, x3, x1, hi
        csel    x2, x2, x6, lo
        csel    x2, x4, x2, hi
        stp     x1, x2, [x11, #32]
        ldp     x1, x2, [x9, #120]
        ldp     x3, x4, [x10, #120]
        csel    x1, x1, x7, lo
        csel    x1, x3, x1, hi
        csel    x2, x2, x8, lo
        csel    x2, x4, x2, hi
        stp     x1, x2, [x11, #48]
        ldr     x1, [x9, #136]
        ldr     x2, [x10, #136]
        csel    x0, x1, x0, lo
        csel    x0, x2, x0, hi
        str     x0, [x11, #64]
        add     x0, sp, #608
        ldp     x1, x2, [x0]
        ldp     x3, x4, [x0, #16]
        ldp     x5, x6, [x0, #32]
        ldp     x7, x8, [x0, #48]
        ldr     x0, [x0, #64]
        add     x1, x1, #1
        lsl     x9, x3, #52
        lsr     x3, x3, #12
        lsl     x10, x5, #40
        lsr     x5, x5, #24
        lsl     x11, x7, #28
        lsr     x7, x7, #36
        lsl     x12, x0, #16
        lsr     x13, x2, #6
        lsl     x14, x4, #46
        lsr     x4, x4, #18
        lsl     x15, x6, #34
        lsr     x6, x6, #30
        lsl     x16, x8, #22
        lsr     x8, x8, #42
        lsr     x0, x0, #48
        orr     x0, x0, #0xfffffffffffffe00
        adds    x1, x1, x2, lsl #58
        adcs    x2, x9, x13
        adcs    x3, x3, x14
        adcs    x4, x10, x4
        adcs    x5, x5, x15
        adcs    x6, x11, x6
        adcs    x7, x7, x16
        adcs    x8, x12, x8
        adcs    x0, x0, xzr
        sbcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbcs    x3, x3, xzr
        sbcs    x4, x4, xzr
        sbcs    x5, x5, xzr
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbcs    x8, x8, xzr
        sbc     x0, x0, xzr
        and     x0, x0, #0x1ff
        ldr     x9, [sp, #128]
        ldr     x10, [sp, #136]
        cmp     x10, x9
        ldr     x9, [sp, #152]
        ldr     x10, [sp, #160]
        add     x11, sp, #608
        ldp     x12, x13, [x9, #144]
        ldp     x14, x15, [x10, #144]
        csel    x1, x12, x1, lo
        csel    x1, x14, x1, hi
        csel    x2, x13, x2, lo
        csel    x2, x15, x2, hi
        stp     x1, x2, [x11]
        ldp     x1, x2, [x9, #160]
        ldp     x12, x13, [x10, #160]
        csel    x1, x1, x3, lo
        csel    x1, x12, x1, hi
        csel    x2, x2, x4, lo
        csel    x2, x13, x2, hi
        stp     x1, x2, [x11, #16]
        ldp     x1, x2, [x9, #176]
        ldp     x3, x4, [x10, #176]
        csel    x1, x1, x5, lo
        csel    x1, x3, x1, hi
        csel    x2, x2, x6, lo
        csel    x2, x4, x2, hi
        stp     x1, x2, [x11, #32]
        ldp     x1, x2, [x9, #192]
        ldp     x3, x4, [x10, #192]
        csel    x1, x1, x7, lo
        csel    x1, x3, x1, hi
        csel    x2, x2, x8, lo
        csel    x2, x4, x2, hi
        stp     x1, x2, [x11, #48]
        ldr     x1, [x9, #208]
        ldr     x2, [x10, #208]
        csel    x0, x1, x0, lo
        csel    x0, x2, x0, hi
        str     x0, [x11, #64]

// Copy the result to p3. All reads of p1 and p2 are done by now, so p3
// may overlap p1 or p2 arbitrarily.

        ldr     x0, [sp, #144]
        ldp     x1, x2, [sp, #320]
        stp     x1, x2, [x0]
        ldp     x1, x2, [sp, #336]
        stp     x1, x2, [x0, #16]
        ldp     x1, x2, [sp, #352]
        stp     x1, x2, [x0, #32]
        ldp     x1, x2, [sp, #368]
        stp     x1, x2, [x0, #48]
        ldr     x1, [sp, #384]
        str     x1, [x0, #64]
        add     x1, sp, #536
        ldp     x2, x3, [x1]
        stp     x2, x3, [x0, #72]
        ldp     x2, x3, [x1, #16]
        stp     x2, x3, [x0, #88]
        ldp     x2, x3, [x1, #32]
        stp     x2, x3, [x0, #104]
        ldp     x2, x3, [x1, #48]
        stp     x2, x3, [x0, #120]
        ldr     x1, [x1, #64]
        str     x1, [x0, #136]
        add     x1, sp, #608
        ldp     x2, x3, [x1]
        stp     x2, x3, [x0, #144]
        ldp     x2, x3, [x1, #16]
        stp     x2, x3, [x0, #160]
        ldp     x2, x3, [x1, #32]
        stp     x2, x3, [x0, #176]
        ldp     x2, x3, [x1, #48]
        stp     x2, x3, [x0, #192]
        ldr     x1, [x1, #64]
        str     x1, [x0, #208]

// Restore stack and registers

        CFI_INC_SP(832)
        CFI_STACKLOAD2(x27,x28,64)
        CFI_STACKLOAD2(x25,x26,48)
        CFI_STACKLOAD2(x23,x24,32)
        CFI_STACKLOAD2(x21,x22,16)
        CFI_POP2N(x19,x20,80)

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_jadd)

// ----------------------------------------------------------------------------
// Local copy of bignum_mul_p521_alt, identical except for the labels
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul_p521)

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul_p521:
        CFI_START

// Save more registers and make temporary space on stack

        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x22)
        CFI_PUSH2(x23,x24)
        CFI_PUSH2(x25,x26)
        CFI_DEC_SP(64)

// Load operands and set up row 0 = [u9;...;u0] = a0 * [b8;...;b0]

        ldp     x3, x4, [x1]
        ldp     x5, x6, [x2]

        mul     x15, x3, x5
        umulh   x16, x3, x5
        mul     x14, x3, x6
        umulh   x17, x3, x6
        adds    x16, x16, x14

        ldp     x7, x8, [x2, #16]

        mul     x14, x3, x7
        umulh   x19, x3, x7
        adcs    x17, x17, x14

        mul     x14, x3, x8
        umulh   x20, x3, x8
        adcs    x19, x19, x14

        ldp     x9, x10, [x2, #32]

        mul     x14, x3, x9
        umulh   x21, x3, x9
        adcs    x20, x20, x14

        mul     x14, x3, x10
        umulh   x22, x3, x10
        adcs    x21, x21, x14

        ldp     x11, x12, [x2, #48]

        mul     x14, x3, x11
        umulh   x23, x3, x11
        adcs    x22, x22, x14

        ldr     x13, [x2, #64]

        mul     x14, x3, x12
        umulh   x24, x3, x12
        adcs    x23, x23, x14

        mul     x14, x3, x13
        umulh   x25, x3, x13
        adcs    x24, x24, x14

        adc     x25, x25, xzr

// Row 1 = [u10;...;u0] = [a1;a0] * [b8;...;b0]

        mul     x14, x4, x5
        adds    x16, x16, x14
        mul     x14, x4, x6
        adcs    x17, x17, x14
        mul     x14, x4, x7
        adcs    x19, x19, x14
        mul     x14, x4, x8
        adcs    x20, x20, x14
        mul     x14, x4, x9
        adcs    x21, x21, x14
        mul     x14, x4, x10
        adcs    x22, x22, x14
        mul     x14, x4, x11
        adcs    x23, x23, x14
        mul     x14, x4, x12
        adcs    x24, x24, x14
        mul     x14, x4, x13
        adcs    x25, x25, x14
        cset    x26, cs

        umulh   x14, x4, x5
        adds    x17, x17, x14
        umulh   x14, x4, x6
        adcs    x19, x19, x14
        umulh   x14, x4, x7
        adcs    x20, x20, x14
        umulh   x14, x4, x8
        adcs    x21, x21, x14
        umulh   x14, x4, x9
        adcs    x22, x22, x14
        umulh   x14, x4, x10
        adcs    x23, x23, x14
        umulh   x14, x4, x11
        adcs    x24, x24, x14
        umulh   x14, x4, x12
        adcs    x25, x25, x14
        umulh   x14, x4, x13
        adc     x26, x26, x14

        stp     x15, x16, [sp]

// Row 2 = [u11;...;u0] = [a2;a1;a0] * [b8;...;b0]

        ldp     x3, x4, [x1, #16]

        mul     x14, x3, x5
        adds    x17, x17, x14
        mul     x14, x3, x6
        adcs    x19, x19, x14
        mul     x14, x3, x7
        adcs    x20, x20, x14
        mul     x14, x3, x8
        adcs    x21, x21, x14
        mul     x14, x3, x9
        adcs    x22, x22, x14
        mul     x14, x3, x10
        adcs    x23, x23, x14
        mul     x14, x3, x11
        adcs    x24, x24, x14
        mul     x14, x3, x12
        adcs    x25, x25, x14
        mul     x14, x3, x13
        adcs    x26, x26, x14
        cset    x15, cs

        umulh   x14, x3, x5
        adds    x19, x19, x14
        umulh   x14, x3, x6
        adcs    x20, x20, x14
        umulh   x14, x3, x7
        adcs    x21, x21, x14
        umulh   x14, x3, x8
        adcs    x22, x22, x14
        umulh   x14, x3, x9
        adcs    x23, x23, x14
        umulh   x14, x3, x10
        adcs    x24, x24, x14
        umulh   x14, x3, x11
        adcs    x25, x25, x14
        umulh   x14, x3, x12
        adcs    x26, x26, x14
        umulh   x14, x3, x13
        adc     x15, x15, x14

// Row 3 = [u12;...;u0] = [a3;a2;a1;a0] * [b8;...;b0]

        mul     x14, x4, x5
        adds    x19, x19, x14
        mul     x14, x4, x6
        adcs    x20, x20, x14
        mul     x14, x4, x7
        adcs    x21, x21, x14
        mul     x14, x4, x8
        adcs    x22, x22, x14
        mul     x14, x4, x9
        adcs    x23, x23, x14
        mul     x14, x4, x10
        adcs    x24, x24, x14
        mul     x14, x4, x11
        adcs    x25, x25, x14
        mul     x14, x4, x12
        adcs    x26, x26, x14
        mul     x14, x4, x13
        adcs    x15, x15, x14
        cset    x16, cs

        umulh   x14, x4, x5
        adds    x20, x20, x14
        umulh   x14, x4, x6
        adcs    x21, x21, x14
        umulh   x14, x4, x7
        adcs    x22, x22, x14
        umulh   x14, x4, x8
        adcs    x23, x23, x14
        umulh   x14, x4, x9
        adcs    x24, x24, x14
        umulh   x14, x4, x10
        adcs    x25, x25, x14
        umulh   x14, x4, x11
        adcs    x26, x26, x14
        umulh   x14, x4, x12
        adcs    x15, x15, x14
        umulh   x14, x4, x13
        adc     x16, x16, x14

        stp     x17, x19, [sp, #16]

// Row 4 = [u13;...;u0] = [a4;a3;a2;a1;a0] * [b8;...;b0]

        ldp     x3, x4, [x1, #32]

        mul     x14, x3, x5
        adds    x20, x20, x14
        mul     x14, x3, x6
        adcs    x21, x21, x14
        mul     x14, x3, x7
        adcs    x22, x22, x14
        mul     x14, x3, x8
        adcs    x23, x23, x14
        mul     x14, x3, x9
        adcs    x24, x24, x14
        mul     x14, x3, x10
        adcs    x25, x25, x14
        mul     x14, x3, x11
        adcs    x26, x26, x14
        mul     x14, x3, x12
        adcs    x15, x15, x14
        mul     x14, x3, x13
        adcs    x16, x16, x14
        cset    x17, cs

        umulh   x14, x3, x5
        adds    x21, x21, x14
        umulh   x14, x3, x6
        adcs    x22, x22, x14
        umulh   x14, x3, x7
        adcs    x23, x23, x14
        umulh   x14, x3, x8
        adcs    x24, x24, x14
        umulh   x14, x3, x9
        adcs    x25, x25, x14
        umulh   x14, x3, x10
        adcs    x26, x26, x14
        umulh   x14, x3, x11
        adcs    x15, x15, x14
        umulh   x14, x3, x12
        adcs    x16, x16, x14
        umulh   x14, x3, x13
        adc     x17, x17, x14

// Row 5 = [u14;...;u0] = [a5;a4;a3;a2;a1;a0] * [b8;...;b0]

        mul     x14, x4, x5
        adds    x21, x21, x14
        mul     x14, x4, x6
        adcs    x22, x22, x14
        mul     x14, x4, x7
        adcs    x23, x23, x14
        mul     x14, x4, x8
        adcs    x24, x24, x14
        mul     x14, x4, x9
        adcs    x25, x25, x14
        mul     x14, x4, x10
        adcs    x26, x26, x14
        mul     x14, x4, x11
        adcs    x15, x15, x14
        mul     x14, x4, x12
        adcs    x16, x16, x14
        mul     x14, x4, x13
        adcs    x17, x17, x14
        cset    x19, cs

        umulh   x14, x4, x5
        adds    x22, x22, x14
        umulh   x14, x4, x6
        adcs    x23, x23, x14
        umulh   x14, x4, x7
        adcs    x24, x24, x14
        umulh   x14, x4, x8
        adcs    x25, x25, x14
        umulh   x14, x4, x9
        adcs    x26, x26, x14
        umulh   x14, x4, x10
        adcs    x15, x15, x14
        umulh   x14, x4, x11
        adcs    x16, x16, x14
        umulh   x14, x4, x12
        adcs    x17, x17, x14
        umulh   x14, x4, x13
        adc     x19, x19, x14

        stp     x20, x21, [sp, #32]

// Row 6 = [u15;...;u0] = [a6;a5;a4;a3;a2;a1;a0] * [b8;...;b0]

        ldp     x3, x4, [x1, #48]

        mul     x14, x3, x5
        adds    x22, x22, x14
        mul     x14, x3, x6
        adcs    x23, x23, x14
        mul     x14, x3, x7
        adcs    x24, x24, x14
        mul     x14, x3, x8
        adcs    x25, x25, x14
        mul     x14, x3, x9
        adcs    x26, x26, x14
        mul     x14, x3, x10
        adcs    x15, x15, x14
        mul     x14, x3, x11
        adcs    x16, x16, x14
        mul     x14, x3, x12
        adcs    x17, x17, x14
        mul     x14, x3, x13
        adcs    x19, x19, x14
        cset    x20, cs

        umulh   x14, x3, x5
        adds    x23, x23, x14
        umulh   x14, x3, x6
        adcs    x24, x24, x14
        umulh   x14, x3, x7
        adcs    x25, x25, x14
        umulh   x14, x3, x8
        adcs    x26, x26, x14
        umulh   x14, x3, x9
        adcs    x15, x15, x14
        umulh   x14, x3, x10
        adcs    x16, x16, x14
        umulh   x14, x3, x11
        adcs    x17, x17, x14
        umulh   x14, x3, x12
        adcs    x19, x19, x14
        umulh   x14, x3, x13
        adc     x20, x20, x14

// Row 7 = [u16;...;u0] = [a7;a6;a5;a4;a3;a2;a1;a0] * [b8;...;b0]

        mul     x14, x4, x5
        adds    x23, x23, x14
        mul     x14, x4, x6
        adcs    x24, x24, x14
        mul     x14, x4, x7
        adcs    x25, x25, x14
        mul     x14, x4, x8
        adcs    x26, x26, x14
        mul     x14, x4, x9
        adcs    x15, x15, x14
        mul     x14, x4, x10
        adcs    x16, x16, x14
        mul     x14, x4, x11
        adcs    x17, x17, x14
        mul     x14, x4, x12
        adcs    x19, x19, x14
        mul     x14, x4, x13
        adcs    x20, x20, x14
        cset    x21, cs

        umulh   x14, x4, x5
        adds    x24, x24, x14
        umulh   x14, x4, x6
        adcs    x25, x25, x14
        umulh   x14, x4, x7
        adcs    x26, x26, x14
        umulh   x14, x4, x8
        adcs    x15, x15, x14
        umulh   x14, x4, x9
        adcs    x16, x16, x14
        umulh   x14, x4, x10
        adcs    x17, x17, x14
        umulh   x14, x4, x11
        adcs    x19, x19, x14
        umulh   x14, x4, x12
        adcs    x20, x20, x14
        umulh   x14, x4, x13
        adc     x21, x21, x14

        stp     x22, x23, [sp, #48]

// Row 8 = [u16;...;u0] = [a8;a7;a6;a5;a4;a3;a2;a1;a0] * [b8;...;b0]

        ldr     x3, [x1, #64]

        mul     x14, x3, x5
        adds    x24, x24, x14
        mul     x14, x3, x6
        adcs    x25, x25, x14
        mul     x14, x3, x7
        adcs    x26, x26, x14
        mul     x14, x3, x8
        adcs    x15, x15, x14
        mul     x14, x3, x9
        adcs    x16, x16, x14
        mul     x14, x3, x10
        adcs    x17, x17, x14
        mul     x14, x3, x11
        adcs    x19, x19, x14
        mul     x14, x3, x12
        adcs    x20, x20, x14
        mul     x14, x3, x13
        adc     x21, x21, x14

        umulh   x14, x3, x5
        adds    x25, x25, x14
        umulh   x14, x3, x6
        adcs    x26, x26, x14
        umulh   x14, x3, x7
        adcs    x15, x15, x14
        umulh   x14, x3, x8
        adcs    x16, x16, x14
        umulh   x14, x3, x9
        adcs    x17, x17, x14
        umulh   x14, x3, x10
        adcs    x19, x19, x14
        umulh   x14, x3, x11
        adcs    x20, x20, x14
        umulh   x14, x3, x12
        adc     x21, x21, x14

// Now we have the full product, which we consider as
// 2^521 * h + l. Form h + l + 1

        subs    xzr, xzr, xzr
        ldp     x5, x6, [sp]
        extr    x14, x25, x24, #9
        adcs    x5, x5, x14
        extr    x14, x26, x25, #9
        adcs    x6, x6, x14
        ldp     x7, x8, [sp, #16]
        extr    x14, x15, x26, #9
        adcs    x7, x7, x14
        extr    x14, x16, x15, #9
        adcs    x8, x8, x14
        ldp     x9, x10, [sp, #32]
        extr    x14, x17, x16, #9
        adcs    x9, x9, x14
        extr    x14, x19, x17, #9
        adcs    x10, x10, x14
        ldp     x11, x12, [sp, #48]
        extr    x14, x20, x19, #9
        adcs    x11, x11, x14
        extr    x14, x21, x20, #9
        adcs    x12, x12, x14
        orr     x13, x24, #~0x1FF
        lsr     x14, x21, #9
        adcs    x13, x13, x14

// Now CF is set if h + l + 1 >= 2^521, which means it's already
// the answer, while if ~CF the answer is h + l so we should subtract
// 1 (all considered in 521 bits). Hence subtract ~CF and mask.

        sbcs    x5, x5, xzr
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbcs    x8, x8, xzr
        sbcs    x9, x9, xzr
        sbcs    x10, x10, xzr
        sbcs    x11, x11, xzr
        sbcs    x12, x12, xzr
        sbc     x13, x13, xzr
        and     x13, x13, #0x1FF

// Store back digits of final result

        stp     x5, x6, [x0]
        stp     x7, x8, [x0, #16]
        stp     x9, x10, [x0, #32]
        stp     x11, x12, [x0, #48]
        str     x13, [x0, #64]

// Restore registers

        CFI_INC_SP(64)
        CFI_POP2(x25,x26)
        CFI_POP2(x23,x24)
        CFI_POP2(x21,x22)
        CFI_POP2(x19,x20)

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul_p521)

// ----------------------------------------------------------------------------
// Local copy of bignum_sqr_p521_alt, identical except for the labels
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_sqr_p521)

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_sqr_p521:
        CFI_START

// It's convenient to have more registers to play with

        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x22)
        CFI_PUSH2(x23,x24)
        CFI_PUSH2(x25,x26)

// Load low 8 elements as [a7;a6;a5;a4;a3;a2;a1;a0], set up an initial
// window [u8;u7;u6;u5;u4;u3;u2;u1] =  10 + 20 + 30 + 40 + 50 + 60 + 70

        ldp     x2, x3, [x1]

        mul     x11, x2, x3
        umulh   x12, x2, x3

        ldp     x4, x5, [x1, #16]

        mul     x10, x2, x4
        umulh   x13, x2, x4
        adds    x12, x12, x10

        ldp     x6, x7, [x1, #32]

        mul     x10, x2, x5
        umulh   x14, x2, x5
        adcs    x13, x13, x10

        ldp     x8, x9, [x1, #48]

        mul     x10, x2, x6
        umulh   x15, x2, x6
        adcs    x14, x14, x10

        mul     x10, x2, x7
        umulh   x16, x2, x7
        adcs    x15, x15, x10

        mul     x10, x2, x8
        umulh   x17, x2, x8
        adcs    x16, x16, x10

        mul     x10, x2, x9
        umulh   x19, x2, x9
        adcs    x17, x17, x10

        adc     x19, x19, xzr

// Add in the next diagonal = 21 + 31 + 41 + 51 + 61 + 71 + 54

        mul     x10, x3, x4
        adds    x13, x13, x10
        mul     x10, x3, x5
        adcs    x14, x14, x10
        mul     x10, x3, x6
        adcs    x15, x15, x10
        mul     x10, x3, x7
        adcs    x16, x16, x10
        mul     x10, x3, x8
        adcs    x17, x17, x10
        mul     x10, x3, x9
        adcs    x19, x19, x10
        cset    x20, cs

        umulh   x10, x3, x4
        adds    x14, x14, x10
        umulh   x10, x3, x5
        adcs    x15, x15, x10
        umulh   x10, x3, x6
        adcs    x16, x16, x10
        umulh   x10, x3, x7
        adcs    x17, x17, x10
        umulh   x10, x3, x8
        adcs    x19, x19, x10
        umulh   x10, x3, x9
        adc     x20, x20, x10
        mul     x10, x6, x7
        umulh   x21, x6, x7
        adds    x20, x20, x10
        adc     x21, x21, xzr

// And the next one = 32 + 42 + 52 + 62 + 72 + 64 + 65

        mul     x10, x4, x5
        adds    x15, x15, x10
        mul     x10, x4, x6
        adcs    x16, x16, x10
        mul     x10, x4, x7
        adcs    x17, x17, x10
        mul     x10, x4, x8
        adcs    x19, x19, x10
        mul     x10, x4, x9
        adcs    x20, x20, x10
        mul     x10, x6, x8
        adcs    x21, x21, x10
        cset    x22, cs

        umulh   x10, x4, x5
        adds    x16, x16, x10
        umulh   x10, x4, x6
        adcs    x17, x17, x10
        umulh   x10, x4, x7
        adcs    x19, x19, x10
        umulh   x10, x4, x8
        adcs    x20, x20, x10
        umulh   x10, x4, x9
        adcs    x21, x21, x10
        umulh   x10, x6, x8
        adc     x22, x22, x10
        mul     x10, x7, x8
        umulh   x23, x7, x8
        adds    x22, x22, x10
        adc     x23, x23, xzr

// And the final one = 43 + 53 + 63 + 73 + 74 + 75 + 76

        mul     x10, x5, x6
        adds    x17, x17, x10
        mul     x10, x5, x7
        adcs    x19, x19, x10
        mul     x10, x5, x8
        adcs    x20, x20, x10
        mul     x10, x5, x9
        adcs    x21, x21, x10
        mul     x10, x6, x9
        adcs    x22, x22, x10
        mul     x10, x7, x9
        adcs    x23, x23, x10
        cset    x24, cs

        umulh   x10, x5, x6
        adds    x19, x19, x10
        umulh   x10, x5, x7
        adcs    x20, x20, x10
        umulh   x10, x5, x8
        adcs    x21, x21, x10
        umulh   x10, x5, x9
        adcs    x22, x22, x10
        umulh   x10, x6, x9
        adcs    x23, x23, x10
        umulh   x10, x7, x9
        adc     x24, x24, x10
        mul     x10, x8, x9
        umulh   x25, x8, x9
        adds    x24, x24, x10
        adc     x25, x25, xzr

// Double that, with u15 holding the top carry

        adds    x11, x11, x11
        adcs    x12, x12, x12
        adcs    x13, x13, x13
        adcs    x14, x14, x14
        adcs    x15, x15, x15
        adcs    x16, x16, x16
        adcs    x17, x17, x17
        adcs    x19, x19, x19
        adcs    x20, x20, x20
        adcs    x21, x21, x21
        adcs    x22, x22, x22
        adcs    x23, x23, x23
        adcs    x24, x24, x24
        adcs    x25, x25, x25
        cset    x26, cs

// Add the homogeneous terms 00 + 11 + 22 + 33 + 44 + 55 + 66 + 77

        umulh   x10, x2, x2
        adds    x11, x11, x10

        mul     x10, x3, x3
        adcs    x12, x12, x10
        umulh   x10, x3, x3
        adcs    x13, x13, x10

        mul     x10, x4, x4
        adcs    x14, x14, x10
        umulh   x10, x4, x4
        adcs    x15, x15, x10

        mul     x10, x5, x5
        adcs    x16, x16, x10
        umulh   x10, x5, x5
        adcs    x17, x17, x10

        mul     x10, x6, x6
        adcs    x19, x19, x10
        umulh   x10, x6, x6
        adcs    x20, x20, x10

        mul     x10, x7, x7
        adcs    x21, x21, x10
        umulh   x10, x7, x7
        adcs    x22, x22, x10

        mul     x10, x8, x8
        adcs    x23, x23, x10
        umulh   x10, x8, x8
        adcs    x24, x24, x10

        mul     x10, x9, x9
        adcs    x25, x25, x10
        umulh   x10, x9, x9
        adc     x26, x26, x10

// Now load in the top digit a8, and immediately double the register

        ldr     x1, [x1, #64]
        add     x1, x1, x1

// Add (2 * a8) * [a7;...;a0] into the top of the buffer
// At the end of the first chain we form u16 = a8 ^ 2.
// This needs us to shift right the modified a8 again but it saves a
// register, and the overall performance impact seems slightly positive.

        mul     x10, x1, x2
        adds    x19, x19, x10
        umulh   x10, x1, x2
        adcs    x20, x20, x10
        mul     x10, x1, x4
        adcs    x21, x21, x10
        umulh   x10, x1, x4
        adcs    x22, x22, x10
        mul     x10, x1, x6
        adcs    x23, x23, x10
        umulh   x10, x1, x6
        adcs    x24, x24, x10
        mul     x10, x1, x8
        adcs    x25, x25, x10
        umulh   x10, x1, x8
        adcs    x26, x26, x10
        lsr     x4, x1, #1
        mul     x4, x4, x4
        adc     x4, x4, xzr

        mul     x10, x1, x3
        adds    x20, x20, x10
        umulh   x10, x1, x3
        adcs    x21, x21, x10
        mul     x10, x1, x5
        adcs    x22, x22, x10
        umulh   x10, x1, x5
        adcs    x23, x23, x10
        mul     x10, x1, x7
        adcs    x24, x24, x10
        umulh   x10, x1, x7
        adcs    x25, x25, x10
        mul     x10, x1, x9
        adcs    x26, x26, x10
        umulh   x10, x1, x9
        adc     x4, x4, x10

// Finally squeeze in the lowest mul. This didn't need to be involved
// in the addition chains and moreover lets us re-use u0 == a0

        mul     x2, x2, x2

// Now we have the full product, which we consider as
// 2^521 * h + l. Form h + l + 1

        subs    xzr, xzr, xzr
        extr    x10, x20, x19, #9
        adcs    x2, x2, x10
        extr    x10, x21, x20, #9
        adcs    x11, x11, x10
        extr    x10, x22, x21, #9
        adcs    x12, x12, x10
        extr    x10, x23, x22, #9
        adcs    x13, x13, x10
        extr    x10, x24, x23, #9
        adcs    x14, x14, x10
        extr    x10, x25, x24, #9
        adcs    x15, x15, x10
        extr    x10, x26, x25, #9
        adcs    x16, x16, x10
        extr    x10, x4, x26, #9
        adcs    x17, x17, x10
        orr     x19, x19, #~0x1FF
        lsr     x10, x4, #9
        adcs    x19, x19, x10

// Now CF is set if h + l + 1 >= 2^521, which means it's already
// the answer, while if ~CF the answer is h + l so we should subtract
// 1 (all considered in 521 bits). Hence subtract ~CF and mask.

        sbcs    x2, x2, xzr
        sbcs    x11, x11, xzr
        sbcs    x12, x12, xzr
        sbcs    x13, x13, xzr
        sbcs    x14, x14, xzr
        sbcs    x15, x15, xzr
        sbcs    x16, x16, xzr
        sbcs    x17, x17, xzr
        sbc     x19, x19, xzr
        and     x19, x19, #0x1FF

// Store back digits of final result

        stp     x2, x11, [x0]
        stp     x12, x13, [x0, #16]
        stp     x14, x15, [x0, #32]
        stp     x16, x17, [x0, #48]
        str     x19, [x0, #64]

// Restore registers and return

        CFI_POP2(x25,x26)
        CFI_POP2(x23,x24)
        CFI_POP2(x21,x22)
        CFI_POP2(x19,x20)

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_sqr_p521)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif

// ****************************************************************************
// The read-only data: a copy of p521_jscalarmulbase_alt_table (constants
// and the byte-plane table of multiples of G)
// ****************************************************************************

#if defined(__ELF__)
.section .rodata
.type S2N_BN_SYMBOL(p521_jscalarmuldouble_VARIABLE_TIME_alt_table), %object
.size S2N_BN_SYMBOL(p521_jscalarmuldouble_VARIABLE_TIME_alt_table), 92736
#elif defined(__APPLE__)
.const_data
#endif

        .balign 64
S2N_BN_SYMBOL(p521_jscalarmuldouble_VARIABLE_TIME_alt_table):
        .quad   0x0000000000000000, 0x0000000000000001, 0xfffffffffffffffa, 0x0000000000000000
        .quad   0x0000000000000001, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x0000000000000000, 0xee00000000000000, 0x23fffffffffffff7, 0x23fffffffffffff7
        .quad   0xffffffffffffffc6, 0xffffffffffffffc7, 0x03ffffffffffffff, 0x0000000000000000
        .quad   0x03ffffffffffffff, 0x01ffffffffffffff, 0x03ffffffffffffff, 0x03ffffffffffffff
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x0000000000000000, 0x0000000000000000, 0xffffffffffffffff, 0xffffffffffffffff
        .quad   0x3ffffffffffffff1, 0x3ffffffffffffff1, 0x3ffffffffffffff1, 0x1ffffffffffffff1
        .quad   0x0000000000000001, 0x0000000000000001, 0xffffffffffffffff, 0xffffffffffffffff
        .quad   0x3ffffffffffffff1, 0x3ffffffffffffff1, 0x3ffffffffffffff1, 0x1ffffffffffffff1
        .quad   0x0000000000000001, 0x0000000000000001, 0x0000000000000000, 0x0000000000000000
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x0000000000000002, 0x0000000000000002, 0x0000000000000000, 0x0000000000000000
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0x0102040810204080, 0x0102040810204080, 0x0101010101010101, 0x0000000000000000
        .quad   0xffffffffffffff00, 0xffffffffffffffff, 0x0000000000000000, 0x0000000000000000
        .quad   0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000
        .quad   0xc818185000704038, 0xd810409868a8c8d8, 0x50a8d088e840b898, 0x981070a8a8f0b830
        .quad   0x101048e0e8b88070, 0x88d0f8d050c0c8f8, 0x88500060c050f050, 0xf8588868b0b80890
        .quad   0x40f0b0382848c878, 0xb8084020f0e8e830, 0x4860081870a818c0, 0x58b0d088108888e0
        .quad   0x589840f8c0a8e0b8, 0xd8b870c018200078, 0xc0d0c8909838a078, 0x7860e050f8a03878
        .quad   0x3b662a1ddfd9e94f, 0xceba293126ba0a4c, 0x926aa03a36893956, 0xc4a9effd806f068f
        .quad   0x2be108b3223d42c4, 0x0b1d3622706a4f3e, 0xa06c0428379ace97, 0xabf6183a878a3418
        .quad   0x1af506651c0cd7bd, 0x5bf5519eaf16d52f, 0xd7bdd6d17f3de84f, 0x673c27484d31d195
        .quad   0xf816986b5772a2bd, 0x116c4cea7a1a7878, 0x22ae26adee9ce553, 0x6d3979afb2813ea9
        .quad   0x1e0ea800277dbcf5, 0x1e0517482390c79e, 0xcce25f7c9875d349, 0x71f2c145161818c8
        .quad   0x56fbbbcf682bcc87, 0xee2f76de96caeb67, 0xf0d056cb409dc457, 0xdf3b509fa305fb23
        .quad   0xfd274891d16d065b, 0x80c09efa393a35ea, 0x68b5563ce9c39599, 0x09d4983d36aabc64
        .quad   0xdabb82c615624e3e, 0x4251a03efc3ec163, 0xa67e8c82df4accde, 0xf756b60b09a14486
        .quad   0xdfaf8f38e97d1b36, 0xa2ed24f679698c6e, 0x6faf47fdbf8e73b7, 0xfc9dddcf965574dd
        .quad   0x9ee6ca1068b2125c, 0x3b668dfe38750af5, 0x0f03c8d010ee0da3, 0xb2c2d4df8c4067eb
        .quad   0xe09baf575e6e4e6b, 0xaab85f9970dde7b7, 0x6a9ad79bce0b18d9, 0xe9ecddd3b807e3ed
        .quad   0x2cb689cdf30009ec, 0xb1e9ef834105534b, 0x25b8620a2b579f8f, 0x21fdd87159173ad7
        .quad   0x0980317395e1fa34, 0x981a5ce61e9fbc56, 0x505c69fc536c1e11, 0x805ecc28ded522fc
        .quad   0x1e0a803fa6e3e196, 0x38fcf441b24a258e, 0x9176ce1bc4ffd681, 0xe4d9aa80abd6cae0
        .quad   0xe2ff11ab3ca8d66d, 0xbc7094b75faf464d, 0xe0d1af60b41aa875, 0x44245c0f3da8a9d9
        .quad   0xc4b78ecdb0deaf21, 0x41a68a21ded6aa5f, 0x7096c7d1b2518d16, 0x63f3693718e3745f
        .quad   0x433dae520f0a3f58, 0xb2acc45e54fc77a3, 0x0c03df18af1dee85, 0x1cee95d52d73988c
        .quad   0xcce4da33585b2161, 0x1069e9faca887213, 0xbc131778090fd9d5, 0xc24b5a4dc2221618
        .quad   0xa923ee90e61ad3ee, 0x9f48f332796773e0, 0xd76531dbcacb8f96, 0x81f5d23196277322
        .quad   0x02dcbf79768d71ae, 0x1bdc092689dedf5d, 0xb1a1556dfebe72a5, 0x81ea15f4c4e97045
        .quad   0x90fba281ba63c4e9, 0xa16b91bc8b3a9ec5, 0x659fba655b0a1639, 0xd5cab9b6a34d9031
        .quad   0x49aa0cdc77f75916, 0x2bda09cd4ceb6dcf, 0xaafebce635f594c7, 0x16ca3074d1d5ae42
        .quad   0xcb6cf50c37917276, 0x2f0a240c223bba2e, 0xecd3918e4e5ff2d4, 0x28f1c7fa64e2923a
        .quad   0x27e26048fd08c032, 0x0414769a7adedd4a, 0x53834c3a2b1d674d, 0x631f39a09f661080
        .quad   0x09031c0b170a171b, 0x1d04000119010d11, 0x15000c150509191b, 0x1016191e10091116
        .quad   0x18091f1d120e1502, 0x14171704070a1f16, 0x0e09140509000406, 0x0015031d15020c0c
        .quad   0x00060b1b170b120f, 0x0614001c15001505, 0x0e1f141c0206171d, 0x0e09191a02141410
        .quad   0x1308191319021106, 0x1b04140b14191c19, 0x0806131d1a130708, 0x1e021d0f15141b15
        .quad   0xc8c0d09858f09068, 0x30b0109090b87020, 0x907000c8d870a820, 0x10a050d8e050f8d0
        .quad   0x90289078a8884058, 0xc87808307850f070, 0xf89878b8802038a0, 0x587060d0f8102858
        .quad   0xb8f82040705018f0, 0x2050287028c868c8, 0x5010a070f8785090, 0x2050904080c00050
        .quad   0x3898f0f07840d8c0, 0xc050d8b0608868e0, 0x2010f03048980810, 0x887020c85860a0d0
        .quad   0x40639d93df04e0c0, 0x313bd1ffedd09b88, 0xeff79c4a4e23ccea, 0x6726ef70b7310874
        .quad   0x310edb5ed8f055fa, 0x7da23331eb8404c3, 0x6dc1e1e86ec37ab4, 0x6082aa756cf27e45
        .quad   0x3a694d1939f9328e, 0xa95f5b22f0afb0bb, 0x949d2af867d4382f, 0x7e2f7585513fc992
        .quad   0xd545db693c5c61e4, 0x2a9c088c53251bd7, 0x19188c9062f71052, 0x5f56daa43fc24006
        .quad   0x7e3d971ff03fbb0c, 0x2c8f8d1cfb035b77, 0x298e5a7170b07723, 0x65be47ad59416c34
        .quad   0x7d4f9c8872c51ae8, 0x70635ddf4c32d47f, 0xae32b206141a000e, 0x6ce7bd2962904406
        .quad   0xba03d7b5eeada24a, 0xe4315f9af94d7faf, 0x81914c2874a73e7b, 0xa371d504f05d1ee9
        .quad   0xf962cdc643b8eaa6, 0x23399aa7ba65a94c, 0x42e0ac614d4c3492, 0xf70eb780cf449d52
        .quad   0xef76b7841e744d1f, 0x8a4c3a8163dc5825, 0x11a2d4e6967e897c, 0x585d4092fae8ec41
        .quad   0xf4f0f2346f4bdd00, 0xfc98a67609718874, 0x7ebc3244e04afb0f, 0xa8aa2bd099e19985
        .quad   0xa5c035b694c10f4a, 0xbb49745648416c29, 0x6551719486c2257b, 0x32a0ee0f1388baed
        .quad   0x77c4cdabb0d28ca3, 0x58a80e615abbf02f, 0xd8cc17da779ef08c, 0xd46c40fe1b5b4c06
        .quad   0x1d67fe49c7e07567, 0x3fdd506bf3b9d77c, 0x582ff464a7b91cd9, 0x10ba5d1e8ed63bfc
        .quad   0xa20816f004cc0c42, 0xa9c790a2f467f183, 0xe32de7c5745a8ebf, 0xe1e488923b46166c
        .quad   0xdb2b4de22129f38d, 0x31216506f5583bf6, 0xcbc91526d6e9a7bb, 0x290daeb089f24e0f
        .quad   0x9bb277f016873289, 0xb76023e7128364cd, 0x0f825d8b29913991, 0x9a70324f9e4a059b
        .quad   0xa1e04b191c096592, 0x8ab4cf03f0465769, 0xaaf38b25b1578236, 0x60689d81139ce36c
        .quad   0xeae3fe79179d4b75, 0xc8a6ad943daff766, 0xe5746237d9db9faa, 0x7e50a67d3fbda272
        .quad   0x0ef4a0e9d37b25ac, 0xbf1533862f1836a4, 0xba7ba28699a6f357, 0x5510fb444a0e50b8
        .quad   0x2fe822e0512bf7c3, 0x2632061b51e8ea43, 0x1164e2ed8007e990, 0x1c414f2f9962e2eb
        .quad   0x51f9c0c0d046a3a2, 0x6eeb3e258cec85b2, 0xef29b64dc607167f, 0x984eca4635bd57b9
        .quad   0x4f0315967bd6a7ca, 0xff70d33c3f8c13d2, 0x9003c4ac169b17b8, 0x1595ed7df5a4398f
        .quad   0x0658028475125bac, 0x9a1f721bd22a8fb0, 0x8b8227dad4ff94c9, 0xf59e455c9eef090e
        .quad   0xb8ee4f6f1a478a3f, 0x8f50d0f2aae3e9ec, 0x359aa026d260f1dd, 0x48bfbb0169d89b30
        .quad   0x0a08171c1c1a1e12, 0x1d04081802040a1e, 0x0a1a020d040f0f0a, 0x1c111504071c040b
        .quad   0x16191f031817171d, 0x0317191a171a0d1d, 0x1e00060805140014, 0x13161b0e0c170d0b
        .quad   0x1f0d191911110113, 0x160c141c00120f00, 0x0a0c0c121f0a1606, 0x120008020a070414
        .quad   0x0f1c050308080217, 0x04020c0409101012, 0x1f0b06080c130d12, 0x0b01191b1c0a0106
        .quad   0xd0b8000000a89020, 0x28b0b8b038408878, 0x70482860e8f000a0, 0xf038b83850c03818
        .quad   0x90e81898d8d03838, 0xf040204090b8a848, 0x50a060c818e06038, 0xd8f0a0a000b04018
        .quad   0x68a0e0a860d08890, 0x48b04828c848c848, 0xf828486098e83028, 0x20c060c060605888
        .quad   0x40b8f8c888a88890, 0xd898c0c878c82008, 0xf0584878802810c0, 0xa068d80800a06800
        .quad   0x73b21a7054b7358f, 0x995e83fca609cc62, 0x583384d763f1ca6d, 0x15161c1bac5e9645
        .quad   0x1a18e3419f037a70, 0xe35e650e9934e78e, 0x470f83f5acacfe3c, 0xaa7ea6c18514be66
        .quad   0xc199c658ba1a968c, 0x4b49043398612b27, 0xc00282667a2a3708, 0xf5680acd46ad4c60
        .quad   0xba5ddb8c2b9dd7f1, 0x81b454ede2f8196c, 0x4f73d7c33b1d2fed, 0x5b40a2c5780cd5e7
        .quad   0xe2bc3f4b0dce6f18, 0x174f2701367b4b13, 0xc57dc7ec59fc25ad, 0xe287b59ad04a73cc
        .quad   0x0ad13d73231ed1c2, 0x1450208ede411035, 0x7027438c0e0bf7f9, 0x087c8d3eb87594c9
        .quad   0x60e96509b7377f9b, 0x0fe23816edc03bbb, 0xe58ff05a0af751a2, 0x8a138de26626e028
        .quad   0x3363713ed4aa6c4e, 0xd9610ef221402735, 0xa10bcd3e14261bcc, 0x79b323769cab4477
        .quad   0x16d56650b23ada03, 0x550896ecc6693586, 0x079f4bc51290e62d, 0x8b50777527726169
        .quad   0x34616e13a22a4ce0, 0x21c17953e7c11cfc, 0x7141bd58b259f09b, 0x2fcdf8eb5ea2b2eb
        .quad   0xefd68ef86846e014, 0x88c877c58be67ecb, 0x47d261335d76db4d, 0xb2cb7dd4b6be3474
        .quad   0x2862a61a3cf27c18, 0x6672b4c88000370b, 0x6fb76ccebf227382, 0x67456e81b9dc5ebd
        .quad   0x97d06e3186fe41d0, 0x5c5b35293d473cf1, 0x98bd051ed1bc8226, 0xe37813c8124e6053
        .quad   0xa8556d73a2de5fc8, 0x1ffb827e1847c8fe, 0x63635c9f7f535a97, 0xdefad27f6d8f4206
        .quad   0x2b80457baae07a64, 0x9b1f535bafe8b772, 0x0aa6d5786c6a2a59, 0xdbfe601f4094b28a
        .quad   0x92750bcd5ffbaaa7, 0xc310f4636f67f49e, 0xee5abe05ff4df433, 0x09621a670633fbc4
        .quad   0xe5d6721a6062478e, 0x3ae2e1e72ccb12b3, 0x5908cec3fa8b52f0, 0x09f2e5344dfa712a
        .quad   0xf7762e246db75613, 0xc1e0bce4218802c2, 0x22bd3af4b154ffa6, 0xb7c85d94036f4458
        .quad   0x8a133899c5ac017e, 0x75fd2b1a12364058, 0x7a7a62eb8f7db34c, 0x5a478a047449ec7b
        .quad   0x332d2ff404c1477b, 0xa6d4e7d49607e1d6, 0x5d4e4f6f31a48c59, 0x720777acaeca1655
        .quad   0xe447faa71eae156d, 0x1ebcdeb59cd64199, 0xf35adc0ca8c02763, 0xd2b036e463ecaa15
        .quad   0xfff3cfb97a8b030f, 0xac5d1c871874bb7a, 0x21db7b2a3898369c, 0x0dc1b023fb3e0977
        .quad   0x13afc3fa89634fdf, 0x26f7ccb5fff1bb03, 0x46899d5b0c3bb3a5, 0x57e35f84a4d26b20
        .quad   0x71f2bba5d70c4e24, 0x8dab086e89e12383, 0xa88bb3d2bf1c3e79, 0x12f91cf3b1fefbce
        .quad   0x04140a150f050f17, 0x1b0715171e1b0113, 0x071a1201110d1810, 0x04121f0e020e1f08
        .quad   0x15050d121a1f0810, 0x14010b1e0b1e1a15, 0x1b03091b040a1400, 0x1d11080d1306121a
        .quad   0x1b010e0a0a0a0d1b, 0x0b1605091512190f, 0x091e0507151e0d1d, 0x0b01191d06081117
        .quad   0x1a160b1119140c11, 0x1513130308040503, 0x140a1a07140d1808, 0x0f020f0904071d03
        .quad   0x60806880c828f838, 0x685098f8987830c8, 0xc0e0c8982048e0a0, 0x6070d8f038880018
        .quad   0xc8c8d01000e8e0f8, 0x60d8b8c0b848e050, 0x08e0104858c000b0, 0xb0605038d0801838
        .quad   0xa8b010b0e85050f0, 0x904070b03848d838, 0xc8b0081898485888, 0x18488018d02848a8
        .quad   0x08f818a808b8a8e0, 0xd800a028f8d878a8, 0x8848d0182090b890, 0xd080b8a0488068a0
        .quad   0x798e4ad7bff3c710, 0x63f6cea8dff4a839, 0xae5b75bc4d761fa0, 0xb9803653f201e61e
        .quad   0x5a4ad4e607f52d88, 0x80ba16190941a45a, 0x6039636d9464e5d9, 0x6e776ae47a185b79
        .quad   0x81fc9fc60992fcd3, 0xbe828acc750ed5d4, 0xc1a50259254e1e17, 0xffa743a7df8f813a
        .quad   0xd97662c72bd414e6, 0x0745173b9f09acc2, 0x9f30b517f492e34f, 0xeb2f79115200bf76
        .quad   0x0b243e0398f46b99, 0x13ebf9b9dfd9507d, 0xa894c4a9456d1d19, 0x6ad008817f082cd8
        .quad   0x778ec01728486d91, 0xeb4c0dfd06c1e71f, 0xb737818839004bcc, 0x057c34e0358ac62e
        .quad   0x3f707c85e2ae002b, 0xe3078cf04f13320f, 0x7175b18a036f73e2, 0x545936022a685be5
        .quad   0xf774c936a7d4b5e8, 0x06ccc91974bf941d, 0x04ed41507ffe0951, 0xf1a662083eec3c54
        .quad   0xa534080d8ec7fb19, 0x870ef12e8e585687, 0xd6bdb69a1601cf38, 0xfedb0faff33dd6cd
        .quad   0x95e1a37e887fc5b7, 0x8d3983690559afa4, 0xf658e5945c7e0dee, 0x4d28006ce6a7f5dd
        .quad   0x2d73537febbfa334, 0x40420e29b0e745f2, 0xaa172204f8355ed1, 0x0f3caef9bbdcce4d
        .quad   0x610fa9824ee78b70, 0xf049a3146ed0e2d0, 0xe52fbf893bbf2a69, 0x291a1b63bed8094c
        .quad   0xe51cb68b763ed5c8, 0xc15a2069967ac9d9, 0x0c2db49d75d2b965, 0xdfc6df987b0577cf
        .quad   0x79291722559f9044, 0xfc4b5ab6e8fbfebf, 0x8e6ef5d1e780ee74, 0x69110f4e84072e61
        .quad   0x39051460f50593bd, 0x6e18477323cbc642, 0x4b20b6b531190ea9, 0x2c36089d1aaf83ab
        .quad   0x7e2a10b599f88674, 0xbea368d3e09e63f4, 0xe65fea22f0abb926, 0x447f52cf2e5e6bcf
        .quad   0xc688a977d8f288c9, 0x83cc34e733a01c9b, 0x4ed0f0cc083493a2, 0x5d9857a552b02c43
        .quad   0x8edbb1b30917154b, 0x5a7a15ee6d7ede94, 0xc6fb839ba9ef73ac, 0xf3ebf00e911fa404
        .quad   0x14a61288f3b359b4, 0x6e6411761467f080, 0xff5ff7dee377b3c3, 0x2b1a0740abf9a0e5
        .quad   0x524ef90e6b7ae2d5, 0xf680d1d62a53f837, 0x8d0d48a31ee18f06, 0x147aca8971100962
        .quad   0x12ce198dae8e76b2, 0x4d7cd58f16478f8b, 0xbe17a4642130d6d2, 0x0767d27a03d207a4
        .quad   0x9b3b4fc97d2eda7b, 0x74c173ac93b7e182, 0x22ba7be8bd4a25cb, 0x98252bf7394e63af
        .quad   0x7de1e3ce00754b86, 0x74e1692e36b2183b, 0x7e9318358ad18706, 0xa527880f70ce905b
        .quad   0x8d899fd0e32471f3, 0x12ba871b8b405d95, 0xf3a3ff5f00b774d2, 0x00871899d5608f81
        .quad   0x0208011e061b0513, 0x1408001115181a05, 0x0e14160b05051b12, 0x150e1e1a07010218
        .quad   0x1d051d0b07110019, 0x1912000a0e09120d, 0x0c1d1a011d140717, 0x1d1a091a111f0102
        .quad   0x031f1a0306040212, 0x04090c04121d000e, 0x1f0a010814101c02, 0x1d17001b1f08101b
        .quad   0x1300081c0d081111, 0x0f0712011616061e, 0x120f1c160b151e13, 0x1a03040b0505061f
        .quad   0xc83890682080b898, 0x10f02018a028b000, 0x10c06088908058a0, 0x10d0a0f07008b010
        .quad   0x98a0c8302008a858, 0xe0609070f020b010, 0x9800b8e8a078e8e8, 0xa028e88080106870
        .quad   0x3098b0082040c0c8, 0x9080c82028c0e810, 0xa09850b88090a838, 0x10a080a010b81028
        .quad   0x680890f8a008f878, 0xc0b038b0c8b818c0, 0x28206060a8507010, 0xb0383068d078e0f8
        .quad   0x25ef2c48e0c4c77b, 0x09a097200b87b0f8, 0x277c38ce0fcacc19, 0x9be08c6870cbeb39
        .quad   0xfcadb8f80f163201, 0x163bd2f4ac51da16, 0x1d09f995fb4a79a3, 0x1504114368c1509f
        .quad   0x54d24f16e8434b49, 0x930483f2dca17a44, 0xfde53a2c4ca41f35, 0x58957adc9dd6aaa0
        .quad   0x89b75eb73da0cff9, 0xd00b660f625a7af7, 0x1a38c97e1dc2bc44, 0xf4502393bc04f76c
        .quad   0x1d80e56fe8e4daba, 0x60434dd29a02ea07, 0x5c922e7702c0f4ef, 0xd364f8baf2037f4a
        .quad   0x5655d984b120b9b0, 0xdc934926a02f975c, 0xb3784ee8628b61f3, 0xb7ef1c28ae713cb8
        .quad   0x50dc150b238b6ff5, 0xc6acd5e31d4741f7, 0x642ddb5a783e562f, 0xb7fae246c6c66fa6
        .quad   0x4a43ba940f86562b, 0xe0173226c0c42ea8, 0x5fa8d910346ffc74, 0xb4ad2dfdf71652ae
        .quad   0x32d712a63e4e6c76, 0x4aae6f3791077fb1, 0xd03ad3a7c7d1d549, 0xebebefa087358fc0
        .quad   0x1ac780b0a4f81c8f, 0xdc8843b6f9ba2511, 0x8d9c138b70d37dbb, 0x8a24edb422003e4f
        .quad   0xf68a72008bdd3618, 0x651bce4af0b0d1c1, 0x6d961766eebf1942, 0xefc665d4f19f3cd0
        .quad   0x8b9bade9387140b3, 0x53aec1424452505a, 0xf28e33a3626e10be, 0x59eb05d1a0cfe422
        .quad   0x3fcf3598a82dc02b, 0x6a5ce7079dceecba, 0xe5aee69c9f61f9da, 0xbd25795cefab8ea3
        .quad   0xbbf640c8b6c9503a, 0x8640f88bac0b9208, 0x9e435ef75995ac5c, 0x1c3333c92af1245f
        .quad   0xa8bccc011e95e99f, 0x9a075cc3168a8636, 0xf3b1815e1d92ec04, 0x8ebfa713018b4f9d
        .quad   0x58900962a54f1ccd, 0x4d4eb6f92091ece3, 0xd72c5d4d647f7ac7, 0xeb9edd6481772c23
        .quad   0xaf8c88f0f3190b00, 0x8c986c0cb433c734, 0x3c2cd6c251d09336, 0x6ead1cdce5df75ed
        .quad   0x4f52e5323e5ecce9, 0x4b7b3f24c21fd153, 0xe1ee8c4dc2c56066, 0x2a5a5a64937a33d1
        .quad   0x3742748b8bcd7960, 0x2afedafa434f69dd, 0xccd70bca46068b45, 0x9cab7f95dd2a2f89
        .quad   0xedb4f707fb7148e0, 0x73cb8aebf19bbe10, 0x4c5ed12312d8df32, 0x6570f045094b7579
        .quad   0xa2638aeecd7a9ec8, 0x7b8e45c62da5efde, 0x188d2a81427ed48f, 0x27a741022dd6cc87
        .quad   0x2a5922f3a7472245, 0xcce8271e4db65b49, 0xf4cc40786c9fbc20, 0xb49d3fa071c878a7
        .quad   0xfdb4a5d5659deac2, 0x6df4de2f645ea58f, 0x5d947e4752416d1a, 0x7b38ace228498e0d
        .quad   0x9a8d29a92af62fd4, 0x983cd94ba6457803, 0x473cf58f86830c5b, 0xb78237157a4014ea
        .quad   0x041c180b03171403, 0x060e081001121310, 0x000311100f111310, 0x1713191c0c180708
        .quad   0x0e0f0a0e101e121b, 0x1a1f141c110b1706, 0x070e000502020409, 0x0c10011d1a1a0e13
        .quad   0x011819121a060b1f, 0x0c040804011c0a1d, 0x070a12001702001e, 0x070219111f060702
        .quad   0x041401161f111010, 0x1d15070b0b001a12, 0x1f1e181f15061404, 0x0c0b0f1a1f1b0114
        .quad   0x485860f0a0309090, 0x48b01858383010d8, 0x0800f8b820b0e050, 0x7020d06830f0a868
        .quad   0x40a878d820b090b0, 0x40a838a838e848e8, 0xe0b8c010b8a8c830, 0x5078a8609820d8e0
        .quad   0xe0d040d880d8b8e8, 0x807060b8081888d0, 0xf08818b0782090d8, 0xd0a84088f8a86840
        .quad   0xa0c0f0389860a098, 0x4890e090a838e0c0, 0x2048c00818783030, 0x4050f030f8587870
        .quad   0xf74cb53184f1644a, 0x53a56f2a0786d962, 0xf4adc0ecad1dd22e, 0x950df2d39e92af8a
        .quad   0x7c9e0c9af0a808a5, 0x9dbf060bb1803452, 0xadca11c62df168cb, 0x91e8b3f275ef9ae8
        .quad   0x214005a786fe34d5, 0xddd1311480d89067, 0x6949a0d4e6ae4df5, 0xf9c4f6f16bce9d74
        .quad   0xa9f7660715fbf2cf, 0xe84aa990609fe7dd, 0xf83389cbfc3b4cc2, 0x78d8bfe2ae1e3616
        .quad   0x392842e9993402ff, 0x25b4ca905af7d26b, 0x1df5caa7616e2b5b, 0x8783c366a98455c9
        .quad   0xd2ea6da7cdf5c2b1, 0xd491a98fd96b5d5b, 0x171f9448049f0b78, 0x870e68d8e72e2fc4
        .quad   0xbf98dbf80909ed60, 0x75be7dfe7def0240, 0x4bf5617cdb0951d3, 0xb5750cd8200bd167
        .quad   0x65c63aeea0192853, 0x17502a505c55b6a0, 0xd23bcbced5fe9f39, 0xff0d3ab1084669dd
        .quad   0x8d89d6b40f0321bb, 0x06125eef9d693f8a, 0x05a5b5840f3f91c1, 0xf9329176d8abf593
        .quad   0xdb5d29b023d9adff, 0x3880103ee682fe73, 0xc9c5fb1790825d2f, 0x6ce506781cf200ea
        .quad   0x211ca6d2a1b4a0a7, 0xf156eef7af0abaca, 0x4c27510fe2eecc73, 0x22b7ebce082c78bd
        .quad   0x4f65ae1815f26b26, 0x42e369de93c94ade, 0x8c0e726ece79588c, 0x283bfaaf28cbc4a9
        .quad   0x51d3665ebaec478b, 0x06fb545a0939f8a5, 0x03b865e458263ec1, 0xea4009367bc77d94
        .quad   0xa71306cdec835bdf, 0xf4800117d650c928, 0x9731e8c850f491aa, 0xdf22606c07c91f45
        .quad   0x866179664ee34e0e, 0x539d197ce1a8ec1e, 0xc8fd1a4814c19302, 0x9691a64a630e3018
        .quad   0xadcb38b800b5cd19, 0xac7130415b43ba74, 0x740b61e0a0c1491c, 0x51a50de4c883603e
        .quad   0x5e02c75cc633fcee, 0x658e6912df29e5de, 0xacb74f3f773adb13, 0xf7d6ea7d26e71c82
        .quad   0x329a987c1cdde01f, 0x9cb6e21572494053, 0x101c4086fdf06624, 0xa015b1fb18974db6
        .quad   0x87db9194c4348fcb, 0x5fa2f478153f9fa7, 0x7d3e1d0d893fafd3, 0x79003bf22c6b0539
        .quad   0x99f5a5b7cb3acb27, 0x4bba2ca017d5c0e7, 0x86ef3553335a67a1, 0x8164797091be0cb3
        .quad   0xe85f7f42af6b99d6, 0x0b4317f47f98bae3, 0x17c8260b7595fe71, 0x25d9e7ea9d80e132
        .quad   0xc4d8504123aa075b, 0x8ee3d4cc9bb7c9ec, 0xc6e95f0e0c45bbec, 0x8d9e619e6c376bb5
        .quad   0xcf518e4f6fe3b3ad, 0x641cda54c5c4029d, 0x47774cbb82c8cddf, 0x0db8485de244b02c
        .quad   0x30ae5e0d5612a9ec, 0x88b5c15d1aee1cd3, 0x7708ed7361d74ae7, 0x0480910d7468522f
        .quad   0x0b0b00130604041d, 0x061608131c06120f, 0x090411090a0e010b, 0x1a0706000f111512
        .quad   0x120c13190600051c, 0x100807161f130908, 0x07020e12151d171e, 0x010d13070008041c
        .quad   0x1f07171b051e1517, 0x181903171b081109, 0x1b1b14031a0b1b13, 0x09040c131b190a1b
        .quad   0x141404160e051e05, 0x1d080e0a08031301, 0x081509131a111612, 0x0f1d121e09020119
        .quad   0x98f0c860c0a888f8, 0x78f0c870a878f030, 0x88e02870c8086800, 0x880860c0e07020b0
        .quad   0xa0d868d060d8f020, 0x38a010305030b020, 0x5068c03090f89838, 0x0058580040307870
        .quad   0x88a04840e0e8e8d0, 0x30b890c03810a838, 0xe85098f898c078d8, 0xc018e0c0d050d088
        .quad   0xa80008a8b850b070, 0x80b0705888b0f040, 0xf0782018d8c870e8, 0x2038f8c0588830e8
        .quad   0x9f9ea2805c67e0ce, 0x8ac98733c57a32e0, 0xf9d2005fbad826bc, 0x492a4f22f72d9f55
        .quad   0xcd874383fe2ed0f5, 0xf4d9d8a121da6c47, 0xe571db77a732d318, 0x557a25bde2994191
        .quad   0x04e4677248c7521b, 0x6c85a8f3fafa248b, 0xd587b5c039afe73d, 0x7eda73b58a7b64c7
        .quad   0x446ce0977214b110, 0x8e05fc85e390f55d, 0xd2049586090c84a2, 0x502687a62496ecaf
        .quad   0xee664838c08af2ca, 0x0a632a28b10356ef, 0x223cae8f4191d66f, 0xf737417aa1dad829
        .quad   0xeccd53119de030c4, 0x0fffb035eb6b7b62, 0x1c1bd41cbef2baf4, 0xb2b0bd9b9caa57b5
        .quad   0x91b011ac10d33f40, 0xa9a6886ae70b43c7, 0xe29df90bb4195243, 0xed5f75cc775a8afe
        .quad   0xef800f22dc212ebf, 0x84de80316226bb9f, 0xe7e680125c202941, 0xcd88a5367acfecf3
        .quad   0x4fc30003880c29a8, 0x0b742e15d77fddaf, 0x8edc06ae03a8774c, 0xfb99f3c811a45008
        .quad   0x7e6d8e4399c83501, 0x1052caa8660731fe, 0x5465ded98ced3a8e, 0xb67b3df51aa76e11
        .quad   0x78f29b580c80a7dc, 0x39189c1e5d80e8c8, 0x2ed94474a4d9760d, 0x98780a46af245bcd
        .quad   0x4f9e00eeea178eb0, 0xfae79d83a3b15e54, 0x7a529a3bb0eccdea, 0x21fa59100e6b2453
        .quad   0x72c47ceb7ac53329, 0xb82ee79e8b5404b6, 0x2ce3b2605e0411ec, 0x9ae4f92672fe5fc2
        .quad   0x0a8d9799be1765a0, 0xac1fba1857f01620, 0xffbdee78254925de, 0x974af45a81d51df3
        .quad   0x52ea3cec907eec52, 0xa8f9a730f3abef10, 0x072b595d16d8d6b6, 0x23bc9f732b3fb0f4
        .quad   0x813f36ff3d67b213, 0x2f45a20348c04746, 0xd4a37d07d9f4382f, 0x7c0305943c8dda19
        .quad   0x1c1cdd63fa15e7b1, 0xbb7a288e6031f136, 0x69d14af8f861f9d0, 0x0d7c9a5ab7daf682
        .quad   0x8559296eaa221fb7, 0x36ef1e729b3b00ac, 0xab766cd398b3f50a, 0x7e3dd9adcdcbab80
        .quad   0x3539aa2b7828fcf9, 0x9759fa311c6e8cbd, 0x15e192b954cbfa9a, 0xa8bdd55900daaccb
        .quad   0xbff669eb37312562, 0x9ac5c9a9670004ed, 0x266dfc6b623af1a5, 0xabf634d2fee7ede5
        .quad   0x18d2e875a1360f5d, 0x75b378c859479b67, 0x3ec11123e55abb86, 0x82a69d0ad1a3892d
        .quad   0xae40a8630170e047, 0xf1ded970a1c97064, 0x53f797c86f01b18c, 0x0919dcb8939a6a5f
        .quad   0x27a39ab9ce83fd38, 0x8e26ad76d1233d00, 0x611437ffbff4c26b, 0x3d6fbabdf4903722
        .quad   0xa76b88ed558bda32, 0xb6ebe1ad2272d427, 0xa8935216bacc333f, 0xd25aed777d1bede7
        .quad   0x071e0f0213030417, 0x1a140c0d101c0619, 0x1a0b11060300081d, 0x0f04140509040a03
        .quad   0x1b1d021d0803050c, 0x1b07051a1c0e1918, 0x160a181a0e140605, 0x120314150c02140d
        .quad   0x1015091f01001c01, 0x0008151a18170615, 0x17080002001d001a, 0x03140c0114021211
        .quad   0x1402080e00131f16, 0x0313001d01190c16, 0x0214180415160c15, 0x0505040e11120c04
        .quad   0x00e8802850a860f8, 0x882098b078880888, 0x60f028e090486840, 0x00c0306850207060
        .quad   0x803090508098f010, 0x00d8d07040d028f8, 0xa0083088e8b01048, 0x08382008c0b82838
        .quad   0xb8f038a870e020b0, 0xe0388038b8c878d8, 0x98684890e8788018, 0xa04860f0d8c08858
        .quad   0x80283818681000a0, 0x6008c030b030e030, 0x58a8889870785800, 0x6000e03088183040
        .quad   0x7defc0a8a7ffd818, 0xa839b4f46e136709, 0xf819d65ac6155f1e, 0xfd4aeb2a24a12a91
        .quad   0x4052ccc246d88d91, 0x87472bc204a7194f, 0x277625ccf081c204, 0xe408f057a97996bc
        .quad   0xfe9226eaed358112, 0x1155e42a78c625a9, 0x0b122ff1e5d035bc, 0xb635d178b5edc4a4
        .quad   0x348c49f8d7899ff6, 0x2f2b6bd0f60c2da7, 0x25cba19f65dbb8d7, 0x991088e57bbcd0e0
        .quad   0xd9b189e8ebe788ec, 0x1d7046b04bdbc86a, 0xf2a290f7c2169a58, 0x30b95892c0e497f8
        .quad   0x04ee26569af91250, 0x503e14edb4627760, 0x69916f402dfed46e, 0x85d67fff899cc4e0
        .quad   0x0ccfaaadcb49b6cd, 0xb6b3d35fad0faf0f, 0x7e4be0df631cb3e1, 0x0b26ff27a028dbaf
        .quad   0x59137b7c066e7b68, 0xc06d9aa5a889af33, 0x6445715ab35814c9, 0x1a59d4cd429dcaa9
        .quad   0x8d4c1dcf60913e90, 0x6009e21781251010, 0x2bc448e8824d0a8d, 0xbef7aba0bc022b1f
        .quad   0x1b64653d2b15d27f, 0x2f036894c04e5a2a, 0xe8d062c0bda8c252, 0x33621fdcc0b00477
        .quad   0xb0428e9427a79e65, 0x34da08d19eb2c62d, 0x057174accd28104f, 0x30151af3fc6dc317
        .quad   0x1e31a8349ba8719d, 0x9c4ee63716a36ca5, 0xeffc8e760f9ad02b, 0x0cece15b8c86c541
        .quad   0xb21f03038793f1a0, 0x9ce915b626744815, 0x30bed8d701776814, 0xc8ec18c5d85d6ca0
        .quad   0x88c298e5a4372ee9, 0x49cd26770fa4e22a, 0x1d98daf9fa670d33, 0xd98403ab28f3f19f
        .quad   0xba799fdc79b878e4, 0xa9d8ef5092fb9c7f, 0x9a2c19c1497123f0, 0x59bfe503860625e2
        .quad   0xab0946538611150f, 0x92f98bd16949abb4, 0x2edb48e743c41666, 0xd1a114b7b0ede832
        .quad   0xda34b11131312371, 0x1cd0838b19f7ce07, 0xd142b19e37d2c952, 0x6cd587048a99a2f5
        .quad   0xa8733d6376a0f619, 0xe288ce7f706a6fd1, 0x404a5b8aae0b271f, 0xb7fda59f27ea535c
        .quad   0x88cf33cf28a005ee, 0x4f5f13f04a0ebac6, 0xa689276aad6fd576, 0x6ca70cbfa2d1e240
        .quad   0xa50803363d47146e, 0x58b17b078ace9914, 0x5fe0fe00c513416a, 0x910a6bfd9abf4ca1
        .quad   0x487a91093d471d37, 0x83b5e7971825afe2, 0xfd05db0d8bff276d, 0x7ec093631802b8c8
        .quad   0x1ef2d1c03828d962, 0xf59e3340d5c0711a, 0x7a24557cd4e81363, 0x274e2836076cac69
        .quad   0xfab06aa857f67356, 0xd21a7f11cea824de, 0x6756681347848343, 0x43077d6ba26b1150
        .quad   0x4f6a7f557ab6c3db, 0x6c6106181f0a6724, 0xe4fdfd4d62eb9947, 0x7f59d25c8fb2c300
        .quad   0x0f010d0b06050703, 0x040a0a010101000f, 0x00050f03060a0a0d, 0x06060b0e070e0500
        .quad   0x02080807070c0505, 0x0c0d000908080a05, 0x0604030e0b0e0006, 0x030c09080100080c
        .quad   0x0d0a0f0a080e0506, 0x0a050e0309070e01, 0x0f00080a0a0a0202, 0x000c0c060e070e0f
        .quad   0x07080c050c050a0c, 0x00080b0709020708, 0x0607010d0b000e07, 0x020702080f05050a
        .quad   0xe84838081800c898, 0x98985880f83068a0, 0xf898c8f070a0d038, 0x5818e86848506858
        .quad   0x08980050e810e0a8, 0x4800b8d090e8e860, 0x28a0e8b868a84850, 0x18a8484820d8d070
        .quad   0x287080300860d0b8, 0x083038a8c0f8f870, 0x587078589828a8d0, 0x08b028b000f038a0
        .quad   0x0070c0c8600070d0, 0xc848e050d09850b0, 0x404848607090e878, 0xd068a810c8e05078
        .quad   0xe0ac5c1148987cbf, 0x3ed61e174d28bc68, 0xaad3cb6e7a7c05a2, 0x2686984f957acc69
        .quad   0x57be3e6fda41457e, 0x8ddaa98128917b5b, 0x00416db8b1b904a4, 0x3d8192817417eac4
        .quad   0x0b9e75e23683d4b4, 0x7ea4e79435183dfa, 0x3a64f11792999b8d, 0xe72861ac6aa958bc
        .quad   0x8535be02bac58963, 0xfbe1e1007873eb8d, 0x72c507c488345f66, 0x178246e31e98c1cd
        .quad   0xbc6b3171a6195b7b, 0x3fc510bd61be6f88, 0xee3e24af6acf9401, 0xfd621a7583a2635a
        .quad   0x70724ea5237e9744, 0x758165b8b745df31, 0x8cf9e81d60fa6b0a, 0x0a13e023438bb33c
        .quad   0x1e611f2a18b81706, 0xa5e97f2adb0ed30e, 0xf0b8846aed295a31, 0x99f05a239603083d
        .quad   0x380a6bb667cd74a3, 0xf3dda6f5acf6473f, 0x36155c9acd5c17d4, 0xa47b05c8a14116a0
        .quad   0x09c7d344fc1733ed, 0xd175af4f62a6301b, 0x532226b61b7eedc0, 0xa5bfbee7967e55df
        .quad   0xce303b8868721c42, 0x235b6ec9a2b54619, 0xe6e4616d7092bc88, 0x26264d1483ebafae
        .quad   0xe42a645e1a7e6397, 0x273eacfff994e53b, 0x8ffff1779a3c43a5, 0x35d83c144dadaf1a
        .quad   0x82d5a184fc86f360, 0x35385b3393d45ccc, 0x9dfc7b478846c403, 0x19992babeacd1ce6
        .quad   0x722d8e342db93cab, 0x6e8a869464202a7c, 0x8007d0f98e71b842, 0x91f79b2c50a2b1a1
        .quad   0x6245296b9e7d2418, 0xae905584215b8223, 0xa2f59c869d6d620e, 0x063c90a1c8606738
        .quad   0xf1a685ff3a3c108f, 0x22f879a06ace6e02, 0x903ab15ef6f7df62, 0x7b3d385b2fcc208f
        .quad   0xe9413833089bf687, 0x95159d422c343329, 0x1049e01035971e1e, 0x993361d805a6955a
        .quad   0x925cb424d674332d, 0x457c4e83b76e8dc2, 0x6018a425c9744d93, 0x0ecb94929299e8ed
        .quad   0x54f57998642c7731, 0xe837071a96f9f7ad, 0x109c3494f9769b67, 0xca9efbd6bca59888
        .quad   0xf41c86eed0ce4595, 0x25c73e6aaad53298, 0x88e1f512b115cd76, 0x542a6d5aae1c3264
        .quad   0xd908826380dc36ff, 0xa56d7831d52d77c8, 0x1273704e03af36fa, 0x624b1c5a15224e47
        .quad   0xd5e6991cd1c62b9e, 0x30a44b5c9a0d3469, 0xbb491aad73dd7a74, 0xefddb919fcd4170c
        .quad   0x25f1e2e081449a93, 0x480d0b079fefbc54, 0x1c25915d33148c5d, 0x27b37d097b91db2d
        .quad   0x08196d50dd763eff, 0x0be9dabe9403c455, 0xe312e797d679d833, 0xd92768eb11d40689
        .quad   0xc976b574c4b0b7e9, 0xa5ff001a77d329c5, 0x2ae2e535c09f9e30, 0x3f0f15a259be1369
        .quad   0x04010b1c100e161a, 0x001a0b1f1a1c1f12, 0x1305050e050d1b1f, 0x1b1119080d0e180f
        .quad   0x1c0609170d131b09, 0x0b0b15071f011715, 0x031b070d060f1912, 0x0419051c1c151013
        .quad   0x040c18131d1c120e, 0x0b0b1808040a151e, 0x110c020d15091d1d, 0x01140206111c1c0b
        .quad   0x1b081619141c1005, 0x1b05140f01181708, 0x02181612161b0501, 0x11171a1e1d071f0f
        .quad   0xf8d88098288870f8, 0x28a860a0e8103068, 0x38c0f818a8b0a080, 0x3810d8e0e8000888
        .quad   0x20c8c83848885038, 0x6888182050784020, 0x10b078d0a0404008, 0xe808106010a84880
        .quad   0x108028b0f04070a8, 0xe85068c8b0489068, 0xc0e0a05088a8e020, 0x6828a038e8807868
        .quad   0xd8b870a878d81010, 0xa8c818d8b8902898, 0xf80018f000808808, 0xe000007010a8f870
        .quad   0x6594aaf68d54c156, 0x330979522cc0f4f2, 0xc32b7b393ba156a8, 0x2727f69cf048402b
        .quad   0x451e310a5e6e217c, 0x2a51afda6fedd62a, 0x11ac0d7eefb56d57, 0x004e1ee15bc5afd5
        .quad   0x96ea4c1fcb1be6bf, 0x20e24885c8f02e56, 0x4edd20e96ed60823, 0x426ff20cd76c4961
        .quad   0x236d2580767c771c, 0x8f5413844ffd2672, 0xb3793c0407a2e8bb, 0x2785f97481096f01
        .quad   0xeb40b126a3e7b4db, 0x345c3f09ffdb2d82, 0xf9dd05c4ca4598b6, 0x7db525f50399ef77
        .quad   0x2c91c3e285ffd872, 0xc669f502b1abf1c0, 0x330db7cd022f213e, 0xad2d55c31053865b
        .quad   0xedc665ca8f667621, 0x97115cab8a13ee13, 0x8080bc76c78661b3, 0x46e08262b820e884
        .quad   0xe4bb7559df29a171, 0xcd69e324768f7f19, 0x87dd551f9ffb5814, 0x912d0d32775bfc1c
        .quad   0xba659871a55c8175, 0x851321c7068932f6, 0x32ce81b3d57d04fa, 0x75cc37caa283a3e6
        .quad   0x5e39cf01da357c8e, 0x3a9a476ac4695fe5, 0x5b022b693b81539c, 0xa1c7bc0d1afa5f02
        .quad   0x6c86420347b436bd, 0xbe11aeac562c025b, 0xc79dba3f877c907a, 0x58587d37bb89dd3d
        .quad   0x758402ad42dedd76, 0x76732e299d2ddf02, 0x56ceb0f6d083d884, 0xe19672c9da03a230
        .quad   0x170915f4c832f32b, 0xcbfa55ef9fe8a1c0, 0x28b5b69f3c7483d5, 0xc5320aaf822b10bc
        .quad   0xa62c04b4cf81a068, 0xb1a9a91d3921d72e, 0xbb47f3f59b9e9ac8, 0x94ed260fe3156c99
        .quad   0x1b006bb8e24c78bb, 0x5917b01208d78b0a, 0x1a6a15d315e6a96c, 0x54e477c2bb26440f
        .quad   0xeebdb2948a9bf902, 0xc3063aa963c8cf09, 0x38620e4969965fe9, 0x1a8203a8373e61dc
        .quad   0x8f6dff59fdfb8038, 0x078a991916064ebf, 0xa09b81c88fe7f928, 0xa07af5291c1e822f
        .quad   0x36d231466b65c6f1, 0x928ad66f751c849c, 0xaf842ad7e7bbd957, 0xe2fc58cdd069fbc7
        .quad   0x3d0b4c3c24c3d079, 0x8b9cd4498970d7b5, 0x23101e31881feac6, 0x86b44b4806225ef6
        .quad   0x651fb38aa799f9f5, 0x963b94323e40df2a, 0x36ceb0f94abc9e10, 0xfc8b1f688a04d755
        .quad   0x69fed56cf4f4f3b3, 0x8f66e94b32bc49c8, 0xa93c9fca06ee898a, 0x315628402d812d47
        .quad   0xe826d215bdb4e0db, 0x84255916cca2faf7, 0x5cf0aab8d0c58177, 0xeb15e314a37a6cbb
        .quad   0xcd172b7d0a64a1c0, 0xeaa4a1a6d1c65b7b, 0xaae94fbd418ec751, 0x50dcc31974e996dc
        .quad   0x0624d53be34b56d8, 0x931c586bee68c32d, 0xeae3c836bb0fde93, 0x22e9aead9f316216
        .quad   0x1b011d0e0f190515, 0x1e07081c121c0d16, 0x11161c1614170117, 0x09140c0c1e0f000e
        .quad   0x0f090006061f000a, 0x140c15050f1a1004, 0x1a0a0706071b1407, 0x1c050a040a1c0f07
        .quad   0x1b13071414121616, 0x081d021f171e131f, 0x0113160e01031119, 0x0601151c170b0500
        .quad   0x1108011c090b181f, 0x0d170d1009190302, 0x0e181e1a011b0e1f, 0x130f13121617140f
        .quad   0x08408088285848b0, 0x20e838e828e09080, 0xe8803890c0e8b800, 0x6858b83818489890
        .quad   0xa8d0f048f02070b0, 0x606888a020e0c8f0, 0x009048f830b84858, 0x80e078a0f0a8c858
        .quad   0x3880900850b000c8, 0x88186020104808c0, 0x2098d0b860901898, 0x189038387818c860
        .quad   0x4050a0184070a888, 0x2098603000784868, 0x7890e850a0b0f0c0, 0x9058b04840b83898
        .quad   0x2c1396c237c20635, 0x627827beb24bda34, 0x61b4a1703192c37b, 0xb33738c0fcacd3fe
        .quad   0x50ef6b739a1eabdf, 0xbd1e0adb28a13e70, 0xe369c6f467dfc625, 0xe60fafa4324c9149
        .quad   0xa0020ddffa19f186, 0x009a1c89609a1c5c, 0x997d96d5eeb17f9a, 0xb27b2f5519c8516d
        .quad   0x62b3976da33d341e, 0xd69f7b85e1e3252f, 0xc4c513d214d5f965, 0x231877833e652162
        .quad   0xcccf57946aedaae6, 0x44b4eedde9d05f5e, 0x01abcf603d3d09c9, 0xd3a1c1166a8ab837
        .quad   0x16697755cd8182b7, 0x4bab8c7ccc449acd, 0x37a97c5c018b793c, 0xf7c5fce061f31e75
        .quad   0xad708b958c9fa971, 0xef169b39797f71d0, 0x4f21f0a6d953c740, 0x65acac71e1bc0e6e
        .quad   0x255ec54c25334d5a, 0xc349f64419637b09, 0x590887669fddb2a2, 0xe7006157b1d834a1
        .quad   0xb6537a9322c923b7, 0x8af55fd220acb0d0, 0xc034efffa6a1672d, 0xdb32cb65650a1970
        .quad   0x9a0a352a44a1ea64, 0x16711780f6dbfaba, 0x14239195191bfaec, 0x92c3b7264ab4ac90
        .quad   0x10e08e630be0e140, 0xd27691bcdce24a19, 0x471a148f80dff070, 0xdb0d25a01c2d92fb
        .quad   0x5fe49ac7cd761001, 0x8e34ecd532cf049c, 0x8c3cfe3ce4d731e2, 0xda010f857ac14ba2
        .quad   0x2f604b4e3670fa7f, 0x62eb1a231cfd7c06, 0x8947d7692b49f6a1, 0x6b03e0eecb54ea41
        .quad   0x7e9e548cd704916a, 0xcd93975a515d6509, 0x510bc76cd2e234cb, 0xc12c3c29d1b06aec
        .quad   0xa15a6c68401c7d5e, 0x9f7eb12ea415b48a, 0xe3558c908290b90b, 0x5a896ea300cd7b1f
        .quad   0xfa90291f7cefa4b8, 0x400e79ce33e01ad4, 0x72b8ab6bb4456031, 0x8a3b5666dbd6877b
        .quad   0xd9706187eebedbe6, 0xef6b51ff2c6c6d25, 0xff3d565615a612c8, 0x22f5dae4d1ff4833
        .quad   0xb8b7bea5bd894c52, 0x6333959c2ad51592, 0x39bbe3b21c1d9631, 0xb08fe04e1e1e332e
        .quad   0x93ed13a0d7717b25, 0x6973dcd95cb4ef41, 0x225452d9de869ac9, 0xbca10c31ba0cc2fe
        .quad   0x4cdf91409f9f62c9, 0xa9566b3c8c28a5a0, 0x44cf39950c708c78, 0xa86edfaf9e5380bb
        .quad   0xf2be8ea4a16397cd, 0x9fd9db97f106bc8b, 0x7d723d4999506d69, 0x3dc0de420681f728
        .quad   0x5bbd15bfc031b56c, 0xd7db542f5b7d56f5, 0xa9f8330350031379, 0xf48253426c69a4a6
        .quad   0x724e1842c45e6478, 0x62bafa59dc9113a0, 0x1a47317439eddef5, 0x6a4b49871fedafbf
        .quad   0x777d3cb990f15738, 0x0825649673fabf7d, 0xcc43f534ff0e7b43, 0xccd3c24252433fd9
        .quad   0x1c09111117131109, 0x180606130115061c, 0x14030e041112060a, 0x1903010a160b1911
        .quad   0x1b17110901141917, 0x08071806140e0c04, 0x040408110e011c11, 0x08041b0d13111801
        .quad   0x0a0e0d011f0a0105, 0x03101f1d191c1e02, 0x020b1d18010e0700, 0x18030b061c160908
        .quad   0x1700001a0f021d1a, 0x0c11140c1117021f, 0x1c1d110d0b010119, 0x011a1414161d1410
        .quad   0x7898a858b8b89028, 0x18a8a0787890b8f0, 0xa0e87048a06008e0, 0x509888506890a090
        .quad   0x98f060203058f8d8, 0x10c860a080587888, 0x18a890d800d8f8e8, 0x4018a0204878d0a0
        .quad   0xa8c000c060b0e870, 0x58e0c840f820b070, 0x204078c808c0d818, 0x6880c00070e870a8
        .quad   0xd0300078a878c040, 0xc8388860483840b0, 0xe8f8e070f05040f8, 0x88600088c8a0b8e0
        .quad   0xbc0cb7b08c7ce0d9, 0xabc14b19963946cd, 0xc6de5c1c25c80686, 0x5e780925fea7bb05
        .quad   0x61d8f70408ffd655, 0x7643ce317d48e38d, 0x53d4e5195cfc33a6, 0x680e6318470a3429
        .quad   0x848e522c30c98976, 0xc108882bbb2e7609, 0x7167eb8a7cd9d95b, 0x4c3639160c63fcfb
        .quad   0x4975910568328b29, 0x93ad29e60ff265a3, 0xdb6f4c01117b75c0, 0xabc69352a731874f
        .quad   0x271fee675d13a19d, 0x3648441034d4191b, 0x9963eea4a9d98694, 0xe3e89f52416ab5ec
        .quad   0x96f97c377111df82, 0x27b9e4132fac3090, 0x4ca85f348926aea9, 0xc4c0614f09df8613
        .quad   0x8d9e83ea4e96c9ae, 0xfa88b3d66e6dd7f8, 0xb17ec2b1a360e1a2, 0x3b60191aa256231c
        .quad   0x564c3ba905190afa, 0xf74a7bed04bbe7ed, 0xaca3cb51331d3fcf, 0x0e810fd801bf085b
        .quad   0x9da10c7c227a3c77, 0x9108a36cf4fe0371, 0x437a5722ec98e10f, 0x3f2509b9a4904188
        .quad   0x67a23a08dd33232b, 0x16d0270b33c1ad13, 0x94c6effdc5e3dcff, 0x5aac29b212e04ce4
        .quad   0x6ce26989324ed705, 0x5027be6462fa69b4, 0x3e46a93a81021860, 0xcc655f855d473161
        .quad   0x82c1c501b5962f48, 0x43180a3a17c67e4d, 0x27b929a080603945, 0x98acd7433fb202e8
        .quad   0x484d30dc8f18e876, 0xb3b2a880afafad6e, 0x6aa28de405888902, 0x85d424639a4e7d9a
        .quad   0xb0efd3b8e4e92e8e, 0x6e9fb724ddc26ec8, 0x7bc4d6cc66daf4e8, 0xe26c394de2947659
        .quad   0xa539bb403f7e5619, 0x12951d88dd55dabd, 0x22ca46133c8907b9, 0x3aea6821b93fc76b
        .quad   0x9fb3f9395e0d2134, 0xc21bdf471362c5ae, 0x3ec2e22ef8f13ab3, 0x5f5f1c7d63c50551
        .quad   0xf56cfe465e068500, 0x8e4362a9ac85e2da, 0x638aa6ea1ecae2a6, 0xc5b924993c6bc55d
        .quad   0x9258392933280204, 0x4bda49e121b2431c, 0x39dd38d5df804305, 0x98ca7f9388726073
        .quad   0x5044121d532d8c43, 0xea069c5ae579965a, 0x4c19052cccb27386, 0xb4e8f51509fe78e9
        .quad   0x1b0de353445c4174, 0xe78d8b8d9f54f5e9, 0x400a5716ae318f55, 0x396863301dbe371a
        .quad   0xe78223c38c8bc5f3, 0xc282ba8651ba6a8c, 0x1cb5935e71b2f616, 0x607e914c0a35f942
        .quad   0x015f63c239c41861, 0xa60299a375b6f421, 0xe1af9a6199a8bf02, 0x6bc6c247af2d9186
        .quad   0xc60d989de3d57400, 0xb122802ce5e1564a, 0x20f06b0e4b81b7b3, 0x15b3238be2369de4
        .quad   0x6139490a69b0eb79, 0x6962b286890d6206, 0xf53098b0667c25f7, 0xfaf8ee05f6acc70f
        .quad   0x0b131e131217131c, 0x1213191a13071002, 0x0a020b1b13110918, 0x0f1b191e05041504
        .quad   0x1e1e061315061505, 0x1e140b0b0e03170a, 0x01040b0e1c1d1709, 0x190c011d0b141613
        .quad   0x0e0b0a051d1b0714, 0x1b0f00080c141a0e, 0x000212001714051f, 0x191b0810061a0103
        .quad   0x1b1c151b13191d0a, 0x010b00010c17031d, 0x0e13140311011b11, 0x1d03030615000917
        .quad   0xa8307020e83808d0, 0xd02018288020b068, 0xa09008f8d0e0c8c8, 0x60089068902850c8
        .quad   0xf87050b0b80040a8, 0xa8f8209828d0c860, 0x58f0506878906830, 0xf8a05058300860f0
        .quad   0xf80040d0e88040f0, 0xf89828d080b0d800, 0x2058787058c8f808, 0xb88040c098200800
        .quad   0xc0a8f05030f820e0, 0x400000b828189848, 0xf0d8d878387028d0, 0x8050506888e088a8
        .quad   0xa4bf848940bf3751, 0x254c79c074807f42, 0x7e64bb58ee0305f9, 0x0f64b67b8eaef3cd
        .quad   0x9719794ed72623ae, 0xb3cb52e8af1230b3, 0x1d3c5c5a4c4717be, 0x91e60cfd7894bbef
        .quad   0xcd7f83cfa7f4638a, 0xae0d8fee4c48b2f9, 0xaa0bc1f8a4463644, 0x10d7cf3aaec99092
        .quad   0xa062265a1f30d3b6, 0xe6860a562c81bcc7, 0xe840d3b2a15ad773, 0xf66dec95e1622b9f
        .quad   0xef861bb874e911b5, 0x88ee5f9eae9fc482, 0x5ea1a0d6e78f9ae9, 0x33a391f5b6b8fde2
        .quad   0x21472b2e2091d1ec, 0x8bc63d93e32a9bb8, 0xc6b417cce1af8fb9, 0x82b4cc0525782d07
        .quad   0xb9adb2edd3f7bf3a, 0x4e6e239face2a133, 0xc9729e804064242c, 0x5e61f3bb401c54db
        .quad   0xc9e0f8de02ae179e, 0xeedd27b69f5acf76, 0x215c0b34f0b86920, 0x431271fd6f983bd4
        .quad   0xb3074c7556410ca7, 0x0712b6a6e8a7cce8, 0x1570a59e96090894, 0x6011c629e8b95f30
        .quad   0x645ace14b955f1c3, 0xcc27bb45caf8250b, 0x33458f16b38cc0cd, 0xc5e0a7dc9dd4a7ac
        .quad   0x74d45c17a9aa8bf2, 0x4348c3193ea0aa68, 0x136c8f96a1c2dfd0, 0xaa0a49ad9d457676
        .quad   0xe1a6b9b53025a077, 0x25fa91b9dc0cc235, 0x5e70a2d73f81e57f, 0x3465b6b263ca7e6b
        .quad   0x79ea5f0377a78646, 0x4b379c4a55022607, 0x3879f061e61aa170, 0x9474997d1a0b7b5c
        .quad   0x12d7c1e56da48133, 0x08fc16b78d98cba3, 0x81974f50595403b3, 0x06d151a15948b695
        .quad   0xf07b5afed64669fa, 0x761d8e912b0b9ff9, 0xe46f32562ea06f6e, 0xe297596359c7c9ea
        .quad   0xc329c4d1d2b163f6, 0xad21700d40fd11a7, 0x5520e68f91c5c9bf, 0x378a4ab49604483b
        .quad   0xfa00072c4b80085a, 0x29a4022c12f1d357, 0x5e8cd426509185a7, 0x844fe38a436aa74e
        .quad   0xbb701a817dc81ed4, 0x4874d0e533465ff7, 0x25c749c5b3e2eb43, 0xd15d1b39fc8d3d11
        .quad   0xe437bca1f6aa4b09, 0x955e31510a58b210, 0xae3a57947c3d4c6b, 0x130fdb3094aea7c4
        .quad   0x5028d3e8d0ff2e91, 0x3e04c84da168ca59, 0x435aeb77eb96484e, 0x0b2b8f51fa125eee
        .quad   0xd9822b63df2c5775, 0x29df4e1caa884640, 0x21c31419b95ce161, 0x0b4b9b2305c47519
        .quad   0xdc37c6baac16b360, 0x853a772923fc73e5, 0xcc487921166d86e4, 0x24cf05d921284b43
        .quad   0xf8d4b39a8ac1f98f, 0x0f048f4088a8f12e, 0xe52d323d160fbb7e, 0xb1f8f3518d91c6a4
        .quad   0xaeec41ca6b00407c, 0xb899176db55f9d8e, 0x6bb7e5073acf83b4, 0x60019db5f70e17c3
        .quad   0x1b041a0c1d1c1e0b, 0x091f050a0f081419, 0x04110407170e0218, 0x18070c0d1603161a
        .quad   0x111716150f030114, 0x03091b0b1a121009, 0x090f090011141c0b, 0x071c150e1a001500
        .quad   0x0f1b1c09111d140f, 0x040a12051d061d06, 0x07030f1b061e0102, 0x171001060608170f
        .quad   0x0117191012061606, 0x120f0918031c1f1e, 0x1c0a04191417030d, 0x001d17061e050b00
        .quad   0x586000c870083008, 0x38c820a830c860b0, 0x6860e05830b82020, 0x9008a83070508008
        .quad   0x80f0a898b8082078, 0x5000d090d85890c8, 0x60c8102850b080a0, 0x606838b8f0e0f088
        .quad   0x10f0b81828e020b0, 0xd0b8a890a0505878, 0x7068e860d8c86028, 0x8818188850e098c8
        .quad   0x1898f0c020e8e8f0, 0x6048908010787808, 0x48f870485880a880, 0x38d0200878c02850
        .quad   0xfd2612a26a024cc1, 0x54a618f445154424, 0x41d2a3051ee6237e, 0x45fd49b55b071f2a
        .quad   0xc19029aef95eefba, 0x66b263c529a8e7f7, 0x39814382ec6af7a7, 0xc292902e64ff1120
        .quad   0xac9527eb6aa85682, 0x2649e3e090dee835, 0xd2319a6a72e84558, 0x26dcc023d4c6ffe3
        .quad   0x4a7385f2677d18c1, 0xe4267f51485fe1bc, 0xfb3ed11004e73673, 0x3a6076078dcb0bc2
        .quad   0xebc11fd8142011ba, 0x40ff9dbf5c3d72fa, 0x42486b26b346c9b7, 0x6887bfbf555844c1
        .quad   0x23dc86795ac94c25, 0x291e42bbff6e52dd, 0xc03250194c75edc3, 0xbad92b89c590cbde
        .quad   0x52e8d6d08902c8a0, 0xd2d858043c6b6264, 0xcb8027bb0bf0dea4, 0x2c3bc07e1245585f
        .quad   0x90340c98c338994d, 0x1041685120189491, 0x8670a965031578ee, 0x6b7fa7575e2f278d
        .quad   0x70310b89317eff97, 0x6721508cde9f8375, 0x605581dd36292cbc, 0x951ea14dfd468f9d
        .quad   0x5d163b1a96d912db, 0x8a72a545095714a6, 0xfc60aac73cbbdb26, 0xe681136319d55d1d
        .quad   0xcdc0f2faf7d0d731, 0xde43e0b0c38e58b7, 0xb2e484cde7766cf1, 0x1dc1be0eb4f5d40e
        .quad   0x2c8a9a70edcfa4f2, 0x21f97c3b13a7bbb4, 0x33c999e01aa6b877, 0x550fa952aa4ec983
        .quad   0xfed8a8254289225c, 0x3d42e0e344850a69, 0xe43f6618837b7b44, 0x379d534a041c2783
        .quad   0xf40c184c7350674e, 0xfd46c95ef9c253b5, 0xaac77e22621087f8, 0x6974ecaad143e842
        .quad   0xc57494f1341306cf, 0xdef71c439f3325fd, 0xf9774767913d17c3, 0x8dcf559c1a28be88
        .quad   0x043c87029e38de22, 0xd72dc1cc21ebb249, 0x0cf9bd326a0f1529, 0xfecf8c257cb1ac35
        .quad   0x993a4313b351e42c, 0x7c8fb1c2fc32b42c, 0xc7348e91baf4fb70, 0x74f2344a13180960
        .quad   0xc458daf702df7b2b, 0x3863959867cd40cc, 0xeec337dd6dfedd75, 0x633726902fead766
        .quad   0xea5d55a509614310, 0x1570ed4a0d14a945, 0x7026ab222b1af402, 0xbf59dda801e63bfe
        .quad   0xe0ca9bdb920e9e4e, 0x436a022dd321d721, 0xb1e2874d6a9b08a4, 0x5bc6156f59ecee3f
        .quad   0x727b7e1a1a08283f, 0x0476b273b9d37574, 0xa0bbce3ef7837693, 0x50ed890a9baa1d10
        .quad   0xc8a6b309df513242, 0x67bf24ca40958bc3, 0x37ab803ef7c230f4, 0x400a4dfbf73fcded
        .quad   0x813e934b7671b47f, 0x4528f34a3af5ec26, 0x4af9dd5b9d8a89c6, 0xdbc3141801903f02
        .quad   0x97c88492bf1b9f4d, 0xe6f50a418adec1bc, 0x1e6d4ef2df42f8de, 0x6ecfd71ef9f570bc
        .quad   0x130d1f1e14140e00, 0x081008040f16101f, 0x13131c1700021d05, 0x12071b130c1c0b13
        .quad   0x1e0e140407121801, 0x0c1f090307010d16, 0x140011121f080002, 0x060c0c1618071113
        .quad   0x1a081b0812171007, 0x000d000b060d0201, 0x0309021b0f170a1a, 0x0b0c0c000e1d1815
        .quad   0x1002190a0c150e09, 0x16151915051b0f04, 0x0e1f1201010a0f00, 0x1b0f0b0901011b02
        .quad   0x1858c8a0c8285098, 0x780028e8f8d89870, 0xf820503828706880, 0xc858684058a01058
        .quad   0x88b8d020f8c0b070, 0x109058a0300010a8, 0x30d840b008605858, 0xa0e040b858f0d888
        .quad   0x2060f098a8a80850, 0xf0a820885028f0f8, 0x3800a8a0b0c8c030, 0x38f060c078982050
        .quad   0x50f0a8f8e84048d0, 0x3830388020b81088, 0xd0c088d850504820, 0x7800503060c8b0f0
        .quad   0x64a9ea3f4a69e6b2, 0x2202d89345c71c10, 0x9a24c381ffe4f5df, 0x7ccfc8fd84781a08
        .quad   0x5cf30c6be71b6f74, 0xdceb9f68135af513, 0xa4d0394e90a65789, 0x96587d0ba342891d
        .quad   0x8cca2078780fad8b, 0x010e5d05ec0ad959, 0xa87189a768e32597, 0x0dc06db463d60ea5
        .quad   0xee695425f9f976cd, 0xf13f3af32ab6594c, 0xfa48937ae6f4ec4f, 0xe9190ab09c7a8096
        .quad   0xfc63fb5e772c43c9, 0x91da9056b484db2e, 0x12bba068429b1c19, 0x8427a01639d15628
        .quad   0x9c72bee3e5e4013b, 0x88002b7dc75117ef, 0x1307c6fb0dc9b73c, 0xb42454825ad9daef
        .quad   0x2150cb92b95e0535, 0xb201f7897676e76c, 0x56ee9fe5d7abf8a4, 0xd4ab8516110919cf
        .quad   0xf2d75ab8a04a3e92, 0x7a53be84851e7116, 0x81dfda61f0c721fb, 0x06d8e7d2cb81ffcd
        .quad   0x2edc1617a45a60b1, 0x3404cebcdea2ba16, 0xa1722cd35dbbfc47, 0xf9f42e30176c1ed2
        .quad   0x249b5c96476e460f, 0x2d973bbc6887c6a1, 0x131b471a42ec37d9, 0xd96e0374c78af104
        .quad   0x62e51e41066f0121, 0x1386a6b9fb0da291, 0x96ad5c6fafd53491, 0x03c0ada2af7982d5
        .quad   0x8276eae055e38e7b, 0xdab737302f7e0ca0, 0x814da1e568a36eaa, 0xe1d4340a8fc94374
        .quad   0x2cb39a9e14de6df7, 0xa4b137465f82325b, 0x5eb737f1fa1515ed, 0x974b39cadc44a877
        .quad   0xc31c3efa1e4f5d95, 0x8e2869eacc920cc1, 0xc8c5eab04031727e, 0x1c4540a452696a71
        .quad   0x1e5b90fb2dc939ff, 0x696cb3b977759761, 0x512da194d85dbdde, 0x08c84dcc57858070
        .quad   0x80dabaf5011fb418, 0xb8364dbb0e984a4a, 0xc04088a28c177c0c, 0xcdbea18bb2dfae88
        .quad   0x80bc2f4a70d13b32, 0x2e67cb0a24790af0, 0xda92afd93f012f26, 0x5cb22b8fcf02afec
        .quad   0x3f6eaa071fdbaa40, 0x3af26c29ead5f7ca, 0x134d3b5670e25bbc, 0x8b0be708c79506f4
        .quad   0xed1de579cffe6511, 0xf3fb835686b85726, 0x259c58fdd0991e63, 0x6a7d46ffa11d002b
        .quad   0xc70791d7b12bb2aa, 0x8f3b258d06e6cf85, 0xbb0882c189c44cf5, 0x53123854a591a981
        .quad   0x9583bff1f7aeec4c, 0x90a3662538542867, 0x3af379158d436269, 0xe7616046df5da355
        .quad   0xccb91df9c09149e3, 0xe381925edb1fddda, 0xd5ac3cc94fcc9823, 0x1efd4f1c9e4d3288
        .quad   0x903ae904e1faa1f6, 0x81c6011be19784b4, 0x4177d0c53a24df4c, 0x4a39746c069efe07
        .quad   0xff35a451d594be6c, 0x8426ec2e9a6e429c, 0x696312e1ae87a087, 0xd4ccc87edf0134eb
        .quad   0x18171707160a0118, 0x07130b1d19131814, 0x000910191219141a, 0x04141919050b0418
        .quad   0x141c1d0a0a091006, 0x0b0e1a1e19071903, 0x030c091e151e190e, 0x110b090a011e0c08
        .quad   0x0f1a090a1f050704, 0x130a191b19081c1a, 0x0d050b121819060a, 0x111607131d050103
        .quad   0x0e1b0b1a1619161e, 0x13101f1c0b190816, 0x1119101815061c18, 0x0e161c0d1b1d0204
        .quad   0x90d0c06070281888, 0x08886088f0403888, 0x28889898a84038d0, 0xb0c8b04860f89818
        .quad   0xc0f000a0f8502070, 0xf020a03008887868, 0xc07858407898c888, 0xc060b8b8e0904800
        .quad   0x50c0e84088786020, 0x5828504070807850, 0x8828b85878f0d8a0, 0x783890d8c8308848
        .quad   0xc838c010a02048a8, 0xe8a020b858002030, 0x20f86080d0580810, 0x28d0d84860f840e0
        .quad   0x359498724d180a72, 0x43f32b42c1e73ca5, 0xca56485375ad3a3e, 0xb81bea1eeaee8d06
        .quad   0xf7095e83dad53dbb, 0x594025e7f7483f91, 0x200bbcca3cb8a3ce, 0xbcf1d968b6276473
        .quad   0xe5222a2ca9ae01a9, 0x3da3f06436f5f7a7, 0x278ce96ac0e519ab, 0x94d2d1ca122c976b
        .quad   0xd66d2a4f42bb88d1, 0x648c6ebd4172cc09, 0x269e393288681128, 0x252ec8f688e2208d
        .quad   0x7567ad30d1828416, 0x9f1dc11f7c6f7f1a, 0x25ffa57446bbc922, 0x51662dbcf1a7408c
        .quad   0x37a1b2ad82263fa7, 0x051495a6bb6d2dda, 0x01399e7bf6074a15, 0x589357bfb059efac
        .quad   0x496912287a414cb4, 0xaaa5306978f734a6, 0xb81fa11e07c98725, 0xece7a57ae73cd224
        .quad   0xfa3e06607f9e1974, 0x62673bf6103cfebf, 0x70507fd1ec740ae2, 0x94e508def49de19e
        .quad   0x962ce64112f478a3, 0x9dafb36cd3167596, 0x644e011cfc31e5e5, 0x14aa672e1a6bfb1d
        .quad   0x9eeee2ded4375cfd, 0x9d2d28cec98a5c29, 0xed8cc1a89e400162, 0x7e31e0d1757d5e09
        .quad   0x1628842fc6a218f2, 0x5cc5f5159a487cea, 0x3de9c4a66027fbd0, 0xc6075e0074982fdf
        .quad   0xf002dd862585e374, 0x32f6b8c4758c0feb, 0xe74af6a4c62de08a, 0x6c757983d5e7ea6c
        .quad   0x38a4889249454843, 0x1bcfb32ba9370c8f, 0xebdc71b6ce9b7d23, 0xb7259dd44d791c2e
        .quad   0x5f79e50d1f5b84b6, 0x13bf8738e56378a1, 0x944ce7c829de3b92, 0x0ca4efa1e1c086fc
        .quad   0x400c2691fc1bc96e, 0xfe46141a2b10e96d, 0xbb40e0a2eb310f98, 0xf14272fe1211994a
        .quad   0xfaf1941c1d2e29b9, 0x53f3e6a956175260, 0xf225c04c409b541e, 0xd2b36b1e60a5d49d
        .quad   0x86d0e546e0b6cd3e, 0xe61b8d8f83180e06, 0xa1f364db4d0c7492, 0x3986bf9041a3993c
        .quad   0x318d5409e18d8ce7, 0xe4b64f16eedbe0ea, 0x76df26aee75eae46, 0xc0bba736f99aa11d
        .quad   0x7e7cc608337ee527, 0x93d7656f89fa85d2, 0x6100d8a0914aea54, 0xd40a1c91c9bcf1e8
        .quad   0x0153a4a8add11b00, 0x9bc1b1bfe92959cc, 0x378abe9289737f1b, 0x03ca8618822d2c88
        .quad   0x474e9b5037844a3f, 0x4edaac66d01491ec, 0x00bc17bf958d7dc6, 0xd768da9b06d0196c
        .quad   0xd3a9b7809998d58c, 0xb94cff78e7d7c067, 0xbcd129c61e4aa266, 0x37790a5bc59fee3b
        .quad   0x9ca90511b50f8808, 0xc6b4516941349f58, 0xc12327742b7fb548, 0xa10900c0c9908ef0
        .quad   0xe1867b7672a7fb9c, 0x7bad35100ae7d94e, 0x9e87565d438ca876, 0xf6aba4cfc5a92524
        .quad   0x1f1f09191a080814, 0x051b0e1c110b180a, 0x0f0a0f071b041401, 0x030a1d0c1d181c1b
        .quad   0x0b00190a1b180b06, 0x1103180f030f0a12, 0x121217121c0d080c, 0x021a121404191e18
        .quad   0x11141a0d16080f18, 0x1c1c0a1e10191f17, 0x190c17150f091d14, 0x0b0c19170b0e1c10
        .quad   0x121f1717081c101b, 0x00190b1000071409, 0x040c1c1f09180615, 0x0c1b1b19041d0318
        .quad   0x303038285030a0b0, 0x089848383040f8d0, 0x00c870b0c0600808, 0x30d00898a07838a8
        .quad   0x006058f830f04898, 0x68f0c03098e0e860, 0xe818b8e858385058, 0xb848a88898d808c8
        .quad   0xf8e098d020a0b0a8, 0xc060f8482870d8e8, 0xf0b0e8f890a04040, 0x10480850b820c0a0
        .quad   0x9030c8f8d0d02888, 0xd018f8c068c0d0c8, 0x907018484810c018, 0x207038a838f8b8c0
        .quad   0x265ccd9b0ecf1055, 0xdc301d70dc0ea690, 0x166daf2a74d04cbd, 0x1cda8e871c1c4e20
        .quad   0x9db472956a6fdb10, 0x72aeebcbe4f92f86, 0x383fbbcff337c66c, 0x889e2a951fe23b92
        .quad   0x44f2c8b1bb6ef090, 0x747873b855050512, 0xdf75318958ddc245, 0xf36f0fc196a126de
        .quad   0x2267074864f038e1, 0x3a4cbbae8f471d0c, 0xe4699a2132cf5baf, 0xffd81daa3f69db35
        .quad   0xbb118b4a76aaff8f, 0x1dc3154bfdfa2a50, 0x1f1dba6c73cf37c7, 0x7741b10da4ee4a27
        .quad   0xa756d409a317d973, 0x958fb86ccbec6e4b, 0xf89b2f1284fc1519, 0x5d7be9a2cddd446c
        .quad   0x0acf5d42b7241304, 0x0f2b47a756853de7, 0x92d20a800b049fcc, 0xed808b3dc9467b2c
        .quad   0xe3c07b97042ac099, 0xed28dc1cb275eb49, 0xcb6024a10c45c885, 0x7fef39494334eea7
        .quad   0x5c3a0d36faca85e7, 0xe309666aa612cc94, 0xfdd8e4ba81336168, 0x4b42452942059b37
        .quad   0x9696b3f25cf44a39, 0x30d7762a26aafebe, 0x405562be93f158ea, 0x9b4a24c2c7a5933e
        .quad   0x9bdbdd5957c63bf3, 0x056fe95f615278df, 0x7c24597bda5038e2, 0x8b3672d3e8cc426c
        .quad   0x59cb6a6bca3e0fae, 0x269fcaa18a59a2d4, 0x67d96f576b37ee38, 0xbe0837f5bb84873d
        .quad   0x848986c52c2b59ba, 0x7fce9747b23a1c6b, 0xde5a31aa302f5fdb, 0x0cdfe0e3f5315b73
        .quad   0x0eda2de075ae1914, 0xe2e8797f20300141, 0xeb272b80be3ff4e8, 0xfa1e896d4ec20b55
        .quad   0x1136d8ea517320a8, 0x5437a4e33c508198, 0x0c6facb646afec75, 0x26a08f34b4964695
        .quad   0x12c5db71caa701ab, 0x3c2c8d5322acfbb8, 0xf23ae6182697e0d9, 0x5efebd8cc34736aa
        .quad   0xd9b22e62425a6c62, 0xb80f99eb5fe4551e, 0x4a2578ea320d1ecf, 0x4a47456af620bf45
        .quad   0x5a133eb10bace448, 0xfe354b78439b45dd, 0xd73328f0a8718c0f, 0xd430cfc940cdeb92
        .quad   0xf4805959a061ec02, 0xb0e23a6882ec2ed5, 0x3a745ea03e5b24d1, 0xafabb67f4a2e1021
        .quad   0x8e370dc5afe6ad51, 0xf88486b0d8a3e660, 0xe7b0a8d7719725a6, 0xddb9e7b5b8c09963
        .quad   0x6c04f97c665c7f6b, 0x7f90b91617edfc8e, 0xf8b5cb162788811a, 0xb8f30fdd5d70758f
        .quad   0x9534e897010eef04, 0x6444dd8099030d11, 0xb8b44306d2b6603f, 0x1fc8409b67f23972
        .quad   0x9a02e0ecd5955bb9, 0xf9b6b38aae3efed8, 0xc20d8cbd75515feb, 0x7def48bb2327ca45
        .quad   0xa60df2232da61deb, 0xef8e4754ac82d2a3, 0xebe34331b2e37cbc, 0x8f652f7276a214a3
        .quad   0x0a1409031116110b, 0x06161e0a021d0706, 0x030b0f041817020b, 0x0e041d1809101a04
        .quad   0x091d111f11180c16, 0x17190f0803100a1e, 0x1e1d16080214060a, 0x06121c0b041a130d
        .quad   0x0203041d191d1008, 0x1701100e04190305, 0x0203060103011b04, 0x091819010009151d
        .quad   0x07051e00181e0111, 0x08060e0f1b1f0211, 0x020714120d0d1f0f, 0x0b0e13171c0b0005
        .quad   0xd8805878d0c06888, 0xf870d018880078c8, 0x5890f0a0d08080f0, 0x70f0e018a030b810
        .quad   0x30d0884850208010, 0x3870e07070a8c8c0, 0x50c850089818e858, 0xc8886880c0e83070
        .quad   0x6850882018f870f0, 0x1828c0e8004098a0, 0x90d0f0e8b0c038d8, 0x403070a00858d850
        .quad   0x0818b0b808287870, 0x60c8b888e03070e0, 0xd868f028a8283070, 0x2840980810e8d088
        .quad   0x1a1f1dc6f1821a89, 0xf1eb93a8bdcf4c51, 0x4aa9a606f6f5c25b, 0x610de5330be9a5af
        .quad   0x29181ac58a5c4e60, 0x60bedf18faadef10, 0x1a82d097de7a15d1, 0x396a872577f8c6f1
        .quad   0xdffb044707aa198a, 0x7b1b173ad9f4eb4e, 0xf809ceea65080c2a, 0xcdff14bc0bee2c54
        .quad   0xcb3d967c222e7687, 0x234d18273fece2a4, 0x509d3d3a15fdcdca, 0xdc8568eabfa84f53
        .quad   0x5e9f980c839e86f5, 0xe8aa731cf0b873a8, 0x28c395b8283d98c3, 0xdc7fc2a099860d27
        .quad   0x4a84f0bf93730f2f, 0x16047f3986247373, 0x691463d5105aae58, 0xab7598c485dbbfb7
        .quad   0x534cfa5f2a6d41ff, 0x1717f28827ba315a, 0x76aaa02a23f072d6, 0x2320b4ed190053b2
        .quad   0x974d28035ab533d4, 0x1e1326f790be1339, 0xe60bb34bc9754630, 0xb1df4536d2248ac8
        .quad   0xe44243fb73cdcdce, 0x440d7bb39d86775c, 0xd7ceee9c42deb2ae, 0x1a9f1c1591d8cb71
        .quad   0x5d5d31e68c71dbde, 0xb933b7b769056b3b, 0x91e224ebe9690f7f, 0xf27c235b5df3ccd9
        .quad   0x524bb8fa74da25cb, 0x08921559a35a642d, 0x45b2effedbb37b00, 0x3cf8c1996afbc718
        .quad   0xcb896a77a35ce77c, 0x58777ec62f04b7e4, 0x42cbebee12302cb6, 0x4ca5ae6b57750e7f
        .quad   0x6427c3d74a8f6b13, 0xb660603d9fb9217d, 0xb2e418b914e7f748, 0x95992fd0f417c1dc
        .quad   0x4e58cb710b9dffbc, 0x590f66c884aa70bd, 0x769fc52380adc69b, 0xd1dc2b7af6cede40
        .quad   0xc43863726710cd25, 0xd7efb86cb2aee14d, 0x98c9b6cffa42c52e, 0x93f8752791ae5c4d
        .quad   0xe79c81c02bd916af, 0x80de9c51217de145, 0xbd4728d2c56c4897, 0x09f3862f78797b12
        .quad   0x1d22358489d9b19f, 0x3efe5601e867c1b8, 0xb016ea90fbc9f8c6, 0x5f6fd5cea56609e3
        .quad   0x09551b4d1430852e, 0x390c87d650045ea2, 0x0cb538a5c55a56ba, 0x4f9bf2f2a6df9d8d
        .quad   0x93dac98b2536cb20, 0x00d14d29cf1a6ad5, 0x59a8018a07febe47, 0xdace1133acb96c2c
        .quad   0x015712c0f675bcbf, 0x614f4bf477d326b1, 0xa252331c55df9ff5, 0x011823a877bd96dc
        .quad   0xfb9680d7fe352368, 0xf23a96f249490cdf, 0x500146b3911a6aa5, 0x2cba165d5bf1b06c
        .quad   0x2cea6a69fadc0f66, 0x50577b2f4579d172, 0x1be7cb1f21466c2b, 0xc0b64829a63d8c39
        .quad   0x77e81f33c028047d, 0x87972c33b94cd8b7, 0x2c4beda8c97bc9f4, 0x28ff7aca18f78fd1
        .quad   0x8279752dcfe1b075, 0x1e0bc5664307c5bf, 0xff019aa44bf287d8, 0x59dbee1855e96a75
        .quad   0x000c0c0f0f030907, 0x0d06050003060b03, 0x0f03080a02090506, 0x080c0f070d0f0a01
        .quad   0x0b0305050709010f, 0x0800000009040a02, 0x02030802080a0d0f, 0x030d07070f02010d
        .quad   0x06040a090e0d0908, 0x0b000d060c0d0f0b, 0x04050e0e0a0a010d, 0x0b0f070609050308
        .quad   0x060b080b01070900, 0x06000a090c0a0e0f, 0x080703020c08010b, 0x0303010f070b0b0e
        .quad   0x70e8a0d08068d068, 0x58009038f0f8a0e8, 0x38b850e01008e0c8, 0xe868c0c8a0b8c8d8
        .quad   0x7080f8188860b8b8, 0xb0982850b0b060d8, 0xc8e08878c8586078, 0xb000f810f0702000
        .quad   0xd828807858a09840, 0x68d030d86078f0e8, 0x0800600808003870, 0x88382878e0489050
        .quad   0x50684818506080e8, 0xa0f850304090d838, 0xc078082070608870, 0x68b078e84018d030
        .quad   0xe251dc1376df5975, 0x1514a80a1f149072, 0x74d31f0871d01407, 0xc62f97b8d956bd25
        .quad   0xb6bdc376d52fae6d, 0x52b929b3a19c3b35, 0xc4386e8f085c81a7, 0x3dd0bb7de16c2acb
        .quad   0x9b252ba7db3b4407, 0x0882a0c22f853aea, 0x5485943cd3ca2dfc, 0xd04a45758f5ebe38
        .quad   0x7e13df1254c49f45, 0xb0f0513d1ad7e195, 0xd1d8ae66c3d5e1ae, 0xaa378296d173766c
        .quad   0x506d56a23fad2106, 0xbaaa7e22a7259aea, 0xe01a2e1172b2b7af, 0x08f1a917efae34f3
        .quad   0xc11ae216b0ce4e93, 0xeb972ef4288874cf, 0xd237449f6e2031d3, 0x0f604ca702714721
        .quad   0x544264551c699bbb, 0x12daf45919648a95, 0x82f6a5cf8ce700f6, 0x953d84524b35512c
        .quad   0xa9c395d04a4dfc7c, 0x519ee35fb272a73a, 0x92937b8cd7e18609, 0x1494c29503a66626
        .quad   0xb2bbbd568f0f0dfb, 0xe9a6d357b94b712a, 0x7df851684b3394e0, 0x1a21f895f53db9bb
        .quad   0x72ae47ed592946b0, 0x5518d6b1786d08cb, 0x6d935820453a69a4, 0xce7b2c4d3be02d40
        .quad   0x29f5bb111df36c56, 0xf5781648305fe9be, 0x4a42fee30e1fabd2, 0x4f4935de9b4faa91
        .quad   0x25d4e68cbada0a0f, 0x918a84112f080e9b, 0xf663f3d15f3e176c, 0x07211dbbce83c47c
        .quad   0xa20b4c9701a1fec7, 0x6777358b8e6d3f1d, 0x1c4bcc8f47021f65, 0xef53d46332c7b079
        .quad   0xebfb91779e8e6eb2, 0x2f144eacc3e538b6, 0x614aa9aafdef66ec, 0xb13d8c9722f72e38
        .quad   0xa4293134f671fc3d, 0x9adc0374c6c2a469, 0x31b29db0bdacb2b8, 0x79b2ddbae6cf12f4
        .quad   0x054b5268aea602eb, 0xd53583f71098ca5e, 0xcbf173a75e2af74b, 0x163b0b7eacb639ca
        .quad   0x122f2005238b0b57, 0x7f4ad46aacb27b8b, 0x65899c452d1a88a6, 0x9556b129c840031e
        .quad   0x2adb7b289fc555e8, 0xbbb6e53d3d2be529, 0xddf44c12ab9ec78f, 0x08c7c272c498dfe7
        .quad   0x1955ea7a2a17013f, 0x62d65d9d240567d1, 0x209f7dc243843b39, 0x9f56db50c40ab0d3
        .quad   0xd1cbaf28cb99f4df, 0xc80df2a7af3e0145, 0x93ea15f43632cda3, 0xd0cc0a50519dbeaa
        .quad   0xf0fbada35517a801, 0xfb14cdc12c67b0dc, 0xdc2e889c8f0d6c29, 0xc88e3e371d040261
        .quad   0xed2719bd47a1b4b5, 0x4261e69b81200ef8, 0xb65bf50240a138a9, 0xd216f6c8052e6f8b
        .quad   0xa3c454f6a136f563, 0x767087db34a57628, 0x3c738be828d323e7, 0xe3ca706b9f0eafc7
        .quad   0xcf71f91f8138c6a9, 0x39ace4dac9436d67, 0xc91418d294c74ac8, 0x7db6407d292757b6
        .quad   0x1c07100708130914, 0x1117071510191204, 0x1613071b05111409, 0x1a00140e030e110d
        .quad   0x1d011a1d06031e00, 0x04121b051501100f, 0x11091e0219110d1b, 0x150713091d17121a
        .quad   0x06151b0411021b16, 0x1116001800150b12, 0x12051204151e110f, 0x0900000611010112
        .quad   0x190d0d03140a0406, 0x1e1505060a1f180d, 0x1102070608001704, 0x0001130c1100131d
        .quad   0x88f8383838f09018, 0x98684078600850b8, 0x4828903870682850, 0x58c0a8b808f850f8
        .quad   0xc0e03058785020c0, 0xc03018a840309018, 0xe850a0186008a8b0, 0x30e0d8a0e8b86028
        .quad   0xa090880820b800d0, 0x9080f01818e81030, 0xc808704010000840, 0xc0409088f890f870
        .quad   0x3880d0e03070d0b8, 0x107058d868a8b8b8, 0xd0589800d8e00860, 0xe8a8c0a040c018b0
        .quad   0x3237bdce7ab5b653, 0xce165b499ec6577d, 0x5f798a0ebeaab166, 0x09138ad8c4ca6e1d
        .quad   0xd616ff5d16f45a2a, 0x385cb0051bafccce, 0xb2b54cfd59ba55ab, 0x2ab29c6ed1dd9e00
        .quad   0xed5ccff0037c39bc, 0xe46cc27447b6a2ee, 0x5e0b44be47a0e9e0, 0xf5cf4d7a8dacd17e
        .quad   0x717906a1e406c3b2, 0x85156a37e7027614, 0x1303b9797ba380a6, 0xfa46691c8a18e013
        .quad   0xe81dba036b002eeb, 0xd5c9d8766f9aa945, 0x6d67ebfc5c43d2fc, 0x2ddfe81b0c71297a
        .quad   0x912d82d11ecf7d05, 0x591c09a1ddde40d7, 0x6ebc5740ce0f405a, 0xc3439e1418bf02b5
        .quad   0x0352d77067e6e383, 0x846fe4effebf951e, 0x5b832b7351093989, 0x486dfd6d1685b1fd
        .quad   0x3cb89361c6743ffe, 0x91d32c2ccb883c02, 0xce16488271b2e3e9, 0x8faccef030040454
        .quad   0x12f200a1ee51eaf6, 0x0a956fc36867b670, 0x44171cfe973a8b97, 0x4c65d6b386b0760a
        .quad   0xf0ba7a5f423da50f, 0xeeb0cc12ccb50ca6, 0x2bce016b69a4546f, 0x05416377ae055c8f
        .quad   0xcc3d57780764e222, 0xa9528e9abec76143, 0xa84a5575bca36c1a, 0x93e3030f99cfd551
        .quad   0x2114374eadbe14c2, 0x7dce129b6c8c065f, 0x5682f6bbf4242251, 0xea9b8d1de060aab0
        .quad   0x4ad8cc27c0cf13d2, 0xdbba5fdebc729ad3, 0x0e28d2e9030556d2, 0x32e31fcd989a4523
        .quad   0xfcf4ce80a36f844a, 0xced0280e6b05bce3, 0xdf91a87082f1fb1f, 0x27db3e97598f83f0
        .quad   0xc6ed831288fdeefa, 0xf22d63a5f6c0d555, 0x62cac0953287d0d7, 0xb4bdc1b81c822394
        .quad   0xc91499c40c74a174, 0x08f068e1ff23da4d, 0x1c4a77d291e25c25, 0xf10396655bd9e1da
        .quad   0x3c91d822308bdf54, 0x5f443d91a7ca9039, 0x12c4d6a87a3af4ba, 0x58121bc2ea60c2d4
        .quad   0x2540300723588a50, 0xd2f5397acb8c2982, 0xfe141778625bec7b, 0x096e6cb4b53325a3
        .quad   0xd45658c24e4305a4, 0x756b24db21c2efa4, 0xfc248ecb6217fa42, 0x245f39b01b46b507
        .quad   0x44c15c71e0115378, 0xeb3c676d5868bad7, 0xd16010c590d7594d, 0x70624ddfc5b6dc0f
        .quad   0xd8beffc4ea8909a7, 0x62dbddd06720ecdf, 0xd4373f479b242118, 0x6ed218395d473f19
        .quad   0x97eb12922a2fc685, 0x13e7b1cc52dd48c5, 0x7a1dc16fd849c6df, 0xa8db1bb63202b782
        .quad   0xcef2edc322325359, 0xa79e9ba01570da5b, 0x6ab79564b25f3c02, 0xcf950ae1b3cb8a54
        .quad   0x0891375299a374d3, 0xc4dc8768384e5ff1, 0x5623f199c4cb24c8, 0x44162ca85c3aa7ec
        .quad   0x1b1e1a1110120b18, 0x060e0c15090a0113, 0x090b161014091f00, 0x0c010e0407080915
        .quad   0x150e190818171f17, 0x1306170d1b08080a, 0x1c0f1d1b14090205, 0x1812071b0a0b1313
        .quad   0x1f0d0d080a070b0e, 0x0f1b0e10161c1807, 0x0c1600011f101d12, 0x101b0c1a0a131b1c
        .quad   0x0401180e0f020304, 0x061f0d07021c140b, 0x0f0210151a080f03, 0x1604190a111b101a
        .quad   0xc0006068f8f02050, 0x9020a83860b86028, 0xa0c81040c868f848, 0x409098e8a080d870
        .quad   0x3810187080b83010, 0x483810d84058b8e0, 0x60c02028d8b08048, 0x80d8e82848481030
        .quad   0xa010b0486060f898, 0xd0805008e0f80828, 0xf8f030d060e0f058, 0x9070c8b800d878b0
        .quad   0x48f018a830280858, 0x48b09028a8e018b0, 0x9008b01018f838c8, 0xb0b0a890384818c0
        .quad   0x7d7b1fa9a049ee08, 0x7ce8ff31e7818e53, 0xb1a574f32669b2a3, 0x75b36199a49ee78a
        .quad   0xb144a813f288204f, 0x4dd842a04f6807c9, 0x01fd4384edcfa86a, 0x90277e77bb89785c
        .quad   0xb3f2f2f3815f0c34, 0xc1a5527def4841c7, 0x56283eba26892b38, 0xa23f409b09314f6a
        .quad   0xe32c40958efe4695, 0x58dc9dd56f341b37, 0x6eb391d4e04851b5, 0x11fdecc613461b9c
        .quad   0x756f61883c76a58d, 0x7be6c2a6721b49b2, 0x7f35447b6ee0f17c, 0xc097d335f72ef75a
        .quad   0x7a99b75a69188744, 0xa10083a17edc5b07, 0xcfa78c1bc7945e02, 0xb5964c7cc0b5fd69
        .quad   0xeaa13893ced8c122, 0x45bf344fccf89188, 0x3718c07a1051f95f, 0x49a3cdd57a71c76d
        .quad   0x9367443828230c28, 0x6df56cfc3df57533, 0x4d9d6dfcaca2c5fb, 0x4381e165f2ebb88c
        .quad   0xe5e9a620a034bc10, 0xab5fa4851dd61c82, 0x180d331992207cab, 0xdf025fb1f6e0c1a5
        .quad   0x3da529686c3cb6bb, 0x43b2e7d0507c7956, 0x8dc37cabe926b9d1, 0xfe1982f266496185
        .quad   0xdf31d75a819d3e53, 0xa51661cf05ba7f8e, 0xf82910385f7ec99b, 0x23dacbe370e356b8
        .quad   0x74ec9b2dba6aca7f, 0xcd15928bf3b92ddb, 0x679d768ad967e561, 0x99b3c5de4ec6d5c1
        .quad   0x6368ebaadcaca4cc, 0x4395612648cf98e2, 0x3430973ff4323fb1, 0xe7150820a5798202
        .quad   0xc976c64955c776c8, 0x6b279af081708763, 0x33e843144d8f1ec8, 0x6c79a969061d915d
        .quad   0x444b61478595240f, 0xbdc2420cd8c273b2, 0x7be3288f0928ad0f, 0xb530facb28b482fe
        .quad   0xffceacd9feabadad, 0x56904eb2ce2f5726, 0x419f5e7199137003, 0x0c969f80d09f5df8
        .quad   0xed63df92f6596790, 0xec3717c6c56780de, 0x2a05681afdc4a672, 0x373a344b04813729
        .quad   0xb954af78f25fedce, 0x9d7ff58a54728862, 0x727cba2513c7c3c0, 0x0e29c89e11fbcf7b
        .quad   0xd89556135490ceb4, 0xee19055c5df01b7b, 0x9407f9b12bac454c, 0x5bbea8a4dcd677fe
        .quad   0xf79bd2a690964f22, 0xf2b6c7ac2063f1e6, 0x5544bd04057a8b01, 0xb9d7d8395ae8bc9e
        .quad   0x75a3ab4469d87ae2, 0x9d3957d84254f02f, 0xde205eeffbeca743, 0x10b832397f8ee3ab
        .quad   0x0f4042c3c73bef6a, 0xae5bab8a73e8ef77, 0x316a9122b6f1b96e, 0xccea6229de2bf51c
        .quad   0xa26caf621537012d, 0xdab390723ccd37e0, 0x450abcd422469333, 0x99201af0c65d64d2
        .quad   0xb4332f5e95442170, 0xc7a72b12c52b3b44, 0xbca1413eb3fffa83, 0x19b0b1763fe7693c
        .quad   0x10030f1311090b1a, 0x091b070d0b0c0903, 0x0d09000209080105, 0x040b0d10130e111c
        .quad   0x120d1007130d1303, 0x171c050206071818, 0x00090c0f06161607, 0x18031605091a0309
        .quad   0x071403050616180d, 0x14081c1a091c0109, 0x080114161c0e0c0b, 0x02070f1013101504
        .quad   0x14041a13191c1f04, 0x011e1700141f0f06, 0x07131b190e040111, 0x19010e0e0c1c0d13
        .quad   0x50a80858a020d038, 0x8860209830e89838, 0xf028e0c88090f008, 0x305098f0d8f8f8c8
        .quad   0x58208008d0a0e898, 0x4888f0e8a0b0d060, 0xd848d82068183830, 0x8050b81008c05800
        .quad   0x7070d04838a86868, 0xd83810d8d88018b0, 0xb8d0f0a0e8f8f8c0, 0x78f80060b04880c0
        .quad   0xc820f82858480818, 0x986020b0b8b0c058, 0xc0d0f090b02830b8, 0xd010289828a06800
        .quad   0x95cb4d5dd2746d87, 0xc9b0009a807b3c1f, 0x75ff03c0636fc0e4, 0x6f853f1407e7d654
        .quad   0xd1798d03a2c0d821, 0xdba389dd57d8d731, 0x51400f510241fe6a, 0x7fd5ffe30718f34f
        .quad   0xce68f64cbee5d510, 0xcd82133717ea85e6, 0xf57e047d269b6221, 0xe68a27ac26807154
        .quad   0x33ee952475adb9d0, 0xb289bd88bc6e0dfe, 0x2090feca183d51b9, 0xa18b95eca736fb51
        .quad   0xb1f3ead9bcc59172, 0xbaabac8e35ad7cd0, 0x0181c8382002505d, 0xd9f36c0cd0bbcf5a
        .quad   0x05a1a8b3f7f92f62, 0x70842f1dfbfde250, 0x4d6df5100bd581d4, 0x8021bc5c8a2adff1
        .quad   0x2c690562ef65ef58, 0x81911148f797cff7, 0x2e0541c462306910, 0xe5172796e9e6b7a9
        .quad   0xfd0a9e04680135ab, 0x2d7cc7b5446cd9df, 0x2d1e3ed49e2bfc98, 0x19bad365a8022427
        .quad   0x13a88f3de013c1e0, 0x0f798f949d75c950, 0x8f6de3e0391eff12, 0xc61521630c7a343f
        .quad   0x4c9c1e78c6d7e6c2, 0xca8747e0777a119b, 0x09c1844e14ec1fdf, 0x8c36ac473a299cbc
        .quad   0x72cf9bd93129e6cd, 0xc95fc15a538aed08, 0xe25effe5e755d25f, 0x60352a34adab5717
        .quad   0xf9acde012e63741f, 0x4c35165d168344bf, 0xfa99623dad70e50a, 0x9107b79778fda539
        .quad   0xe40b7ce3393b4422, 0x55e7f05bb246068e, 0xa62807f3a2922b63, 0xc01333f8a037ef2e
        .quad   0xe88ff1ee3ec96ee8, 0x6b5948371502d8e0, 0x3d5d1403be56a62a, 0x1cc5fb228643c230
        .quad   0xf32f6ced7b17ecc9, 0x7d93e10302b57866, 0x240a7249508f18e0, 0xcc1ca02630244c66
        .quad   0xdce737e105fadea8, 0x0fef5a025b66de20, 0x56c5769f208771fc, 0xc99e84ffda1a079a
        .quad   0xa4a6cb44588248dc, 0xba5f1be7b68140ee, 0x0072f59648d9e222, 0x8821549c4fa3d638
        .quad   0x9a28ac03ae9a5100, 0x9adad67a6596292b, 0x1b01530e7adf291c, 0x93cd7b0cd9cc51af
        .quad   0x09fe28aa11c4efc4, 0xa73486419adb5a93, 0x0148db7215dcec32, 0x4b2acfe773607232
        .quad   0xf4d2eed95fccc554, 0xac616867ae451087, 0x131af3ad05419345, 0x4b4805d157aa4eb3
        .quad   0x9a50f0f4982dce96, 0x7285948d525e460f, 0xeca3317a070ea2f4, 0x782d6617e9bc14d0
        .quad   0xd6fd1ae3142445d6, 0x4cf94dd37f03b32e, 0xf13d7db229209ce7, 0x10e7939e0701b1d0
        .quad   0x802290e9a33a4e27, 0xe47b3eed643e77bd, 0xc20f14b256d73a45, 0x7100c4692f54c7fd
        .quad   0x9b08c5d8c21f9f0f, 0xc01458b1792175bf, 0x894bbc0a5acf0f43, 0xed672726938c3083
        .quad   0x15070b0b1d1b160f, 0x151f1f1f02170b09, 0x10081b12060c1316, 0x1d13180e0a16190c
        .quad   0x05160e0712040019, 0x1607091015000f05, 0x1e13051f130b1a1e, 0x100b051e0f000e0f
        .quad   0x050a0e1213070901, 0x05100803170a0407, 0x1f0e1604111f1004, 0x1f1b090b09170409
        .quad   0x091d03041612141b, 0x0d04110b0a1c0715, 0x00001d1d03110012, 0x1b14190700170c02
        .quad   0x7868d8b07808b0e8, 0x9800a0f818a038f0, 0x7090e830b86058d0, 0x6868f02810f0d8b0
        .quad   0x3000f8b858c82848, 0x2830e83058906840, 0x6070f840a8903070, 0x6080005010681878
        .quad   0x0038285830184078, 0x88283898d878a068, 0xe8c0c0c8f070b000, 0x6048a03088584030
        .quad   0xc808e818f048a840, 0x1848f8305098c000, 0x8028f8b0b050a848, 0x20c0d87818e060b0
        .quad   0xd281ff5446555a3a, 0xbd62a7fce1060a08, 0x0932bb396f6a7e0e, 0x6ce260139af70d03
        .quad   0x6ca2fa5eb89fa0c3, 0xc66a92bff0348ab8, 0x4e73023ec34a1a27, 0xbc815ae6f01fbaaa
        .quad   0xc9d2b1bf6c0be3a0, 0x903dddff34d5759f, 0x6538fd5cb007e135, 0xd1bbc74e748722f4
        .quad   0xb5d360e694ba91be, 0x6172030638605eee, 0x89a3cff2f0dacea1, 0x847aea2938e1067e
        .quad   0xf4b1eb265bf3b621, 0xc5b4afce819e203b, 0x61e383ab5a034bfe, 0x57c14090d393784d
        .quad   0x3c6513481288fc93, 0xa98944ca7e5c4458, 0xa41dc0de44162275, 0x80e34b16a5ec6fa7
        .quad   0x6cd35164069915fe, 0xda685f69d05b53a6, 0x61240a58e59f4558, 0x088f5cf9737d2dc0
        .quad   0xb919a436431c244b, 0x841fa1bbe13d2c7d, 0x742997ab1597d125, 0xef8959320ef60102
        .quad   0x1c2ef9ce1c47660d, 0x19f31ad87bd31756, 0xe9b72463803a16d9, 0x4176b169a71e492c
        .quad   0xad123ba9492d94b6, 0x7679e40f24ca1ae3, 0x55d509d9caa77032, 0xf0920894a827e00b
        .quad   0xd4cfe263ad8b2eee, 0xe500a4fb1d74dc96, 0xe1e41f10e4b80860, 0x2a53cf2858287cba
        .quad   0xa3bee986d0760001, 0x5d77cfbf46c099e3, 0xeab929179ece4cfa, 0x88b244b8da335df0
        .quad   0xa254e0615b6acff7, 0x4b5f3d15f9194b1d, 0x3ec16c6e9c641d45, 0x01d697fce373a7c5
        .quad   0x45ec8c3264f5ef93, 0xae9e6acce28237b6, 0xb303dedd33d003db, 0xf385b7c4dfb63f28
        .quad   0xc750788024e75892, 0x171573d14241df9c, 0x3fb8b2bf3bbf76dd, 0xff0001795c8ee2f9
        .quad   0x93bb339bd322a9da, 0xb65228fae7c75d35, 0x5e66e962a0c5b212, 0x2031df8046221305
        .quad   0xc19f391638db4c11, 0x1f763bbdd0b2a38f, 0x6daddb7cd5776a5f, 0xe27ec0ef4bb3367e
        .quad   0x34dc539314760040, 0x76061f2fc2dae894, 0x6e867eb722c5348f, 0x9bb1b3623b989726
        .quad   0x2a33c043723a00ff, 0x0f210c1a0fe317ce, 0xcfee4781f43d778c, 0xdcb7b1a56251ffdf
        .quad   0xc0ee3cfe727674eb, 0x400d0dabf4c4e2dd, 0x5277d7b4b73178d0, 0xe6812b18cddfc62f
        .quad   0x01b9315cfb5789b2, 0xdf36e7c704e3245f, 0x13230f52c959b664, 0xe08983cf86aade3f
        .quad   0xaa79e3c6e0d70e76, 0x20f7cb0b50f47112, 0xbe9115c3a4e3c158, 0xb3f74a14632689ed
        .quad   0xf4ef386b14858312, 0x402583636b121a99, 0x75599c8fd3625446, 0x3c06d87480d4fdec
        .quad   0x2dcc9f93cdffe501, 0x80d44417dc86cb9b, 0x2c11b92af990d4a8, 0xedacb486fec4f41b
        .quad   0x13130f0c1b1e1113, 0x190d0511161a1c08, 0x18181918151f080d, 0x05080506111f0f0c
        .quad   0x1d1b0b120d0f0b1e, 0x06021c1706081010, 0x180302131d170812, 0x0416061b011e1b1e
        .quad   0x1017070f05031604, 0x061b1000030a0d13, 0x120e0018120e060a, 0x0d141a13030a1c0d
        .quad   0x081501020f051207, 0x06011b17031f0201, 0x0a1615071c0f0501, 0x02110b091605170f
        .quad   0xe810e88078583890, 0x182800f040900848, 0x5848d8a0d87850a0, 0x604890982030d0c8
        .quad   0xa098b0f0202870b0, 0x70c8485058e838f8, 0x2000d0c0e0005028, 0x7828c85898984840
        .quad   0x60b0787008002078, 0x78e0406820385050, 0x18b078b840804880, 0x400098b8c038a838
        .quad   0xb880708838684870, 0xc8502838c8487060, 0x08a8e0e0b0c8b810, 0xe8b8001800b8d070
        .quad   0x25d13aef89c37e6c, 0xcc0552f3878277a0, 0x174c618bb6623a76, 0xd62fe56a53e0b4e9
        .quad   0xec8b84608c4340ac, 0x19c0bee3ceaf7701, 0x103da20833713dfe, 0xe40c2f5eca8a2f6d
        .quad   0xd9931510ff666250, 0x0eec75832891e2a1, 0x58948926ac0440b6, 0x69a97be5e60be41c
        .quad   0x8ca76f4664944ed8, 0x2fbaf9477f990894, 0x2f118cdd25afc772, 0xc2136bbd9bf88375
        .quad   0x50081167f36da0fc, 0x71255658de0af3b7, 0x241dc1a9fd609cb7, 0x579a7fb5278d06cd
        .quad   0xb69611382e7d3838, 0x4d3d5b3c566047e8, 0x798484ddd740fe2b, 0x5e6e7a15c5bea9c1
        .quad   0x9625240ad9afd288, 0x0ec031b2b80a6e7f, 0x0b43515c6c3b3d39, 0x6f169aba6a266324
        .quad   0x63b055310eeb71ac, 0xf1b739cea26409e2, 0x75ceaf642ef7006e, 0xed1e1e7c4925328f
        .quad   0x38ea882f67bbfd16, 0x2a1e6a1f412f8336, 0x9b25132dad3b5f44, 0xbb98b73cd6c6fbc5
        .quad   0x424a03f3a03fcda3, 0x8f7d866042146010, 0x63b3455c87b827e8, 0x4facd94ad11f6c88
        .quad   0x106a8a3b278763e7, 0xf4c33e0f984ab515, 0xcf616ee8bca98838, 0x99fdc6588fd28564
        .quad   0x5c4b0403ac7873f6, 0x82c3d94dfe3d07c8, 0x7d2f3ddc01b7344e, 0x31e277ae86235513
        .quad   0x28627e72b991a96c, 0xec8a44b90a4d120c, 0xc833e94c529ea594, 0xe94419381fedea17
        .quad   0xbfc95737601b0c00, 0x32d928d62ac47bee, 0xa59dc5bc51090410, 0xb460151d65d43cb8
        .quad   0x5830cf5727279fb4, 0x7128a2f1e3568ede, 0xa8d82eebf1a1ee27, 0xaa0b6d75fb438ab2
        .quad   0x6da38ba599e488fe, 0x1490a5ec35052c4f, 0xd16a7c86399cf1a1, 0xa958f3535c4eb271
        .quad   0x1a9e3113c8678928, 0x6fb09c4dd963cb69, 0x79e7045e6d630b3c, 0x821657a66d16c5ff
        .quad   0xe8d7dd4ad7218e4d, 0x0d1314e27a886a90, 0x21318e94ae9e44de, 0xcabd70e167fdf82d
        .quad   0x11b146975214ff3a, 0x4a47f6a1f31e9773, 0x7d5ae8c332616955, 0x64bb2e1ae9508587
        .quad   0x79e4c8c75d43ccda, 0x93acaf2ff020dded, 0xf67137eb9e46034a, 0x29952b0657a37d86
        .quad   0xa4d56144b106c990, 0xbe046e0763aba187, 0x29e6d80d3f1b7da0, 0xc68d22fd25e00b0a
        .quad   0x5d0301cab892f2dc, 0x58dd1277a9e4cd50, 0x2d64c3420a88b00a, 0x7d3b2cff18a29c0a
        .quad   0x31c4e4d2ed277dd1, 0x09668d9957342f0c, 0x97ca570bb6ae8a9a, 0x2bb97b81693328c3
        .quad   0xb7a454b8b79de611, 0x0b984ba9b2db2feb, 0x5a3cb10e2b0edd5a, 0xba33dfb8e19e7e8c
        .quad   0x000e150519031110, 0x0d1b10060d05141c, 0x0910130801130f0f, 0x121b0f0c1e0c0701
        .quad   0x171a1c0b0713101b, 0x19161c020b040714, 0x1809150e021e1910, 0x140f070a00141116
        .quad   0x0f17031f0703040e, 0x0218050e0f110312, 0x091c180f040b191f, 0x1b10160c1912090a
        .quad   0x130c120f1205151a, 0x10111b060211170a, 0x0206041e041c081f, 0x031808020a1f0803
        .quad   0xa828b0188878a020, 0x10b0686088e8a028, 0x60109850a8b8b888, 0x10a0a800c0b000f0
        .quad   0xf8889820b8b0f038, 0x88c0a8306020e010, 0xc0d84848d8d08858, 0xf868b0f8701070e8
        .quad   0x40e85048d0508078, 0xa830c0f0403838c8, 0x00208078784848c8, 0x601048a0487870e8
        .quad   0xf890b87808d8b0b8, 0x20885890f8b088f0, 0x404000e00018f820, 0x80e030f858b87828
        .quad   0x30ac0d93fa863b9c, 0xf3bf77ccf46bec36, 0x627cb7717b44e331, 0x95fbc9df78426430
        .quad   0x65ecfbebe9fde0de, 0x50bb37235bdd9053, 0x77adb8f99fa25922, 0x19b9536e68ea42a1
        .quad   0x9cb5693eeb10c72e, 0xfde625151691538c, 0x8f1670fe5a93ed67, 0xbbe6e0fab32aa7e3
        .quad   0x2a537f6b67e1a926, 0xf333dfb3fa65815e, 0xc78c0a2b73f7da3a, 0x48f53eb6a4154d39
        .quad   0x8035da566880ba61, 0x6900d3533b1eef1a, 0x5d7ac13d72f2409e, 0x7cfb442596b46d83
        .quad   0x6029a3b23ff6a202, 0xd56889dc6c3fa2db, 0xa08271eae76f9500, 0xebfd749352a724d8
        .quad   0x851910eec0045e48, 0x34fbc30d16dc2628, 0xa132a7aa9be1489e, 0x6ce8ccd6d6ad963a
        .quad   0x44617614b303cfbc, 0x355c5556412d4bfe, 0x477d36c0a7ba6a40, 0xe94ebd65d31af8c4
        .quad   0x7f34bbff85cd2403, 0x7ebce649dcfbcd55, 0x5f838ccf6e2a953f, 0xaac265df52802064
        .quad   0x9afa28cd45b49931, 0xb9f8a8bd72c48ebf, 0x5941d70119c4fe10, 0xd622eeb5715e8d36
        .quad   0x20a5fe446306b088, 0xb1fc26d3e83ef8ba, 0x567255196e28135a, 0x339a8a8a5e2ddb5c
        .quad   0xe33694c5d8cfc140, 0x99957de8391652ff, 0x439d6263f64ba6be, 0x5a66abd60c9d0112
        .quad   0xb8376cf5d57f0392, 0x6e866a5d7981f704, 0x6958d45e5bc5cd04, 0xd96b882d47c927d0
        .quad   0xcb224af6ad0fa468, 0x5b3ded830729722e, 0x5050dd964a630cc0, 0x0a181ae679dbedad
        .quad   0x2b1d51df32796651, 0x5a81450eab7667df, 0x3258bc4deb71382d, 0x2cac7e106a0f4d61
        .quad   0x280577e7d8eecb64, 0x25a1ab8c894a4a3d, 0x201ae59b3d5af66b, 0xa3e6c237de897e6d
        .quad   0x7c8372f7fcb8af0c, 0x322d373708cd0cbc, 0xd46ccccf9b516a6e, 0xad031136dc717cf4
        .quad   0xd2e0137ac994b3a0, 0xae02cbac116e0769, 0xfb888d63b1ebcb03, 0x922ca662dbf84b14
        .quad   0xd3aec4bbe2ecdcff, 0x4a262d412593e1db, 0xa273c7e64a541ed0, 0xc175798a121f4283
        .quad   0xf1fc6d1c9d33bfd2, 0xc1015d4903aad3d9, 0xbdff59a2773e5fdc, 0xde0593c3bfc98dd4
        .quad   0xfcd1712c69ca895a, 0x1ebf329a7c0eb850, 0xced0f60c85821e53, 0x1fbc3f40ed1b9b4d
        .quad   0xf6b0c61c7098e3ef, 0xd7126f19256fdffb, 0x5cd1dfea591a10c7, 0xd778d22989dc9a40
        .quad   0x68620314baeefe8f, 0x36f15d5c2868f557, 0xe89c064fb25a2492, 0x7850e1faa91ae824
        .quad   0x6d41bc83b8f657ed, 0x736d4ba666b7dc58, 0x60232ee57ca8c585, 0x25cceb1d1129cdae
        .quad   0x17131a0502090d00, 0x0c100e160b101512, 0x1a02000a08180412, 0x0206061a0418050e
        .quad   0x12101e1b03170703, 0x0715180d1f0a1416, 0x02160b011c070216, 0x1b0d0f1508191803
        .quad   0x1315080b141d0110, 0x011b1c1e1107070e, 0x030f070f11161e12, 0x1c1c161c1800121d
        .quad   0x15050f0e1e031a03, 0x080915051c070b18, 0x10011d081a061911, 0x0c0a1c0a0b05150c
        .quad   0x5890f0b8e0a05068, 0xe000a808b0589888, 0x60580850e08808d8, 0xa000a07008006060
        .quad   0xb040e8a0108038b0, 0xd070103098d870d8, 0xc00078e8606080a0, 0x687818405080f060
        .quad   0x7870e8c87818e8a0, 0xf830b8981060d0d0, 0x68a060b8c07038a0, 0xb82870e030c8c0e8
        .quad   0xc06018a898884018, 0xf06058c0904080e8, 0x209048b870706838, 0xc868f808a0f0f890
        .quad   0x4115641f61e5c5a1, 0x3c770083fccb2a4d, 0xf7a10852a3fb1f76, 0x12103ae69546848a
        .quad   0xab756fca6a28e818, 0xd4dfc550e6378f70, 0xa217c9bf7bb221f8, 0x7ea5b79d7583fe07
        .quad   0xc147b58529ee4c2a, 0xdd463df9a1fecb81, 0xbcca8d192acc6f77, 0x981ba50258e00cb0
        .quad   0xcbf6caca8ff04d38, 0xf80f17d0c556cde8, 0x9bfee9e1f2a2fa8d, 0x801253ceff1d8db8
        .quad   0x6f380099f2e873e5, 0xe4f5b2d3b6850a21, 0x89469ea1af8e440d, 0x21b2d80155bb015e
        .quad   0x615abfda228a43be, 0x0864cb49bf1f3b57, 0x3a4714d650d37367, 0x6155b897a771df6b
        .quad   0x54707dece1404ccb, 0x4f6c5024d282249e, 0x4face1badcb1586f, 0x55433fff2827701c
        .quad   0x375f1bc7cfbc50b8, 0x8c4c89e7ad8267d3, 0xb3e1ee8e13c34c2a, 0x2563b35e1908ad03
        .quad   0x315c496cac91777d, 0xb9206bf63ada6281, 0x5375b8d3c820577a, 0x4db75fa04b9cd3ae
        .quad   0xb61e0db181b3cd33, 0xa5012e30306a40d1, 0xf19a0f7b2403ccf3, 0xe05b73b0ef738f58
        .quad   0xe2aac5f132b55a23, 0x140ced6c2800ae35, 0xe2dd971f4ae7f236, 0x112eaa8125ce874f
        .quad   0xb57c851630d97112, 0xecc4d79dda52b18e, 0xbb83358872c9e1a0, 0x511db0a9f7f83134
        .quad   0x27b8b092e7eed809, 0x3c67e48f97e1dc1b, 0x2784c3599078a676, 0xf903acc408454696
        .quad   0x22a4fb3f103725b0, 0x6405ce7ed58fe6fb, 0xd02c71b0d2aa3160, 0xea490f5f0b5a0331
        .quad   0x2d44ed91c603b0c5, 0xddbf8ac56e7ab500, 0x62b3939cb378a95c, 0xb554d4cd6b7f2500
        .quad   0x690b1f8ab8938d1c, 0xdc109b5573779e68, 0x603071ff6dcee53b, 0x6adde330fb691efc
        .quad   0x8cb53ec7915c575a, 0xfcb5aa328a9b7137, 0xf2634fe5c9b4a123, 0x96f5b459abdc459b
        .quad   0x0bea4a1e22e9d7b1, 0x7c594d18d427b6c7, 0x7fe1da47ba426d7d, 0x23a78f4bfe7e02e2
        .quad   0x9bda40cc2a62ebed, 0x3c1bb98507b7e12f, 0x3ed4cbe059d2a485, 0xebae59e465530dc1
        .quad   0x34869edfa074537a, 0xcefd43d52da89985, 0x62c5065d55be48ea, 0xf83152bf4bbc11d9
        .quad   0x3518c20bada77e2d, 0x14fccbfd55b71dc5, 0xc325b004bdded2a7, 0x24320bc58f916646
        .quad   0x1c95b821f6055835, 0xbb6178e6502aea24, 0xf25544a98f363b44, 0x6b7fdd20b476e489
        .quad   0xd580a4eba6eb1d3d, 0x63fb5280c3ab867b, 0x782a79846ce1d2ad, 0xfe044fb38f00168e
        .quad   0x7da5162e437b05f3, 0x4cac1ca855b456b8, 0x31268a9a4f7ab8ed, 0x7bc5f211a7ac44f4
        .quad   0x04030c0c030c0107, 0x0f080b050b080d09, 0x0c00030d00080406, 0x0a070a0a080e0903
        .quad   0x0107070309030c0d, 0x0d010b0502050608, 0x0003040a0f060b0d, 0x0f0f080207060c08
        .quad   0x0d0504040407070f, 0x020e080b0d000d0c, 0x060b0b0a0601090a, 0x030e070f05090f02
        .quad   0x0a0606020504000e, 0x0f0402000c040307, 0x0601080c0c020a09, 0x0301080b010a0c06
        .quad   0xf0501878a8a0c060, 0xe8701860d880c8e0, 0x1820e8a0100858f0, 0x802860a0b00080a8
        .quad   0x083008a028006090, 0x7828e85800b0c850, 0x78f0e8488048d880, 0x40d000c8f0787070
        .quad   0x1880d0707828c830, 0x20c82800c0385018, 0x58b078a8e8900808, 0x7020506878386070
        .quad   0x68b85838c8f0d880, 0xb0e09840c0c8e8c8, 0xa058c86098306860, 0x98308820c8985068
        .quad   0xbf0dcb87b2afb86e, 0x949698ce0cce363a, 0x7e0b80ed952b0498, 0x891ba45b0e6df96d
        .quad   0x1d619698ea26d7f4, 0x8c3c06fa0c03f5e3, 0xa63fae7b4fd9379d, 0x699de0fc5340c53c
        .quad   0x334d434c009d232d, 0x75421dbf02e06619, 0x9131986bbfc114c1, 0x8f35de92440e0e7b
        .quad   0xac951e35158e650a, 0x5716ad70fb347914, 0xdc75b51a8ef0ab64, 0x4fddc1e0c0534cd5
        .quad   0xa80d6a5f4e2ec2ac, 0x0dce11e9f0d0a63c, 0x7293c5fee03ac1f8, 0xb3820496bbd12f77
        .quad   0x524889f1a3b278fa, 0x360efc36189fe5a8, 0x724415af2a81ae81, 0xb5e160d381fd1161
        .quad   0x1753c3678cd4983d, 0x52daaa840a3238d9, 0xe8582ec71e5f1f33, 0xb8a0596efc46c8e8
        .quad   0x2ef7e04a6934b2f3, 0xb1542c69d133d48e, 0x147d1b36b5d130ef, 0x703e25d2c5331195
        .quad   0x6c476580a1934d0d, 0x3421e8cdaf924a51, 0xa29d63e85cd9b0ed, 0x824a60148ce56f23
        .quad   0x3c93b581e9461a32, 0x4566cd98154ebcc4, 0xc586d8ca79ebc712, 0xf75681d67f6474dd
        .quad   0xdf908e4273ab3e71, 0x0949306e4fdc1262, 0xc3d9090c4b6c0fa8, 0x34bd5cea53ff3df8
        .quad   0x257a93e68776a887, 0xe72e71f42c2f2124, 0x1334046b9787b1bc, 0x456029ee6328f334
        .quad   0xdde1550d5ce51487, 0x0ae976db694b09b9, 0x5be2181c1e8d3ce0, 0xc194c245f311f5bb
        .quad   0x197f609809f30dd4, 0xd7d4a412e7b4ab3f, 0x5ee79f90c2217fc0, 0xd094d7a5356d08a9
        .quad   0xbaac5b48d2c3e99d, 0xb542e1339c4692c4, 0xbf7704fb24a0e850, 0xdd126dbfe74a8597
        .quad   0x753cecd5dd3cc747, 0x01c93ed89595562d, 0x2c720fc1bd475c06, 0xcba610229fe9cf0f
        .quad   0x49620d526e336460, 0x583f38281247ae19, 0x6db1d58690a1251b, 0xec71b2e87fcd1dc3
        .quad   0x2b6bd4cc0c2013b8, 0xd1af0b5526ac4609, 0x4e6b6df2fec24bc0, 0xc5651d00eba32308
        .quad   0xb1e587e5164ee990, 0xbbe25b664188e244, 0xf58a98583cf59f60, 0xb88fb53120296360
        .quad   0xfe7ea0cb9358c0c1, 0x13e6ccefc577fc50, 0x69a43f067c16a948, 0x69120c6632d34223
        .quad   0x290da243dbc30288, 0x1bf852c3e5e57af7, 0x6254a2cb4b40fed4, 0xf447f6079e119df2
        .quad   0xad0d9619cc7116e1, 0x594383e6c33b8a7b, 0x6387c635776fb762, 0x4563bef29d9af49b
        .quad   0xc8f59bdaf5f923d4, 0x398d521e46544f72, 0x484139a93f903f36, 0x3b265a6cd00c1574
        .quad   0x9d3bd5363472f929, 0x6e9e36bc64240e41, 0xb24492fec7b808a4, 0x450347f55a68a62f
        .quad   0x01101b1213011b15, 0x08010f05141c090a, 0x1719021b1411181e, 0x181f041c1c181e19
        .quad   0x130f1514010c0008, 0x0601061b1b1b0903, 0x080d1a191e040405, 0x060f1a030609190e
        .quad   0x080c041d070b0c02, 0x0610000a15100108, 0x09120c121d130e18, 0x1b09140809180100
        .quad   0x1f060206101c0617, 0x1c061e11150c040a, 0x021b050f0d19161d, 0x10181f140d081602
        .quad   0x8028188850286830, 0x00588010c89848b8, 0x38601848101850c0, 0x6038b898a8903060
        .quad   0xd8b0e0488098a0f8, 0xe838e8f068705028, 0xf818a060100040d8, 0xc0e01008a8f038a0
        .quad   0xd8a890a8f8407038, 0x3830e020d0102000, 0x5838184888b0d0e8, 0xe820f8b030f0d060
        .quad   0x30a018e0908070c0, 0x60b8a0f8e0f07020, 0x8868e0f0c8684838, 0x3898e8d810a0f000
        .quad   0x25d30c8c1990d8a6, 0x0e5f078b97f5324d, 0xc6e93aafb12e5add, 0xe1040988a500c15e
        .quad   0x0681c18a4f73f563, 0xed889eb46caaa9ab, 0xf2e3729eefef5168, 0x1f76147c04b013b0
        .quad   0x1964dd2fafa684ae, 0x93e9f5d07532c224, 0xe8d32b4dae8008cd, 0x1db1549c9567f869
        .quad   0xfa22f0d368f4e479, 0x9de01e61da88fefb, 0xeea0e29554ff2807, 0x7c54a6476975f1e4
        .quad   0xc0cd6bba75cd5319, 0xdf53c7e3a9904c87, 0x0c618647193ce7de, 0xcf60bf94fb03e81c
        .quad   0x77beaf01caa86793, 0x1eaea776737a9635, 0x9625ff7d011673c0, 0xe4df5a3c373c0300
        .quad   0x226cd2a1799dd563, 0x48263334f5972f13, 0x7692a1b6dad0778b, 0xc8156137c5db4a0d
        .quad   0xf76acc8cdef8c493, 0x4a9c622340e054d0, 0x6ad82066371eff3e, 0x0b19a44799b52293
        .quad   0x2d8ee4c983624526, 0x946ed84667638dfc, 0x52360683a242b1fe, 0xb245a4bbb04aed83
        .quad   0x117983b8debf6c30, 0x10c7326dd50e1f4c, 0x98b738a769344029, 0x7e875d67be4a76e6
        .quad   0x0add93e7c6cbe6b7, 0x839ba133b8218603, 0x7c0cf123ec5b638b, 0x72bf2ea865f0a702
        .quad   0x8c65581f802e964d, 0x9ce0d2a8299944be, 0xebc0e4347275fdd1, 0x49783d094e72eb39
        .quad   0xb09217d9d9a11acb, 0x9cfc3a375c57275e, 0x6d3ee788795c8586, 0x8c1ae5bc5061f316
        .quad   0x2bde3bb319e87042, 0x323d35dc4443bc73, 0x5436be08f2f362d1, 0x2547d5af21cfa267
        .quad   0x1d5498fdaa687997, 0x776827b7b8d4e1b4, 0x625dbf77ce604bdf, 0xb7a04baf72233edf
        .quad   0x30ff29a281b234fb, 0xe7ef7afc3261a3cc, 0x7485653eac861d72, 0xb7890a91f821a98b
        .quad   0x7c63da27029ed91c, 0x719f731e313b1456, 0xe8968e31b9bbe437, 0x42ab6430435e29f1
        .quad   0xd2a59ee574235709, 0x2f723621fecbdd82, 0xf7e2d3fd33fbed90, 0x2385cd67fa4ed223
        .quad   0x6b94ff26f6f10061, 0x56ee06dc0d0cb290, 0x0b76fe4879f7c25d, 0xb767738eb47dbc1c
        .quad   0xd831523e10134e86, 0xd6fc4c87957a2ad5, 0xcd4019f43cef3aeb, 0x682b434caf730086
        .quad   0x7d85835aadcb5f7d, 0x941af211068bcf0b, 0x4729815d19d32450, 0xef205065a1a4a257
        .quad   0x4d4f7dd23a9ad184, 0x2d19b62e2d707599, 0xb807da5eec3f8b35, 0xe0cad7743fd44227
        .quad   0x60fa5a8ac62d6a8a, 0xdd2642c471fd3b99, 0x934589b98e886f84, 0xc7dfc6ed7b5c2fca
        .quad   0x9748b9269c9bd97d, 0xf8f28eda04da9baf, 0x86eea33216a477bd, 0xf0ae10db8553ea7f
        .quad   0x13020e0f0d0c1706, 0x07070a051d080e0c, 0x09041e03031d150d, 0x141113050c070f19
        .quad   0x1717121d1c06040d, 0x091a031009171607, 0x0d1203150908170d, 0x0406031a02151b0f
        .quad   0x18041d1f190a160b, 0x0e0601131316020e, 0x0f150d07130b0013, 0x14131d010c040713
        .quad   0x17031a1506180904, 0x1b0e1a0e1b0d1a17, 0x15001802060e040b, 0x05161b110f1c181a
        .quad   0x1050480008c8a078, 0x980058e0884020f0, 0xf880e09038782808, 0x103038083838d898
        .quad   0x888880781840c098, 0x48f04880a8902850, 0xb8d06800482898f8, 0xc0082048b8286030
        .quad   0x106848e8e0d0f800, 0x5060982098d0b8f8, 0x38789010c078f0c8, 0x70204078f898f0f8
        .quad   0xd098186070005880, 0xa8707838c048e8f8, 0xf0c038f850c070f8, 0x908840b8c0c8b088
        .quad   0x7b612fece8d8e7e8, 0x32fbac1684114d1d, 0xe04bcb455ff07ec4, 0x97242441b471d352
        .quad   0x21540a6fc5ba2803, 0x5c57116b45595663, 0x2b8c923fb72dfbbb, 0xc40b6451c859ab2e
        .quad   0x8232c378565f0ace, 0x1ca2b60c723a19f8, 0x2e29a81d711953d1, 0x9d7ef31e234c29a0
        .quad   0xe2bb6c4c4c3954bc, 0x9a742246b9e15b18, 0x59424e984c55f008, 0x8ad35038c0306cc9
        .quad   0x0ed9db72801d5ad8, 0x9a0f073b01b47b14, 0x4f4090287e9efbdb, 0xa29b7fd48532ea87
        .quad   0xc7e83c60930c85e0, 0xa7778b289368283f, 0xf614c9d399abde47, 0x51b61010c86d8857
        .quad   0x7210dd81861efca2, 0x2b39a04a3bad579a, 0x70182a66d1945f53, 0x0445e2f3304e8279
        .quad   0xa5f4af0f9752ed99, 0x3a449f8f63c09a10, 0xe59e87b489119173, 0xd227e598fa87dfe6
        .quad   0x6f9c09e3f26dc67d, 0xd87303b41531d917, 0x778b8ab1879216f6, 0xb31d829078d11ac0
        .quad   0x734b34462b4514a4, 0xda5da2530ffd1792, 0x59ece4f36c533180, 0x45b61b1a8243cf5e
        .quad   0x1d1e2dbf9e95ec43, 0xb33b070214d3d18a, 0xe132a4e5561f98ba, 0xb8245d6b13186dd6
        .quad   0x464d01ed2bf19036, 0x39d85199be4f79d4, 0xd9c648d5fd39e5cc, 0xed475058bd2073d1
        .quad   0x2eeb04e06b6ea874, 0x0d01bf42ffcabb47, 0x06e06ec6b33342a5, 0x3857d83f74158f5b
        .quad   0xbef9f06f5a27191e, 0x2b3652e041277a25, 0xb13a7c05b0497906, 0xdaea23395e38c7ce
        .quad   0xb9b45795722e30c0, 0x956ec97dfa066bf1, 0x4a6f77d0ead6fb26, 0x111cce217df27abf
        .quad   0xf46c0cca30d8c3dd, 0xb63615cf9a313c49, 0x58ab6aba34733529, 0x4b7f5c0a10183db6
        .quad   0xe35b54705b6d4f04, 0xa8af870cf3f4e913, 0xb0307c3b45284d49, 0x2a11cb6ca92e06f8
        .quad   0xb25c046c38eaba36, 0x388fd9eef96970ef, 0xf5f1e81a028282eb, 0x401c49258c2f0397
        .quad   0x69b08309002dc133, 0x6229e0d09761022e, 0x6b4a82ed5ff15f56, 0x525df6200edc63fa
        .quad   0x2c9e3e5a040cbc48, 0x585b6eab16e3a855, 0x6103b6d356703719, 0x31d19bd0d90796e7
        .quad   0x6621d0954d6fb8ab, 0x335de08556658a83, 0x697b976a294f9abc, 0x4607f7394b5a2416
        .quad   0xd8e30410e8daa095, 0x93993cc9290e22a5, 0x344899a9fd94cbd8, 0xae9824a0313b7347
        .quad   0xf50ad8688a37bd6d, 0xebac86a79d717f82, 0xafa9d398ee076c3f, 0xaaf5a315a0c8c201
        .quad   0xeec8b1b8c6329cca, 0x5494158d69ce9962, 0x597bbc2ad37f67e3, 0x4c5270ee09196bcd
        .quad   0x1f1d050612160b09, 0x1a0c1d0a17040116, 0x181b06010107161f, 0x06120b071e100f05
        .quad   0x1706190117081c10, 0x16050d0e0d140303, 0x070013190205151c, 0x0e0a1d02031d1915
        .quad   0x0805000a081f1905, 0x18110108010c051b, 0x091b100202081a16, 0x04090a1c1e060e05
        .quad   0x05071a1e19161517, 0x121e1d1018021f13, 0x0d15020f06010615, 0x1205050901001b1f
        .quad   0x705030e040d0f010, 0xa0201888f048c038, 0x28e890c8a89830b0, 0x70f848e0f8007030
        .quad   0x20287838d8c848b0, 0xb0c0d020d0206060, 0x205068f0a8002028, 0x207888e898b058a8
        .quad   0x88e07888a0f880f8, 0xb03000c040b84078, 0xb0f8b050a860e880, 0xf8a888f8581010f8
        .quad   0xb868784800c08078, 0x481028380810b0f0, 0x4068c00850b8c078, 0xd090b0f860a05028
        .quad   0xfd3c4c433c5d70af, 0x136c4963af94c556, 0x1e62e09856ce0253, 0x72e6b069dd9f3cb1
        .quad   0x2c59e4070b777607, 0x2c01b16e01976cd5, 0x718f7d812d7cb263, 0x66e108b969b6ce51
        .quad   0x2a8977130b50c40b, 0x9f60fc870a2e27f4, 0x4ed364aab6699474, 0xae78faa1aeeba887
        .quad   0x7f8f33d72a1c8f1d, 0x1213bb0d50995a75, 0x85f1ec55f83d7cd9, 0x0af8281909eca131
        .quad   0x4ec74bcc8695e660, 0x030844fc3208c7a1, 0xe7903f17aeaca6e2, 0x124c364c572a84a1
        .quad   0xa62a7a0feaea4205, 0x70274784157425bc, 0x3d51e91bb6bb9f15, 0xdaf2135853d4b4a2
        .quad   0x6418611b0e65a53f, 0xb7d2ab816d801702, 0xc7e93daf21756a9b, 0x213bbd2bd5fe1bea
        .quad   0xf69042a0408c58ec, 0x6fe3e93e70d4f594, 0x6ade6817359f516e, 0x56e29708799e147f
        .quad   0x8db4356e7fe6ee0a, 0x340d02cd0d49cf18, 0xcd2a074ea44b3851, 0x43a3912b3edd5d47
        .quad   0x77a15a45661942bb, 0x835aee76115649be, 0xa63667e2eb0c2c93, 0x11bcbd91c78dc99a
        .quad   0xf5fd6cc572290ed9, 0xc21bd63aab024082, 0xf1fa1f3d72a879cc, 0x310a00f0422b9d2d
        .quad   0x4d6adb08992ed607, 0x9874eabe6b78f405, 0x01baa225d7a66a97, 0x7c078ff89bf9e13b
        .quad   0xfcace0c24e387921, 0x348f153274938019, 0x5d617900283f0e6f, 0xa150cc31e8b7610a
        .quad   0x751d485403ea3420, 0xf6ece49a37f1d33b, 0x794fc4d24fc59426, 0x533cce94971c9c9a
        .quad   0x913f88d57f84d522, 0x40bf02513b2765aa, 0x6a6bbfa517ab7519, 0x0dca188a55e7bcb5
        .quad   0x81f598efe7cdb1e5, 0xb23807396c331230, 0x17c361d02a17e54b, 0x4e0c1539a481b10b
        .quad   0xf713062d020de814, 0x2f26976e92f82479, 0x398afa864f7e2425, 0x92a29fd2b6903a24
        .quad   0xf6dae127c31f1832, 0x06c36eea1dd28858, 0x53bebec62af29300, 0x6dfc98700e415c74
        .quad   0x7454bf8134b2198d, 0x89f54bdef9ba30b0, 0xde45b5b51504ba8a, 0x1028f8e9c2d42c77
        .quad   0x4a9430519c7a28f4, 0x545c54709f7f728f, 0x20a84b6971e8b7d8, 0x472f681e7ad8bf9d
        .quad   0xc62a082f5878c8b8, 0x175a00d2e42d80c1, 0x351828c77734fffd, 0xa6da80c5db05863f
        .quad   0x8f2c71c9fa95e124, 0x8343b6765d00609f, 0x5e5b7a93ad36fc68, 0xc7e11ca972a682cd
        .quad   0x1c16d91248d0eefc, 0x0d2f058a5c308696, 0x52dc4254eb165b00, 0x827d2f3ee524d933
        .quad   0xd4cc0b7824882cec, 0xdcd5774559abe059, 0xba058dbcf2b66ab7, 0xe8d93afd94790144
        .quad   0x0f0c1a1201171c00, 0x0d1e19101f1c0d0c, 0x1311090f051a0e0f, 0x110a09010c0f1b09
        .quad   0x1e1b1d180e131c0f, 0x04101c0703051801, 0x1f0d0d181409080f, 0x0c0b011f10171017
        .quad   0x1c011311070e130a, 0x0714011b120c080b, 0x18181e1c120b0708, 0x1413081304001b02
        .quad   0x1a1005101b150616, 0x191f0e16150a1a1e, 0x051a16170d001010, 0x0911110d17190918
        .quad   0xd008e808709038c8, 0x385828c0b840e0f0, 0x20e068e8b0500090, 0xd870c808c05820e0
        .quad   0xe8d8a0600848f818, 0x586048e078307000, 0xc09808b02088e868, 0xa0a0b0b09058f810
        .quad   0x08309840d8c06818, 0x78e0b858c888d860, 0x1048a02088501038, 0x0868c88888a89848
        .quad   0xd808a8b0504088d0, 0xf89858984810d8a0, 0x28105898f0f88858, 0x48e0780848e080d0
        .quad   0xfa5833240956b00d, 0x68088e3c89155d18, 0x9a034c1f02f6b010, 0xb7f1dbfcf78f3c9f
        .quad   0xbad329bbc775450b, 0x6426c67adf22806e, 0xbbddaf5d5637de4c, 0xc267a4ffd8e57bd3
        .quad   0x0302e935fc2c258a, 0x408f599222572246, 0x6dec187bc01db87b, 0x9bbada7db348ffbd
        .quad   0x1b281979b4bd7728, 0x77d57bc5efdcfe84, 0x93a6efd86628346e, 0x89b732d551ea8807
        .quad   0xf520e6b1cfc4765f, 0xf0e44fe5fe18f1b1, 0xaceb244b5246250e, 0xedc4d1efc472870e
        .quad   0x7a2ff53e0d2a8bc3, 0x08e12c54602d007b, 0x19b75b82934c3978, 0x07c63f7e41abc9ee
        .quad   0x7c8731cfe3c22eae, 0xbe76524f13861bed, 0x682ff28dc8d1701a, 0xa4d60dff5fddeb62
        .quad   0x29b846112301744d, 0x74e70a35a19a3927, 0xe58503df236146de, 0xa57889499295cf74
        .quad   0xf9adc7c4792e6311, 0x4ca319d95f2f5347, 0x81a2681000c52630, 0xd67599165b4b211f
        .quad   0x5cb6aea87bf4290e, 0xdb440995b358056f, 0x256590d7d995453e, 0x3f66a42925ab5956
        .quad   0x5a5cacb8cbda8c3f, 0x359323ec845c9213, 0xf15987dfad609d01, 0x32d02006e94eb1a7
        .quad   0x03d9c7c359b4d613, 0x7fc8305ece662a06, 0x369a8a28d0238750, 0x83f5beaad60095ab
        .quad   0xccd3d711232f9fba, 0x8f73ca360c8d807f, 0xe71ff74ff67d45d9, 0x60ce5af5a14d442b
        .quad   0x7702745158ccd237, 0xb60e7b5ac1dd4379, 0x0fca66cc86da4458, 0xcc7da7d14c6c4008
        .quad   0xa731b6d056e7c7da, 0xc0eee3474d159a7b, 0xc64bb10860da7d91, 0xf90a737e3a8c3762
        .quad   0x24bdb6981c9a84ec, 0x54f2455603dc7bce, 0x061c6934b05e633c, 0x29cc36bdc34c2f62
        .quad   0xdeb93012f85c784b, 0x14642be87a124662, 0xad28ffa066b8f62c, 0xad7fa7e34917fbdf
        .quad   0x627fe54a750902f2, 0xda371fef29f84c57, 0xeaccedef01710596, 0xc46e7358b3ad9f11
        .quad   0x6ff075a4a3b639fe, 0xe64f13a8d9c62d56, 0x9c09875f3bc3756b, 0x7e0be74de64aeedf
        .quad   0x756171240d925967, 0x3e0dbbcdc75f55b0, 0xc9ca92cb052bea60, 0x44012389516f6913
        .quad   0x95f6d9ceda54f211, 0xd0e986b6d43ac038, 0xe12cab96681c7243, 0x41668787c01b5a63
        .quad   0x2daf131cc6ca7d58, 0x1bd6a4830937bfb2, 0x13dc626fab1b7d38, 0xdf26c7364c5cec9d
        .quad   0x7ff864cda096cb75, 0x3ffa64b4fc9d7cc9, 0x2be9754d72a80b7c, 0x5565a9d27ba5345c
        .quad   0x908a2b11ebc865a9, 0x9b531077780ffbca, 0x4aa66946b5619d29, 0xd0eed770e2f7f26d
        .quad   0x1110101b150d0104, 0x0e19030a1e1b1910, 0x1813090d041e0d13, 0x02031d0607010310
        .quad   0x000c19071c121702, 0x0210081c130e1e07, 0x040e0a1d0a0f0200, 0x18110208030e1000
        .quad   0x04090f010602081b, 0x1d110d0712170703, 0x0f11040f1c1b110c, 0x1e1a1f09111c021f
        .quad   0x0c1b0a19081d060d, 0x06070a011c1d1103, 0x101201170e161a03, 0x0a07051e050c0305
        .quad   0x089070c850709820, 0xe8b0e89850a80088, 0xe0e8e81090981818, 0x48b838488030d080
        .quad   0xb868907038a0e0e0, 0x909080c030486810, 0x4030102038e06060, 0x5088088088d89858
        .quad   0x18c8b8c0a838f8b8, 0x40503800c8c8e888, 0x8898a80888b0a000, 0xc818e8e8c82830b8
        .quad   0xb898584020d09830, 0x684090d808c0d018, 0x502030f010a81040, 0x18e8d8a01058d0b0
        .quad   0x46cc014c4542eb64, 0x9768c24c24eec2bd, 0x144d893b486d8ba7, 0x7e6de61f65e4c45b
        .quad   0x356890d2da48951a, 0xf58ad3647e2ec1b6, 0xce916833e0e25422, 0x00d309ace6e09d16
        .quad   0x4f85136509ba93fc, 0x83c1eb83de63d8f7, 0xa02561f98d1049a7, 0xa51bfc008b42e985
        .quad   0xab3fd9e5a42d86b2, 0xee730b1493361078, 0xd33f4c6c456dbc72, 0x1e218162ecfbb790
        .quad   0xed4f2a07bb0dc8bd, 0x931cf3b191e6353d, 0x78ab99fbb60f21fe, 0xa3ad27172ff347c2
        .quad   0x8725cc84d549077d, 0xcbf3093f9deb8fba, 0x0bee082a503f7707, 0x345acfbcd995a5d8
        .quad   0x9dd5947a26ba087a, 0xf550642427b43143, 0x1de51cb8a2922cdc, 0x3bf3acd9dfacacce
        .quad   0x842a2c198b9052b5, 0x4daabb8d33282a49, 0x8441960ef00ae25c, 0x6f27145afe528ac6
        .quad   0x79e4e79f38d4cafd, 0xcc4587230dbdbddd, 0x509581dfdaddc4dc, 0x2879a4a6bccede85
        .quad   0x33f3c8ed227ac81f, 0xfa0a945fff9862a3, 0xbd3fb50dd845e2d1, 0x7d1e319a745cf7a0
        .quad   0xa41b9214abd6e18a, 0x77dba41aa7ee3d23, 0x75426c0ed69be63a, 0xcbaa58cae6b7274d
        .quad   0x6031e42b9cf30fab, 0x041d334fa1398200, 0xee68b17b978f508f, 0x0e2f7ffc9a2199ac
        .quad   0x438c776fa7fd81b4, 0x4b4b9a498637a6ba, 0xfefabe3b75c45a1a, 0x700676ca87915b6d
        .quad   0xc0f542b4efdf70d7, 0x07b6458b3add2d2a, 0xaefa9776bfaa4f7c, 0xda470315efc0ee8a
        .quad   0xd583a0fa72fa8a2f, 0x37742d3886718138, 0x70595e02e9647acb, 0xcb52a5fca5987d1c
        .quad   0x7346048dfe33546f, 0x80decd420455a307, 0xdd5d148dc73be1f8, 0x3ef6c065c6fb90c7
        .quad   0x48701351abd32970, 0xfe234036d95874a5, 0x5a86f3a1fc2fd320, 0xac978eafaead919d
        .quad   0x835f857b4685bedd, 0xf4fc933b575aabe2, 0xc8ec8e8eff0f0a1d, 0xe120d999fdf9ab10
        .quad   0xa6734eb4ea96eb92, 0x5fdd9de07765ebb5, 0xc0a20c6cfd25e8af, 0x0161a2bc9d429b50
        .quad   0x11c0db79570db393, 0xaeaeb628d2845d97, 0x73f329404a699884, 0xe130c50afdb34e5f
        .quad   0xbcc46c0214f10d52, 0x3dba219c50afb774, 0x315dc1a3a13cf5c8, 0x9ff27fbf32093eff
        .quad   0x7834c54525d1ac65, 0x4943ddae90c05693, 0x362811e4357398e3, 0x1bbb919bde119d86
        .quad   0x38ac0cfc958f325b, 0x5a30f89a30217eec, 0x54e624f97a1095b8, 0xaf29292f9ff59df0
        .quad   0x0a9fe421ed9c67ef, 0x1d7a820e410cd3c0, 0xe2c3eab8c12d8fff, 0x86ce6f56165f19bc
        .quad   0x050709050e091f10, 0x150d100500150b0d, 0x050304060c111715, 0x161213160e031b1c
        .quad   0x08140a0b150b0818, 0x0a000b0e1f111816, 0x0507191d151c090d, 0x0711070717181011
        .quad   0x0e0a011e11170c0c, 0x17011f0514191c15, 0x0a1c051f1a141501, 0x01181e171f1e161e
        .quad   0x180f0f1310191206, 0x1f050a17130a040e, 0x030c011d1a031f01, 0x040c1602061a0311
        .quad   0x60b0f800c0f0f838, 0xd8f8200060001000, 0x38905888a00020a0, 0x086828f870785810
        .quad   0xa0b0207890e8a040, 0x3828b8a8101028a8, 0xb84068f85048a8d0, 0x50d8b83840e008b8
        .quad   0x387878b888f040a8, 0x106010f8b010b0f0, 0x70c0d020e8e87878, 0x2880b81070409090
        .quad   0x2030e090489890e8, 0x60e030b00850e8a8, 0x9058486028084078, 0xf8300840880840b8
        .quad   0xcb12a2b795292879, 0xc1950fef9645ae00, 0x80537ab1770f102d, 0xd8a92fac67207f73
        .quad   0xfcdc3ef0942d860e, 0x3794d2d9ff629df1, 0x2b1088898b3e66d8, 0x4ff6aa0661cfab5d
        .quad   0xe0accab949c3af8c, 0xe846453f0ae65b6e, 0xd26aeed8e6f180b6, 0xbc4190dadde7555c
        .quad   0x986761503d5d57c7, 0x37e81050970af389, 0x875a5a27c2f0203c, 0xc29e3f11dd479bc5
        .quad   0xdd9c581cddbce90c, 0x180af295b8fd382f, 0x4c5a42289b63d1e3, 0xb70057cb0e0da32b
        .quad   0x6bc4b00925227c2d, 0x7f45a6d51599024d, 0x13ed7b40c1edfb68, 0x44ecaa77c9618cd6
        .quad   0x5810a71d916946ea, 0x99ca240a44d7c6a0, 0x0ebe7cdfbcb7b10d, 0x9d5004a4b847cb7d
        .quad   0x22cfc7001ba83bfb, 0x0f28909d674b881c, 0x0ab1da8bac8b60fe, 0xb77ec71db7a40310
        .quad   0xd08fdbd334242323, 0x1f84a447fc54d27d, 0x2ccbc21b14178c8c, 0xd9a1c838be435f18
        .quad   0x969e8350c120b9ec, 0x45ef385ae5d1e9ec, 0x8599db40edd1fdfc, 0x4c16bc4f53a8ee58
        .quad   0xd02260cad150546e, 0x7075fa60eba69fbb, 0x142bf31ed2d323ac, 0x39471b2892c31364
        .quad   0xee166a6bf8ce8f1f, 0x51800fdf6fb4e254, 0xd3f36bf3eccf7cee, 0xeed5685014a03b01
        .quad   0x2027bb8e53601d92, 0x30a8355c5c470636, 0x48c5d093a008ac92, 0xe35cffa1f155cae0
        .quad   0x1d93e6016bcf8b0e, 0x05b140846efd2ca7, 0xaf025e1cb57eb0ee, 0xf4b3b2cba1241f52
        .quad   0x2fdc59359bde1d87, 0xbf08baff274fe664, 0xb9bb92cc150549a0, 0x0c750e3ec6444899
        .quad   0x76ed8a6142f5dabb, 0xf5aa5f9d0e85c9b0, 0x20e75b35e7111ee7, 0xa0f749dd0309e4a4
        .quad   0xa4bebf357dc56d44, 0x32d6ced10b5f98fb, 0xcad59cd044f7d3ab, 0x1cba8ecb56ab81b7
        .quad   0xebc47963522338f1, 0xbcc64e4a2ca7b9fe, 0x7f1a9a38088c99e3, 0xc2d2d71a97aeb6f3
        .quad   0xc1c1c2e7593427f3, 0xbdc334ac3f9c240c, 0x09505d4a038794ad, 0x22437bf4e7614240
        .quad   0x27bb50489f7b1778, 0x8a7c387a06ad7901, 0xc03e3dac5f4c647e, 0xb237e8a1b4c0a925
        .quad   0x9141cab0c0fc04b7, 0xfd6d92e44153c195, 0x9eee9b9a82a39351, 0x889ca956f597b4ba
        .quad   0x288ea6cc4f5bf168, 0xa12c4b1ac3f73f6c, 0x908978a34ef7cfd0, 0x9670b4705118a84c
        .quad   0x16cda009c0c02f11, 0xcc8b2763d951ff90, 0xff952fb01ef2bbba, 0x60e180f0ff2481ee
        .quad   0x5a5715570a770c7d, 0x2ba2acd943f84d6b, 0x6a95d737997bc33c, 0x9c3f7b1330e1154c
        .quad   0x1107080e181b0d0e, 0x1a0c02090d161c03, 0x111c1b1e0f15180c, 0x1e100813121b081e
        .quad   0x080c101c1c0c0e19, 0x1f051f101f081417, 0x0b100114190f1b19, 0x0d101e0a17110603
        .quad   0x141f05050f1d0e1d, 0x0900041512151d15, 0x15020c190003170a, 0x1a160f190e1f1a0c
        .quad   0x1c1c0c02081e1717, 0x1814110c1a151b0c, 0x131a080605170408, 0x0f0813061b18110f
        .quad   0x602078783838b890, 0xe828c0d000a0e8f8, 0x18d8481040105840, 0xe8f81890e0a8b8d8
        .quad   0x1810a8d04868a8a8, 0xb8c07018202860b0, 0xc078401058b0b810, 0x20e86848c8d07800
        .quad   0x20d0e0c8a828c8a8, 0x60b830d068f860f8, 0x00687068d0d060a8, 0x9070707888f050d0
        .quad   0x909008107880c830, 0xf0883020204870a8, 0x3040f808b0e00888, 0x88e0a058580060b0
        .quad   0xcb7fbf4537c8959f, 0x5866bca850d5b3a7, 0x0a0d408c3e15fb64, 0xc0302f3c1046b5f7
        .quad   0x22d4327174ffdacc, 0x150c0de03574612e, 0xa6ba08f51749eba8, 0xc8d6029a399a2e5f
        .quad   0xdb46fe298767383b, 0xf006f780c0b5a8e8, 0x88c9d41e3181732d, 0x6010165c77f02310
        .quad   0x95b2a12e0a684432, 0xf1c6fe295133af0d, 0x56c98d4048df5488, 0xd48142d14890ad09
        .quad   0xc3203386521a81c2, 0x2117cf0b7b0f472a, 0xe266344dfdeb945b, 0x0fb2d0a3d228a447
        .quad   0xe46779ae950440b7, 0xa445781e83ef79e5, 0xa29e9fd7365a0e18, 0xac8d8bdc69ff279b
        .quad   0x510649ee71c1a299, 0xcb77c39ef5dcdba5, 0xcc09f49639b9035f, 0x48ddc6ddd79471da
        .quad   0x806a4f5b212c4f3b, 0x948a5d207752de1c, 0xbe15f1c70c1e67c7, 0x184a5bee85127f4d
        .quad   0x329d9758ff972932, 0x2d9774a4bfea8db9, 0x97eb499fa5ab6c71, 0x8e5c352dae24a539
        .quad   0x125306c838ee3886, 0x1445861ca7cbabd5, 0x54497fcf54bbfa36, 0x8d88040fec5b14a6
        .quad   0x3359d15deb14bcbc, 0x68a313bb465ffd42, 0x1b7822b98dffc4e7, 0x650fbf59029a2f07
        .quad   0x79101bcbdd61f9fb, 0x3498da079c13f3e9, 0x6e48f35bd26f4631, 0xdd1b67c6e664f029
        .quad   0x02450a2d8bf3c206, 0x90d6891b85235e9b, 0x3409404d35f89736, 0xd54232137dc5978b
        .quad   0xd1472842fd69c978, 0xd535c7b68f740fb5, 0xb7cf7efa753b4415, 0x4e16565e9e3eb089
        .quad   0x88fa56a52c5e11ea, 0x6e09942e20260025, 0x68d9945dc0a97a83, 0x8205a8658adb5fa7
        .quad   0x420f6e175c09ff9a, 0xcebccf25dd048112, 0x15269ef09a3c9af4, 0x06b2a53b67e5b085
        .quad   0xa0ab1f0f03e9e995, 0xae006a9a78c442ff, 0xb3b970c00148c179, 0x513cbd199c3fa9cb
        .quad   0x66df4d4f31449443, 0xda2b94008e2a6db2, 0xa25c4e7630a8120e, 0xe55f57c8eecf1dc7
        .quad   0xe45f7b42a1fa83ca, 0xb5988eda4489e90d, 0xcd7d5a1451eb60c1, 0xf65be5a5b48b52fd
        .quad   0xe925856bf73b0f78, 0x0523c8718f106073, 0x3dd9c64473983ab7, 0xf4ff5e46797b3c86
        .quad   0x314ae04a7a2b474f, 0x0526ea155cb74a51, 0xc997b826ca75c8c4, 0x3530592755416be9
        .quad   0xac6204fecb12a19c, 0xf97a7b1c3afb8c49, 0x7050ae936c8c5174, 0xeb4a42f43e8ff219
        .quad   0x9b8c6ddc641e90fd, 0xd72533da33bf604c, 0xb3f9c69f453f4aac, 0xc05c8caf8c57c340
        .quad   0x217da43053ff75c4, 0x1ef642aee3a5fc12, 0x2d22a2cb3507bc88, 0x3bda92ac6a9d10e2
        .quad   0x0c14091f0d080702, 0x140e16000d06181e, 0x13061c0c0e071b1c, 0x140001151c071213
        .quad   0x180c1e191c01141c, 0x0711181008170c18, 0x051a1700010a0a14, 0x1f17021e0b0d180f
        .quad   0x031603170f120c0c, 0x141e1f1b1f1e130d, 0x1a0700181609080f, 0x001219130e09091e
        .quad   0x1f130d0803041f15, 0x0610140710050a00, 0x1a08131706170114, 0x13001d090f171a1c
        .quad   0x3048488880b82048, 0xd8a8a89010c810e8, 0x6068100840b0c000, 0xb0d0b02800284028
        .quad   0x50504038f8e058e8, 0xf058e0587018b8e8, 0x289070b0a808d0c8, 0x5000f0609058d060
        .quad   0x5028d0101078c038, 0x6098a830305858d8, 0xf85870208070f0e0, 0x18e020b898884078
        .quad   0xc870d8e0b8a818d0, 0x30b880c84028f0f8, 0x1020185038c0e858, 0x7828b0f8c8c078d0
        .quad   0x64b2182c674f4cee, 0x882bd174cd9debf3, 0x635ffe3f6d563bb1, 0xca19c9a0c30beb9a
        .quad   0x3b7fddec72f3d8ce, 0x2ea41375d2c5f249, 0x8055c2dbaf090e1d, 0x63c34c3d38ab4036
        .quad   0x4f6b00748c24759b, 0x13a354078855f801, 0xd572d608c11ba5aa, 0x26951961711ddcc8
        .quad   0x1878234cb35cbbba, 0x3ac91008959eeecb, 0x420493dc06dd70c7, 0xa23822b4d587c298
        .quad   0xc0220bf21464b886, 0xbd1e5513f2064b34, 0xb902e3e3c20228dd, 0x02c7db8e8c791fc9
        .quad   0xd8b7731ef49a7816, 0xa29d23e277f0850e, 0xa366117cdb947aec, 0x8ab3543de7410813
        .quad   0xd2f715df18a2b7c3, 0xc2973979e79a52e9, 0x796772b32b5e0601, 0x9904409aa8133ecc
        .quad   0xf5d29548a0cfef0c, 0xfd430bd3765583cc, 0x435ed450d8347579, 0xdb0c47939dda29ad
        .quad   0xea0a1ef8ada40bb0, 0x83f7504eb4dafd54, 0xa14c63f60e71205d, 0xaa38600cfdd2a148
        .quad   0xc4d11afd532b6524, 0xd384417fe9f0cd69, 0xc46d834fc42aecf7, 0x43553c92c2366d9f
        .quad   0xc1d9701cbe136f22, 0x74213dcd18746bf3, 0x201e72b7f3938944, 0x023ede8a651365b6
        .quad   0x32bf6bbf82a85b34, 0xfc1d36d7b616089a, 0xb164c6272ef25911, 0x781a5c7db8a653a8
        .quad   0xabe4b915fb60cf87, 0xa779bbc8f18a8462, 0xd74e4f6c73ffbb55, 0x5d9b7d7b57eb060b
        .quad   0xbfdfef8851899b54, 0xb469726bf8e6316a, 0xdf7a5836a1779524, 0x18936230076c5349
        .quad   0xa0bba07354ee817b, 0x3a52e6feec3f31fc, 0x5d53ed5873709206, 0x71c58500cb2417fe
        .quad   0xe9582aee7f4b6b57, 0x456074038e2dc0c9, 0x07c4c0e06b6eea66, 0x2e6f83fe4005abdd
        .quad   0x81ec17a579dea899, 0xb241731a0b16e070, 0x16f7add62cdcfc07, 0x8472277aa2101c0d
        .quad   0xb2f1b6066397b409, 0xb1bd43190ef16daa, 0x2c565b9a3cf9c4f1, 0x1b842ea3a1b39a40
        .quad   0x490ca55a8750d0e1, 0x8e04914e0ce03197, 0x8b3b661aaa198f47, 0xff7fc8c05706787d
        .quad   0xd36924904f06f97f, 0x6eb71a3b90754625, 0x35c397942473d8c3, 0x9ecd3ad673ecde0a
        .quad   0x64804a80149f1d1b, 0xf7d1e53f6b78e0b7, 0x27bb35f8c513affa, 0x69cbf691e325053e
        .quad   0x0e6c19b911a56af3, 0x76e3cfe38f1edd57, 0xf1358edb4a7719af, 0x94e7f2fed642f597
        .quad   0x3b0900ce8715ba2a, 0x4f8c2f20d7b77dce, 0x0ba1a395ac2730a1, 0x632a29689bcce819
        .quad   0xadfe8b3e0b7858d1, 0x5b08747b5b68a6ee, 0xfb156cb0dc9bbde2, 0x3b86549f7f55126a
        .quad   0x011a110508110214, 0x0d19170a051b0b07, 0x1509161f140c0414, 0x0a1407101119180a
        .quad   0x0918150c0a1b0c02, 0x18190f0303150e0f, 0x1402071b12061707, 0x0b1d190801090101
        .quad   0x1d0b05081a131212, 0x1b0812171801141f, 0x1008001c0f080c0d, 0x0e1c190f12001511
        .quad   0x08171f1d1a111713, 0x181219050f070012, 0x041a161610131304, 0x051f1d180d0d1b06
        .quad   0x40d860f888a0c050, 0x5800f828f8380850, 0xa0d88018804818e0, 0xe848008878b810a0
        .quad   0x1878783878501808, 0x5008a80848a81890, 0xe8b0600098a048a0, 0x48e020a0a8f84060
        .quad   0x38f8403848f8e0c0, 0x28c010f070386818, 0xf0c0f0e8a0a8e830, 0x38e838f098c0c810
        .quad   0x588818d060087898, 0xf8005070e8a840a0, 0x8818507060105858, 0xd04048a85060b0c8
        .quad   0x7618a036a4b81d61, 0xb58a9d893ddf46c1, 0x248e5aedb4b863a0, 0x60b647d9a67a9bba
        .quad   0x565233b33590ff4e, 0xe15d5a29359e09f6, 0x1b568385ce1a6842, 0xa043a751c6a656b4
        .quad   0x58d90c65d0b42d96, 0x4995072c2a06753c, 0x54d9fcedfd4cddad, 0xcb55ce07f42e3dfd
        .quad   0x04673ac7fbc647d2, 0x397ffe0b96ed1910, 0x3a59844edeae2c72, 0x185bf1fa91cee36e
        .quad   0xd6fd807abc10760d, 0x5c968911f7d7848b, 0x966e7a83c6c24a08, 0x110dd84a90b45e55
        .quad   0x94d1536d6d1fceeb, 0x0e4ab42997e264fe, 0xcb12e492d02ac3de, 0x1a4a79c5ab130ba6
        .quad   0xd7113dfb7900715d, 0x0ecd21e0053179d9, 0xd43ec41853248c04, 0xfe8bdcc877149bf2
        .quad   0x0841ea77be7951e6, 0xe16bfd2c081b39a4, 0x5994c9cff72a6ba4, 0x3479c752d271ab5d
        .quad   0x04bb53a93ece42d3, 0xdc3f9ac8c6731b39, 0x07117378490820f1, 0x9acb7e5556ee6166
        .quad   0xf445b497bdc13c0b, 0x78e51884bd080b7d, 0x5235bead8f1c526d, 0xd31526e74a16ad1c
        .quad   0x9ffd4f426bb4d903, 0xd15153689db08b12, 0x86d15da7a355e007, 0x660b16f41cd905a7
        .quad   0x59df1d77d25bbec7, 0x8415b839a758504e, 0x7c80be072f076352, 0xd9dc25bec0945049
        .quad   0xb5589d73e1ce33cb, 0xb6852bd5a5e668e1, 0x2b09fc4952328e1e, 0x44d22bd4437c02a1
        .quad   0xb78c242e434f4332, 0xb4be61a6119bb006, 0x672647012d59cd51, 0x6d602a748959a337
        .quad   0xc95be0ecd4d9217e, 0xcbfa934aaf51d771, 0x9283d6e9456b6a6c, 0x3a9e99f276a23096
        .quad   0xa3dbc6e0f8c5e026, 0x0e8d6ad062094a4c, 0x972c70fa0521f652, 0x1c6b59b1ca358469
        .quad   0xfa54bdee770977a3, 0x0e1f86223b3cd922, 0xab2217778efd8cfa, 0x6e379df28de52db5
        .quad   0x69c0314ca01d9b38, 0xece4c54aa3019098, 0x0454ccdbcb7e7d67, 0x3005257c3f7fb741
        .quad   0x3fbebe84ecb9c3f3, 0x4c9d86b16591988c, 0x0ace7373b210c21b, 0xd987589558ce6b70
        .quad   0x5ff555b3556a11be, 0x28f1710f2b9747fb, 0x6b935630b891f440, 0x8fb1d20da1b36846
        .quad   0x494a0a230b7ad67d, 0x8ad383b7012fecfb, 0x1b61161ed51107d5, 0x930220978b237f2e
        .quad   0x59dea2b6338797cd, 0x64c0dbe529baeef9, 0x8edbab0bfed158c8, 0x1a259804abcab280
        .quad   0xdad8ec375c80bae3, 0x07828f2fc3cbbaf3, 0x034f0f6395902b81, 0x427a708d7fdb278d
        .quad   0x8cf01cf93504d242, 0x00516a6a3498a9d1, 0x1542c711940ad34f, 0x4bfa8da22746b282
        .quad   0x000c090909070702, 0x0d080f0c0c050d0b, 0x0207030603030f01, 0x090b0f0a0f0f0b05
        .quad   0x0b0c060a09090d06, 0x0d080b0407000b0c, 0x040c00040e0e0d07, 0x020b0a0d030d0e05
        .quad   0x000303030d010d0c, 0x050e060b05060a06, 0x060c020d0b0d0508, 0x070b0203010a0705
        .quad   0x040d010500000f0a, 0x05090604040d0807, 0x0307090c03070f02, 0x090f030b050b0c01
        .quad   0xf81030200828c820, 0x30c848e800909860, 0xb868c848b0207088, 0x58007808f088b858
        .quad   0x40a0c0a01858f0c0, 0x10e858b8b8382088, 0xb85830c070889890, 0xf0785858f8a09878
        .quad   0x002850b01060c0c0, 0x78e850e880100830, 0x98a0f8e8c89098d8, 0xb06870b87898a068
        .quad   0x08280810d0184078, 0xc8206070106840c8, 0x90605090e0e8b0d8, 0x309018584838d0d8
        .quad   0x5a51f2948e3f3509, 0x4acf02810a08f2a4, 0x8a58636f9c6ee763, 0x94abf419a354257a
        .quad   0x300523f3dbf99ab4, 0x02e4363a213ae864, 0x6af876efa0675f0e, 0xdb8c5f5ed83188d8
        .quad   0x43bba91c669161d6, 0x7789503a1b46f8e0, 0x4715be0efdeaf051, 0x868f9b48ce355cc9
        .quad   0x678bf492f21912da, 0x1ce225a0fc3d1bdb, 0xe1603d8fa8dcd26b, 0xf9b8b378af5971ee
        .quad   0x411ec86b2aa2d511, 0x94421bb43e998675, 0x195dbb0dae57b38a, 0x2e71d909188ae737
        .quad   0xad6c74be807477ac, 0xc3cfaa8ffc12c641, 0xa3c931f93eea92f0, 0xeac7a2f3ca2164b5
        .quad   0xe221c2bdf7f10685, 0x452a133ec17375c7, 0xec3a60012eda2879, 0x9a08011cd1166c6b
        .quad   0x8d8553751184308a, 0x5fad33d8485dcb52, 0xc51e96939b8a3152, 0xe57f536631afaad8
        .quad   0x4b8300d36dd20a06, 0xaea182b34c3d9492, 0x8cefb849207b777a, 0xcde0c85c3bdd5695
        .quad   0x18274938492d0b5d, 0x8f3c459edf46bfc4, 0x13dff2a0d1a4101a, 0xd6aa045e888cde04
        .quad   0x819a4a7b7920a0b9, 0x00fd5adf5c471788, 0xe60e18176e1ea22f, 0x341fe502d6807898
        .quad   0x7997b2bf71e4a9b9, 0x2d1d737be319f9a2, 0x1aebc8764af5476c, 0x06cc51b69314d374
        .quad   0x9c2ac343ba18100e, 0x2346e62b32e8e2be, 0x7d5e973953504bb0, 0x47a129026680a41d
        .quad   0x35a94b14aeec4257, 0x6ef0f337bc274090, 0xbea0e5a20fe914e6, 0xefc638831507082e
        .quad   0xe563aea57b4ec951, 0x15690b429b0cc305, 0x7703b42a76b37573, 0x1ad0282aa04d8f02
        .quad   0xf7ebbd0f239dbd18, 0x22c29cd7f1f01b9b, 0x51000cb0caf2f9d5, 0xd58060a71fd3dfd5
        .quad   0x76ac02b92eed95e2, 0x585fc0b7e25792e6, 0x0f7ff1f23f02d79c, 0x401f530b4d62ab82
        .quad   0x34ce90ab9f676ac4, 0x4beaf7516607a5c1, 0x9e866c65cbb08334, 0xa0c00781d9e9ee7b
        .quad   0x3a431ecc82a565ab, 0xf8047b754e4814c8, 0x3b43c48131553ed2, 0x8d611b18b8a5d6c2
        .quad   0x0bf53c46a4e9b3d8, 0x23347176883a8c6f, 0x3dd443c317ab2abc, 0x7cc20e92a78a04d6
        .quad   0x38f7bfa0351aac9d, 0xa527d5941aeee744, 0x8bddffc171a79354, 0xb9fc06f4d3fa816d
        .quad   0x0fb3673d78d6150c, 0xe59111f9fceacf20, 0xb43ee7cfa280ead7, 0xe2307b1b17b01863
        .quad   0x80956f7289a26de9, 0xa3cb401cff7b5688, 0x1a7084d4bb9ef39b, 0x000cd13c5f877eee
        .quad   0x848da5caf618aa2b, 0xde21f370ae202e64, 0xd19be937b47860b0, 0xa8a996b1d576c311
        .quad   0x1e0e101f18110f08, 0x1f12161f04021f1d, 0x130b0f06010e1e19, 0x0116041a0c011401
        .quad   0x0911010503011b0d, 0x1e040f0a07020600, 0x0115040e05121f08, 0x0118030d0d16131a
        .quad   0x1f151d17130f1603, 0x1b0c140319181011, 0x151d1d1905191717, 0x1e0f0b1a171c1c18
        .quad   0x1909100507001a0a, 0x180e0c0904110107, 0x051a031f160a0102, 0x0c061d020d05100e
        .quad   0xe8e8d8e030a0d070, 0x701828b0d0d0f868, 0x88e0e0f0d020f8d8, 0x9890c828d8f098f8
        .quad   0x280010b8f840d838, 0xe8d8505058b040c0, 0xf0b8c8e088206800, 0xe0c068f8581040b0
        .quad   0x1850305098005890, 0x589880d0a8702880, 0x882850f0e0404080, 0x802820e090c04040
        .quad   0x902078e8606850e8, 0xb80038f80848b810, 0xc808407078b0d040, 0xa858b000f0c888b0
        .quad   0x025b382eb1c8948a, 0x3ad62476e572298d, 0x93045759f6eccefd, 0xf6c7a3e16bcd3d99
        .quad   0xa1bafef3ce8a672a, 0x8a127524568305dc, 0xa9e7b555371c15c0, 0xd729b940f8ee5b84
        .quad   0x5d1490447e561928, 0xa3a5737a5f59458a, 0xffcff454441dd7fd, 0x9841aa9405e0cbff
        .quad   0xda738659e529cfd1, 0xbf2aae3d81a75156, 0xa93495df127d1d39, 0xf552d428522d2e24
        .quad   0x42679c1e1e1672b1, 0xfb63028c9fa208ba, 0xec79de491cdc353b, 0x48de683dca8f2331
        .quad   0x70f0c6457aa22abf, 0x623c35708d73acf2, 0x966ca9909e4bfa45, 0x609f7b20e3c18c7a
        .quad   0x613ff56c014ea237, 0x881465263dc7d724, 0x7d6bd239762d1ef8, 0xbc7537d1e0bbe662
        .quad   0xaa6404fa379a20dd, 0x7b101c41769c46dc, 0x58090c7c368474c8, 0xb2de220d021be6c4
        .quad   0x98e5446682a34b91, 0xc07770750bbe897a, 0x6a45b83fad791a28, 0xabbe1958a6cf81b7
        .quad   0x9228703f564d6604, 0xd9c1be9c2d239602, 0x985db257abf82988, 0x9b1e37eff92e5593
        .quad   0x9200027b9ffb5ed5, 0x8e9fe70a78f27916, 0xc5227d9430ab1cf4, 0xc1329cf9a011d8ee
        .quad   0x738398ecde213704, 0x25aa8d65bd3e6af6, 0xf93b664c655c8db8, 0xbd8a1ffa380a21f5
        .quad   0x245965cced777185, 0xea82b3cd151514ed, 0x283bb98e0a9d478a, 0xf51f5ae97d3f9b3e
        .quad   0xab7ee2168a370827, 0xfb70659265b61ffa, 0xec315f0103f24da3, 0x9cb2d37997df8117
        .quad   0xfd6cd32ea09dbfd7, 0x8d5fd6cd28c40fd7, 0xe824a5b9860f4771, 0xcce0589407f0d9f2
        .quad   0x86f9838b7c846d36, 0x354abdb50c3a6b26, 0x4b0bfd34376b6560, 0xbbf906d42e2d2bdb
        .quad   0x1515a07d31064fbd, 0xe26007e88c9414ec, 0x6aa5fbb258e7b122, 0x24e1e5d0c4cd515a
        .quad   0x6bfe8fd0b488b939, 0x16f2f49f6edca255, 0x27e658640b339313, 0x46ee6c26a840f941
        .quad   0x9032f8fc8eeeac06, 0x2bf4f9c45e5cd80b, 0x81738eac9071ef7b, 0x2420933e7080adcd
        .quad   0x6c839709d487d7f3, 0xe66c5fe22765fec4, 0x80add52fb28c61b1, 0xba7611467f118b2e
        .quad   0x7bd3b4b5d0f9598b, 0x1f8df980314541db, 0xd29070747d09c5a4, 0xbc0af07f042dcd8d
        .quad   0x63ea79fd962cbf35, 0xe79c466b598ba790, 0xcb061f0439ad00c4, 0x8c310f4d9605dfac
        .quad   0xd215c4e8be994494, 0xc782e5403d2415f2, 0x6d6f7c0b89e729b4, 0x169dfc767f2f744f
        .quad   0x86d5f53b0782b1ee, 0x8fba4695bafcf59b, 0x37a2f7e583fce13b, 0x7dd5e3fee8b8d027
        .quad   0x090a02020c1d051c, 0x180b13040c031611, 0x111717011b0e1a0a, 0x141f0c0a1d0e071a
        .quad   0x19141e1f110f1015, 0x000c100b1715010c, 0x19060c14031e0301, 0x1a011c191e150411
        .quad   0x1d010a0b080c0817, 0x1615111f0b021219, 0x010c141a0c101e1f, 0x0106010a1d180c1a
        .quad   0x1a16060e04050519, 0x0b1018011d001d17, 0x1812000407181d1b, 0x00180110001b0014
        .quad   0xc8d0101848a8c0d0, 0x98e890e8b8805028, 0x6008b89020781058, 0x30584870001088d0
        .quad   0x70b8e8b838402050, 0x40608050284840b0, 0xb0c8c04810103810, 0xd0e0c038808010c8
        .quad   0x60f800b8c0380860, 0x7070584818d80028, 0x1018684038f818b0, 0x70e0709810886890
        .quad   0xb02870a890b8d818, 0xf868980828a838f0, 0x1820f038f0987828, 0x501878188078c8e8
        .quad   0x723c3b276c0b196e, 0xcedbd768d0e87fec, 0x2efaa088f0fafa89, 0x6c4352e82bebca86
        .quad   0x8a1ce622a327abe5, 0xbae86e32d7ed2e34, 0x1a34d405e197626d, 0x7955625d3685a8e2
        .quad   0x04387b03db55257d, 0x31d56b12650e4e88, 0x07f8bb709c3e3b58, 0xddf7814364338715
        .quad   0x5188c338b48fcea9, 0x123785fd7b198be8, 0x40883b84f88e9d2b, 0xd4611605c4da00a0
        .quad   0x975dabdff8cf3318, 0x8a062ce733cfdde7, 0xb0085065f3d4b7e6, 0x8de8ca4c3c263d69
        .quad   0x49d864ef3895c255, 0x99f486a137179dbf, 0x1d54aad4c19998e6, 0x46caf1c364d4e2d5
        .quad   0xd6030f09dacf2394, 0x3ac6340990873092, 0x79231e280a7cad15, 0xa3f5f7f6aeeefd45
        .quad   0xef8c33bb066a97d2, 0xb02527400d671da9, 0x093a8acee0aea0b1, 0xaf1ea218c4848752
        .quad   0xbd5e00b18f685b85, 0xba24311c319215fc, 0x5fdf2f3c4ea5f118, 0x3d942424483fe100
        .quad   0xb3e1764e8c8efa6a, 0xb2d9b9b418b5814b, 0x9dab59a654c53d7a, 0x486ff84e8886b84b
        .quad   0xda589b0708400d7e, 0x58860227dad33cbf, 0xb58c63a4ece0f2f7, 0xb350b99b0d22de88
        .quad   0x112ed55b2f5601a7, 0x5e6dba3d1fbc2251, 0x0f1adf0f140c1a98, 0x807496de33622d9b
        .quad   0x6c355c82b2928d93, 0x5784d5296bf01822, 0xebc1fa575c70abc4, 0x681d86c415dbb1f7
        .quad   0x87c80eb80f039a6d, 0x4eb5a35f3f153a01, 0x02c94930e9833b10, 0x5f81d56364881677
        .quad   0x818e495e7687e6b3, 0xd07ee66a4249c0b8, 0x075f6b465fcb9565, 0xef4a921e202222b0
        .quad   0x651f5260b9698bd2, 0x5da6987d2db40b75, 0xaa678aec748ce5de, 0xd7979114a809f2b9
        .quad   0x58f80eebed4140ee, 0xb418f98ea7630505, 0xa66305988eb22e87, 0xdcba425266a3dd58
        .quad   0x21bb57c62af67b8a, 0xebc117fc1258d5fe, 0x35b272d00c20cd9a, 0x50da2081c39db078
        .quad   0xc0721ea9149159ba, 0xcf7eebb3c9a85111, 0x56187bb42d21c4ec, 0x48c6105448a32a3d
        .quad   0x1313bf265809cf14, 0x6bdb9ca4641aa663, 0x3cf7509223a5812a, 0x0a7a8c9f6733dbdb
        .quad   0x2e83c9bf61c8b256, 0x893781ca2bc84deb, 0x280d321c2c5a579c, 0xccdb0f2419dc9822
        .quad   0x79a246afc0f0fa9f, 0xa9f68bfdc7a137ba, 0xc8c961aa3504c44c, 0xfc4c3828b00d284c
        .quad   0x8d9317bdb7f57e64, 0x691ac13445f8ffa7, 0xcd95107a5f8efb3e, 0x779d8ffca406c357
        .quad   0x312b728d63f17ebf, 0x4d96a63bd2019ed5, 0xd3a4271160221e84, 0x1a515fef2082283d
        .quad   0x1c04051c08131b17, 0x010f0e0d17121015, 0x10131912181e0e1e, 0x190a020b11190111
        .quad   0x080c0b1a1f1d0917, 0x001f1106000a0703, 0x09060115131f120b, 0x15160b1f0c0e0313
        .quad   0x0b0817171b0a0101, 0x07121614090b060f, 0x07130c130f1e1210, 0x19021d1a03100811
        .quad   0x19160c010e010614, 0x03170a0103181d09, 0x0a0611130c130c05, 0x1a1f010f07080501
        .quad   0xa8a0085098a88850, 0x9098504078f880e8, 0x38f098a0b0183030, 0x90d8a030d018e070
        .quad   0xc8e0580808907838, 0x38b00830f0387838, 0x98b8f0c8b0d8e088, 0xd0007838d09020d8
        .quad   0x18e8a8384048b880, 0x807030f06878b070, 0x2870f060302008e0, 0xb868e8d018507838
        .quad   0xe070f088a8f88070, 0xf8b06808d8e8c8a8, 0x40d8f0089850f078, 0x78e02878901000d0
        .quad   0x43cdcbad99d04b29, 0xf27a61fd4bc5bf41, 0x332c9c77c75d182d, 0x8b60f904bd99c5df
        .quad   0x0acb3d7756d253f7, 0xdc142f567a990a17, 0x918f54c1fdbd02f5, 0x182caf748be08bd5
        .quad   0xae94d198adca9b24, 0xf03601429446c331, 0xcbe306290620d1d6, 0x85ed49f19f1603b7
        .quad   0x02cdb6a94d718735, 0x9b9235644ba3de3b, 0xf2672386883b58bf, 0x9aa0fd3fc2dcb268
        .quad   0x489bf185d3ba80ec, 0x59c69ff8a4d58d3a, 0xd41f1e5ebafbba11, 0x52ea7c26429af1f5
        .quad   0x34368b916b3ca9a7, 0x7661858daf60cdc8, 0x5574bec9230dbd82, 0xd543c86d806ad82a
        .quad   0x1bebabeb4529a569, 0x5af1f71f17c8db27, 0xa53699d7ee487bc4, 0x64243dd959423ab5
        .quad   0x5b983bf2e8b4b051, 0xdbdf2908664a7d6a, 0x9b1aac78d4f6bffb, 0x8785f5ef7740a56c
        .quad   0xb2e5b356a27df7fa, 0x25aef3e945b54fc4, 0x091f619ac57a4507, 0x871fbd5c1b6dbbfe
        .quad   0xdd06b68e8521c5f0, 0xbddb159f607db169, 0x4990e64db6ae5e74, 0x39dfd0c8f950b5e2
        .quad   0x7b9b5df289bff41e, 0x79ae6470acc824bf, 0xa85dd0bcbab47cad, 0xf00cb2399cc9247e
        .quad   0xd54619a14cf8ddba, 0x5a200fbcc3625a74, 0x7870ae98c93e66ce, 0xa8b6c03e128d7137
        .quad   0x8cbdc1a1729b2fbe, 0x7764931d51e7484d, 0x8744873270a8a6ce, 0x3159da7db732e5d8
        .quad   0x6727858936efbbae, 0x51d383052c75b380, 0x81d7bc63613aeb70, 0xa9daa2a63456d1eb
        .quad   0x90fe302f5a65ac2d, 0x1296de3a9ff3e68d, 0xabe2c6dc690c8ab8, 0xc50afd32ebe73d75
        .quad   0x11505722df3cf6bd, 0x2a0b6fef2b8d3d7a, 0x94c58db5b475aab4, 0xe9f5008550d70965
        .quad   0x835eaf80f9aa6876, 0xacff05afc8d2a232, 0xb071cf8066715a74, 0x4e76c9ae45b0deb0
        .quad   0x4a518073069a9c17, 0xa14e33dbc109039a, 0x35a5f22d38f296fc, 0x1b2f3887833d8f0e
        .quad   0x8c37192f775c5b49, 0x8f2ba8ef8e17cdfa, 0x9ec00f773e1154d6, 0x045575643e79add8
        .quad   0xd135ef9970b9e52b, 0x330cc6e91a850c0e, 0xa912b8b2f26b4bda, 0x452820c785502c25
        .quad   0xd990abe64115e8b7, 0x22947977242a409c, 0x756ed570b1b46161, 0xa4d49b70192fd590
        .quad   0x3e6dc54ff269f538, 0x8ed262d7bf3a4e82, 0xce404bf8415a6b11, 0x1d67bfe8e81f4142
        .quad   0x490852ac6380a5e2, 0x30bf79be664bb9e8, 0xb154c55cf86df922, 0x4bd29bf5e1bdc813
        .quad   0x1993b91bc4116e11, 0x75a7126a6805f722, 0xc3e103334fdf917f, 0x35d808fdab198396
        .quad   0x131d0a09110f1519, 0x0e1c1b151c1b1705, 0x051d101c1a1e120e, 0x101109021a011715
        .quad   0x0416120e0d18141b, 0x0d041c041c161c1d, 0x0b031b1b120d1d08, 0x0f03050b16181b07
        .quad   0x070b0c050d000d16, 0x160417110c081d11, 0x15180a140a0c1601, 0x131e0c0214101f1f
        .quad   0x0a060512101f0f00, 0x0310180e1c0e1f16, 0x101e11171c010715, 0x121c03071c0a0003
        .quad   0x50c0f0c060d01030, 0x2810106088803850, 0xe04028a820308088, 0xd018c80020b8b8b0
        .quad   0x80f060d840a0b8d8, 0xc0c0d000b0d800e8, 0x40a0a03020a0f0b8, 0xf80878f0d8307000
        .quad   0x68c0b058285068f8, 0x10e8c8b8d0008830, 0x8898c86858a04020, 0x4890b0f0f8a8c8f0
        .quad   0xf050682098109098, 0x20f8c8f078584878, 0x0888b830507848a8, 0x1078300070a81878
        .quad   0x00cbbbb2fb862af6, 0xd9f2342ec68a764f, 0x338cb1f31346c6b9, 0x16ea276b886b1321
        .quad   0x5371d14695f880b8, 0x4269dc375d7c75c6, 0x78c2804d8d1abd7a, 0xe3b7ea73e5e62625
        .quad   0xc24c8f516c043846, 0x52bacc3e7d776105, 0x8dd88b19a4c492ae, 0x84f72ea866bd514d
        .quad   0x074d111645dacd73, 0xdc4c736fd5f328ca, 0x45573ed5d83871f2, 0x4ebb923061dd286e
        .quad   0x6c32839c16648a50, 0x5d85d01858f20e81, 0x73a7b6abafe6774b, 0x2fd7e7059cda3ec1
        .quad   0xf2dca910373a6abd, 0x7f836309e3954a65, 0x5edd87c0722e26e9, 0xce2177171ac4372f
        .quad   0x6bf0a6de9b6da679, 0xaeaa9d20fae5e397, 0xcd30b376cd4d9ae0, 0xb1ab31518d52fdd4
        .quad   0x870925fe49f2726d, 0x7798669803c1deba, 0x4968eb5084cbee42, 0xf8f96a0e4ef08e2a
        .quad   0x13ad945f02a3755a, 0xa5c100006ab6993d, 0x86e752ca06647b78, 0xd2a5879606d28829
        .quad   0xf823e991a0d10eff, 0x3731238540051d05, 0x37097a394ef42bf0, 0x8e345f3ec43d0bda
        .quad   0xd5ebe8b284f5d070, 0xea57fb173b8390ab, 0xbb0e4ce803a60d8a, 0xb2671c2812b1224f
        .quad   0x2acd5f707feea88f, 0xd8a28f329df21d45, 0x3235277569a461f4, 0xffb3ae11ea2b3bee
        .quad   0xcb1e97a8aa5e5acd, 0x79cd9cfb1de9a970, 0x3697bbcae3a4fc0a, 0xde72bdd78f25182d
        .quad   0xe4394a2fe0e85f9d, 0x9cef8d57727c71df, 0x1c5f9e3598fb763f, 0xeebf238e69032549
        .quad   0x7149a6469eb33c74, 0xdbe0f51a4d189192, 0xd09d2b4d8eaf40a7, 0x3722135ee5b51d23
        .quad   0xc9b8e7e09b970480, 0x4457d3a43c2556e7, 0x0062a63d796424c7, 0x663a692157687b4a
        .quad   0x56c5deab6bc979b9, 0xb4736d8e647b6c47, 0x2cca6005e5b39ab0, 0x272b89d963b3e501
        .quad   0xec6b196e6bf357c4, 0xb6a63bfd4f8512af, 0xe22928c63cbd9955, 0xe57d98c1b60164a1
        .quad   0x8850f41eb7669ff7, 0x2b719bc1f8d8ea0e, 0x796827e9d03ce29c, 0xc57268dc6fb67f97
        .quad   0x661f7ae518583aec, 0x7b3c2e64dac2e248, 0xcf905194e35c3947, 0xb1a968f6dc759faf
        .quad   0x31ec001771a2cc1f, 0x38548802f3c7df06, 0xdf9fc610bbb57c62, 0xec66d70cb5f9fca2
        .quad   0x579f7592b6047a9c, 0x0573e8433b070435, 0xb9db07d0d1cbb8e9, 0x43d82dc2b6200770
        .quad   0xb34296caa9a46557, 0xa0f65e7acf870860, 0xc6771816e63a3628, 0x77e693b0cf838378
        .quad   0x5a0848b23a0d879e, 0x6f3106abe0019f8e, 0xccef94ea0160592d, 0x8a20938969dcf3eb
        .quad   0x0b1a0d0d0111090d, 0x131c0f121d01120d, 0x06061507020a0601, 0x130b1b18180c0d08
        .quad   0x1e02020012160406, 0x0f091605050c140c, 0x151a1c1f0b1c1d17, 0x1307001a00051f07
        .quad   0x1116021610110c1d, 0x0413080f19101404, 0x1812131d07150e0a, 0x1e160c130d0f1618
        .quad   0x1b001014031e1715, 0x1e0d1b131b09140c, 0x021302061c090515, 0x0c1b0d0f100c1512
        .quad   0xe048a85020103810, 0x780820c0e8087818, 0xf82050e820c8e0d0, 0x30883070b0e8c860
        .quad   0x8098d89040104078, 0xd84880f0e8f03038, 0x10b0102060902070, 0x30d8085830100860
        .quad   0xe880c0b060a87858, 0xe81850d8406830d8, 0xa83860d858a0b068, 0x00508828c878b850
        .quad   0xb8f8d8c878a89020, 0xf8481830e0e8e860, 0xb09050d0f0d018f8, 0x480850d058587068
        .quad   0xa66c0a045acb6982, 0x61b0da9ccd9fe338, 0x24c7b2b5b1e68ca1, 0x06502e2332bfd05d
        .quad   0xb60a820208920f5c, 0x4a855f3707dc034d, 0x813d1b3439b11c91, 0xa26fe25383b998dd
        .quad   0x6102b6340392ad48, 0xc3764620b2bd576c, 0xc5311fad72f5622b, 0x12be82f6881a3e21
        .quad   0xa4bd6a8943ac5adf, 0x15437a13a71f1c6b, 0x171a9352b00feb65, 0x4fafc340b545e1e6
        .quad   0xe85f10f6404f22f0, 0x610f8c37219c5e64, 0xde03651a903c7667, 0x5f6022a1e3738ae9
        .quad   0x4bdf0bc181e65034, 0x5d77c65271c30e73, 0xdb30123166baf6c3, 0x85c7a67b5fa02cec
        .quad   0x1454363cfd76d0bd, 0xb90eef487f255f92, 0x986dd186a3023b00, 0xd9fbee4e63d96d05
        .quad   0xee94fda892b91707, 0xd748829ee9afa4b4, 0x5afda6c83ccf61a6, 0xb44a96657d2a12ca
        .quad   0xc12d5dfeb0a6d2c2, 0x02b1de2f981e84b2, 0xc2c581d326f592bf, 0x7015d75fc1693039
        .quad   0xe1cde561df9ba629, 0xbd5fe50c1694fea2, 0x9339f78dbb4c65e6, 0xa6b59f9c409d7630
        .quad   0x14082a0137a76d92, 0x97bcbe40cac69308, 0xcfbc5b8f7ca63d59, 0x6f656267c06c348a
        .quad   0x98726aa74199151d, 0xb358570177535a1f, 0x3f933e3d5addac4b, 0x5bf9286a96ac516d
        .quad   0x4426862f28f9d322, 0xb79035bb1f54ff26, 0x212a8e975660ffd7, 0x8c50353b46b003a0
        .quad   0xca066f891e1862ba, 0x130de3973729d9f0, 0x47c5fe23963edee7, 0xd0e106dd62583442
        .quad   0xc3527e5f98bb7540, 0xbdd04b0a9d88e98b, 0xa0315cbfebfa6669, 0x451d16306f963cce
        .quad   0xddca41318fdb4090, 0x15c1fd1fcc4fd945, 0x5db288fd0ecd2c08, 0x0c7aa8793ae60076
        .quad   0xc6bdd8a869acdeab, 0x07559d6b3765af80, 0xc504857b4a5a7078, 0xd26b7c4d43df7c9d
        .quad   0xe2a0e5986f1e2b17, 0x8795ce33d25eed5f, 0x1c88d1835c00eda5, 0xdc55073c2b693ed3
        .quad   0xb33eb2df82bb3ad1, 0x1124c51fc0d96cea, 0x0ec48d8ccec24e5d, 0x0a62b8688090062b
        .quad   0xda44df5ee6e33eae, 0xcb05cd21155b6aae, 0x339195a78c066d76, 0x0a8152a3f616aab4
        .quad   0xc06f1b65eaee15a6, 0x36e51cb51a24568e, 0x071b92540451e3e7, 0x9f1b4a11deceb242
        .quad   0x558b4479d1f57df8, 0x8d4fc3ee6c90c47c, 0xc4b3e502bf29e978, 0xe0b8a6c284c079bb
        .quad   0xeb9d767ccb333eb8, 0xc692a1802cc77d86, 0xa210f426a3ea1a26, 0x4b1ca82e61f9e24e
        .quad   0x5031bfe01fa23d1c, 0x34d80337bb6179e7, 0xc0fe7eaf34c1d90d, 0xfcf2a22ad270efef
        .quad   0x15181c071d0f0b1f, 0x0d1019091e030f1a, 0x181f11141208120b, 0x0f161a0a0c181813
        .quad   0x12100e1c100a021b, 0x041e0a1c120a1c1a, 0x0614110e1d101d16, 0x16120f1e11100702
        .quad   0x0500010301130613, 0x1b0a1418160f0e13, 0x0514070b191e0613, 0x0f07060b1811091f
        .quad   0x0a0d0a14030d170e, 0x0501031c09031101, 0x130d0b121210170f, 0x0d041810081f020b
        .quad   0xc0a89010b85880e8, 0xf830e81098f010e0, 0x28b838d8485050c8, 0x10a87068e8d8a0b8
        .quad   0xe890c0c0c028a0e8, 0x60c8b05098b02058, 0x38c0d8a08848e0d0, 0x2838909858303830
        .quad   0x0890a800887808d0, 0x0830f8687058c090, 0xf828b8d090000018, 0x0800181820981898
        .quad   0xe000c0c870603888, 0xe888f0e8f0781050, 0x8898709050805838, 0xe8c0c858382030e0
        .quad   0x747c733713ddef36, 0xfa3bf3824ccff9de, 0xfe969c89999f55f7, 0xc864bb74f943f84f
        .quad   0x1dd4038539312c25, 0x86d70b6ede83a0e7, 0x6c43e7039ab29386, 0xd1146bedffe75c97
        .quad   0x4a71fed4c1f7cb30, 0x9ba9bc380148a5ee, 0x8c90bba4b4edef52, 0x994b0f07070094f7
        .quad   0xd562c532cc8a5d59, 0xa1cbaadc4adf54a8, 0x46979123b5f4edab, 0x74628e0d77d5e7c3
        .quad   0x2d05b1bfb0950d4d, 0xcdc53ccee12ad3d7, 0x8976b803cc1a6cbc, 0xcfcf0c623c73d92d
        .quad   0x85c396ac6130101e, 0xf2aeb136ee0568a0, 0xc5f355a8d43468fc, 0x2c5660ac61a3d0ae
        .quad   0x70bc40a9d75dde06, 0xf45c2095550fa114, 0x8cfc1dd2616d7f65, 0x0780edde1cb8e93f
        .quad   0x6c7b731966c2fde7, 0xcfb0de4ec83df65c, 0xa1ed5cf2fcc60290, 0x3048c51ccfba744a
        .quad   0xfb172530adaeca36, 0xc4538164a179f9bc, 0x3288d745b854ad23, 0x3c31b57d884ffbac
        .quad   0x90e866ec256b2b23, 0xd8f111fae9310b79, 0x3099c75c18483531, 0xd114bd91d4c5827b
        .quad   0x481bd3073b67d140, 0xb8e34a89de8b7b0e, 0x19f5428545aa367c, 0x8036cfeac4ef502b
        .quad   0x331d9438e4384702, 0x068311a1efdfab13, 0xf2c88dc20b3f6beb, 0x590e7caa9ceb71fe
        .quad   0xe5b9da9ee363959f, 0xbdce45e107e998b1, 0x0321e91695fc6037, 0x731f439f90fff013
        .quad   0x0ffc867e0ff649c9, 0xffd090a88caf2569, 0xc7c2ea8767a80158, 0x186fa5fd97807754
        .quad   0x72ad16022b8f98f6, 0x7776417c1af2a25f, 0xb2750ac6faabd81f, 0x7cd0884ac365448f
        .quad   0xb036273e32b8a919, 0xa35a661afd7e98c8, 0x4e101522f0f5f8dd, 0x5e81252b856d51f5
        .quad   0xb5d6f78a66d12096, 0xcc0c12b87d2e46c3, 0x57fec4896e4ac009, 0x125dd4edcb32a74d
        .quad   0xe0bd197c2a413c1c, 0x5178d47f79dd68d9, 0xd70cca0ceb53b5dc, 0x7c3178b8f252fbc4
        .quad   0xebbd90e632c6c429, 0x9898dbdda12428a8, 0xa3686a65116a2b2c, 0x26e8c975efaee013
        .quad   0xbff6a38eb82e4f86, 0xfccd7d7c4c741003, 0xb33c574bdfb58664, 0xfbd98c34d62d7cb2
        .quad   0xb44a4cb7b327a650, 0xdd854f8a7d4e31d4, 0x720f5ec4ac517d5d, 0x9503fdc996f6c41e
        .quad   0xe902047772d62900, 0xb2c16acc87875ea1, 0xab20694ee3d8812c, 0xb73e909b027dcdc4
        .quad   0x72749484c352cd32, 0x341deb2485c57e59, 0x0c187e5b603c6790, 0x0db4d92b442583ff
        .quad   0x917231c77d1ec83d, 0x68fdaaa9231d05fd, 0x74fac0487854bbc8, 0x586cd4d690cc50ae
        .quad   0x0c080c0c0f191b1b, 0x181b1e160c091713, 0x0a121f011b101817, 0x021d1d1f1a100107
        .quad   0x180a16171c080602, 0x190804000d141612, 0x0d1e000f1d081f06, 0x07120d0e03010603
        .quad   0x150b191b16131c00, 0x0302090805020218, 0x0a0b0c1a1e100300, 0x1e070b1119021b11
        .quad   0x111d011e1a1c1610, 0x15071c0f1f1c0a07, 0x0c0d0615031d1216, 0x0a1f010e09121d15
        .quad   0x4868d0a0c8d82820, 0x601050b82028c868, 0xd8a078307880b828, 0x6068c02088603080
        .quad   0x40b8a0f020608888, 0x30f8e83848b048e8, 0xb8c8c8606030d0a8, 0xe038982080f8e8d0
        .quad   0xf820e03838a00068, 0xb0d8d8e84008d820, 0x2878e028a0589068, 0xe09010a8003858c8
        .quad   0x90f838a8e8e8b030, 0x7088c860a028e820, 0x8810e0707058d858, 0xe860387068d08820
        .quad   0x96efd9db82717290, 0x37f00f64533a27f8, 0x87479c0d72f3219b, 0x9f2df61532a49252
        .quad   0x69b6f0d08067c8b5, 0x1d3505f3f91b1ea0, 0x0d7f7592dbe5ed2e, 0xd30c19695e421081
        .quad   0x504f57895d1ca35d, 0x00b77ac0a8429496, 0x5dffafc2a87e34a0, 0x26a2259d4fe64e86
        .quad   0xecbd18c45580c77d, 0xdd23e1a13dc2e3d7, 0x71df180c7628f070, 0x16f34ef4f814f264
        .quad   0x1c28e97e8a8adc91, 0xfdfb6ba5a85bb9a1, 0x40f85769e3a582bb, 0xa8a1705192b0617a
        .quad   0x83745b43b9e7ea98, 0x00c62476d3da984c, 0x34424eb0084fc499, 0x07a561b29bb7360f
        .quad   0xbf769ce35c464d45, 0xe51d8a01fb639f03, 0x90f28423c261393c, 0x4cee994a7169132c
        .quad   0xf073977fa0847f11, 0xc7c3be8a2fb46d74, 0x3b1c6f886c4e8e99, 0xf7bc7f767ec9535f
        .quad   0xe5454c64735060c2, 0x4cd88d393d60cb37, 0x124d7682a509bf69, 0xafc6dc36b1ef18be
        .quad   0xae51c56dfdc94b6c, 0x2f3e0bdc4c0096a6, 0x07d74ddf02d66689, 0x2ef0c74c449a4e27
        .quad   0x67dfe227660f1fdd, 0x1b26a543bda6bf34, 0xb2ffba7cf4682d65, 0x6d8a9e654858de73
        .quad   0xe205f12464c4aa04, 0x52fdc2e712b82160, 0x664fa3a459bd5c3e, 0x54f74f92b160e916
        .quad   0xdc703d935c4c4906, 0x5249ae1e92a5c5ac, 0x0d20f44475220f9c, 0xfedc9855aab1573a
        .quad   0xe195a98bcfbc97a1, 0x28987df70512be81, 0xf67c515b582b9435, 0xd820d758497dac2b
        .quad   0x3b1245226f0e4829, 0x16ad1c8a63eff505, 0xfdcc77d0e12a4144, 0xb721e602d533d8b1
        .quad   0xdd6549959a586eb4, 0x8b82be8eec3e31ee, 0x57b11aab6337d936, 0x6324781e494b6be1
        .quad   0x0e6f83ba71ca7324, 0xc37fd73e5a6cba47, 0x93e0bd95010c4845, 0xd093ab0ab7b5b473
        .quad   0x36e19db6a2a19ec0, 0xaf27e0baeae8433a, 0x2e70c817230143e6, 0x303b1665a160939b
        .quad   0x9e9d31932f248b57, 0xd3e1f4dad09eedb1, 0x0893eb77c4c2bbdb, 0xd118f968936141fe
        .quad   0x089915d460d6967a, 0x267a636cacd41968, 0x1b184ab90d345d70, 0x937d71e71fcc55ae
        .quad   0x60b3c8147ce73e26, 0xd4920300edd2778e, 0x2a20004dd13cd1bf, 0xf1c1105ef9f15c3e
        .quad   0x13134415dd549847, 0x4cce797b00a63349, 0x4143b0dde8420973, 0xc50b4389da813828
        .quad   0x47b06086a69bcf5e, 0x817338e9ccdc76b6, 0xcab00fef0d3d691b, 0x94046e8ca3a2f8e3
        .quad   0x5df33ca8daa45181, 0x13b65d21277d7b5e, 0xf5d95a1fbd85e803, 0xeb5dbbfa2dce53c5
        .quad   0x0108090a0c0c0702, 0x0d0f0401000a0306, 0x010c02070102040e, 0x000e060d03030309
        .quad   0x0a0b040c0f080c0f, 0x0d010906080d0603, 0x0401080d0a010c07, 0x07060905080c0b0c
        .quad   0x0808030f0b0a0d07, 0x07040e000e0f030b, 0x030d090800070805, 0x0403000b0e07010e
        .quad   0x07030c0c05020802, 0x0d0a050b0600040c, 0x0204080e0d0c0a0c, 0x000a080d07050c0d
        .quad   0x98d8500830f0d0b0, 0x20f880b0b8a05008, 0x3888f8688070b098, 0xc0902868f0401860
        .quad   0x48c01050d8d870a8, 0x9808b0c880f02800, 0xc0d0107078204860, 0x78a828d8a850c8a0
        .quad   0xc000e0b8787038d8, 0x08589090a8a830e0, 0xb0a0684858d028d8, 0x0088502070f0b8a0
        .quad   0x60283870e07010a8, 0xb0e088e0f8c83020, 0x9028488010f0e808, 0x30305858f8082848
        .quad   0x31a32f98002cc65e, 0x78dc22fb97e2435a, 0x16a6e04761341f6c, 0xe88b225043487316
        .quad   0x5e84b7c7b0ee1b82, 0x402cb3efc1536a12, 0x8fb66e5897c69587, 0x107a00809a5bf829
        .quad   0xad571559f0b9adab, 0xb61c00c2902d6725, 0xd955b50633cfa949, 0xee0d7ea22f7d582a
        .quad   0x9a0c7205a78118e8, 0x8b5e5597ffe18e09, 0x4acd1de7e3e763fe, 0x0204ca21d43761ff
        .quad   0x0097b331ea2ae5f4, 0xb9ad0bfa4a0bfb17, 0x47e4000e625c39ec, 0x9a0744afa0c9dfa7
        .quad   0x7a105b38b5235514, 0xd2b2891bd345fe7d, 0x7e228212ba484dec, 0x83f9fc81c145c296
        .quad   0xbb9188da707071f7, 0x937faa10926fe0ca, 0xbd0836fe86f80b9f, 0x2216919cf527511e
        .quad   0xdfe713683a42d709, 0xf5f249d2b1b823e1, 0xdc44b255876c02d5, 0x847f502e1b088acb
        .quad   0x8d0b982d242056f5, 0x5a1ace8e036d3073, 0xca0553cf1c6f06f5, 0x3584e194f0225cfb
        .quad   0x85469588758eef38, 0x60885af3b8d4d504, 0xb552f54abaf92fbb, 0xb4664b65113498a2
        .quad   0xe0b5f7e0669da1d9, 0xd150a21be47e1c82, 0x40ffec8a5c7dbe81, 0x967de7b2def379af
        .quad   0x17653d544eb80660, 0xb1335bcb3af0ac4f, 0x84e5a3d7afbceef5, 0xf51fa5a7388b8427
        .quad   0xea4acf5033efcb69, 0x87c517f46204e620, 0xdec69bedbea9dba8, 0x309ea15fc88409d7
        .quad   0xd8c0ffd6e4e94fd4, 0x1e2210b6487f36c6, 0xc1ccacc2b4c3f48e, 0x1be1e36ef9f219ad
        .quad   0xac6954878c837b64, 0x82cd115552634409, 0x42e6359c53161b28, 0x0160dc89e455d795
        .quad   0xfbc142e4f8926c35, 0x9e32b43856b0b163, 0xd3b58c2998b89e8f, 0xc4f4b32a7a3fa859
        .quad   0xaf364c34bfb4c1f0, 0xae4d120af1073adc, 0x221ae1d26e5cdd79, 0x918065ff5712789b
        .quad   0x4bc5a570b70ef2e0, 0x0cb138ffffaff3a8, 0x521e6b5959847503, 0xc33676cd06935ebb
        .quad   0x32e41eca8b0f95f0, 0x2648784e83e6dede, 0x48004ca0b536a3eb, 0xeecd6fe17cb9bf3a
        .quad   0x96c280bb85f189aa, 0x4f656125233c1e8f, 0x26406784d73b2d36, 0x04ac3fc9957ba517
        .quad   0x02c39f371b1ce47f, 0x7fbcb28a706a1078, 0x1bacbfb05d23642f, 0x32bce416c954b8b0
        .quad   0xe4a90b6f2216fe8c, 0x2377041a06a62ec9, 0x4db150a3b42b586c, 0x43e4606d52e12c6e
        .quad   0x257bfa42be76d110, 0x662630fd935e2f0a, 0x7434ba0adbedd42b, 0x612f7741fb2a9b27
        .quad   0xef660f76ada09110, 0x953281fc9cbae4e3, 0x4ed5771039481ba0, 0x79816486bc0b74f2
        .quad   0x19011c0f041b191c, 0x1d10140916100501, 0x0219161d051c0411, 0x1a11120c0c161f1a
        .quad   0x1311180b130f1611, 0x03101c1c05141918, 0x0406121f1216100f, 0x04050d0a0918190f
        .quad   0x19160d0b19091900, 0x040a1a100c0a021b, 0x001d1b1a0c190203, 0x1c101911171f1914
        .quad   0x081d1c1b1b010b0f, 0x071717131a140f1b, 0x0715131c1e0b1004, 0x00021a1310071d04
        .quad   0xc8909058a0780810, 0xe068c80808701840, 0x5868a89808b0a818, 0x7090307008083838
        .quad   0x58b8d04888902890, 0xf0e0e088e8e86040, 0xb088b090b8b8d0c0, 0x98f8806828a8e808
        .quad   0x2878d0f8687860a8, 0xb8987000d85078b8, 0xd04078a83080b058, 0xf8d8180878f030d8
        .quad   0x50d008c88088d858, 0xd840c098c0e8c048, 0x88a0f0100800d8c0, 0x6038d02870989880
        .quad   0x8480097159a94232, 0x1d17f535197b05ae, 0xf26c6fc860d346d9, 0xfd94405dd3c61e26
        .quad   0x5411c8b06c480a24, 0xea305716f60b3fb3, 0xfb1bd888f40b45c6, 0xf651acf8260d3a98
        .quad   0x2381d78af12a904f, 0x8c95d00fc90d2c5e, 0x2785f7a414ecc59e, 0xacd8ba3b83c7b3d9
        .quad   0xf45293cd44ea96da, 0xe418ec12b2cb7e3f, 0x240e89dceeeee6de, 0x9f6350cf14fe4ae5
        .quad   0x34c52b4f38eb16db, 0xc7bdd166c9e9e50e, 0xd71faa76cf558965, 0x88923b74fbb4fdab
        .quad   0x155011ca88e7de77, 0xd90ec4b2cb84ddc2, 0x87ed4e7ebd4d148e, 0xd19688e072cb2871
        .quad   0xb3515d223053167e, 0x86ba21febf757f8b, 0xb13dc70537087539, 0x2d73fd202be0dc05
        .quad   0xebd49b64ca929ab0, 0x2406600b8f21a3cb, 0x6a56b941db8d3d24, 0x3a7df4a68745e9a6
        .quad   0x1cf35d90bfa5cbf9, 0xfeba8562935878ce, 0xa26c218941dd4d5e, 0x58c17b67e808bd7c
        .quad   0xfa40f0c4ba730869, 0x6cb5cf4fb6a36c6d, 0x36c9b92ff8610230, 0xaa2c1a3c82300a39
        .quad   0xe44943ecd771370f, 0x974793a14b16ea65, 0x2929e5e47d3d7876, 0x8fe77fc120f9d6a1
        .quad   0xacc5fae22b0da2a7, 0xfec2afcdbca19935, 0xdf335f6dfed8711c, 0x51c451115b210351
        .quad   0x1468ba4dbcb42e03, 0x187a6a5a39ef04ca, 0x29f41043745d064e, 0x52fecc0b265cb68f
        .quad   0x4f54e2590d51710e, 0xbca359e6aa5fe44d, 0x2b1cd62e91c42cc4, 0x12eb3fb6baf351ae
        .quad   0xba30a7563f9c9565, 0xd9abc8be2a00affd, 0xb161318a9739dbda, 0x9e8b49f9bf5ce493
        .quad   0xbc683ba75f237eb8, 0xf5cdfbbfe099b636, 0xb4da3075329aaed6, 0x4359425fb71554eb
        .quad   0x974cacbad8830000, 0xa659e0e91b0cdf5c, 0x80f8b54f6d9ac14a, 0x2faa3c3d7807d413
        .quad   0x0026dc8cd08ad150, 0x7eec1e89171923ba, 0xdd01a7829a77f4e8, 0x84105e97ca05041c
        .quad   0x3bdc6475d42e5304, 0x0a4fa92eef3dbdec, 0x8809db662a20f627, 0xbd0cce7d097ffbf9
        .quad   0x981ba03bc4293592, 0xd6b715c3ff39efec, 0xaf7defeb73f7c96c, 0xeb6d31e6f04eeb02
        .quad   0x42efa4acf7ff9e95, 0xa4201b681029322c, 0xdee80c39498be92a, 0x5c914cb72a93326b
        .quad   0xb1bd24a61c1e7063, 0x53657826a396f7fa, 0x2589b80ea1a439da, 0xa61698e5c1ccbf65
        .quad   0x89f67cd22782c3ad, 0xa49de8c720601e51, 0xf20debe5002faf55, 0x52af85e748322340
        .quad   0xa0b87cd2bcc34eb0, 0x6a0c08358fc0e2aa, 0x9cd0c5e984846162, 0x0411d50b7f49110f
        .quad   0x1d0a16121501121d, 0x061b12121211001e, 0x1b00181302030216, 0x0b0306151e03000f
        .quad   0x0c161b011c1a0e03, 0x0b100a0d13131210, 0x150b0100041a1c07, 0x1e0d0200191c1812
        .quad   0x151b02141e050b16, 0x1c01160809180a07, 0x0715091c03101902, 0x1908050b0516160d
        .quad   0x10131400160f0d01, 0x101401121d070f03, 0x0616160e0118170b, 0x12161300121b1b04
        .quad   0xd0a8980090909098, 0xd808205080285030, 0x0010482860d0a808, 0x001850b8a8f87890
        .quad   0xd8189860a0c0b850, 0xf8a038a0c8f8e8b8, 0xd0e0e8a040d8b810, 0x500078b028905018
        .quad   0xd068687038904090, 0xc0d8c880387870d8, 0x90c8d87810a0e0f0, 0x10488808e8c8f858
        .quad   0xb0206840a0b89038, 0x1870b86000c8c0a0, 0x380840c8b8680848, 0x1828f89880a8c048
        .quad   0xc396ca43f44e6e6a, 0x8f1049aecc4e2a10, 0xcd91aadd9ce8f4ef, 0x234045049a7c8663
        .quad   0xfd7e895c007c38ac, 0xf39c5afe23bc97b2, 0xf6e9a890fe523e0b, 0xc7049bcd24eb2ecf
        .quad   0x5ca7b0545231f20b, 0x743d1b021180ae91, 0x70390b65f4842897, 0x83db325a1081233d
        .quad   0x86d5972d541c656b, 0xf0779f875607fb01, 0x9456c98b7aa56c72, 0xe7bca86dfeee0217
        .quad   0x8480fc7967bef3ca, 0xea536ebb1dbda78f, 0x3f94f80711813c83, 0x00d6203ea6846abe
        .quad   0xd0193e79d3c5dd33, 0xb52b60eba464bf07, 0x852010910f975af9, 0xcb74224a2691b93d
        .quad   0x4c3a98d6ef2bc191, 0x488ede6dac27dbaa, 0x45507fa0b9455cd7, 0xdc329b4c8a3b1c6c
        .quad   0x7cde68d6a489ae58, 0x08bdc439662ac4f3, 0x63593ee74b6d192e, 0xeb143bf97215a8ae
        .quad   0x5be14c2953ff33e2, 0xad1d5958934ef3a2, 0xa787e851e6b8516e, 0xc9b151ded4c3b7b5
        .quad   0x9b97f739319eb0e5, 0xf82de984ab274a1c, 0xc9d3f2a78e3750ad, 0x7d70211bf8373a61
        .quad   0x2f1686126896fe71, 0x96fee7fee7427847, 0xcdafd94956a2750b, 0x159a343a5148dc85
        .quad   0x710ab45603500f2c, 0xe48f1d51cb887744, 0x2f959fb64eefa0d3, 0x4f2139c1fe9cfc25
        .quad   0x918eebe808ce3a19, 0x4caf71ebd7b19d0f, 0x59312983d872f9e3, 0x948d8a23b4dff415
        .quad   0xe7b0ca7f15b3127f, 0xf20d65692a0d2024, 0x3c44b9b832ad1319, 0x2ac3853813160ebb
        .quad   0x0279ee9652308cfe, 0xcc2a4c44cda513c1, 0x5d70a99f85c37a06, 0x7b62c461521c3973
        .quad   0x77f40b4bff3e1b34, 0x6ac5a56b4abbb350, 0x4e812e7eb24cd786, 0x9322ef4259835790
        .quad   0xbf4c882c362c20b0, 0xdcb6f5f0c6fbdf7a, 0xcc24e6295e411d97, 0x22c673f1efdc089d
        .quad   0xa2555669d48ccc4e, 0xeecb846ca6200341, 0x330c54be71e7d964, 0x4fc87bfe6b5176db
        .quad   0xe3a27f027c06093d, 0xd051b118431e1362, 0xe35e241997479888, 0xa974ab95dca95118
        .quad   0xddc6fa9417cfe7f6, 0x9218988b5bbbfdbe, 0x672bde2dec99eb6f, 0x6472a8c957390f08
        .quad   0x10d6bf81a49debd8, 0xff874cb054b438b1, 0x12090ae12590ca34, 0xaf8da755a860e5ce
        .quad   0x2c273c45a2b8534b, 0x631ffbcc8513e067, 0xa08b191f5fbd97d1, 0x133f5d13d50aca7c
        .quad   0xe0870588da82cbf0, 0xd51569f7150a2232, 0x23172372577beec4, 0xa86033c2474b091a
        .quad   0x478dbb57025c7d9b, 0x28810469fbd8c8d2, 0xb7c53327624de26d, 0xf6b81c973e579fe8
        .quad   0x12170414090d1300, 0x1c01110f1f07070f, 0x0408131915181c13, 0x0815000413190013
        .quad   0x1a191a1a1e140502, 0x0a0816080a061e1b, 0x0e17040b121e1408, 0x0a0b1015000f180b
        .quad   0x030c1f1e0d060517, 0x050a03151c03000d, 0x140d1716151f1b07, 0x0607101115111917
        .quad   0x06031407131b051f, 0x130b150615190c01, 0x140c0a100c011b0f, 0x1d0f1715151b0b02
        .quad   0xf8b830a820b098a8, 0x48082058d0f84898, 0x706848200060e080, 0x9040288860e00028
        .quad   0xa8487098c0004018, 0x90386800b898d8a0, 0xf0405838d0c020a0, 0x38a8003878402060
        .quad   0xc010800030b04000, 0xd050d078681098e8, 0x801060c848f08878, 0x500898f880981038
        .quad   0x30f0a050f880f8e0, 0xf89040a878205840, 0x804878d0d090c810, 0x58a08858e818d870
        .quad   0xa8fa8d203924bc10, 0x7256e87851d8a30a, 0x32de2cb3657194fb, 0x844f058f73f1e461
        .quad   0xe35aee940e16fd93, 0x364318126786de71, 0xc533a7c419cb5990, 0xb128af2ee6f21db5
        .quad   0x8cbca09dea0d21e2, 0x54a1acb54f7d8079, 0x2d84e9c64e61afd7, 0xdf2b395d7da7cc6c
        .quad   0xe8c5e98e4536b5b0, 0x0220117975722b37, 0x6b43a771fc664ce4, 0xe7345ad6a00a1260
        .quad   0xb6d1a98ff782dcd1, 0x928922e2bb2f0e61, 0x473bbf8a09f83b71, 0x07e6067db9622417
        .quad   0xcd1ce3cb610ee298, 0x9663b4dbdf3c1ae1, 0x4cba4226f42d0b12, 0x68b216ec72cc2826
        .quad   0x0851bc7075d309f4, 0xe85c7ff3ef783c4b, 0xa4fff6dcf0c490ce, 0x912ce87af011f3e7
        .quad   0x272409133052bfde, 0x4342c6db0c84971f, 0xd896dbb8ecf1d9fd, 0xcff8f9d2a1543887
        .quad   0x7e1d2b018e0f736a, 0x45699d4deda3e8cf, 0x1e573349881e3315, 0x4de5a2ddc3b614fe
        .quad   0x225625da5f266ce9, 0x4b5f9cfb8a86197f, 0xa93f81cff14293d6, 0x123114f84e1bfb0d
        .quad   0x77bc11a13e2326c0, 0xcb3887febf394c16, 0x072217d3b197dcca, 0x0ed542a9d46c4ab3
        .quad   0x0f6c07d3e30c5d9c, 0x8bc03b3122cc55bb, 0x0a057b1566520518, 0xc14fbbc9b1305b02
        .quad   0x7b73cada5f012ea9, 0x0394190ab5b4b914, 0x3db726deee092eb1, 0xf16e06e05433a166
        .quad   0x29c4e08823771486, 0xe0e4418be9d8c341, 0x76904b427be0ec78, 0x08b1c88ffa6c9e89
        .quad   0xb5fd44ff0b7d17f0, 0x8ded86cc378f253d, 0x0f8fbdf8608d03d1, 0x1fabd8c09991259e
        .quad   0x7b349a5a76532cd3, 0x78f399bd4555fd4b, 0x7ade2e2fcefcda44, 0x03ba8b6cbfd90a4b
        .quad   0x3a7121ed8cbd66ef, 0xebe86a33147db6f3, 0xb92019617331c7a0, 0xb93e840fe98515a1
        .quad   0x39040d0a7621f375, 0xc6d8ece70e207ce1, 0x378dd04ff0374d7c, 0x39ea2c527d52c83a
        .quad   0xb32fc025f4a45cf0, 0x096d76e59d297c14, 0xb17f778388884c01, 0xc07a7c8b4428c315
        .quad   0x47f1906e5358b8f2, 0x480bc2437ea6b913, 0x1cd9eb4b0cac3fb1, 0x6865ee8e769c1309
        .quad   0x971bc69063aadbb3, 0xf98d20e5bd8b9b9b, 0xfc8fd4eceeb3cb7b, 0xeac68862fdca5a3e
        .quad   0x47addfffa1db43eb, 0xc55d0a54b5932756, 0x1bcc78867776479a, 0x8258db61398ffebe
        .quad   0xb0b85f6ca411c9cd, 0xeacea9a49930f432, 0x4df0d284561e6c2e, 0xf79ecde79fecfcc0
        .quad   0x3cc7bb2c5f6bfe71, 0xc73b1693deb109fb, 0xd2189b2f1d04575b, 0x69b214491c767882
        .quad   0x010e1f09010e130d, 0x1204140a06150a17, 0x1515090f0a041a09, 0x1b081114130b1906
        .quad   0x07031a0d18100312, 0x0b10040f04180319, 0x1207121b171f0d1a, 0x100e020619141c0a
        .quad   0x080c040a130d0e09, 0x130b0f1711151f18, 0x1c1f1b0a04190e1c, 0x0e070012140f0a16
        .quad   0x140406100b0b1e1c, 0x0d1d010e181d1f03, 0x181c151c121f081d, 0x0c1700110b000418
        .quad   0x8850181080d810e8, 0xe85020883060e0c8, 0xa8c800a890301828, 0x3070f028b890b030
        .quad   0x780898c81820c048, 0x1098687010682008, 0x0028c0a0f0583878, 0x6008c8584060c028
        .quad   0x1848e050c8889888, 0xe8a090b008280038, 0x68006800a8a06030, 0x6038e8a000e010d8
        .quad   0xf000e008e818f0c8, 0x6880d04860380098, 0xe808507868587870, 0xd0e890b04858c070
        .quad   0xfc88003c4bc8796b, 0xda875213485e66c6, 0xa9fd9e01da93f713, 0x95e143aec22427a5
        .quad   0xc41665a92490a942, 0xccc5e9bf52dc2014, 0xbf59d48ea43fe7b7, 0x154fe2e340ad94e9
        .quad   0xaf340c55857f39b7, 0xa18c93ee49b85ca2, 0xccb9bb3dd42888bf, 0x9e3ad62c82dbf445
        .quad   0xf8edd96f12acc9c5, 0x631e677ed9b1edb2, 0xdebe6a59782cc515, 0x7e0f18aaddaac99d
        .quad   0x086e7372fc89c55f, 0x32cac9c8ac80941a, 0xe4bef2e594d699e6, 0xd9e3269dfa034669
        .quad   0xc3f2fd8cd3319e57, 0x12454d0278b2980c, 0x54c2662c05da4c51, 0x2378057bc0377f60
        .quad   0x47f6b764ddc577ec, 0x7e8da63e92dfff6f, 0x2d714f53448aa60d, 0x56711b4b7e99863e
        .quad   0x19c85be5d1d4d617, 0x78b9bfce045fb8fa, 0xc146698c343fae80, 0xd632e3131d7ec8c9
        .quad   0xcfdb11f967bb4f67, 0x752b2ffd14ff6e2a, 0x3ad9e58010e25724, 0x6195eb59bbe6f23c
        .quad   0xe3b7221cd1fe0ec7, 0xb178f861fe67fd01, 0x94f3b27be1786463, 0xb17774d7f4428d81
        .quad   0x3ef1ea437a7159c0, 0xc30d1d6e391851df, 0xf2c83ef46d914390, 0xfdeb565371da72f8
        .quad   0x1a63119a4d757d2a, 0x105efeee6f5ef0db, 0x0813603d2c2208d3, 0x730bfbed8da0cb04
        .quad   0x5a649412e0817e75, 0x20e21dbe42ddebfd, 0x463100cb312d41fa, 0x75baf105d98bfc05
        .quad   0xe5202b40529321b8, 0x8d0b96d1fb3c0004, 0x047b2282c356a5e9, 0xb2de4a7f47f8e251
        .quad   0xc2d23edce2cbc67e, 0x22e98b59092d0b80, 0x64547209e2303011, 0x9c3df71a6966a9b0
        .quad   0xae69e7128878ca18, 0x9178996192092c58, 0x43e283e9f139fa42, 0x5feb00e7fd63b89a
        .quad   0x383cf606d214bbf2, 0x653acc4f5e5bf582, 0x8e30548d0a5f8eb2, 0x06bcf00985ee4c9c
        .quad   0xd22caf7d4e115e61, 0x2afd49f245b02ca0, 0x6e71d05772dccdae, 0x3928e2bd6ad1491a
        .quad   0x5af569462a2da223, 0xb56ea2e553099ee5, 0x0aca265c2ce31880, 0x6b3f2c6e5ea5e270
        .quad   0xa1ad0c04bfd8f04f, 0x2f0dd528242e9ea5, 0x77ac6450ef31ab32, 0xec1a67d48bc43bb4
        .quad   0x0644b619278caa97, 0x0f480e5719b146b9, 0x4c31c49c8bce6815, 0x7a57ada9db68b0a7
        .quad   0x326a66d2a31206b7, 0x307960e43a0eb180, 0x59d4008c2d1d7ed6, 0x138b30e1a49b9bd4
        .quad   0x871189ce2d0e6ea4, 0xed1843f73084fd49, 0x3c196b34cc641c1e, 0xf3ed652a76532927
        .quad   0x5991fd62738c4481, 0x3a05f40d40d61580, 0xa0c9e03c30adaad5, 0x6f2c3a8fd2818093
        .quad   0x081f0803031d1312, 0x0e11051d19001104, 0x1a050a0a0713110c, 0x1e1c050c110a1800
        .quad   0x181d0f0c031c1603, 0x11111a1f19160e05, 0x1a070313181c0102, 0x1f0c0f1f071d031a
        .quad   0x1819050b06090a17, 0x0e07050118011703, 0x051d0c08101e1a10, 0x17110c070b0b010a
        .quad   0x06170d12041b1f19, 0x1c0408080b111603, 0x111012150810131b, 0x070708010e03071c
        .quad   0x70288048d0f0b050, 0x583838e8d0a8d0c8, 0x10b860f0d8684808, 0x081000a800c03048
        .quad   0xf02070a808d0a098, 0x304030e05838d858, 0x9020a06088d0d008, 0x0840f89870f0b068
        .quad   0x10d068e8f8b8b8c0, 0x6090b8e038c89078, 0xc0981860d07018b0, 0x6808a8d07030b018
        .quad   0x5898a83080b00078, 0x685830a850a8a848, 0x80d0084830c01060, 0x1880b090406090b8
        .quad   0xe0632f0b2d651d91, 0x409c309b0aa6108a, 0xf93f14a7ae05727b, 0x6d1f999d0bcbe6ff
        .quad   0xc6a5098f1ff58ff2, 0x473e3479cdbca614, 0x925acacb49e196db, 0xc0e80d0b23b00819
        .quad   0x45ec7767bd3432a1, 0xe2b4583671ffa565, 0x981465a19f291465, 0x9f74718f36c28850
        .quad   0x7a3fa86f9bc9853d, 0x81495fd4adcc4a9c, 0xa441ca0867864fa4, 0xd9e68c227a3c671e
        .quad   0xf30f1b357e1b0e2d, 0xe30c1a47db2950b4, 0xbb2317b0e1dd965c, 0x6da91ad33accf5d4
        .quad   0xb9a54cc7e09cad78, 0xc0c44d1368ef18ba, 0xdfafa54524d1a0bc, 0xd509f58bb06489f5
        .quad   0x7f607a6319909853, 0xbabe0f972450d454, 0x681d17cbdfb54d99, 0x2c2901863e2245c9
        .quad   0x43d5e7dd7610a0f4, 0x983a9d6f3ac89c34, 0xc61876826083c183, 0xbcfb7dca05cc9a57
        .quad   0x8e24b4951e01329d, 0x4784ae629d01fc9c, 0x9253d0f80ce78d6a, 0xf20b0be2bba004b4
        .quad   0x69f2a1175ce073c5, 0xa86cd1c31c48f2ac, 0xa91e1a58ee8fdd2e, 0x6e578a279c8edb2e
        .quad   0xb2288e270c3ecf52, 0x8b16d4bcbcb8a3fa, 0x69beb75910d67a31, 0x62edc18cfff0094d
        .quad   0x8ff8492b2a6fa187, 0x8ada994ccc596c80, 0xe4c0e488f1fba0a2, 0x6f53184ae3acd520
        .quad   0x1a50906d1439ad12, 0x91c2b2546f405089, 0xe5b6d9b5b871dd46, 0xa34004b00bafbd7f
        .quad   0x5e5a88959a74bd05, 0xc7ee371f5ee1a0af, 0xb712a29a93bc6242, 0x4d54eca7d19b2fb3
        .quad   0xbe38bb5cb614937b, 0xbed2b545d2912bbf, 0xad32acfdcfbe3277, 0x31fbdbd13c7c0929
        .quad   0x91f30f6264467f19, 0x4713cc0398faeacb, 0xfa5d858c85ee9b61, 0x02ffcf7c47f0c117
        .quad   0x9f893c4a0d351a71, 0x38556ad086b28628, 0xf525bddbf517a911, 0xcf77c0905417a562
        .quad   0xd20fc1f9a1996fd4, 0x8251cac07ae8a1de, 0xf2751ac125008f3e, 0xdd203b78169a7a66
        .quad   0x79664030f00dc3c6, 0x0d832142f7fda0c9, 0x9f69fcd107675907, 0x91c0d7aca362e759
        .quad   0x0e1303e3ec4288f3, 0x1d4c7c4734d02a96, 0x408dda8a6b697b44, 0x4c429bf6ed45fe69
        .quad   0x1cf5e4660d806f96, 0x8e28eb63f5cb6c56, 0x8b48b81994e2a450, 0x345a89e64c37ddac
        .quad   0x668fa51446ccb166, 0x8aa7896bce678e40, 0x27eb26f79bdc16b2, 0x088245ad4171f8f5
        .quad   0x7c2206179bc33559, 0x9a3c48270ee8916e, 0x33553661c779a6ed, 0x2deeb18f40d99a3b
        .quad   0x391b7b5ac21bcb39, 0xcbf86e6fe4f40599, 0xa0c36fab882eadc2, 0x8b4045998e595f36
        .quad   0x0c10191f16010e16, 0x1c1c08110b081601, 0x0a1d08050a06140e, 0x19011f09081d1e17
        .quad   0x031c1d1a06121104, 0x0f07181905031413, 0x01160401040e070f, 0x1805080b0902100e
        .quad   0x1715051713010501, 0x061b19141e160e1d, 0x190903021c140404, 0x111f0c160d19101c
        .quad   0x170a1611131b0c11, 0x070d111f1800011c, 0x0900150b1e1b0b14, 0x0a0d01091d180719
        .quad   0x1890488808e0d000, 0xe098007878009858, 0x386060f020b82860, 0xa8507000300098c8
        .quad   0xf050885838089850, 0x98e090e0d0805858, 0x600858c060b0e800, 0x60f8180008c0f870
        .quad   0x8028983028c8a8e8, 0xa008083878408838, 0xa040d058f00030b0, 0x68f80810b0d0a0a8
        .quad   0x4810c068987848e0, 0x307858e038c86060, 0x48d0284010f008f0, 0x10e8b8604008d820
        .quad   0x8d6039f6ffb23167, 0xc903187698f5f459, 0xbf3accf821ff6d24, 0x242a62968a72129d
        .quad   0x91e86e9b8b615d94, 0xfd79c355a7ffeb3d, 0x43b9a9caf93e6fc8, 0x4e4ab8cfeb3c7b94
        .quad   0x425421e530cdc073, 0xbb43409d45f194d3, 0xeaa9418723c4bfd2, 0x51539d575d6377cb
        .quad   0xccecbde7b62598a9, 0xe9e597db7b02aa46, 0x31fe0262003d9ea5, 0xebcea6af4c382ec9
        .quad   0x4d1dd40b8344a5c4, 0x5f0f4e088ea66118, 0xb9937cb05c1fa253, 0xdff8f1d366a6429f
        .quad   0x7578df3dd485a83e, 0x335fcca01e20cb5a, 0x8f47663468a190fa, 0xad250412220ca22e
        .quad   0x90e872d1354b140b, 0x93f204e7e56243ef, 0x009a4abb9dceecd5, 0x71f95378030f985f
        .quad   0x07389ef35c26883d, 0xb895fafc23500611, 0xc32dbcfc50877cb7, 0x54da29204d73a7d3
        .quad   0x40609355110eb2c7, 0x0c1e4db39c7033d1, 0xeebc88bf530a88b0, 0xcc011ef737febcb2
        .quad   0xddec4935e2c79513, 0xf2d9dc9abc48097b, 0x6862627e877f7754, 0x8a775179286f2b07
        .quad   0x4e498ff4e747e2c0, 0x0b90980ea9dc39b9, 0x531ab6b2d4bc495a, 0x3c07c8afd7d58738
        .quad   0x376622ae301b0ae8, 0x15677ec3ef115c8a, 0x85bf2f4f9faee351, 0x1c21d6766a8058ee
        .quad   0x13ae07df74146ea3, 0x5d824ea6598657a6, 0x54f7828d43791927, 0xb5345f81bd3d95b8
        .quad   0x815fca3bff241fa3, 0x304c35e3c5834433, 0x19f9232b6c2258b3, 0x45f76f53e2b96f67
        .quad   0xcdd59f1b8ca876f3, 0x9b1dcc55fb9f11e1, 0x244f79305f6cce50, 0x16631e7099359847
        .quad   0xe9d134b964f88600, 0x1f729c9bc3d78eff, 0x7d57dda99a0fb2f4, 0xb90ad1afa086f986
        .quad   0xe8ebe2c4a0f6d5ef, 0x533667807a2ec07f, 0x5c93d0c500bb5bb4, 0x329752190fac917b
        .quad   0x4b5e47606d5added, 0xca2a1c419218befb, 0x433dfbed53e43015, 0x19fad618364c3afd
        .quad   0x730c21901d3a0102, 0x7cec7d64fe08b337, 0x6337b7c3baa1fa3f, 0x16b8de773e3f15f4
        .quad   0x5288be3d52b2785b, 0xd907e3cd2deae1cb, 0x15389806f353bab5, 0x2868e7b46b2951db
        .quad   0x139e809dfea3ece3, 0x098ecece84d389d0, 0x06e4673c02f27748, 0x1e8d36b14bed84dd
        .quad   0x3f83c0242d9e907c, 0x46ed38aa820273a7, 0x2f2d802ef360b01d, 0xfd68f7f37c6060f9
        .quad   0x64c8f2a30f399a63, 0x502c5f5e23daf038, 0xf13e31c9c618e1a8, 0x53012b6ce2504089
        .quad   0xf7553a1e045779fd, 0xa1718b2fb3261265, 0x91f01a7f70500bfc, 0x9c820d4a96933456
        .quad   0x13040915120b0019, 0x1b1d051907100f09, 0x0f1c17181e190913, 0x16040c030e14160c
        .quad   0x18101a171919050d, 0x0b0009121c070304, 0x020a191a13041902, 0x130817101901060a
        .quad   0x0e0a110519091e1a, 0x10030a031c151003, 0x1f0f010403101b0c, 0x1b1712191206010c
        .quad   0x071f09190b030c15, 0x1003141502051909, 0x140c0f12191f1e08, 0x0a101013030f1e03
        .quad   0x8060c838803008d8, 0x98c80848e8c8f0f8, 0x8830d0f0c88018a8, 0xa868d8f07868c8a8
        .quad   0x68801890d0b81818, 0x7860a05040e080c0, 0x78180860b8a0f080, 0x2858e08860402060
        .quad   0xd8504830685830c0, 0x20e050309890c088, 0x58887860f89010c8, 0x783028a8b0384018
        .quad   0x20b858607078d8b8, 0x1828909870302818, 0xc890e860f838d038, 0x404888b0b0d08800
        .quad   0x550266042048315e, 0xb9daf90c3c620255, 0x26217340d91c7acb, 0x4e75b5cc898004e5
        .quad   0xbfd3fb6e8c3a998e, 0x3eb8534a1b25691d, 0x8e4e7b024e5cb305, 0x8a3b1f0bacbafc90
        .quad   0xd695b74fe2113d0f, 0x91fda2f24b53d850, 0x7ac1e3ce4f224bd5, 0x329b6a14af422f44
        .quad   0xd91d4ffd0ecea895, 0x14ae2f13e931ce18, 0x6b1aff56c46c81bb, 0x037cd34900ecbb5a
        .quad   0xb886d54c9da34a82, 0x92ca83056910b33b, 0x1ec1b519d35348db, 0x56bffa024ae797eb
        .quad   0x768dbb22390570e8, 0xbd847375a62f7ea8, 0xa314ec754125b2a9, 0x6f1c16f78a5c7975
        .quad   0xe934f6dc5fd60dd7, 0x2070890916d15c14, 0x9f30385369898a67, 0xb140e90e418b36d6
        .quad   0x33a6147b09dadac3, 0x1b8326042dd98c27, 0x7865911250c90f36, 0x8ffce048a851f893
        .quad   0xeae96f08db3b244b, 0xa7c18bcce0ea497e, 0x8ac98b0a2bef7d36, 0x64b1f55dc8300339
        .quad   0x74c325370e7d5734, 0xaa8753f4796d2acb, 0x3c549c5f7b74e8dc, 0x0b23b090bb01a8e2
        .quad   0x7dfbed361b5892be, 0x9a7e534a7fcee95a, 0x8d1abe7c02d0ea63, 0x893e0f2c72f388c4
        .quad   0xda588e747add31ec, 0x3c52e0a6ba870536, 0xb132b6d63e2c9a2a, 0x87be9e9c2065cf46
        .quad   0xabbe606630c03a42, 0xb1c324053e09fb3e, 0x51652e453a80467d, 0xd2afa6032d3274a4
        .quad   0xc340ab77944a20f7, 0x283aae43fedbb0c9, 0xe46270160ffb6fd0, 0xd78f03aaa70a6a4d
        .quad   0xc4d9a5eaea005448, 0x28c64d87857e80e6, 0xa9601dae99b62e41, 0x545f6d33cc579451
        .quad   0xf5e5508104f2c936, 0xd50c3c381b6758fb, 0xb9dd6bd6f9a2fb01, 0x364b57eaa9cf67a5
        .quad   0xaf962bea28e78c9d, 0x314ce684f7579dec, 0xeb3f8a0d27360683, 0x7a9c262f36df2800
        .quad   0x2269cba7f679ced0, 0xe5a4ef54bb10023d, 0x1b8ae412ea659c2c, 0x66b4966704f59844
        .quad   0x292e1f9d09a83572, 0x95bf2c87560cf20d, 0x1667006f521ecad5, 0x3d0bf0bfb32d6dbb
        .quad   0xb4c14c6d5d0f96ad, 0xbc263b5038a390e1, 0xaa1ef291a82b9282, 0x546a9f765c1079c7
        .quad   0xa9bd3f46cfb0cece, 0x75d38ab222589e1f, 0xca7fdc035c6df1c6, 0x29bae5f5df4e7f59
        .quad   0x4b2cd54f725aeaeb, 0x7e0b98a5130f2f6b, 0xbde522f288ae6ea4, 0x5dabff62dfaf3c73
        .quad   0xca5ef6ccf730142d, 0x41bbf96754eea635, 0xff53c1f83abbe017, 0x7101c8eb299c095b
        .quad   0x38e9137461e6179e, 0xed27b0fc218ab641, 0x8d6fcc8ced0a61e0, 0x228a434ea73c6fde
        .quad   0x091f14140a0e011b, 0x0b110913100e1d14, 0x091814060b101f1a, 0x14030b1102011b15
        .quad   0x050d12031c191002, 0x1a100b1707121808, 0x020a090101090009, 0x10001a1f03181b13
        .quad   0x020d07130e0e0a1e, 0x14100e0105061519, 0x0f101d170c000d07, 0x1717100413070a1d
        .quad   0x190a000f06070f0c, 0x141a020f0c1c1300, 0x071e06090a161c15, 0x091e06080f100603
        .quad   0xa828901020007000, 0x4088a8e878580860, 0x2890b0b888a80090, 0x10a8f05828d0e808
        .quad   0x10b8088870c8f848, 0x58980880e000e8e0, 0x08d030f830f87800, 0xd8205880b8382008
        .quad   0x38608800e068c8c8, 0x181888d04850c860, 0x28b0f08098c090b0, 0x60e0689008c878c0
        .quad   0xb0581058b0b0d808, 0x4050d8a0b88070b0, 0x0078e850a0f8d848, 0x98905088d8601030
        .quad   0xb9d2363355b7477e, 0x015e703126026f70, 0x019bdbee5546396c, 0xa363d43149ed2eea
        .quad   0x6fc94f095fd5cb92, 0xa9be816d3a6180a3, 0xbba70b654ce93213, 0x37318b5fc87508bc
        .quad   0x5e716d192f809f9f, 0xef83467ca1a345ed, 0x848a8f2091513c95, 0xa1806924be95da73
        .quad   0x9ebd3e20e39f1d5f, 0x2506b3ce0cb031e1, 0xbfccb2c8363d83dd, 0xec0418abcd8ae6f2
        .quad   0xdb6ae20291abef34, 0xf2d21351386de39d, 0x5729e7896c27d477, 0x3e987ba28efed265
        .quad   0x9951e3b22c0f0cd0, 0x5c0966c4c6922ec5, 0x99bff1ed1aa47521, 0x203642217eb55d45
        .quad   0x6d9f0be02d21bdea, 0x704733e97a4f03cd, 0x09bae1167f48ce0d, 0xc07f7e6268d5e4ea
        .quad   0x2a83aa928fa193f6, 0xc7c6c0a881676ff4, 0x5237fae020aac9fd, 0x5cd75ecdaad2e869
        .quad   0x614228b38a4294bc, 0x9b9f9446c95fe93e, 0x7f0005e19e141f0f, 0xf14efc7be50b30ca
        .quad   0xcb7b8c9c9072f08e, 0xc7025808307915b0, 0xd75a81f742dbb695, 0xfc32180c30f1c107
        .quad   0x13d73b9dbd824239, 0x72d9ef7446af808e, 0xe9133321f5d2e85b, 0x598a1b84da8d3810
        .quad   0x3c88425537ae4599, 0x4ed4f3e11dc7a79a, 0x6067933cfc721051, 0xcf1b15457f404246
        .quad   0x2732a798d853db7b, 0x1ab564d71a966d69, 0xca9670d4e7ffd7e2, 0xc35e659c82578868
        .quad   0x8c2f27985e182a1f, 0x7e1914507fe4ed41, 0xd96db9a2c57f947d, 0xcb9f673768696a35
        .quad   0xcd6dd12091d476de, 0x96845fee5cb5da85, 0x90e2d09d21409c60, 0x6b60e2e29f6e5323
        .quad   0xc7f86cca6af45cdb, 0xe1da2c575bb98cb2, 0xc0f3474cc667f06e, 0x39837ef934b2337d
        .quad   0x31b263bba855f725, 0x9e28aaf46d9b8b73, 0xad787ab376c168a2, 0xcfb3605ea67cdac3
        .quad   0x42bfa9b3447d07eb, 0x965464a0a1e10add, 0x168ee9573ff020e3, 0xdb15884516216ab8
        .quad   0xf4c64becc38cdc12, 0xb6522c2bde29fcfc, 0xd520bacc9e5f8585, 0xbb3bcf891adb72d0
        .quad   0x8874447410bf5e86, 0xf671bb081c86bd50, 0x7c19309101352c6a, 0x18568493ecbeb396
        .quad   0x08d59f7e7a7fe143, 0xa90a64a571bdf609, 0x7fb45bc392ddc4a9, 0xb8837919a966e358
        .quad   0x68cb910763a534ee, 0xfbc00b8d531684a4, 0x31646cf47778b8fc, 0x39e50769e246b1ad
        .quad   0x23adb5fd8b168a89, 0xedd29a070fb394aa, 0x351dc722bd49a5af, 0x7a6b235948609d36
        .quad   0x2ba3321e90a4af71, 0xf1687fcc6d5ae825, 0x14fdeb6a2f809246, 0x595d1193877776df
        .quad   0x08130f09190c0505, 0x17120d041f130014, 0x1c1f061c1a081509, 0x0a171f111f171119
        .quad   0x01000e0b1f030206, 0x110f161607181c01, 0x12121a0b141f0211, 0x121d0513070a1412
        .quad   0x0b10091c1e050d10, 0x141d0708101b0008, 0x16120f0a0a090002, 0x1b14051d1a010c17
        .quad   0x000b070c061b0519, 0x0f130e0d1b021f08, 0x0b0f150e18170201, 0x15100b1f0310020d
        .quad   0xf82080c07888e840, 0xc808f0a800189088, 0x389068904020f838, 0x6880e088b8a878e0
        .quad   0x588008981840e888, 0xa070b8a89868a050, 0xd08820c8f8302848, 0x78c8380898e0c0c0
        .quad   0x88309060c8b83800, 0xa8a090d018901890, 0x2038789890883010, 0x0800885000787000
        .quad   0xb8407060481840c0, 0xd888b8f80050d010, 0x701000d8f0804090, 0xe860284060a85820
        .quad   0xf452df3616b24a2e, 0x054b70dd33ac5830, 0x7d4a16fc8035661b, 0xfd911477c77d2356
        .quad   0x326801f88147d88a, 0x44208e72b8c223c7, 0xd5a8b32426129343, 0x22905f59b5c95836
        .quad   0x9a7a95f1f7b6385b, 0x6aa3f0463bdfb34a, 0xc0b621037c84e361, 0x9c7dddc2f1a32151
        .quad   0x65955c1b7d9d26ef, 0x3de80988d6de1f34, 0x7e778ce382575b27, 0xd0613b5cb54a5a3a
        .quad   0x891dbe8d6e25ca92, 0x240bcb91be2862bd, 0xeeab6b8857ada1fd, 0xa4b933e0eca1202a
        .quad   0xf2bb6f4a8546ebf0, 0x7765f1f99518f674, 0xb9e7897a3f6f5eac, 0x394648226daff4e3
        .quad   0x298ef19802d1c082, 0x57cb834a6ba49c9b, 0xa83374e924fbd065, 0x4fb04462d0f7493e
        .quad   0xef5b823ed79d6ffd, 0x8696c74c5a8967d0, 0xcaa7747ddc8f1051, 0xee0900dc427bfc00
        .quad   0xfb8b676b6654ca44, 0x98377b537bcdce8e, 0xd6fe6de0403fd423, 0x352c84f85a0a9246
        .quad   0x076b0513d4e05f40, 0xae80d87a39e5ace2, 0x530a3423eed5f652, 0x95f873ce57e4cc70
        .quad   0x423cae222021df80, 0x035fe2491bd328df, 0x182c552f5eb50635, 0x4b6a6d39346dec75
        .quad   0xd0253ddc279e52d5, 0x03d7426b034dc8f4, 0xa4297e0c4f2979eb, 0xed0a406d26970ba8
        .quad   0xa3f1293b22a5f604, 0xfbf0e194b261c779, 0x96b8ad31c330ed4c, 0x8808f6cc9ae25f33
        .quad   0xbc83cdfb9d38332b, 0x5df50fe1d7b4f0dc, 0x0d9b46b7d702f337, 0x3bd3e5a54e506a7c
        .quad   0xfcaa2ecf05e1588e, 0x70e323fd1d4bebba, 0xae94b8f09f8f9956, 0xaf16dd916a258b96
        .quad   0x95585552fb50246f, 0xb508473f083e702e, 0x95a20525761d2130, 0x305d8ee2bd8f38f4
        .quad   0x19554d8f5ebad749, 0xdbafac0e8a6175f1, 0xb9ecbcf96c211eea, 0x754ee28d1e6faf7d
        .quad   0x528d4301ae9259a6, 0x538800419be3eaa5, 0x43f181531c6815a4, 0x5b5cbfab3de4d75a
        .quad   0x1030aedf8ba3d3a6, 0x075bcdad699451e9, 0x7dbbf4010b9f3cc4, 0xbfb3d2d4d98ac689
        .quad   0x20ed56a172b6f04d, 0x1343126fb057a995, 0xd320ddb81ee3d79e, 0x54ead02d57ab0afb
        .quad   0x9faa71f85e36b04e, 0xcf3fe6632bf7ebbc, 0x918d2a4dfd37a17d, 0x4b314787165395b6
        .quad   0x1453109c9c983cbc, 0xb9ee588b9c3a2b7a, 0xfe2cf0eda1873964, 0x6ef773b2c52fef9c
        .quad   0xdc563f6da1794b73, 0x3b67f8c7c5e46ad0, 0x759ab004a24a8553, 0x2fd00f2f58a43bc4
        .quad   0xc2bcfcc15e8400cf, 0x86fbfc68f367a015, 0x4a199ba18e840ee3, 0x4a04bcaa4caef8d4
        .quad   0x0b07070e0a0f050c, 0x030a030d0f050206, 0x0208030206020e0c, 0x020e0d0301090306
        .quad   0x0203020c04080408, 0x0e0b0b0c00040201, 0x0b0e0d00000c0e01, 0x0c0009050a03020a
        .quad   0x040a0b0203000109, 0x04060e030d020a07, 0x0a0e070d0e0e0007, 0x0f0c010a0c0f0201
        .quad   0x06020c0608010c03, 0x0e0c080302020d08, 0x0902040c0b0e0a0a, 0x0300080105010104
        .quad   0x988020d0f0800060, 0xc86038a030b0e8d0, 0x48f00890c8302068, 0x884060109870c030
        .quad   0x308860a0d0189068, 0x982090d85048b8b8, 0x10e87860a080c878, 0xf008d0f0f0601898
        .quad   0x30680870e0287050, 0x60b8c0c8c0684820, 0x4878986800a06800, 0x7838487870c840c8
        .quad   0xd09090e858f8e8e0, 0x2850d08878b01090, 0x50d850a070680018, 0x08c890e8f8184810
        .quad   0x084070f8f850f078, 0xd828689888c038f0, 0x1808a818d040f0d8, 0x40a0c02038708008
        .quad   0xe090b880e8483038, 0xc820a81888f06868, 0x2820b8b8406020a8, 0xe8501010c8c03070
        .quad   0x380060e0c080b870, 0xf0f0c0d078f8a8d0, 0x70a8b010b0c86010, 0x7080702068a01050
        .quad   0xd82878d038d850f0, 0x0098c0b0783858a0, 0x6078f000b098c868, 0xc82890f09890f8b0
        .quad   0x3161e2ca901d2938, 0x4753fd95b601039b, 0x5dfac6264e76f00c, 0xcb02f1993c82de07
        .quad   0x16793c5a32777222, 0xb9bd8bd3db62b4e0, 0x7ea911da30e45bb7, 0xfb1552146fdb43cf
        .quad   0x145e7fd0bd746952, 0xcb6ac0592f0b8e9a, 0xd2744d8c1590e440, 0xfc2ce290ddf64d46
        .quad   0xf05ad6c01e743d48, 0x07922763d1314a7c, 0xc006ef1b9c32ad06, 0x07dc8a3dcde7adc9
        .quad   0xd27fa32221619d3e, 0x7c9a37eab3036f0b, 0x5e8b3ec2c8ebfdc2, 0xc686409572f72ee2
        .quad   0x02afbe15c44965a3, 0x9ea11234726ed09d, 0x999effc50fd5c17c, 0xc31770e65d337c34
        .quad   0xabffd97aa48baf9b, 0xa49f1fa120bc4127, 0x321b9ba0532a1401, 0x62a8002d37eb1924
        .quad   0x2dcf7734739067af, 0x6732eb1560d6b87f, 0x0d6ab507986f147e, 0xa7faacff119993ae
        .quad   0x9a007b50317af331, 0xe9077f99fcffd1d2, 0x3e9404b6f78b39ef, 0xb38c25373fd88805
        .quad   0x272a9cfbbaeca0a0, 0xf65b4cda88db80b1, 0x1ed91b2a06a2a17c, 0xf6d9dd25b3195585
        .quad   0x94fc91ef104cc4b7, 0x0624c29f7f7e276c, 0x2bc62e6c1ef60c9e, 0x2d0b515be28a988f
        .quad   0x663e9e34d9dd77c5, 0xbd9375d801393432, 0x68af5714660cc4a7, 0x7309ccf964f77b54
        .quad   0xb02f5b6247a92cf1, 0xf6cb5ed54a95a279, 0xab0f80e5779d6ee5, 0x34b2259f202e6a0d
        .quad   0xe8203b08655d0fcc, 0xce389fd8b19f5be4, 0xd5ccb85ccd78a8f0, 0xae1d2d6df52f07c0
        .quad   0x04a0cd3b5c9c7b42, 0x18f48a3e48eac4d3, 0x40ecfd13adfe3dae, 0x6fe87f89905465f6
        .quad   0x5b1665fdd74e8990, 0x15d063062a39ae35, 0x11ba34425c557ea8, 0xe89386e9549366c7
        .quad   0x23b9e85729b0b1a4, 0xd30bdc652499a6dd, 0x05211d154942dc7d, 0xd99294625ec76ab5
        .quad   0xf5de284dd9860f6b, 0xa86c6e8fc05bb447, 0x3da6440afbe39219, 0x47b2721c8e9d28c6
        .quad   0xb2b97a527f939f91, 0x1532c7fa52fcd135, 0x9afb3ce4f424db19, 0x14ca50f6eda5487e
        .quad   0x69286ae98976090b, 0x108fef74d81e7b46, 0x813ca37195481845, 0xcce2e8c0d404d8e8
        .quad   0x070b08ada51a9550, 0x8db069f923cf5a6a, 0xbe49e6a8e9f99dbb, 0x7fbe216f3fdb82dc
        .quad   0x91cd4938aea3f324, 0xb208c4ccd01045a4, 0xe3a4ddb667edda46, 0xd88bf91ed81d7e4c
        .quad   0xd654dfefd67b43bd, 0x53d529b200278a24, 0x0947998ae716ab40, 0x3fca0b84e768ab10
        .quad   0x63c2ad5f58f509a4, 0x3e579346a7e6ce90, 0xe3418701cebe7e50, 0xc12a8249b4ab9c61
        .quad   0x56f9179cf4ae5fdd, 0xfdfaf5d3274b9eb2, 0xf59a45f6cefc58cf, 0x112f3e0f8f45aab3
        .quad   0x757796b47dea783c, 0x384b311e2e8fe222, 0x81af32de4a8cf086, 0xa14538099b9629f2
        .quad   0x7ec42c7564cb57d3, 0x2241cda2053b2542, 0x3892e63dab6f85fa, 0x6d8893625a78082c
        .quad   0xc857f7f5ffa3856b, 0x0cdf465d53692f8f, 0x790bb117ae8525e9, 0x894217aa7bf541ac
        .quad   0xb0da3dc2fe1068bf, 0x6310808c6822294a, 0xe49e3b88ca3edd3d, 0xe491b9581f3ebdf2
        .quad   0x785234392af3d917, 0xa5227b692943decb, 0x84464c3fbd500552, 0xacc80e6fef4e1ace
        .quad   0x3afe9e2b7ad63313, 0x417ee7c0cf484b16, 0x53b39cb3ad88280e, 0x111884c2784cc72a
        .quad   0x6874579c651b365e, 0xa13e3220035ebe02, 0x3a5f94855491301f, 0xd079b61471501f4a
        .quad   0xfc21dec85857a968, 0x11d2fc5bd245eb1a, 0x25c7920533741cdf, 0xc75ca1549434d6a1
        .quad   0x4168bf5ce9ea703e, 0xeb1090183f146a92, 0x66c212907614386f, 0x8e9a80e9cd5defc6
        .quad   0x5b15604635409157, 0x2d73c762573fd03e, 0x529b97231984f31a, 0x34a8841de9c10abc
        .quad   0x2d416f17e2d747a8, 0xdfd55add54d89cab, 0xae4da3fe993bc570, 0x4e0e580eaf5cdac0
        .quad   0x6b1fe02070fdec65, 0x3e4d84466e09b286, 0x44cb1ddd07b70dd3, 0x5026c6879813b886
        .quad   0x78f7d65a63e69611, 0x8f4f1a074ed6b364, 0x72f441cc0b3fbf01, 0x095321fec55fdb47
        .quad   0x9fc18922d38b5edc, 0x98272b8a6a9d5067, 0xa415507e38b91db1, 0xbb88b4b71c4ecfb9
        .quad   0x33b8b55135f69543, 0x3330dee809a042c3, 0x1e200e236eb4f5e8, 0x9835d34f7701a148
        .quad   0xde838986d0393046, 0x426cfea5bca846ea, 0x168ee1b4933e0b0b, 0x4884a1a344d44dcf
        .quad   0x0fee8a87394acfd8, 0xf3e7fa3571fc157a, 0xf48390e5850f18b4, 0x4182679a521da687
        .quad   0x26913c8c367da47b, 0x3a151f3124b38883, 0x3d3cc1a5cb550253, 0x142d92555fb27748
        .quad   0x140c8cd50e5f72a3, 0x61c17a8bf564eb3f, 0x62c9e7242405d0c0, 0x1cfe056e2f5721d0
        .quad   0xdbb64dbe6798fe4e, 0xac20e0cb6c9c79e1, 0xf7d19bb15e19ad13, 0x7edc98c45790279a
        .quad   0xea9cab7a7c6dd51e, 0x1ed56858d64eb4df, 0x5e66b7d5d48dae73, 0xc5c85e541e60bdfa
        .quad   0xa499ff24315f77cd, 0xb8ab01bd61b75c14, 0x7164b4d65f3cc996, 0x50cbb963cda3c10f
        .quad   0x445da44e6fea808f, 0x8a095382e7666977, 0x61b18c68703ba83e, 0xc2881e424fcd58d5
        .quad   0x1d1711161c1e1d17, 0x0519070c011c0f02, 0x1e04130b1e150f04, 0x001f0e11000a0111
        .quad   0x101a1a0408080a1c, 0x101719161c080f0b, 0x0207161e0e0e0a0c, 0x1807180817140209
        .quad   0x090a0c191a080911, 0x190e0d1b16161c02, 0x1f130a171c001210, 0x0b1f170f020a0310
        .quad   0x011f100e1f020701, 0x140c1d0804010e09, 0x131c0c1a0d0e0e1e, 0x01120a0001181f0e
        .quad   0x091915050e140c14, 0x04111b0104121a19, 0x0b1707050a1d1d16, 0x020b0d1f1f0d1b03
        .quad   0x071b071204120606, 0x0402030c191d1911, 0x021e1d0d0c000813, 0x0f160c0b1e1b000f
        .quad   0x021b0c1b0d16011f, 0x0b0b0a0f070c0316, 0x0c0a11040e131a19, 0x0e110f19140f110c
        .quad   0x0c19010c001a0f05, 0x1f16131f1f191c02, 0x0710030212051c03, 0x0a1e010a1f01010a
        .quad   0x60d098182838f0a8, 0x50b08018e0e82868, 0x4890a8c8a8b808e8, 0xb0286888e060e0e0
        .quad   0xe00868b0f82068a0, 0x0808f890b0f060a0, 0x6038a81880608878, 0x80f00028a0c070e8
        .quad   0x58708858d82870e0, 0xd0f800e030d87020, 0xe09010b01050a820, 0xd8a058f8a0d8b078
        .quad   0x00784858f0d84058, 0xa058a0303808d030, 0x90c830a060002048, 0xe0588050b0581898
        .quad   0xe8d040f868605810, 0x5810a8b8387870b0, 0x3088609058f0a008, 0x804848403880f8c8
        .quad   0x60d070c0b8389088, 0x388888d8482808f8, 0x3000c87878585020, 0xc080686030d8a060
        .quad   0x18a0e86018e890b0, 0xd858688850b03880, 0x806808a0d84808b8, 0xe038700830e8a898
        .quad   0xd0c80030c048e880, 0x886040c890c078f8, 0xf05818c808780068, 0x7878b8f0f800c8d8
        .quad   0x495f9a12af4a1551, 0xf99eb111d62453c9, 0xe585ddaf1fe293e7, 0x39eb2f91f4679c39
        .quad   0x38c04fee4fc919af, 0x8c3045032fddf268, 0xc0307ff0d2463f97, 0xc852fe29adf0ed6f
        .quad   0x84d81c57037bcc69, 0x0964b4342bc78f8c, 0x08b08ff833e431d5, 0xd808330166cd6274
        .quad   0xcee53f851fe9ad30, 0x3c66b7ae29f52615, 0x666830bc0c0581d5, 0x223bc3a392860476
        .quad   0xccf7043fcefd168e, 0xef5f623bf7197a8e, 0x229cb335d58ef2f8, 0xebd0093036a543b9
        .quad   0x5467e20bb083d7be, 0xfbb6c019b44f41d4, 0x7627e08b9756e405, 0xc791ecf218bd4cf3
        .quad   0x7f94cf6f701b5991, 0x88bdc34c6bde45ff, 0x8e33ddd3c571fede, 0x7162594c1d9e044c
        .quad   0xdf958f128635b9d9, 0x2d01c0b9d8d61fa8, 0x75e4e87a624237fc, 0x421bce735433c419
        .quad   0xf3dd450007134d48, 0x30588b27113559cf, 0xf4fe0ef1488b9e1b, 0x156f9ee84932c9b6
        .quad   0x22db7ba5dffa5e0f, 0x640ca235d78bb6da, 0xeb8d9539a014c255, 0x0cc1bdaa193b3f9c
        .quad   0xf0db65ee067da5b3, 0x69df75373ad20c7a, 0x6fcd68ad050b034d, 0x2a89e572a253654a
        .quad   0xea355e1bbb352b4d, 0xf36106dbd145f94c, 0x1c74d6a0b41b8def, 0xc527aa716852c784
        .quad   0xeeef0d3dd8c37df3, 0xab977ce05f9e41e6, 0xad3f5a80d551429d, 0xf14ad82f0c662025
        .quad   0xefb1a23819964310, 0x630230d24f34f775, 0x5d530be7a9d5c846, 0x3e1000b849d957a2
        .quad   0xee1ff61382d49c5c, 0xdf594636b07ce955, 0x95a036ec4ad8708c, 0x7a81397cef9ce206
        .quad   0x64de4310c23624d9, 0xbbef5de81cfd1997, 0xfb9e9bcdf04555bd, 0x2891275eaf5aa10b
        .quad   0x2fca042924c85c12, 0xe1d10da4a7fbd3a2, 0x63803c5dceaf5e2e, 0xf700c5cd409428a1
        .quad   0x5f0c76a76dd95c71, 0x99d462c0aa02864f, 0xe6a7d4a9dc597fec, 0x4ea5171c3773f3f0
        .quad   0x571ecdd08a8ba44f, 0x08cb6af8dcff4014, 0x27ebc0acaaae4794, 0xf88f36f787f1ba17
        .quad   0x60a65c80808c7829, 0x48c3d037ce746a0e, 0x609936760ad5192d, 0xbb55ad9bc3390f6b
        .quad   0x69fc832db37c0e1a, 0x98a4e0c32c3129c0, 0x33e8289b23b6ae50, 0x94707bda3f7b6d1f
        .quad   0xd0328b56441fdb87, 0xf279531a9b46d523, 0xe606525f7860250e, 0x27d8b8ff9e6b16ba
        .quad   0xc3dc22c699d03790, 0x898a0ee9e530e9fe, 0x5b3d4e9e71a1ca06, 0x4b7d640a8b837c01
        .quad   0x9c5a3c1b8c096d83, 0x66db6416c5406eab, 0xcb25756abb0111d1, 0x7cf98441be212542
        .quad   0xbf337f8b75f00dfc, 0xc8176dc99394868a, 0xea49dabc02d28388, 0x68a5b8402be0256d
        .quad   0x8a592f14bf6bf83e, 0x2f90cfd1bd267fd7, 0xd04f4c09707bad7d, 0xdc4064ec280f0ee6
        .quad   0x3200df88f78b0b4d, 0xfeb0bb56d5f10d04, 0x2aface8fee288049, 0x56391cb5c276da31
        .quad   0x8381b01e33ef20b6, 0xf9171fbc0444fc82, 0x0a23bbe044da8f82, 0x86b27df6f8e4161b
        .quad   0x60a141f08941208f, 0xee65cbc09a5c222f, 0x4e25883043012ff9, 0x8529a0d44d1fca44
        .quad   0x7af08b8b250864b2, 0x29c30437770f26ee, 0xc72ea34f78ae3bb9, 0x5766dce2eaa97acd
        .quad   0x9d1950ca85a3efea, 0x85105606949db3e1, 0x08b243d970abfcb2, 0xe868d9485dfafa29
        .quad   0x807376324d8e7bf6, 0xd4e29332fa0bed70, 0xd12d5ec1a898fa20, 0x90777386b78bca45
        .quad   0x683e0340e1986949, 0x51eb59ff12522306, 0xf3603993d6dda971, 0x9721cfb166c90b50
        .quad   0x409545772b470b36, 0xe2b13bad9d3ad545, 0x0064f101e77a9cee, 0xe41130f8e14525f0
        .quad   0xb509feaf20f1f823, 0xfc3f04d8cd59d678, 0x0d0be66b77cb03d9, 0x1ac8ac76581a5ab9
        .quad   0xb389dd2d1c430137, 0xd3b27003d99449a7, 0x9be79774ae6524de, 0xaffdb4eefb562cc8
        .quad   0x4e686e302b4d2fbd, 0xd3163135b181e086, 0x3fab9d6af81a3630, 0xe5cc808fce3e1330
        .quad   0xc469897208e8b788, 0x5ff8d40931cdef49, 0x7f9ab3065bb2bec9, 0x9104cf87e4a94c56
        .quad   0x2d740159abed076d, 0x125cfce0636df025, 0xcf2168e9b30a9e08, 0x5410c5c1649d2b61
        .quad   0x632c88b56b5c7c90, 0xf633c9a041f675af, 0x255efee72adb1af8, 0xf211fbea653bb2bf
        .quad   0xd7023e57e65b5052, 0xfe9a72bd4970e673, 0x4850b62e161d9a74, 0xfb624ce4df4a1c9d
        .quad   0xa57eb4b2d6f363ee, 0x025b3a14ab2c7ecc, 0x036da14e97d4dc4b, 0x7a56595236bc1501
        .quad   0x76e4020196529eed, 0xd7f107cae3c31a42, 0x6602fc95ed757c62, 0xeee72d1b48760a0c
        .quad   0x3a82f0f5c72be046, 0x5eec19eb72766625, 0x804465ce12d29268, 0x136a77e61092bcff
        .quad   0xc8502bd156c51310, 0x26132a898656ac02, 0x8582ae30e856ff21, 0x9feadd04b5b21350
        .quad   0xc5364a3e3fec1ed6, 0x747bf9549bf6a335, 0x7501671f20be7473, 0xa1597ac222174569
        .quad   0xfe8d4dfd955171be, 0x06b649649204159b, 0x5ac10be7d47d2978, 0x0a9d3ad4fdbef5f4
        .quad   0x8b9a1485a118ef88, 0xf8e5ea0c63c094f8, 0x76e81371bf1454d7, 0x8cfab263e465c275
        .quad   0x100a1e100c1a160a, 0x111d08030c030509, 0x0d08071602040518, 0x0802111210031f10
        .quad   0x041a0d0c05071f16, 0x1a060c18170c1113, 0x021a010e1c1e0c01, 0x131a12070e1d091e
        .quad   0x19011c07090d1f0f, 0x161410160419071f, 0x151f1c0a1a170608, 0x1709171508061d05
        .quad   0x171d0f0412170607, 0x03051a0100100d04, 0x1e121f1d1e180a0a, 0x1619051d0b021c1e
        .quad   0x101f06170a11030c, 0x1a191a0615021d0d, 0x1b031700181b0c1a, 0x0c0608100615060a
        .quad   0x0f14180f12011c1b, 0x0f001f1f021e010d, 0x100607170f00061c, 0x0e1714180e0d1d01
        .quad   0x071c191a1613001e, 0x19160a181f11040a, 0x1205000106180409, 0x161602070c140a15
        .quad   0x090e1c1a1f050201, 0x0607041a17101912, 0x1a040f17101d1500, 0x1b1e18051c12021e
        .quad   0x40a088984800e878, 0x08a808c8d8507830, 0x58b088688030e000, 0xd0609870b8c81038
        .quad   0x40607858c0581078, 0x9870a0e05850b0b8, 0x20a8101008586830, 0x38e06070b8a88000
        .quad   0x60a08048f05850a0, 0x804038b8c04060a8, 0xc07830a058283048, 0xe0f8f8587818a0e0
        .quad   0x0828887840f03070, 0x1090d0e0a8c060d8, 0x489828384000c8c8, 0x98c8f0f8c898c8d8
        .quad   0xc83038683028e8d0, 0x48e8a060f81070c8, 0x98304828582820a0, 0x2838481830a87098
        .quad   0xe8105890f838b040, 0x78f0c0f0e0387060, 0x300860e8c010a010, 0x4088684870e02888
        .quad   0xa0108898c8d040f0, 0x0090f818689090b8, 0x70505848b89868c8, 0x405098b04088e800
        .quad   0x702808601090f8b0, 0xa0181838b81070b8, 0x3818a060b8e0c8f8, 0xc8a85040c04058f8
        .quad   0xadc4e2cc2d968213, 0x7f422d75c651f930, 0x72574a5d13ab9ae0, 0x2c60d6e134b9649b
        .quad   0x46fecb0a65d4c535, 0x69200c56071a3d7e, 0x57f42fbe8d86662f, 0x2a30fdd4c7255112
        .quad   0xc36bf0e6371c5717, 0x7a5450a49cca252f, 0xf85858d60b11e920, 0x341b9b15e9d1cf24
        .quad   0x820bb575a21aa5ca, 0x2318be829032f7a8, 0x541199a6578a6c8a, 0x3debde76b0a5548a
        .quad   0x24af1e7c12040f84, 0x190ad954e489e900, 0x8f0cbd7072e42941, 0x65f04b184506706f
        .quad   0xfe890e3649862187, 0xa4f8bb5dc1f0ad66, 0xd45382efe231509c, 0xfbafc5a14de5b357
        .quad   0x4864e2effebfe78d, 0x3603b3ba89b22380, 0x57043f6b6195b75a, 0xc0a31eca402071bc
        .quad   0x38ac419e0b1b4838, 0xcdf29bd594396b4d, 0x9105063a6916f9c9, 0xab286f338947c39c
        .quad   0xff35578b53e3f465, 0xb758421ab4aa13ea, 0x41a38fff61bd6431, 0xec7ac6a10db24a04
        .quad   0x279fc943161ea799, 0xb327346ce3b0385f, 0x93ca54b9f962a72c, 0x845582b13f26f7d6
        .quad   0x659ffa5314669016, 0x7094a3e93a6ee114, 0x443fc7465971ab3d, 0x6c7f092806856dba
        .quad   0xb5ffb4c469b5cee3, 0xfcf1bd3ea8c45b35, 0x858ccd9963e6e1b1, 0xdc027dca06d1b0ad
        .quad   0xd8e6e905d098114a, 0x35b921f2e9782df1, 0xb88a9630a654757d, 0xfe261e149937b76c
        .quad   0xa0f75140621179fb, 0x6e1b299bf40779a6, 0xa4cc8f7aa3660ab6, 0xfb9aca4f617e7e87
        .quad   0x715494816427754a, 0xcaa298400db28193, 0x7522dfd446df5506, 0xca0682f516f9002d
        .quad   0x6b0ab3f967f55b3f, 0xf6f5cf434aa8f524, 0x3487aa0766b3c2a8, 0x1c616ec4c89f5fbf
        .quad   0x23caf966bae079a2, 0xf70c979365672714, 0xf947752794d6c0f7, 0xc1543d3ed1b558c8
        .quad   0x2455368c3d55c3e7, 0xab370db2a3c5c18d, 0x29e3176def6c1838, 0xe56eb659cfb3d6ed
        .quad   0x424b205e4cf16eba, 0x17ca9ed80a322d1a, 0x4ac803a73b80373a, 0x47790a869fb6e92e
        .quad   0x93fdf53e524828b9, 0x3a96404ba3235486, 0x2060782fa0a4a444, 0xc69c95f9d53559fe
        .quad   0x12248e1e5805aca3, 0x0df596aba19fea39, 0x3818bb229a477305, 0xa74ef8c0b45f0b73
        .quad   0x17b2cbd72654fcf9, 0xf766deee207922a8, 0xcbec569ca9cbfdf0, 0x085ddb090293c92a
        .quad   0xe95ee82516d0189c, 0xfbe37153d1c0c0f3, 0xc682a4f1c5a47cb1, 0x61d375fc8d07f245
        .quad   0x833fa1e56a0a4c36, 0x6574cc11eef452a0, 0xf66da26a221d7fe6, 0x0d6d69258e6e2d6b
        .quad   0x1b5cd1a885d175c7, 0x6bcb337dff8478fa, 0xc0cee82ed1bf82e4, 0x0ea2292cadc164da
        .quad   0x7bf3bfb62b56aeb2, 0xab14c27ecaab79be, 0x1a65e047bb106f1d, 0x0cfbca1130811c18
        .quad   0xfbc85195eb8dfe79, 0x824bf0241e163ac3, 0xca0f24f5537c803b, 0x3ad79b46821a1b89
        .quad   0x2b5325807e0f30a4, 0x4959e512e170e681, 0x109b246262e8ae48, 0x311dc2c0bc05eaf7
        .quad   0xede9c75a5a028d97, 0xeff8d6115bb81cb4, 0x0fa75a42f898ea79, 0x2831af4b369378c2
        .quad   0xf3b5d173260f6714, 0x9538242bbcc724c1, 0x23978a586dadb683, 0x08e62eb0c0415bdc
        .quad   0x52098e6538c37160, 0x9b6c20b6babd3064, 0xe927e308b8cb40f8, 0xa911d53b18c59c82
        .quad   0xaa052314f12772e8, 0x770ddc669a18bffc, 0x67cf869a5be21488, 0x83e73e4259e74def
        .quad   0xc3f1ee341557a209, 0x44b6021539eac0f6, 0x82f6e60ceef80844, 0x1cbc91df91e1fa61
        .quad   0x08d9e840ec9362c4, 0xde875666dea5aa19, 0x6a5eeb5ec64d5620, 0xa0154207c39cee4a
        .quad   0xd6c3c6a14f95da08, 0x628a1ea526f1946e, 0xf565cf16dd280bdb, 0xb8f550c1b4d118b2
        .quad   0xa57c92c77a48c474, 0xb02f7cd6797a8ba9, 0x25a9ab292bc09b53, 0x0e966e32afcb63c6
        .quad   0xf1972f7b037c85bc, 0xa1ff9824fe33846b, 0x34da3a7181b5a51c, 0x5036b512062fe4db
        .quad   0x14b26e93cc5b9796, 0xb027e0668c4dada7, 0x4ea97f301d91488d, 0x83016f8a846e0d13
        .quad   0x11e03d54dc951be0, 0x44af8eb0a9e5281f, 0x094ac19380bf0c9d, 0x14216bdf03c37497
        .quad   0x1c38ae1ec67a8788, 0x0da920e3ea073c40, 0xef3d1b57dc67a383, 0x45d801483fade316
        .quad   0x755c172f3f5d7d84, 0xf936cec28e5414a0, 0xa63cd388849b11d7, 0x045ff352da653430
        .quad   0x41adc2efb986081a, 0x6f58a366f8358b9e, 0xa86aa9eb7c25c256, 0xfb0f9fdcc210f70c
        .quad   0x1e9915471e227261, 0xf388de5613d353e7, 0x5b5d6dc07d9dbba8, 0xda40adcf14c9a954
        .quad   0xfb41152d8dd464ad, 0xc304d4890b920954, 0xf7733d376f398160, 0x55e492c43b653755
        .quad   0x078fa0d839a71439, 0xde4816b1996ea068, 0x867778eca6c868cb, 0x9dbe42feb2899c25
        .quad   0xf46acd1114ce0ae3, 0x7e089a1211b4b3bc, 0x39273511beaa268f, 0xc61b5ea51265ffd7
        .quad   0xca1d104610ca1f10, 0xeaf94ffb6ed24c84, 0x1ae8f978ada1aa6a, 0x347c0c4b2cc2dfa3
        .quad   0xe46fa1a1592857be, 0xf6e92bd1bf15b002, 0x558728cd265d2d01, 0xd26b874c42ec416d
        .quad   0x0b1f151e17051313, 0x1d020808190e1c0f, 0x1f1c101f051e1512, 0x1b19061b1711051a
        .quad   0x0112100216180108, 0x1b051a1a06041606, 0x19180b0b1f11170f, 0x00081d1f1b16171f
        .quad   0x00161b150b180a0d, 0x121a1d181f1d1a1c, 0x010d1c110e190909, 0x0b0314181f011d0b
        .quad   0x1c0b0a040f181d07, 0x0e11010b03120e12, 0x0506110c1a081c04, 0x13041116150f1d03
        .quad   0x09120a0206111a17, 0x1712100b08181002, 0x061205180f1c0d02, 0x1607040f031d0818
        .quad   0x021d15181c150603, 0x0f0d1902040f161b, 0x0a12051a1b07130d, 0x1f031e170a121400
        .quad   0x170a0819180a191c, 0x0100120e04060a0c, 0x1c1117071a170317, 0x1e1715010e131704
        .quad   0x0d110109191e1c01, 0x160208001b010704, 0x1409141c18080d07, 0x0c17121412110113
        .quad   0x78b8d088b0a02840, 0x2870d060082820b8, 0x609010187060c860, 0x3870d800e0a890a0
        .quad   0x70a09840381020a8, 0x5070488040003078, 0xb848801880206058, 0x083050f800400878
        .quad   0x0818a030c0384070, 0xe848c070d090e8c0, 0x18a0c07850b0f870, 0x20e8d06000d820b0
        .quad   0xa818387060a888b8, 0x58c8b0d0d040b838, 0x081808a0381090d8, 0x3818680048e8f068
        .quad   0xa05800c838901880, 0x48685820d0f06050, 0x3898806090b898e0, 0x78c878b020b0d0c8
        .quad   0x9060382878003888, 0x102870c0606808f0, 0xf83808e030404018, 0x2838305838204038
        .quad   0x303068305860e058, 0x183078387068c848, 0x8808a0d8b0e800d0, 0x78389818d8a86868
        .quad   0x68e0a868f068e8e0, 0x00003830e0a83878, 0xe010706098f030e8, 0x98903018088888b8
        .quad   0x4d076daa6029ffbb, 0x3907e03555c8ef95, 0x90416064c98f69c4, 0x820756630f77bf08
        .quad   0x5d305394579b8479, 0xe17ec449dd80c331, 0xb17b07d42ed9eb08, 0x7ae22e9e526004a1
        .quad   0x1f3a2ce668794b4f, 0x714f0eeb6fcd786c, 0x82de48540c39711e, 0x4230a6e21d94cae2
        .quad   0xcd7edc8cb847ce73, 0x782eadfa9d3f18e4, 0xd7fe5a27ce11fbc4, 0xad53a6597a136b9f
        .quad   0x7dcefb405613220b, 0xfc35893168288c53, 0xb925cd8f64d2a5f6, 0x26b4fdfae295cb7b
        .quad   0x86d4c217ef92a9c3, 0x49c4961174ebe928, 0xf12e586b6d9ebe32, 0xf0333f85fe45cd63
        .quad   0x4a798797f7e9ecec, 0x77e5013b0f8533f6, 0x45189f6959e639a1, 0xc8929e9b5ad2871e
        .quad   0xa738639ec9d17c6d, 0xf0b2e57c8b5cce79, 0x6371b4b6b7af1a2e, 0x1bbcd36bb3dd5fbe
        .quad   0x54d45a053ed1d003, 0x34ef1292f2e1f6f0, 0x248b4115ece96fae, 0x3b34c38133fca9b5
        .quad   0xe2ae732885e35c50, 0x523f1d36612271b9, 0x807c126741b69f72, 0x3dc9dbbee8c3edf7
        .quad   0xdb8396577b34e262, 0x2baedc088fe0eb5b, 0x9e18f3e7d4157e2a, 0xdc0a6a8977d23342
        .quad   0xa8a4e0f5bfadbf77, 0x4a931f253e7b7e46, 0x91784a2ba5b556e8, 0xad44e95e33f6bd26
        .quad   0x271e143516b81da2, 0xfc0a264bd48cfd82, 0xd13fb243aaaa00c3, 0x07808e63c3ce3036
        .quad   0x8dcce4fd65cb3949, 0x321683cbbb535adf, 0xb10a6f2f60dd1e7a, 0x5973a994a1190cad
        .quad   0x0cc807ffc9082ca9, 0xc4ddcbd977f34728, 0x1184dfbe88df5002, 0x1b14b8b5dd97d4bf
        .quad   0x3ef341514a8bac70, 0xb4e3f004ee65be35, 0x23d50cac3e6c7429, 0xafee87b4fe8008db
        .quad   0x6d893d3cbf2f8dd3, 0xfeced30b0a85b123, 0x183be36d8a015410, 0x52caa466c80a8f8c
        .quad   0xc50a2ac6414086a3, 0x3aa23c471d40ffaa, 0x8300593b4b4fce52, 0x7cd1155912236557
        .quad   0x682e4712a2198054, 0x3cebbf8f63977b9b, 0x0343c07f17caeeab, 0x4bde15014dde8f56
        .quad   0x4c0b995ba1d9e571, 0xaf4d964855349fd9, 0xb2529649999cf4de, 0xd181b61b49d493f5
        .quad   0xae166b0a4df5dc51, 0xf4e368e8bc068933, 0x8004cc962b9a7edc, 0xfe6c1e2c662a8782
        .quad   0xd9a9e16ad402713f, 0x20b4f3f40d270895, 0x1549ad468bc94ab7, 0x720d0de8340d8159
        .quad   0x29f69c27d4ed3ceb, 0xf052acf9591df4dd, 0x5fa76f0aa70f00db, 0xa5b464e9f0f62b2e
        .quad   0x3b6ae845d81ee90d, 0x99b7e54fd162a9b3, 0xff94ef270473ac3c, 0xd8a0ce998cc4b3d6
        .quad   0xd25b27539eda06c5, 0xd59372191bff147d, 0x8168f13183179488, 0x9fae4c5a740f4543
        .quad   0xf5e3565a895afd62, 0x6563d569686986d7, 0xb0deaf2c855ca752, 0x1d2a0642546d0400
        .quad   0xce698f0acf11ca82, 0x53e65823e6f81441, 0x73e27d549e12ed0e, 0xc2eb88c4a07c6ceb
        .quad   0x0a78379e0e222447, 0x2502f75a272ff9a9, 0xec7736835693a771, 0x4662d37acfe3bb30
        .quad   0x7091bdfc06ea9b28, 0xcfcbccc6b732a5d3, 0x7eebaf15e3565099, 0x07823bf33a6a0ca8
        .quad   0x026409a16de9ea4c, 0xc6d2a1446eaaefd2, 0xbc70ba530ed691e5, 0x54af617488016ca3
        .quad   0x2bddfb7ca87df439, 0x30c915de566548cf, 0xfc1e8e35e40db67e, 0xed1225307f69e856
        .quad   0x85fa085f5b833b7a, 0x9f080ffdb74fec0a, 0x2426d1aa3ec775e2, 0xa9ed9609a6720277
        .quad   0xe4a76fd1c99ce3fc, 0x2007968f25aa0593, 0x59f87b4efa285c2d, 0x53112628be1faf93
        .quad   0xb7e0802f2399864a, 0xdccb479c6db722b0, 0x64a4096ca621fbe5, 0xefb94299f14f0e1e
        .quad   0x4ddee8f0aad88cae, 0x8b8889426faedec4, 0x52bb2d2218cead04, 0x350cad89ad10727d
        .quad   0x769bed242efb4b69, 0x99784283c76f3a37, 0x71d2c6d27c0cdf2e, 0x88f98afc428e9678
        .quad   0xb8f9f1d2e37a21b1, 0x256a40eb3dd81407, 0x170ae699ca695066, 0xb24bc14b48e2219f
        .quad   0x7a2a11ef4f33d02c, 0x05311f954976a707, 0x893ca40eaa22f441, 0x85eedf8f73e51b03
        .quad   0x64795310604ca274, 0x1efe561f126a9cee, 0xa94884364e0b702b, 0x7f91808e86fc0c6e
        .quad   0x9bdc2eb7838be8a3, 0x0f80ad837efa703e, 0x9aa99aea28e3e5cf, 0xf045165845b0e412
        .quad   0xec08f49ecc8972b6, 0x90c85dbdb19daed5, 0x169c89fd1a81abda, 0xb3ebb8c4007a71a6
        .quad   0xbf1e9d239314cb8c, 0xc47597b90c22078e, 0x2a090a51acc0e37d, 0xd501ff8787c8fdb1
        .quad   0xb9dcbb601282def6, 0x1df237ec2bec64b1, 0x7b8fd986a3e54d11, 0xda91204a3af61f77
        .quad   0x2012026d87616087, 0x1c21ee8e96add84c, 0x53100209c824f4b5, 0x7dc23ce41511c203
        .quad   0xe45095dc5947657e, 0xdbbb5c538873bea1, 0x1b077411228960cb, 0x95e1abb7a4d9fc77
        .quad   0x4ff2a559a39fe30e, 0xac7b7322d7b45ea9, 0x8644b4b0c0c5a6a6, 0x9dd0754b9cf7463c
        .quad   0x500d7da1f94e6535, 0xad63abafbbb47b74, 0xfec059d45da3dc58, 0xecd312f3a9d314d1
        .quad   0x6de4a80f83fd4dca, 0xf4020ede3efbe1fe, 0xc8e825dfb58cf025, 0x7e9750cf5bcee994
        .quad   0x090b041c04181c09, 0x0d061918070c0201, 0x100e0a0a1c121306, 0x1b061d181e0e1412
        .quad   0x00080b1c16081105, 0x030807170c1a1010, 0x060702010f1f1d07, 0x1d0801051e0f1500
        .quad   0x01100e1a121a1f1d, 0x1c09141c07170514, 0x0d080f0c0810061c, 0x1414121e11001b17
        .quad   0x0b020112110e1910, 0x0f1c0d1e0b180a03, 0x1e14110e0203180d, 0x0f0e0417031c1a04
        .quad   0x0d1b020312141a0e, 0x191e150807031c0a, 0x190811171a1e031b, 0x1e1614031a06181c
        .quad   0x0e070100020c0d09, 0x060f1b081c0f0512, 0x16060f1a0002081b, 0x0f1d0a0507160b18
        .quad   0x08021b0116100f07, 0x131517091b02110f, 0x1c0e0f0a04090d1d, 0x1e060d1f001d1b0b
        .quad   0x12051b0c151a0503, 0x190e0806031a0201, 0x141e1b160d0d0a11, 0x1c18050b001f1612
        .quad   0xc0e8d8307030e088, 0xa870b8a8d01818f8, 0x68f0e88068f8e818, 0xb0d800c85880a0e8
        .quad   0xb0d05858e0980030, 0x20687050d85898d0, 0xb0b0f860f8e04838, 0xc0c868c08088a088
        .quad   0x283010b88858e878, 0xf03808a8f808c8d0, 0x28f860e04808d8e0, 0x30785848c058f0a8
        .quad   0x280078a820c0f080, 0x00f8601080f8f0f8, 0xd8c8f040b8b8d078, 0xe058a0a87898e8d8
        .quad   0xb06000d0b030d848, 0xd05878e000c0b0d8, 0xe830c0b03050a0d0, 0x60f81898a0c8a898
        .quad   0x58586870d898b840, 0xf0880028a8b820e8, 0x8868700898e098e0, 0xf840e88890e85038
        .quad   0x70c8b8d010200890, 0xe0405030403850b0, 0xf848987030d040c0, 0xd0689878e8901880
        .quad   0x50104040484068c8, 0x6010f018201820a8, 0xd0d80818c8e01880, 0x9898b818e018b068
        .quad   0x712351e8d4f16e0d, 0x3e64ce0dfb43daeb, 0x79d1882ba6f5558d, 0x2c8977ef12d35bc2
        .quad   0x35ac44d408ecb246, 0x26ba17256bd2fcd6, 0x626ecb8320ee29b2, 0xb20f3983781441df
        .quad   0x1b74e6bf38124615, 0xe6b76937645b0852, 0xd0bb2f68fbba5044, 0x5dc8a64a33b33c22
        .quad   0xc52a0e3def73adae, 0x651ee88defce490a, 0x1d15acd35aac99f9, 0x3741f3e9da344adc
        .quad   0x6c6c5862313f097b, 0x50b9c6ccd9434495, 0xea61d165d0dde691, 0x1ae9ea882f49b5b0
        .quad   0x680de07cbbf25434, 0x3a5c0c95dd981355, 0x71f87d8fa0e8118e, 0xf32cb22949929b78
        .quad   0x18ad863738352e68, 0x3efac393f4175435, 0x0eea251ded53b7a9, 0x17585bc708b2ceab
        .quad   0x5af3331a0ee9bcc8, 0x56ec5d5fa9a115c3, 0xa0f5d9bda110dd38, 0x2befbe1de22d89e1
        .quad   0xec1341ee5c20e72e, 0x183d7bae6822ce8c, 0x545cc44ecb0c01d3, 0x433cd1920710dc12
        .quad   0xa6ba9c5f3b97caa7, 0xf4d224ee2f5b0ac6, 0x40360f18a62df994, 0x7f24b7f240492a63
        .quad   0xa3c5caf6df722c69, 0x475eb57cdc186588, 0xfe5d7f52b4140549, 0xadeeb43cd311dfb2
        .quad   0xc99d13ef0e321133, 0xcf5c094099bce163, 0x76da180c88feb01b, 0x69bd75215d90622f
        .quad   0xcef39ad1dd28d9bb, 0xec258838862cd061, 0x709b5ffa7dab27a7, 0xd1ff5fd192d63f10
        .quad   0xf6f02a7b3551a6a3, 0x33d77019c4d7f38b, 0x3ceade55ea46d2c1, 0xd7d8a56a7abe8927
        .quad   0x7f2f326c25066379, 0xbebc168c2d649e7b, 0x020ee1b48459a6c0, 0x5adbd9ddde1d8f03
        .quad   0x81779665fc0a3b04, 0x236096445ec2228c, 0x728dc945a9a4588d, 0x188f0feb163126f1
        .quad   0xad86a1b2cd92a06f, 0xae1d5f172e15e908, 0xf62c50caeeb37866, 0x63a97e71af95c411
        .quad   0xf25e87a809e8c453, 0x2bf31c25d9d7d9e1, 0x345d260bbd897168, 0x1c8af403017aee72
        .quad   0x3862f08eec3fafaf, 0x2ae167e559e81195, 0xbfb3284c25ebe58e, 0xcd02b4d6d59df038
        .quad   0x70882228870d01a1, 0x654f7af5e92df349, 0xf80c97801c4f266f, 0x7e898e9c8fca9b57
        .quad   0x3bc18159519b6107, 0x3e400312e9bf74f5, 0x0bf93ef3f9bd5ac9, 0xe3f842abf3e9a41b
        .quad   0x62a62bf97f6f09bf, 0xa1f700af5fd265b9, 0x251c6051887ac18e, 0xc24cc2eee351b4e5
        .quad   0xdb4522c270810eb9, 0xfa063a72300656a5, 0xc061cda12f4926c5, 0xff500ca2b46cbac1
        .quad   0x0c24972137cfaf34, 0xe805996a12efd35d, 0x65a18a446618e843, 0xeae0fc36cf2a278f
        .quad   0x8519ae78ecdfdb7f, 0x5725b1a27ea9f102, 0x703a6cd9bae721c6, 0x931894f24cc941fb
        .quad   0xb4da6b5fdb77f214, 0xefd87d3ecce6657d, 0x0869be43d8d77399, 0x7e79d30ff64bbd58
        .quad   0x80920911d83a0571, 0xa5a69d80b62b2960, 0xb228ac982d9f9366, 0xc8333394871177a9
        .quad   0x3c79480db1f9a23f, 0xd9d7f6513eb93025, 0x9ebdedab30558c08, 0x9fa6c31dda97e119
        .quad   0xd21cdc253771e236, 0x66e21563219acd91, 0xdf55efd41b350187, 0xd606ee04cc6190ed
        .quad   0xf243f1bb30d46764, 0x58f38bc535d11198, 0xa600bc8abcfb70dc, 0x5a770b86a336c07e
        .quad   0x28a934e137372b16, 0xa98a2558664052a0, 0xb536e05089c15a50, 0x7d2e35cf75cc4783
        .quad   0x2ceaaeab1e48227d, 0x2d43d5eea7699ebf, 0x1673819908d0fac9, 0xa9e5fb1eb2fe01e5
        .quad   0xf7cf70c804ec7774, 0x9a98d82ed7df2560, 0x36b66902c76e86f9, 0xcb153dfd80993b59
        .quad   0xb52feaae5370924d, 0x0a00a31ff7d0cf3c, 0x584aeb942e9b696c, 0x8d2d9528fd3ad3c1
        .quad   0x96896bb6a1da0658, 0x8dbc67457ca5c138, 0x5d236aedcae051e5, 0xc07affb79ece7d97
        .quad   0xd03525aac6b09bd7, 0xe68a0ca68c8bd7d3, 0xb10fd6e8ff205c30, 0x3f3cae3339e04729
        .quad   0x84cd14d063fde568, 0xe351ffda9e347a28, 0xc8ce7870bd6b56ed, 0xdc2b654f980d4481
        .quad   0xa71e6ee0e1e67525, 0x67a637a967a0efd0, 0x34de084c79354598, 0x630f0b1b251b8cf4
        .quad   0xfdb3596c4db234bd, 0xe07838d13eede450, 0x6bd6ea05589e9751, 0xe6429d4931bf07bf
        .quad   0x343199793404c08e, 0x096e108deae64219, 0x638a16e73fc039b1, 0x66d2ed5040702605
        .quad   0x73fa1ebb0b4a3c95, 0x219d49e2449772dc, 0x283ae0b28b09cda6, 0x3b46d41203ad88e4
        .quad   0x7adfee936430e868, 0xc672a9f56b1d41e4, 0x9f77751fdeba7ee9, 0xeb3cf91019de9f40
        .quad   0x0218710718307146, 0x8d96628c0626fbcf, 0xe8f8d11f9c37af0f, 0x8d83d615526a5a5b
        .quad   0xff7bcf65db568f0f, 0x020e20ecde53822c, 0x1f2027ffca0e9f3c, 0x6853bba5685367c2
        .quad   0x588bfc36f27384ba, 0xd17f1fbede040071, 0x02fa957e8458667c, 0x38dd327e3493c7c5
        .quad   0x7c9cd366a10072b3, 0x107b2e4f8e5c757c, 0x065eab70ea5c23a4, 0x5d7a4ef5d33140fd
        .quad   0x92b166d52871ce22, 0xa195b23dc56e1942, 0xcc71e35e7c4c39fd, 0x5c9fa9700b5ee655
        .quad   0x48983402390b7fc9, 0x3662d2e60f8ec98f, 0xdadcef038a3a1693, 0x232027b563569809
        .quad   0x1116101019051013, 0x1e161d100a0e0f09, 0x1b03040f04121f05, 0x08130b130a0c080e
        .quad   0x0d0b021a130e1c12, 0x060e07160e011019, 0x0a0b1b140a0c0f17, 0x1b0e170d1d1a1315
        .quad   0x020b0212151a0b1d, 0x1f171e1c061a1907, 0x170c11040a1c071d, 0x1b151d08161e100f
        .quad   0x1b1613131108180b, 0x120c0a0202191700, 0x0d0f1006070b1316, 0x0e1b13041605001a
        .quad   0x110e041c131e0300, 0x02150f1e0212020f, 0x0e0205120d051a10, 0x071812041d100809
        .quad   0x1e1919190f0d0a0f, 0x170d131516041406, 0x150c0a000e000218, 0x1300060601040412
        .quad   0x11010506080d1b04, 0x15190c061a171208, 0x1f0e171409001217, 0x01040b11010a081c
        .quad   0x101b041f0b0a081b, 0x1d061e1014090a06, 0x1403191b0c051e17, 0x1815181e15181e19
        .quad   0x282818e8a0783080, 0xa8e8f070c8a070f8, 0xd848701838d8d850, 0xf8a0a050807010b8
        .quad   0x284090b088e85078, 0x48d8c08800c0b8f0, 0xc8f09048a8d0b868, 0x388008283800e098
        .quad   0xb05020c82848b898, 0xa8706858d8e8e0b8, 0x90b0c028b8483868, 0x98d8d810408868e0
        .quad   0x98a8b090a8a03078, 0x3870d808d820d080, 0xa8380068a8f0e810, 0xe8b8d888a0209888
        .quad   0xa8c00828f828b030, 0x80e8783858d8c0a8, 0xc0c84028f8d028e0, 0x5018a018d030b8a0
        .quad   0x00b8d82888482058, 0x0038c0f078a0f0f8, 0x30d0e80070488070, 0x7890d808a8e81058
        .quad   0x2018e070588878a0, 0xf028e078a0d080f8, 0x7090e0b87068a058, 0x3808d08058f848e8
        .quad   0x181010380018d078, 0x98c0d058f0f00828, 0x8828484880582810, 0xe0b0d890f0b8c028
        .quad   0xd4a47bf7a101af95, 0x90b5150ce6fcc0c3, 0x3015e94f0e965c51, 0xc632868bd76d60c8
        .quad   0x2c88793c0c99fd7b, 0x72a585a7a50db905, 0x38360ca29d8d5099, 0x4276d14ff19ff860
        .quad   0xc8d21ea3e138569e, 0xc2fcba793b199d8f, 0x2ab6cf5ec2f50cf5, 0xe70f5c3078516f3b
        .quad   0x768636764a26f079, 0x5328104a96979441, 0x3511e0e8db5317cb, 0x1393a9a86703117e
        .quad   0xf163939a106897be, 0x529280c14ba95b74, 0x8ed58514ef588cde, 0xa52a3e61fe68070b
        .quad   0x381604087d7047f0, 0x8f47ccc40220baa3, 0xec424ff80c216154, 0xf743561c5441508d
        .quad   0x5063efa66ee2cc94, 0xd118f51a2ed67cba, 0xb6be805398082453, 0x1a24f3de0915781a
        .quad   0xb9fda266361a6332, 0x8b7182ad8b82a079, 0xaa5cf37576ed27af, 0x7faee62ddab4c264
        .quad   0x6c5ac5b5dfd78335, 0xc959db7791755f4b, 0xa81a9902f069046f, 0xca8199b602fadb78
        .quad   0xfd29a351877c77da, 0xd77df57e7d6ebdaa, 0xe2089c31674c7456, 0x990156e11ecc1cf2
        .quad   0x502446a6cbf641ce, 0xcae7573a73fb0d7d, 0xca18e3874e6e4173, 0x916dd5864334624a
        .quad   0xb7d08fb9ad8490c2, 0xbef11a85f25b1d89, 0xf704299b3ada1f2b, 0x0957d88b0f804005
        .quad   0xc7f835d81775fec5, 0x8026cf7c969dc542, 0x70b9a054c096460a, 0x2efc72d2b6c36806
        .quad   0xf14e47f7876743a5, 0x707b95b7a421451b, 0x619dbd1d0fb0d1da, 0xaf6bb662eb4bc5fb
        .quad   0x1693135d9df0a990, 0xe6f502b214f3be7d, 0x278fb5c97f29eaa4, 0xe9e20af928196191
        .quad   0x65fd2cda2c425504, 0x98356cf160e4347e, 0x7474b19c08c7b25c, 0x3d9887c1851dab1c
        .quad   0x8cd8e3681f85e33c, 0xa035494313443931, 0x49e9186e9d07e195, 0xd1f0d33a80ec2f69
        .quad   0xe70abfd5867f7057, 0x2a6ac342744b649a, 0x45889b7660f650cb, 0xf210f4a997733186
        .quad   0x6fa6561810adefde, 0x4fb37e2fcdfe2b07, 0xf0966eb49a229358, 0xe1676e7318026f61
        .quad   0x13a28e2346637928, 0x012ec6b368f5415f, 0x429988cc734f418b, 0x7999bce0fe7e1b7d
        .quad   0x781b6aef173d0097, 0xbdcef0011de6f78d, 0x9c6963ccae904a1a, 0xd0a852657b5f6130
        .quad   0x38f2b6e07cb6b513, 0xb83e70d5bce73235, 0x03a5874376496b81, 0x0e8478d50912ff89
        .quad   0xee07b23e52509b48, 0x173ebd726084751e, 0x5d72f9087835a04c, 0x42f6a14c2bc7777b
        .quad   0x57538b3956f7cdb7, 0x391b35ce2e9dc238, 0x8ad2d35c84234717, 0xbdb8a97e3153bb5c
        .quad   0xacbf1f3179f136a7, 0xf69584813e648058, 0x752279ac047575a5, 0xd2ca693b160fa883
        .quad   0x42d2356818ff27c6, 0x1e6890a2c623be8a, 0x422104062a89dfed, 0x8b745aae2dc6766c
        .quad   0x218115b083eb423a, 0xe470d76da67be6f1, 0x8b428a2ebb7ba661, 0xbff4d797e6e27d63
        .quad   0x97362b987bad7e30, 0x12b34c7c6feb8924, 0x5b5199757265808a, 0x517900ad7a5f71ce
        .quad   0x5b6ee89aa8121131, 0x05528f22ed4ded8e, 0x069af950c49ec9fc, 0xab78f92c213beb3b
        .quad   0x688615fdac02b6ea, 0x67e11253155c010d, 0xcc4beee10e8cb087, 0x1278753158e16057
        .quad   0xdba1473e471945b1, 0x7a5e4662c44e640b, 0xc0565625a45fdbff, 0x6493cb504e947b95
        .quad   0x2aee3015b1afec3c, 0x07afb76226f97d16, 0xae0806f611bbeae9, 0x861665a43eb1a78c
        .quad   0x3552ba853eb9d808, 0x0afd6704da5f98f2, 0x9feeef7b625ec3c5, 0xe7cb336bb2f1ca82
        .quad   0x268044a83e454f08, 0x636526040ee317a6, 0xe5221e610c881d88, 0x39058339311aee60
        .quad   0x8a1dd2f7c442215c, 0xb2a314042a8c2330, 0xd8a76eef2fe34951, 0x4f3c2ed386b7ec9a
        .quad   0x5de185d3a0906545, 0xe8787469ee0765fe, 0x8b827787d49b010c, 0x506c2256963486e7
        .quad   0x9e1a25d25d5110e4, 0x3f4ef7ff3159f064, 0x67f35cc3bb8c1bfe, 0x18e6d34a705cf789
        .quad   0x5a75eb873457049d, 0x5a17a696d0b9becc, 0x8809f6dbffbd75e0, 0xa7f4786beab63cda
        .quad   0x10fa398251da33b5, 0x03f8d161834726ca, 0x8f6f845736c5113a, 0x52a579c2cfc7d8cd
        .quad   0x66a53c84da08d031, 0x71d9612f776e4cd1, 0xf62dd3ff9f9a4567, 0xa134c9807ce23c6a
        .quad   0x092855fa0d7c3cd8, 0xe077f9a4338879a0, 0x9d9471d165c03780, 0x8ee029c1c9ef2464
        .quad   0xd5cd1d1cb6d4498a, 0x1de0ac2d51864ba8, 0xd3f6ffdfa3662fda, 0x6b4ef5edbf230b1d
        .quad   0xaa7dab57cb15e3fc, 0x744d45f27e7a289c, 0x7d0b4448a21d5f3e, 0x814ae7702ab49c38
        .quad   0x7bcb8f967d623b67, 0x4272da23b73b1545, 0x6b8bc76c067549aa, 0x05bfcc8aad7ccf8e
        .quad   0x8c7a9ed8111a4b06, 0xde3ac91da9cf91c8, 0x4b55deafd04bcd7c, 0xce552d9bb093b65d
        .quad   0x17fb837612a62ccc, 0x4dc247bdf26b8473, 0x446af14201af5e61, 0x8bcd54406cb781fe
        .quad   0x7d964747d30bf022, 0x1e0a5048391a9939, 0x928bbea8f41dd031, 0x8f6605d039c58010
        .quad   0x035149897dd2cd5f, 0x7e12063bc29cfc7a, 0xf8d1d00225c8f089, 0x5895b8dfec0973de
        .quad   0x170d081b140e0116, 0x1b00030c0e0c170b, 0x10130b0f111b0007, 0x09101b0612100411
        .quad   0x0e1f121711160f07, 0x16141800050e0900, 0x031c1c1a080a0109, 0x1f0a03091e000f1a
        .quad   0x031d1a050a170d1d, 0x0b10090a04181d0b, 0x101c001a13000e04, 0x0d18190b06031704
        .quad   0x07050e1f1e141c12, 0x010d091c16030b12, 0x0f1814121d0c130f, 0x061c1009160f0813
        .quad   0x0a0f180c0f131018, 0x1c0f1a120a100c16, 0x0b100d19171b1e19, 0x0117101c1418011f
        .quad   0x0e180c050c1c1403, 0x020f02161510160f, 0x06121f1f0400140d, 0x1115091404180011
        .quad   0x0d151d0f160a0803, 0x0b13131208161c06, 0x0a0b061a040a181f, 0x18170f140809161a
        .quad   0x0f02161c19190900, 0x0d180d1b04000d12, 0x18191b0b06050e00, 0x06121d0f1c071d01
        .quad   0xa838e8d828980088, 0x089078b0a0a03820, 0xe04890e8c068d8c8, 0xf8c840d0a03078f0
        .quad   0xd0b8f8b058903818, 0x48a8f8a8d8989090, 0x781848e0102800c0, 0xe860788000b02010
        .quad   0xf858a0403070d008, 0xf0480860c0b08020, 0xa028f8c09080b048, 0xa8c0502800202020
        .quad   0x60f840a8d8403050, 0x889860105068b878, 0x80a0d84810a010d0, 0x70f858081800a8b0
        .quad   0x08e0f0e880a008d0, 0x103898606008f000, 0x00e8c098e0e87830, 0xd08808e04068f880
        .quad   0x30a800b0f0403098, 0x0070788868a8e800, 0x4058d8b830502080, 0x28103048e0201870
        .quad   0xe0d0f03078282038, 0xc82818f038788048, 0x38283038e000f098, 0xe84890a85068b888
        .quad   0x20d8f808a0686848, 0xe0380820b058b0d0, 0x4838d8d04090b8e8, 0xe080402018a8e8f8
        .quad   0x7bbf06236a3e68a9, 0x0a3ff824452e932a, 0x0f8113b1db946ac8, 0x3fc2065eab923ec7
        .quad   0x52560b38e8f0719b, 0xcba37da91c368db3, 0x939f0a7c9546b9c1, 0xde59716ac368770b
        .quad   0xfcedf52bb8b29e8e, 0x2bc55d5bc5e4199d, 0x911dfd2858faf797, 0x900e47391af3dc90
        .quad   0xcb4a9023262f178e, 0x455f80722e634728, 0xa80109616fbf4a7d, 0xc913f5c396758bba
        .quad   0x5fe0230088eb6e4c, 0xd2d0ee1a6c1af7a6, 0x3bdf538d2179d663, 0x167c3721a5859458
        .quad   0xb84706492216a189, 0x06aaa1382aade0ed, 0x575727e544cf65cb, 0xc99b32e7bb6581f2
        .quad   0x8eb01e5744077730, 0xb6a59d2a2ba968f3, 0xa2d938812a7b9286, 0x85d80fda5a927006
        .quad   0xb1e3af242bd3aedd, 0x60ff35fb4bd59a33, 0x941bb17bc6498074, 0x564b3c28700f7d9e
        .quad   0x9c84055943162657, 0x5cc094cb9f7b6c4e, 0xffc3799b9131fb7b, 0xcf8ceb2293aee962
        .quad   0xc225da61583740d4, 0xee1a8ecf8979c169, 0x571d19e246b8c617, 0x5b31327c8f892f27
        .quad   0x47233eb6a17cf006, 0x8ddda5bf4777e32a, 0x3a0205aa8c33ad77, 0xa95b73f17d9a6588
        .quad   0xc8d1963219d700a0, 0x082890c6a96dd7e1, 0xae04efcdabac4fa4, 0xc74cf7d2f247b59f
        .quad   0x89f171257395147a, 0x028e1cbff66f9cd2, 0x9f9ccf6fb36263d5, 0xe26e3dc4a0fa03f0
        .quad   0x8ec2e92bf8f41d24, 0x871d3c267a34d324, 0x2195f1db4d9f72f2, 0xa926b7dd3ac6dafb
        .quad   0x4808ee27734d872c, 0xe858b98bcf75d76e, 0xa21806f81dc5b5e8, 0x79c17656aa030a83
        .quad   0x4796ff594585fe3e, 0xadce1ed9b701a28c, 0xcf66fa02c0f224bf, 0x2fa1d154288bc3f3
        .quad   0xe46441b9eb47d585, 0x804872888326ef5b, 0x3b900fea7b6bd7e2, 0xf2028a4df027ded1
        .quad   0x5fa11f9ffb66f829, 0xd3ec92d90c4e43b0, 0x21ded8676b79cf57, 0x448c4553826cc81d
        .quad   0xb682da28a1c1d388, 0xc6b541eb86e705b9, 0xea5be465a0175403, 0x7f2f81e5573b88b9
        .quad   0x50e3c25d33926e1e, 0x5057a90e2f240da2, 0x10feaf0069099c1d, 0xab67a2617b56b909
        .quad   0x6d9543b189324580, 0x2c5287ec0eb78545, 0xa86705b26e464f61, 0x93211080510a8e6a
        .quad   0x6b01fc7b6834ab43, 0xc9c3080a6a55f4eb, 0x77e572ad27dfd869, 0x6234bf42384716a8
        .quad   0x2a6788e5b6bfed6f, 0x0bbdb57fb9a9d7df, 0x6d6ff55b584af702, 0x4bc959019bafc50f
        .quad   0x7f7d7b7efec6c82e, 0x8a61920204815b34, 0x5a87f3a82df858b2, 0xe86e9ac88b7da072
        .quad   0xe3d50f75edd416ad, 0xe2bb3748844f2d19, 0x9678e66d6d1a82b5, 0x2fc50b0682f2d6e3
        .quad   0xaff1d3f2ca3cd0b0, 0xfd03689267f7a8ab, 0xa717f805db5293c0, 0xaca04260f43d86a1
        .quad   0xdfd136e58c19cbe1, 0xac4c80875709d10d, 0x27a0ecc08efb86aa, 0x78fb43d20436e550
        .quad   0x5ae5d8ec7c00400a, 0x6e18b5a1e89c89f0, 0x512a0074af6834c0, 0xd3c6943eddbe68bb
        .quad   0x83ace1e5700ca70c, 0xe7c65f549fb309a3, 0x8ba7c279f246cc11, 0x43c6c4d9bef9c0c0
        .quad   0x6876a73fd9ef21f4, 0x18e1eb6c5e060d80, 0xc7de800986750912, 0x4a84211e04b170bf
        .quad   0x5181b4a50a609daa, 0xf171f926cfd8c955, 0x448776bfc0089b10, 0x6a72de60a45777f1
        .quad   0xbe2b3209a69adea9, 0x209047ef122abd63, 0x5b0c5d4aedc0d86a, 0xdebc5c47be16a978
        .quad   0x92de0349e216ec6f, 0xbfc8fa8da8c8a182, 0xf26ffda060c61a4f, 0x5a5f911f2ed8849f
        .quad   0xf2fd801251d5f428, 0x579ef227468172df, 0x74abf042cf15f36b, 0x2dbe3d01e44532f0
        .quad   0xcad8c852f81f1cc5, 0xfd32683b8b884194, 0x2c5f2ad88e6b3e93, 0x58aa8a7026d22ab9
        .quad   0x7c5ebc563f9d3b27, 0xfd9490470cdc4e58, 0xaca4ef0454013036, 0x2eb58ceb18d40df3
        .quad   0xa1420665d9d51704, 0xfb2ecd53e635c646, 0x1a046dd109c136e3, 0x27d2d182af420228
        .quad   0xed56d89f9ad23a0d, 0x43186f0664705551, 0x4444821dfb9b73a6, 0xe7f80f13090ff69e
        .quad   0x7127fd8ecc48c9b7, 0x469d6bc46a86f3d7, 0xaad81b69b75fc37b, 0xcb0121ce46b141b6
        .quad   0x35d9a5e43b3bd5a0, 0xc375c12112874d9b, 0xd48e2b3cbb57e890, 0x820fe05b41d81b15
        .quad   0xb3871e00dfd85b01, 0x2dc8a118fac015f7, 0xb37637ec7b213d1b, 0x38f1e6eee68e18e6
        .quad   0x86a261084de22250, 0xb1214f637f612bdc, 0x0c41816c78f8c883, 0x935f657dfa53315f
        .quad   0x81e37d60b15c50ab, 0x4c0c3bf15f734380, 0x85a5330f5ecd00d1, 0x52cd1938e487e1ee
        .quad   0x349be37bc87439d8, 0x3be239f4203dd8ec, 0xb3a6f3eef7ad9e8e, 0x7b542dd45880b847
        .quad   0x69b3ef70c316e443, 0x43c5279130bfa1c8, 0x8430edf519dc7a3c, 0xe6d311008443ed27
        .quad   0xdf4ce60232769993, 0x5fab781ca13bb739, 0xcd99b6da945eb91e, 0xf16d8a808c86688b
        .quad   0x605b88770bf48eeb, 0x2cebd2002d76112b, 0xe82247037af1af4c, 0x733352c669220c5c
        .quad   0x4792b93c3c71ff10, 0x921d63698107c8a4, 0xa07648bd5a67611a, 0xc98d6c753a087e23
        .quad   0x0907080a0809130f, 0x0908120716181f01, 0x0b061718060b0509, 0x070315051f090910
        .quad   0x1e0b1f1107121311, 0x040a1c1509030f16, 0x10000b1b0212051e, 0x0703091b0f1f0b0c
        .quad   0x0c160a1b18121f1d, 0x0f0e020b0607190d, 0x1d0f021d15040e05, 0x171f110a191f1306
        .quad   0x1e061f100e13171c, 0x121b031c1f031919, 0x0f1c12180714120a, 0x1d0c1e141b190c1c
        .quad   0x100f08080607130e, 0x1602170e040e1f0f, 0x10021412180f0d06, 0x01020505010a0818
        .quad   0x0b081b061c081d1b, 0x0e061c1c0110130f, 0x1c140b09060b0004, 0x180f1b0f0b110206
        .quad   0x001d070c1f0d0b1b, 0x02161913021d1112, 0x151f050a090f1f0d, 0x0502050605160200
        .quad   0x0f0805111d1c130b, 0x151d190013121515, 0x0d1d16110806171c, 0x13180b1b1f1f121b
        .quad   0x8810f000c0a810c0, 0x5840400078b84818, 0xa00898405038f0e0, 0xd00010c020481088
        .quad   0x68b0901030882890, 0xb85098e0d0300058, 0x68e858b0b87898b8, 0x28b0d0f87800c068
        .quad   0xa8c0801060d0f028, 0x48a09088581080e8, 0x70905098686838a8, 0x9058b8d0a0f058f0
        .quad   0x7888c8705870f050, 0xb020c8a098901008, 0xa81810a00068f828, 0x78e888e0c8d05060
        .quad   0x786810783818b8a0, 0xb8203058e0304888, 0xc8c8e0107818f0b0, 0xc8c0506880f04060
        .quad   0xc09030a0e8e09800, 0x685098c8e0c898b8, 0xd8d0288888404878, 0x18089848a8f8d048
        .quad   0x8810c840b8d0d000, 0x38004810d008b0d0, 0x906078780850a0d8, 0xc0c0e038a8d810d0
        .quad   0x78f0f8d0b870e018, 0x10b840f038b8f8b8, 0x7080a018308030f0, 0x487018c0a81828c8
        .quad   0x63c3ab0932a5f6d6, 0x8d3e9435247fd531, 0x85e40d0f7eeb2d64, 0xa4b052f9a79d3351
        .quad   0xf9ac383ae00432d5, 0xc38b36c9582977e2, 0x66e8d5fdc26dce4c, 0x2a819370091de37a
        .quad   0xc03d23b5cbe8d742, 0xfbe4b1f61eaf5920, 0x8a16c7cd2a4d39db, 0x72ad9066948956df
        .quad   0x23288c48e3a56e7a, 0xd7e5b30fdbbc9977, 0x46dc04f24fd1b896, 0x81e02d05a6a63a46
        .quad   0x17eb040896759851, 0xb8b8828a4b880f6b, 0x3a7fefd29af0c099, 0x5cc2c9460df7451d
        .quad   0xbf655d8e7e072934, 0x830fc24150869abf, 0xe9bf96a4caca92dd, 0xbf430d9171dc0091
        .quad   0xc4516b709ec8d9f1, 0x20e761c4d98c99d0, 0x7655249e12e61ef2, 0x62f4184cb6ab22bb
        .quad   0xcf47b65d2afb22d5, 0x75fd1491d22ab89c, 0x94b1d61c474a8974, 0xb40c62357b6c0f3a
        .quad   0xb56ff996721df287, 0x59978119b13161ac, 0x81bb5116e9da6558, 0x022cbd53538f306d
        .quad   0x50cc5e0588d8e3b3, 0x58274a1ba261f300, 0xe1a26f2d1b152dd3, 0x8814aba248b39860
        .quad   0x1d11488d49199978, 0xcc52c27505d1a914, 0x765e7917fd4e757f, 0xd7377c08f0a0989c
        .quad   0xe0c5f5b2ad6b7208, 0x467e80998f3f59b7, 0x4bdb687272f32628, 0xdb4cb9f0728af097
        .quad   0xc4587581a25e31e7, 0x07281a27fec715c5, 0x1ba66ebcd5e597b5, 0xb202c073c8af2cdd
        .quad   0xc18a5199947085bb, 0x92e02ec3023ba9c0, 0xf22d2f884d80a652, 0x01302659c8688260
        .quad   0x8811a8aa0ae7b911, 0x2790654755a5b2f5, 0x615726ecb39bc5fc, 0x0c03fa3d13277ca0
        .quad   0x5c6692aed53cfe25, 0xafb10b606924d85a, 0xb443c4802dc36310, 0xd1e9130540c09ae3
        .quad   0x3aa4a6783c08713a, 0xacbfafbb307477ad, 0xef4a37661fc503b1, 0x7ae9f0c9809aec26
        .quad   0x453fe7cb6e568b99, 0xf0ab6d3ba5cada3d, 0x8e7605cbad30a446, 0xb92bb15d30996686
        .quad   0x6889a92081239bac, 0x31463e38a80da972, 0x1f4be48a71f54571, 0x58efd92ff05d0613
        .quad   0xeefeb283306eebdb, 0x3b545f3fb4314038, 0xec2c4834324fd634, 0xc92e8dccb0a4f7a6
        .quad   0x1e6139cba6ba0169, 0xcd2dfe6fb2cd3afb, 0xa9cc8c951e57907a, 0x764db213c1904b82
        .quad   0xf93d7049a275fd0e, 0x55ffde89eaaf75fb, 0xb77f5b4f09e8633e, 0xbe25c52127080704
        .quad   0x9800155fdb599243, 0x42297b387e47b01c, 0x3051c0af3ff9fd61, 0xa75f7e6bef2be932
        .quad   0xce0aaf529f08866e, 0x18915110514a79a8, 0x2ab9b372458f1f3b, 0x96fd80228cef9696
        .quad   0x1d8173bf08d25df4, 0x68b4cee07c0a0437, 0x94b7c2d78367e93d, 0xa5d518585f0c373b
        .quad   0x82afb9b01117ede0, 0x08fd0a455d34f0f8, 0x586102c9c8413a57, 0x503529439c41899d
        .quad   0xce4e1df46f499d4d, 0x364e1c3e1a50f390, 0x7a480ad529639bb6, 0x5cd3f5f717e3c107
        .quad   0x1c88459962ff56a3, 0x988f24c09dd1b966, 0x1ff87dfb4f626f30, 0xe93e89a4efc26486
        .quad   0x7062a6a151acc93f, 0x167b8921a215b1c9, 0xab9e3a871343d437, 0x9c9bbfe08f041561
        .quad   0x936624ea60cfa386, 0xdc599210c7ed8e25, 0xec58e0092b9e44fe, 0x3ba14509e730e380
        .quad   0x72f8360fe09eb729, 0xb0f00719bec9bcbb, 0xe77a5c58b34bcf86, 0x8c339fe10978f689
        .quad   0x34781258131f7da0, 0x4e6687997d8507b9, 0x740df5c309f7d404, 0x36cc9d7b5446af30
        .quad   0x27f16ec43e16b25a, 0xbfa1582d032434d7, 0x4fb9101b6047064a, 0xa0461403c9c94de8
        .quad   0x1edd456a87fc6942, 0xb87c9eee3ab05375, 0x2bcd48e383821a82, 0x30e3cb7ac1f96eab
        .quad   0xd33ce0648baa2eee, 0x624f024e68cd2f67, 0x9452dd2f2d92d8a9, 0x06188ca99fa4692d
        .quad   0x9e525d335ebf90cd, 0x5c6488d7d840f76c, 0x2889be41c58c3b93, 0x23c5db7fa78c72ad
        .quad   0x94499a762e4e516c, 0xa8c6580f1c4a13ab, 0x522db8a1e5b8fc6e, 0x7e633c68f82e66ef
        .quad   0x956f489de3e044d2, 0x368b82698519edd0, 0x8d7a4a78a932919c, 0xae3a1c67763be261
        .quad   0x902f08bc355f649a, 0x8f89f889ba57c952, 0x6335faca9e21ead2, 0x9cb8ba8b2695a9fe
        .quad   0x95d004295ee46356, 0xac41ae03f7bd311f, 0x89bd43f0c17a4e3a, 0xb75d994c03a5b6bc
        .quad   0x3b9b5df28babbced, 0x6528c8d594d6d3eb, 0x9e2accd18f38c42f, 0x85bc0599281dbc51
        .quad   0x339d39104f1590d7, 0x5fb9d52e7105df81, 0x0fb531b4350fe575, 0x21718dd54f52e486
        .quad   0xcd8e8b9fa40e4dea, 0x67523de5e6c4aa07, 0x8b3930be978a6b83, 0xdeed99267658fd80
        .quad   0xad81099946ff0580, 0x10148db74f76191b, 0xad093280cd65778c, 0x19f4fc90a7033faa
        .quad   0xffc0df3cba174afd, 0x2fb9a78e02a483f9, 0xfdca66a515968bca, 0x2799fae9c385b10d
        .quad   0xe14bc93f1e57f374, 0xf4aca7aba8a37fa6, 0xc1a5a9193f9317fd, 0x7c43b5dd334aa03f
        .quad   0x84a4e3c1a5e544e8, 0xa98cf01b29418f85, 0x9fc38ff06ff968b0, 0xd8e3dd781665c920
        .quad   0x7cdac702919f23b1, 0x94e2067ab65e228f, 0xb9118b19d9731b6d, 0x15f09a3a509e9f0e
        .quad   0x070f0608080a0805, 0x040205010705000d, 0x000c080d07060d05, 0x020606000a0c0206
        .quad   0x04020e060b0a0a0c, 0x070901000c0a0901, 0x07000c0907060608, 0x01000d050909030f
        .quad   0x06020408050e0307, 0x090b060605040d00, 0x060506030b0c0d06, 0x01090f0f0f0c0a0c
        .quad   0x03010d03040d0c0e, 0x08000a050c030907, 0x0b02080f000c0c0f, 0x00020b010f080301
        .quad   0x070d0b070e0e0e03, 0x0c0e020406040a0d, 0x02000504090e0504, 0x0c0f030702090e09
        .quad   0x080d0f050b050404, 0x01040906070f0509, 0x070d05020809040c, 0x03070b0e060a050e
        .quad   0x040a010f0b0f0601, 0x03070102060c0006, 0x0c020b060e00000f, 0x010d050508090f03
        .quad   0x080b0f0e0f0c0d02, 0x0e010d0e07070f0b, 0x0a0f0b010001020d, 0x0e0c0205070c040a
        .quad   0x30d83878d078f070, 0x88086050e8f00880, 0x80c0b848185098d0, 0xe888f808d8b03890
        .quad   0x20d80010c8207860, 0xd84898e878e86048, 0xa0d0e8981898b040, 0x0808d848808870e8
        .quad   0x001880288818c028, 0x8040d04860e87068, 0x285080c06888a840, 0xa8a0288080589020
        .quad   0xd888882058d81808, 0xf888c8d07808b880, 0x9858d0a0502830d0, 0x80a8001860a028f0
        .quad   0x60509008c8a89020, 0x38708088f0c09868, 0x90f8d828c0b060f0, 0xf09828d8087040a0
        .quad   0x90982820b02028a0, 0x5850b06808b8f840, 0x80d0984010785818, 0xd808a0e848c048f8
        .quad   0x58e81850f820d090, 0x48e0185020a8d828, 0x08b0100848a820f8, 0x905888a0e8508830
        .quad   0x887870a850f0d0f8, 0x48a088e0385810a0, 0x6818286098d048e0, 0xc8a02080f080e068
        .quad   0x6a62c6058459200b, 0x76d853828d614cec, 0x70f619563d570b4f, 0x832b4758b16ccfed
        .quad   0xc9bbc550b618d6e9, 0x9ad63e9210f8b98b, 0x91921b667466db2e, 0x9f42cc69d32466b4
        .quad   0xa62b47d88f657643, 0x1d45431165ef5d24, 0xec4c673dcc56f57f, 0xf6c11c0a6bf69990
        .quad   0xf504bdb0ef14af9d, 0x2b93a0ae969b3b02, 0xd193e2a8ef555cad, 0x29f200e6a3ee0212
        .quad   0xb7b76068ba67c741, 0x3dd68094bddfe484, 0xac87bf067f5032dd, 0x16b6d4fd6dea86b0
        .quad   0xe95c83f2f025e2a2, 0x31a9dcf4c6f47d33, 0xf239637d3a931e1c, 0xe45d4a529003d205
        .quad   0xfb66c41ac47fd1ce, 0xd097193b535c83aa, 0x1a127620ce815248, 0xfa00b5ec5e7870f9
        .quad   0xb0d89f68e9b49fd5, 0xbc1ac25fdda0d9af, 0x764c24da5dd87ddf, 0xdf1bae1db25886e6
        .quad   0x314d16e50339606a, 0x9fa7fc1e9e58d800, 0x233af84115504ab3, 0xceb3f74ea90395bd
        .quad   0xc5af196fee421a35, 0xae9a6889a6a23614, 0xaeb80cb9c1982bb9, 0x28bd91a99e9d46a5
        .quad   0x2f188da2f9bda638, 0xb5bd5f2a5f04daa2, 0x0bf7a4bbb8565ef7, 0x6a9a38f5cb8a206e
        .quad   0x8bf86883747571d6, 0x5597f6b23996de9d, 0xea165f964603fc93, 0x60b6ae365d926fee
        .quad   0x80ec748b32b0b325, 0xf3f1f80951d177e9, 0x0a8f305d0611ca25, 0x452c8f71e80d010f
        .quad   0x0f97a7974756af1d, 0x2caf4760a9681686, 0xf2eb441cc0980147, 0xbc60ea67a018903e
        .quad   0x6f6fdd353aff2915, 0x4259ed201f0a736d, 0x75f71b4094827ebf, 0x75f1fc9c89debd6f
        .quad   0x929d061d623cd6a9, 0xd79378f49f5dfea4, 0x9c2d1494cd448865, 0x1e120e72aaa1648b
        .quad   0xe8a59f53a1dca379, 0xad149c49ace16833, 0x79d9354c5eb344bf, 0x30f03c9906a5e405
        .quad   0x9e46ca68c2ebcc30, 0xa5d0f3ddc80aa8e6, 0x54ad7f5935da0c22, 0xc13e7a4b06a29d83
        .quad   0x40d646b401dbc304, 0xa37979fa4405ac51, 0x8a52311558619aff, 0x19a6faedc9aee4a2
        .quad   0x6dd2dfdc8e5d7d75, 0xa29330939be430d2, 0x19201ca1f6ac6baf, 0xa749ec0e0f833ae3
        .quad   0xdbdf83202386a7c1, 0x74b0fdba33f24adf, 0xa0adfacaeaa44ccb, 0x04436d7dffd965cd
        .quad   0x6c3882f1af26ae70, 0x8bcdc6aa67cef7a2, 0xd3538c4a7eef1380, 0xb9f36aee94774858
        .quad   0xe39662f5430d3f0b, 0xfb7f74cae77f31ef, 0x55d4052f2d16b11a, 0x9e38964a226815ff
        .quad   0xa135bf64e8a958ed, 0x6c5ea7c146b0008f, 0x88cb00cbabc5ed5b, 0x6f06a77c7cac40ef
        .quad   0xa4cf771c5258caaa, 0x81d03a30355ac13b, 0x1927e8a621fe896f, 0xb9b84c691f744cb3
        .quad   0x331545d0381ed3fb, 0x756482aa511b86db, 0x140b6e7efd7402b3, 0x52acb769e8d77239
        .quad   0x00ca01b1d4a3965f, 0x3ef2da26e82f2f68, 0x6eefa4f5b953d0d9, 0x6d7761d2f02f0693
        .quad   0xe8300ab4d4e05cb3, 0x750825e96f462d96, 0xb464953b42781908, 0xdcdb384548d7b2ff
        .quad   0x74cdbb9c222a8370, 0x923725345bb25b80, 0xaa741f4931bde306, 0x05f635d15f6dd923
        .quad   0x924cea5609cc0f5e, 0x7a26dc55fa3564cc, 0xf1ee665eba822242, 0xddd138604897500a
        .quad   0x1e762610fc206adb, 0x5102fa412383fce5, 0x8f7c17073a70140d, 0x6cd6b562d030441b
        .quad   0xe630b3ff5ef9924f, 0xdf3f8f277fa03dd2, 0xc63db1daf79e34f1, 0xcd78830a02a69752
        .quad   0x45e6b60cb5cdd5ee, 0x5601811aa0a0154b, 0xec6c02867f380c04, 0x8e1bc8a57c2faa62
        .quad   0x09387ea4d85ff015, 0xed81d669c7e0ee82, 0xc81471990ef5b675, 0x25abe998947a590f
        .quad   0x91c3807bd866f35d, 0x9777f5e6d474bd45, 0xc04e5339189ed978, 0x0637fc7c521feba1
        .quad   0xf4f43be6f408a7a2, 0xb1f645a212e1990c, 0x47f301601cde5b08, 0x61c35f011827b7d1
        .quad   0xdc12c7ae8aba50fc, 0xdfc42ab9e080e1bf, 0x587fa420d8e75254, 0x3b582fadb6406c35
        .quad   0x6b98539c49d9dd61, 0x0751543b055cae46, 0xe350727658cebfe7, 0x594b2a44d198e970
        .quad   0xd7d1347ff620a779, 0x093f3231595a00e7, 0x519d9b79e1e0b7d9, 0xd239ff162648cc62
        .quad   0xc3a2e086f553ed80, 0x1aba87c8b6de782b, 0x09d85563352fabbd, 0x0f490d2ed1c869b1
        .quad   0xddbe2ef2f0f6c45f, 0x94b35f05b0473edd, 0xdbc673861046d8a9, 0x0b03258896f25258
        .quad   0x03543c55f7d20f3a, 0x1c39ecb9138e217c, 0x24ed350da72a6630, 0x0ac016f2687ba733
        .quad   0x2a49e43cd842949d, 0x745fa21663a478bc, 0xf056e6a85da93c9d, 0x44e0d00e598b465a
        .quad   0x66b219cce64c7f75, 0x219eb32028d5c98c, 0xfe0c9e09c20ec2f4, 0xaee19eaeacc49e17
        .quad   0x1d71071bf49a4360, 0xd127896ac9f17077, 0x7a0f56ffc576adef, 0xab587ae8578ebb61
        .quad   0x870978a61d459e29, 0x73ce5991ecbf944b, 0x6b54411cc0795c83, 0xbce94a67347b7b0f
        .quad   0x1bd755fbb3ba9a72, 0xca31dde54f0fdaf4, 0x2951b25baaefafd0, 0x2948be957c2deead
        .quad   0x7365f10da39b2411, 0xb08b77e0308deadd, 0x68747955201e9687, 0xb85a36245dfd6546
        .quad   0x040b0a011113110b, 0x0e1312160d140a13, 0x1906050a1711040b, 0x15050c08030c1301
        .quad   0x081518021c1b1500, 0x021e1407130f1f1f, 0x1a1a10120b150711, 0x13020b020b03051c
        .quad   0x0206020b1714030f, 0x110b0b151a08071f, 0x121d09051b06090d, 0x171b100c0010061c
        .quad   0x15190a0502021d14, 0x1f181d010c111714, 0x1c060803191f0b1d, 0x011d05020d161c1e
        .quad   0x060304100b091403, 0x0315130c1c17121b, 0x0801191404170807, 0x0a1c000b0d0a1c0b
        .quad   0x1e1c0e130e081600, 0x191e07161910021d, 0x160a001d09171219, 0x0806140f130e021f
        .quad   0x1c1a0e1408061d1a, 0x0a180c171a181e06, 0x0f1f0a161c031201, 0x06071f1a17070b05
        .quad   0x100f17041c0c0202, 0x0108161f0a0d0f07, 0x190b100900050401, 0x1c1f0d0a121e0513
        .quad   0x80b010003000b8c8, 0xd8a8b0304860e888, 0x50e8301088809008, 0x10b8e8f890a06038
        .quad   0xc85028b058287038, 0x38a848680090d088, 0x5850e0b880d0d010, 0x9090c0782808f090
        .quad   0x40d86000c85040b8, 0x50089040f8005830, 0x2078b05888683020, 0x70a830d0204878a0
        .quad   0x508898f0907068c8, 0x9878a868c0483008, 0x78084878c8f04080, 0xc070782888780808
        .quad   0x683868f070c83840, 0xa828980048d8d810, 0xa0a8e04868b0d868, 0xb0780058c018a8c0
        .quad   0xb820e0c0a82028d0, 0xe8c8301028a08070, 0xd800d890e0f880f0, 0x28302860c0e0b8c0
        .quad   0x30b850c878a0d848, 0xb8b8f8a0b09080d0, 0x2810b080a010b8d0, 0xf068a0e048b0c020
        .quad   0xe8b87080b8f01880, 0x400060d0785818e0, 0x80d0582060c80858, 0xf018500080405068
        .quad   0xd18533569d4eecaf, 0x1f9ef43970c83254, 0x4a002e00d3364e37, 0xc6a30de44faa9529
        .quad   0x19f83e333a71bec9, 0x6a85b3bcf7aad8ed, 0x471fd75a2f6f8bf7, 0xfe9729675200fd75
        .quad   0x5995e036c8fc0e44, 0x407f70f2c29104ab, 0xb3294601631fb319, 0x75ab52e168012460
        .quad   0xf78f32b8b02aa9ba, 0xd7b864069a5dceeb, 0xefebe29fb138145e, 0x67b8fecdd2ddac13
        .quad   0x8c7f9a74bc05d142, 0x86339c4193fa6160, 0x895a9c34b7a39500, 0x575aef78b289bea0
        .quad   0x9a38e8cdf52c4f65, 0xadbad95889f1935f, 0x59531931be158e02, 0xa851d9259a6a1081
        .quad   0x5ba250166d29a72e, 0xbc61bf2426195437, 0x2fe68af3089ba28e, 0x18ad62f4b4be658e
        .quad   0x8390e9fcb5bf4ff0, 0x0eca981f3addd19f, 0xe1bea67531267a1e, 0xc5d4fc758d0e81a8
        .quad   0x2d08bff9a480500f, 0x241366cee7205266, 0x4fbeb9fb137364f7, 0x677c7186498923fb
        .quad   0xb21505b2ee5dbcf1, 0x83bb359ff45b298a, 0xe4738a2207af5792, 0x3079b854a65b1a44
        .quad   0x4dd766397e43ca11, 0xd8b72099fc692200, 0x0350b7ace6298452, 0x048253b61f562815
        .quad   0xd155ef7f9f46b7fd, 0x70e27cba7f3a220e, 0xbc3f47e3c3c99b9f, 0xee95954535661cea
        .quad   0x395667455442c8ec, 0xfa7246b726a809ee, 0x754726055189fcd4, 0x141583628f445cb7
        .quad   0x9cfcef267545efab, 0xfe0c802f79aa2f70, 0xa0ed5e1e2fdb90af, 0xd99ce0d7e80e9d1c
        .quad   0x6e02d940c80f9835, 0x84da130bb9aa03c3, 0x353d5e3dbfb65538, 0x36ce2bf97bb551eb
        .quad   0x0a71c6151e5878fe, 0xa6d81ef7a045ad8f, 0x7170ef41e0186dd4, 0x42856a65d65b0979
        .quad   0xd1020e90c3bfd6a4, 0x8f12379669fee74d, 0xefedf8998d5fe7c3, 0xf68a441483ff1032
        .quad   0xe116a6713c4cc153, 0xf2cb4e653199e296, 0xd55cbe7847b04df3, 0x331fcfedee7be944
        .quad   0x90afdaed5dfc2bf6, 0x293e7d12073beaa3, 0xb5367f8cd87d4956, 0x78df3fb1bf7f115a
        .quad   0x256d0edd88ac2fbd, 0x2189e9670c9b837a, 0x653aa4b004942e32, 0xf8fff49bd8e9cc52
        .quad   0xa17fa947e420818a, 0x3a573c1f743f9e19, 0xc373672f0a47802f, 0xe5efe83ae23c0ac0
        .quad   0x18f3c4104f72782b, 0xd1c86572869b69ff, 0xedc07b7899aace71, 0x1f850cd0bf5b74b4
        .quad   0xc39b85ab12c0e077, 0x280fb2634df3afcf, 0x7c2c680c06102032, 0x94bfbd24d1781848
        .quad   0xc0ef439b80e74491, 0x857a9dd19b54be6d, 0x154bc201df2d5cba, 0xea5bfa0875e33796
        .quad   0x1b24bcbc23fb5918, 0xb2b8e2893acc39a2, 0x052936537be382eb, 0x67b18e30468171a3
        .quad   0x5873665228977b80, 0x5d84852818b391bc, 0x71aecf503964ae02, 0xf10f05f7f7810fc6
        .quad   0x2c2529014a652c12, 0xae6b428e344d73d3, 0x7b95bb558a8a6bed, 0x47de35bd29ee8da5
        .quad   0x05af1c9c8e49ca05, 0xd97d774b087ff28d, 0x55b206e8119d0e1f, 0x32381001cae61376
        .quad   0xbb310efaec2b3044, 0xbb07e682d02d0eb9, 0x0253725f7b693066, 0x3e65d381b69866eb
        .quad   0x26d5097d96876f47, 0x5006cb427dee2ef6, 0x77e964402ffaef73, 0x0e022b30cb26e13d
        .quad   0x9b707b962f903317, 0xa9e2edb9f13bf919, 0x0231e7bbe7a10e17, 0x28abd70efa79666e
        .quad   0xa4caae368d0eb913, 0xcd9ccdc48501c16f, 0x8be0b446c2fe1749, 0xc8a5ff0218072a9b
        .quad   0x82eddb9e6c063bfa, 0x4a43ffc510409bee, 0xe36ecf5316384602, 0x278a073ca34ef9ab
        .quad   0xa8fb7c274ee6dfee, 0x20b35c7e1b7bb655, 0xf015a0e4568e1ca1, 0x06ace528459a11a9
        .quad   0xbfa8c120acd4934e, 0xe8964ede19fa9e3a, 0xd15ad5f0dcad01bb, 0x615b71a5f362c5ef
        .quad   0xa8afca31d5d9313c, 0xa6b3cc969855cde8, 0xaa2fbad00c30dc75, 0xb449fbb6a8b92be6
        .quad   0x81b7f74ecf8896d0, 0x07798735f56a263d, 0x55608db8d68aa5a8, 0x7979af20dfce5396
        .quad   0x9e642bc06a46aaf9, 0xc4070f3a768920d7, 0xeac0a41659bfcac7, 0xa84a203c58f3044e
        .quad   0x0ba482254ff351f6, 0xff967afe7de9872d, 0x9d861f85e61054eb, 0x2fa49ef9ba5e9101
        .quad   0x50b3a64a69c71f5a, 0x28e5c62244c63fde, 0xf5c4b9cd44c597ba, 0x9f16b284c89a25aa
        .quad   0xcb1fe0b44a567d34, 0xb8fe1bfb1e737487, 0xb268424038bd5800, 0x504cf67c5bcb84c4
        .quad   0x533d2707432fc4ab, 0xae6b72e1ef64d9a8, 0x36b1c9513dc05b86, 0x5a8d350fce3e6e93
        .quad   0x5a73ad27eb5bcbb6, 0xad4abfe3ef78c242, 0xc811e8650568a0ba, 0x995239e6749d4ba3
        .quad   0x08122918cf467ffe, 0x37627343369be650, 0x90f15c38ba10e8ba, 0x5c43bdb465cb1287
        .quad   0x9d0d28ad6e3de8bd, 0x7359ff138336f890, 0x00f7cee8339176d9, 0x483326245dd05e69
        .quad   0x17fca53da0fe5b12, 0x8ad5877d67cae61c, 0x9cf1d83afd71ad60, 0x8ae3d5dee01e0ee2
        .quad   0x8e7bf8bd607ba96f, 0x10f1c473a0c5d57a, 0xf9e2dba913dfa3b6, 0x0777ad08ee018d9a
        .quad   0xa4e4bbc3a163b23c, 0xe42908eef0bde597, 0x7479883b7850b6a3, 0x1a3d08b4a8eb5784
        .quad   0x151308000a1f0317, 0x18131b161f100405, 0x020e120f1e19081d, 0x1f1701181f151b03
        .quad   0x030e0c16151b180f, 0x010f1a0b1d0a0c1f, 0x16150b150918061c, 0x0602130c041b100e
        .quad   0x1504091300051d09, 0x0f12000c07051a00, 0x16021c101a070802, 0x0717050a04191207
        .quad   0x0f1d091c0d1e1f04, 0x1c10021a03070e09, 0x191b19171e130f08, 0x0317001a0717110c
        .quad   0x1b170a110e110214, 0x171001090e00001f, 0x11050e101e0b1f06, 0x080c01000d0a0c03
        .quad   0x0918011401180717, 0x1314060e0e130116, 0x0403020c18140d0e, 0x151f080c1d011606
        .quad   0x0d1d1608110b0704, 0x091e0b1d0b1b0610, 0x1f091c160f001512, 0x100319131d040b18
        .quad   0x050f110f12141918, 0x19151b080f050c10, 0x1b0e07131e1a050f, 0x01161e0905130208
        .quad   0x28580888d000d060, 0x48485098c030c0b0, 0x6898a0f0509020e0, 0x08a018f028d038a0
        .quad   0x08e0502018f06838, 0x8048986818083008, 0x688838b008282828, 0xe8a0a090a8b058e0
        .quad   0x609820a8c84830d8, 0x2030383058908090, 0xf82878d870382800, 0x68b8a0c800801808
        .quad   0xe0c8485078e8d810, 0x002800a038e8d028, 0xc05870c098705898, 0x982018107828d870
        .quad   0xd81878a060d08830, 0xf8c8d0a0301848d8, 0x28f820f018a0a0d0, 0x08980870a888e850
        .quad   0x8058704810587858, 0x40f0c8889050e048, 0xb8c8f02810380800, 0x28a0e0f82038b080
        .quad   0x30c860a0f0307000, 0x30c8d86038606860, 0x68005060009850e8, 0x88588860c0d020e8
        .quad   0x8038280858180068, 0x40e868b8101008f0, 0xc0f8f040b00850a0, 0xa03890e0c050f030
        .quad   0x314cff80f009a5e7, 0x7c59b5f2b36568a3, 0xe849a56463c43ac3, 0xe17bcf1eb8bce05d
        .quad   0x42fa59d02158bfec, 0xecfbccd8b0b8fa27, 0x39993b3595a9ade1, 0xf59f89a1808c360c
        .quad   0xf5545a6c5c57e8cd, 0x57f858a7d4d47414, 0x3953508c1df6ef2d, 0x014752486046b057
        .quad   0x46829c34ec3bdf38, 0xd92fc84d185c31de, 0x8dcfc094213808a6, 0xee317fc4386ce41b
        .quad   0xaefd9161b58b3a56, 0xe9489a809e1041a1, 0x8f1d5f7f7d931c79, 0xd84e7e9b8d6712f1
        .quad   0xd1ea47180189a067, 0xf4344c22fe1ceb0b, 0x22e26437f1cef4e1, 0x2e10be36cb07b946
        .quad   0x47a237ee715393d1, 0x700a5bc17c7741fa, 0x62144412709a452b, 0x1e945e69abf5ed98
        .quad   0x489e84dc1d89969c, 0x0d34f7e30c90a618, 0xa30e37361dabbd0f, 0x6a791b0b4a285952
        .quad   0x518dce3d2f57967f, 0x7a33d181aa2863a9, 0x614d778001a97eac, 0xc2db84a6dd22f793
        .quad   0xe7f6955c3b42d17a, 0x9ff3c1a6a416e10f, 0x15218477c5f8c7d3, 0x7e3bb9b6a58e123e
        .quad   0x0f28d9ea1ec120dc, 0x8ff50cdb6e2cc448, 0xd9f00aa6e9616e1c, 0xb61fb51077710c1c
        .quad   0x34bf655f724509b6, 0x4b1e6ad2f5f71500, 0x8898ca33bd9d9d36, 0x28792c152b227555
        .quad   0xa1123cf2a5a3d526, 0xc54163a1627ef81b, 0x2d069ea5b8a6a7e8, 0xf862d84067df8a6a
        .quad   0x790a91403b2eb95c, 0x63df6690d43956a6, 0x032fcb3dc40faab2, 0x8734b7f341e70e46
        .quad   0x165e72a91bc889c2, 0x8224a19ee123c2e2, 0x28fd9c0ef9baa226, 0xa1f81ab8599deec5
        .quad   0x388a900c9dbc1d9f, 0x49c1c18470aab35e, 0xf30b61391d26a527, 0xcf328a215551248a
        .quad   0x9f6ae9cb2a3ae0b3, 0xba9633fea0a7aa90, 0x2152963c8ff2bcfd, 0xa4a941a8c6910439
        .quad   0xe29b1622d55530c7, 0xcd8c6e4d5328255a, 0x18ca2c8965efe611, 0xc7644049b46e6bae
        .quad   0xf471d6a7be81e425, 0xd90c33b5f94f5ff8, 0x8d656c489cbedace, 0x4cd7edbe6768427b
        .quad   0x1c418c678eb328f0, 0xd1595866e6291627, 0x1e978549409e6f32, 0x9ac3c7f18c460266
        .quad   0x7598e066c59d77c8, 0x07389df38676622c, 0x6fa42fc37703082a, 0x9a511c5b7a959c1e
        .quad   0xef9029284d9eb778, 0x3b6a2886f8a08262, 0x49866ab30f6c9210, 0x46b32e93505514cd
        .quad   0xf60476f0045ed591, 0xaa145a38d9e00148, 0xfb3d1c0ae25423e1, 0x1b9e3a09692dda1e
        .quad   0xf78c6531fcb875d5, 0x9bc352348e095880, 0x08bfe24ac03f37ad, 0xa4c504bda7364d3a
        .quad   0x91214a69488b5d0d, 0x5a6c597d8bed2604, 0x7e14b3ad8b034169, 0x9f3c848ecb3db05b
        .quad   0xf343d6d8915be592, 0xde850a05bd738ab7, 0x853784c8520911e4, 0x07bc3a49cb0f4092
        .quad   0x9f30f6d4fcbf790f, 0x829523f38962f046, 0xd18e62c2adcb8a90, 0x1484140da5622537
        .quad   0xca3ff036af7a1b2f, 0x6f3dbeefe8ff59b4, 0x635b02d112f6fbcc, 0xfc76abf14c3fab81
        .quad   0x51669787da40c788, 0x6c4c5dee826d4dbd, 0xf103e12eaca4d9de, 0x3b96f7a9f4df0237
        .quad   0x755b7c299a87cf96, 0xb8eb29487f41b04c, 0xda45447e8abad42c, 0x5c283bd5256e9c62
        .quad   0xb88a96970000c415, 0xac7636822a6d0298, 0x6ee9c04243feb55a, 0x3a27777d46734329
        .quad   0x1d72261b97d2b8ab, 0x3cff24eb251da3c4, 0xc76164c296f57e04, 0x8c202d1aa534a853
        .quad   0xf3a219bd7083afbb, 0x5b53dda43b28e576, 0x1d4a7732c25f6b03, 0x9547145d5f9a1880
        .quad   0x48237d8e1d4a2993, 0xa289041a02c9b874, 0x9f5f19cb076021ad, 0x58cd9f63e31696a0
        .quad   0x604d08ec7433706b, 0x9f63440b0ddf6ebc, 0x3f33c52c0fb3c3e0, 0x5e606c32efc0bf8a
        .quad   0xe1ddae6ea3180be5, 0xc4869543c2ad172f, 0xb24bcf34c045c375, 0xa51f5407885df27c
        .quad   0xbbb34066114d9d48, 0x2e69d306c6432fef, 0xf2fb467f13937e04, 0x313281211787e290
        .quad   0x5c2950388903c2cb, 0xcb5ae75a9c17360d, 0x664d0dc120d7f206, 0xb97148d16a57df80
        .quad   0x77567a8aaf678ad0, 0x9c1b33bc147fcc5b, 0x0278233d4abfadaa, 0x9afae88fe4cf1d74
        .quad   0x1d4eb86593fabb63, 0x79afa61d08e47cca, 0xda099cd5bc665752, 0x00696c1feb9bea7d
        .quad   0xeac51fa82eeae2dc, 0xfe82b0a3e3bda1f3, 0xa5689bb3b01d21b3, 0x5ef78bf9da749b2d
        .quad   0xc096143bc147d879, 0xe1c0ec03178ca7d3, 0x2f28b0c73a4c18be, 0xc3e9acfea4ef3335
        .quad   0x4fa873e9f1a317e3, 0x4bd0f127d70526ef, 0xead7606b60448ac0, 0xacba23eb8f95646c
        .quad   0xa956d174e360281c, 0x48f1a141b698c7bc, 0x023e6816018f079a, 0xa64a1ba042b5d0b0
        .quad   0xb76b6494fee8856b, 0x0fb297fe65d1a100, 0x2bb9eccb3aed1f55, 0x760713e710074df7
        .quad   0x723ee9afb731be27, 0xfdffc4be22ab6671, 0xb803f87a2e66833c, 0xc743b90df6a66ac2
        .quad   0xe34871ceafb878b5, 0x91a9880b20456125, 0xfb4b1c5eeef53fdd, 0x48453db5a178842c
        .quad   0x298c1f0fea7404e6, 0x954da5313e575a95, 0x1b83958391f5dcd8, 0x6496056ac5335ca0
        .quad   0x041905130108160c, 0x06181e071a0e0115, 0x0813160419031013, 0x1a0000061a1b1303
        .quad   0x151619040e010a14, 0x121e031c12101f15, 0x010c1705131e121b, 0x0314161d19061315
        .quad   0x06140c1a040d1d12, 0x0019020c12021407, 0x0c1117050f18081a, 0x180a111e1106171a
        .quad   0x0f0b040410111602, 0x010f001602091010, 0x0d0c0f1603031d09, 0x1d141204081e1f1b
        .quad   0x1707020e181b1512, 0x1e01141916040c0e, 0x0c1608070a191405, 0x030b0f00061d0c00
        .quad   0x0106130e1b0c020f, 0x040f071f15090913, 0x001d070411140a05, 0x061a150b041a130a
        .quad   0x0d13090513071e1d, 0x010015011413151d, 0x0a14121418061102, 0x01010618001f0f03
        .quad   0x1818101609021519, 0x1d120a1211071208, 0x1e160b1b14161c15, 0x051d1109031a1401
        .quad   0x70f020789090b020, 0x88b0782050400058, 0x1088f87808f020a0, 0xb09080305088a068
        .quad   0x50786010a080c0f8, 0x0818d0487848e868, 0x7898a80818c8d0b0, 0xf018f008b8089030
        .quad   0xd0d0d09810d0a0a0, 0xc0a8c848b060f870, 0xc01838e0a8182848, 0x48c86018e07008c8
        .quad   0x0020a8b8d0e0d898, 0x98d898c0185088a0, 0xb828509010b068d8, 0x9828b8f030184838
        .quad   0xb0781098d0e058d0, 0x0070782838309810, 0x40f8a8d0785828b0, 0x30286070c048f880
        .quad   0xa8b81090903898e8, 0xe050c05008e00070, 0x78404878e81008f0, 0x5878c03838503050
        .quad   0x70083818b8081058, 0xb078c02828382858, 0xe8f8802890586090, 0x50b0c86858e04830
        .quad   0x78c0085850e8a888, 0x3038d83080685880, 0x680820a890f80810, 0xc808002098e03058
        .quad   0xd4f6bfce6f977437, 0x97bac7cbb0bb6aab, 0xe3df310024a61918, 0xe69aa983a40f3ea4
        .quad   0x786cd94e76378e48, 0xc3ee1a283ae30fb9, 0x8c1de65b3f35db3e, 0x10d79aa363af53fa
        .quad   0xb8bd3494832902dd, 0x0a97e8d747003f20, 0x0b256991ce40396d, 0x04e38c19848b8e17
        .quad   0xc2b4ac539b90e96d, 0x700549446fdeed77, 0x6d7956f8cb35b370, 0x2aac23b17f88cae6
        .quad   0xe8fafa9ef8ecd4d2, 0x67d031bf2f7b6937, 0xafdaffce85c2166a, 0x88e4cef28ba166c0
        .quad   0x69868db3007a4c90, 0x994ae113caed4994, 0x3be98e1df7693826, 0xe77123b9cb292453
        .quad   0xa45b6e14a7e10944, 0x20a248f7af3b5580, 0x5bf7949df616852c, 0x0f1099adcad58559
        .quad   0x8386146084ef9de1, 0x92d530c0f8d6c97a, 0xd2809f0eee03e37b, 0x2c4f53e73a04095d
        .quad   0x521ba2a463d37405, 0x716ef063f414be7d, 0x980d50f6af9b943a, 0xe1818d2ff7f71898
        .quad   0x5bd182b215d1de8e, 0x51f5f4ce0aed90c1, 0x778d0e35ee831b7a, 0xaa41852406b77094
        .quad   0x17817bd845b2a182, 0x41f88f8e6ed3239a, 0x06dcc64d057a3ec2, 0x5035d49d0369b9ee
        .quad   0x647dd5307809f9df, 0xd44a37ed54350b7e, 0x5d77015e1151287c, 0x5fd8485a35f148c6
        .quad   0x6960717ccfe1c9b9, 0xd1ec6ee6592de71f, 0x8444eb33530d7ad8, 0xfa572eee47ebb42c
        .quad   0x8f9de4ca362dd845, 0xd1e9fc3121358749, 0xb68fb8c1014f3595, 0x59f97003493e3a9d
        .quad   0x9af495b36b0dd6b0, 0xa0fc806984ce1e49, 0x99989ab0cbf81be9, 0x428e0e77ab5ac2af
        .quad   0xdf84d0b1d82069f5, 0x55baa14b64e91c58, 0x6553ec2ead711091, 0x9de146d4265dbb3b
        .quad   0x054e24b1d2f52c04, 0xd33a21cd2885b8d6, 0xcc63caa2eb53c62a, 0x195da5c501671f16
        .quad   0x35b268da4c9f5b6e, 0x2e7b4456d3614a2b, 0xf8e20aff875e3a7e, 0xf840db8e0ee102c6
        .quad   0x7035690f9d258636, 0x32137a5db7ffb1f6, 0x1ee113d0a3299560, 0xfa8f0f4162463026
        .quad   0xe360e965796456c7, 0x112e57163491799d, 0x85ee2e1d371ae1be, 0xff81fc20a7168300
        .quad   0xaafa0e88276f0afd, 0x364725457c2eded9, 0xcd1ffb5fd6c3dd1b, 0xda7e91e3ca13508c
        .quad   0xc2e9f4ac61da5a83, 0xf5a35ef1688be64e, 0x3d08f4996700b09a, 0x99946ac0a2d5c6b9
        .quad   0xafdb5b31c5fab675, 0x157c5029d78eb83b, 0x141630f5ea74490d, 0xfd632c9847bd77f9
        .quad   0xa5a4b932942b3e9f, 0x9bf2471cb2091ddb, 0x5eefdc347aad5f63, 0x39f8383af4b9dccc
        .quad   0x608363053d995b22, 0x4e43148f103efb3e, 0x872231e2a1f8e0b2, 0xe97bef12bd55da59
        .quad   0xde040b8cb3489e96, 0x0881a2dc85f36439, 0xc56cf42dfdd3f06a, 0x74e5c118593e8c0b
        .quad   0x0a0cac74d4d13a1e, 0x6cc8e8cdb1448e94, 0xb5b1349bd2dd8139, 0xf24340382777af96
        .quad   0x59d5deef84f3b302, 0x441e6df1b92f1351, 0xae83b7f324a7d0cc, 0xa99f70df5b66a133
        .quad   0x098041f642d67f7f, 0x82780214c8199eae, 0x0fe5409f255d7033, 0xa85fd7d02b0f3e71
        .quad   0x5d727b05825fbea3, 0x5813b8baf0ac22a7, 0x8f1a8188c573022e, 0x4cd80fcbac961577
        .quad   0xdc57a0721dfb6691, 0x304e2e3158f94157, 0x4aa75feadce27d9a, 0x207f5747075d9167
        .quad   0x7a7e7a30f88c4da3, 0x12d662d74a2b1899, 0x43569e92dc9758a8, 0x3852930d678c2002
        .quad   0xbd77406e7bf0b7d9, 0x4318bda5fa5d825d, 0x112f677079e16d36, 0xb786188c676b026a
        .quad   0xc0e4d2d7e5d58f58, 0x5d9de028cf9e299e, 0x03d278a48413cc4f, 0x39af668da5e8781b
        .quad   0x33be975fb456b338, 0x90dcb6f80a7c61b4, 0x0392d6b92029211f, 0xd341dd24726eb3f7
        .quad   0x4daaa4ce62ab4ce4, 0x9397e312b3515a4c, 0x9b4fa8e7fdc7b96c, 0x7268443b38dc95ae
        .quad   0x759eb5fd36f914f4, 0xdb7b21a338ac4a12, 0x8de31dbc49ad0553, 0x851b83f3c90a14c1
        .quad   0x2e6784028b478c9e, 0x26985cd2b04be55c, 0x3a1c4531a770a817, 0x9a66d9ed07b77f08
        .quad   0x1473e5d8d028f1b6, 0x82a2d2e9e901b516, 0xe66a9c2ac1d5fa44, 0xa59fefb65a998cd3
        .quad   0x3e566f89dd7b3b2e, 0x317a24b7206a184f, 0x82d36084b028705d, 0x774d6df64677592f
        .quad   0x87578e21be1eb951, 0xa427644dd241539b, 0xa26b7d0db6dc3585, 0x25463ef0a03df9ff
        .quad   0x118edf2ddeb3e840, 0xf9a4c1c9a0c255c5, 0x42316ef3b877888c, 0xaeb661321160fceb
        .quad   0xdf11e834eef77cb6, 0xbcc8cb758baa6d02, 0x4d76f09ba1ff7c83, 0x59be32cc4ac9c275
        .quad   0x174b6ccd25f2b302, 0x7448c298c9cc4256, 0x54bf310ef9a59153, 0x7a76719c0b749cd5
        .quad   0x6b19663221820c46, 0x1ac8c5c6537a4547, 0xc1cbc7e9e840c6bd, 0xd4efa965b2b2a287
        .quad   0xad1260c46e89da81, 0x423062ae0dc959e0, 0x9094dee1abf4479e, 0x39436ca7d6d06701
        .quad   0x78acea7d16343a50, 0xe4a3d2d01641b592, 0x5739393e9d7a7cbe, 0xcafa500acb74ea5d
        .quad   0x4be5136d7dccd5da, 0x66e5c2ce190d2cd1, 0x8012d5d1c443c512, 0x148574600958b845
        .quad   0x161c1505040a1a08, 0x15061e160e1f0708, 0x13010f031e090c08, 0x1819080f1d1b0c15
        .quad   0x1314100c141c1a12, 0x180a090509130417, 0x0a1a1e00140f0e05, 0x121a181e000b0d12
        .quad   0x09041008190b1b04, 0x0d0519151d040d10, 0x15090a1117061d0b, 0x140d051819161a00
        .quad   0x16110a0b170e020d, 0x141b15170c131d02, 0x0f140b0d05080212, 0x1a080f0607130e03
        .quad   0x0a0715160605150f, 0x191809190d0a1616, 0x0f17091d161b030c, 0x0609130212131f15
        .quad   0x1f0f190e1f1a040c, 0x121f0b0517161814, 0x080d020c091d1207, 0x1709001201111206
        .quad   0x0a0f121918001c07, 0x160704051f0e140a, 0x130f0001131b1a0d, 0x1a01001508021f1c
        .quad   0x1809011f0e02141b, 0x1e0e12141e01000d, 0x041c01120319051f, 0x11151717071a1909
        .quad   0x58484808f0e808e0, 0x50f8e83848b8e8b8, 0x10a0b00808b00068, 0x30d0c85808903080
        .quad   0x6048302000381818, 0x78d028680868a0a8, 0x78b0f8f8c0f0b028, 0x18507008c090f010
        .quad   0xa00068e03038d8a0, 0x68e860b0986050c0, 0xa8009878280888b8, 0x70709060e8e8f070
        .quad   0xd82038506070b858, 0xd030a018b0a00000, 0x70b8f070b8a808d0, 0x9888509850709818
        .quad   0xd8d87028e81888d0, 0xd84040708838b830, 0x0000b0d898c0f0b0, 0xb838e01058209010
        .quad   0x78d0c8e818c0c8c8, 0xb888f890084818a8, 0xf8e8a0b8c8508030, 0x307808c07800a880
        .quad   0xd0a0485898801020, 0xc8b0b080b0185848, 0x08a0f0a010b058d0, 0xc0b0d07890880858
        .quad   0x1868d8e088d03890, 0xf868609068b8a8f8, 0x082018b000306000, 0x481830c860403030
        .quad   0xb9de54712bad066b, 0x0bd3e3107cc7cc22, 0x58f2dd0adb41cba8, 0x31102113b4e4bcd9
        .quad   0xc35ef7ed1e2468c1, 0x1aa681da66605053, 0x68285ed7fd43bf1e, 0x0afa81d28f42485d
        .quad   0xb03541e0e4d436a5, 0xcec85bdfe1d661f5, 0x9c6d4c52161b6a16, 0x2da2996ab05525a2
        .quad   0x7fbb9a795368df80, 0x8ce1333183bea5f2, 0x5b97d3214bef80c7, 0x28543b9b70080d73
        .quad   0x77ccabf72fd44b91, 0x649dc3b9c3f20dfa, 0x989e93251b497bb3, 0xfe0bc5521e5b848e
        .quad   0x3283d3989907dd0d, 0xaebf33bbbf147698, 0x98f2a228594e5f61, 0xef29839ad0769e66
        .quad   0x602d39744c9da7ce, 0xd20baa1237d0d16f, 0xc13b5b221c9ecd40, 0x51d77f12050941f3
        .quad   0x1a7210fc6586d824, 0x089ac32d6f07484f, 0x420f01e0fa9f1ffd, 0x2df32e7c9d8c25bb
        .quad   0x248e2f198ab25844, 0xc5733ec0d7557557, 0x0c445d42f4e047cc, 0x433397125cf6b414
        .quad   0x5db9dcd26824f391, 0xadeba92d50123627, 0x5934421bd4e5805c, 0xc6133a1485f34350
        .quad   0xc781d64ba7d4fddb, 0x301d65a5d68e0433, 0x37795e0f3ca4305f, 0x32508ec4120590c1
        .quad   0x234ea0c3f11376ed, 0xc12d683baa4d7d7d, 0x06f10f7853583317, 0x8bbb27245784da15
        .quad   0xd0b9cbf9c4f9efea, 0xe2a4a98df226f9e3, 0xc89b19bdddcb8f83, 0xee6a072c9181d969
        .quad   0x3ae1d170213bcd8c, 0x8bcb26a7e7028bbb, 0xf1ed3575bc6570d3, 0x8e5baf7840e62d58
        .quad   0x1a7b9f2781e7f7cc, 0x91a6a20724f8ae0b, 0x7b1aa6ed99d6593b, 0xb8976a21840aeeab
        .quad   0x4bfb58fbcc37a59c, 0xb9e6d85aea5b42fc, 0xd66c0045058bb899, 0x83d4193c99e8c96b
        .quad   0xc4da54ae7b4f59e1, 0xc5c92e533295448b, 0xc60aae23e83e5b10, 0xe6d819905108919a
        .quad   0xec7e979fb614169f, 0x4877a64ccf01a882, 0xadd3aa1601a4fc2c, 0xaa8943c10e0d9c80
        .quad   0x560e5001a0793f1e, 0x1049acc44ffc4871, 0x7f04314293f10968, 0x7641928a667a55ac
        .quad   0xe8b64466eb039097, 0x8ccccbab2a1ee5fa, 0x1a05df2cdad7171a, 0xfcf87028d24c3064
        .quad   0xb05ad3f343e400d4, 0x7e2c584261e00bf0, 0xbe6f6e3901c61193, 0x627be56e15bd027f
        .quad   0x8449df6b1ef81e2f, 0x937d8290007da3a0, 0x456965e36a257191, 0xa5ba8a3200e1b74f
        .quad   0xb719e30fde3aa08e, 0xb15c10fbb86dea1d, 0x4e108b0b419e83e2, 0x247f43eca0db56fd
        .quad   0xe8d87e277e9d006d, 0x949ce0f5c162830c, 0xc1b0fa63744b4d63, 0x62408f1eebb11466
        .quad   0xba45ffd8f5807765, 0xf06d061d5cf84732, 0x8cd4c315375923d8, 0x1a9cdedba1e8fd66
        .quad   0x10797c1eb8c36b19, 0x5fab0bbf2f2296fe, 0x010a4f2d278ee9e9, 0xd4339c67b2d59532
        .quad   0x4719c9388843871f, 0xa34439dd7e569651, 0x41b7567654f8cb7d, 0xe72e5910eef1af58
        .quad   0x35f2c6e5064cf639, 0x964dbad6ddc78625, 0xd87a00888b4b2d44, 0x8afd6a726238e783
        .quad   0xad9439d5b8646901, 0x1315a4703dc3a90c, 0xa6804f6db26183c4, 0x4d1a90581829bde3
        .quad   0xe0e4314b3614a6b7, 0x3646a450631a6f9e, 0x0ac6d6e4aeb98812, 0xe07bf334577d6618
        .quad   0x4ea35b71d5b86733, 0xb5b2a2476583751a, 0xeb87f5c2af33e94b, 0x742c17c98683be65
        .quad   0xbd35f279a805c866, 0xc8842a1f7b363135, 0xb53b0897e052deed, 0xbf70f5f1e6166bc0
        .quad   0xcacee8ebd860ba36, 0xc39458023582c6be, 0xfb6bb72254defba1, 0x12200b6dcf7ea780
        .quad   0x51acf1065456b71f, 0xb4696c2ad2d1aa80, 0x4bee289ea07d941a, 0x7d7f24e7d1305f7f
        .quad   0xd4117e9e4da01cae, 0x01a784c566cb127c, 0xd69905a1da4b5c82, 0x688d8362f2fb0ff7
        .quad   0x5d5c0718d21987bc, 0x5a935cd8c24a3bd2, 0x8fee1115cd7708fb, 0x5b2905524bce4da6
        .quad   0xb8c32df16ab5de35, 0x8c1087f0b7a2d7b6, 0x5bd025b953d2a054, 0x9baaccb6b95c4392
        .quad   0x7eccd924940ef7d8, 0xda81e2ceb87fdb54, 0x44fdae0b2e4954cc, 0x2e106bf2245c32e2
        .quad   0x4cc1fc99c4777dee, 0xb6deff886572269c, 0xa64538c69bd52478, 0x0878cef3241fcd0b
        .quad   0x883dbd7130262f7b, 0x7c6f451dee607e03, 0x3c1aa438a291bcd2, 0xdc84b017b635752d
        .quad   0xc12ce15e6344fccf, 0x6c5f58d187059681, 0x7f64eb7f5a150004, 0xd8496e076e45b05b
        .quad   0x7122f3cdf7905ba4, 0x1e23ba2b5d719617, 0x3fac06526ce99c81, 0x009a014a8db55c5f
        .quad   0xc40c74622f5c7eac, 0x11fe737ab6f72ea2, 0xd626a4df701419c7, 0xef25875a9cd9e0b2
        .quad   0xde6357be3055ba04, 0x70b6fee027c16308, 0xf427bfd9d1696019, 0x8ccd5ca085ce354a
        .quad   0x343dd41478f7b242, 0x1409e4ea319eca3f, 0x6f3f229f9904a21d, 0xe240a061d4432e4b
        .quad   0x55899a8e593ce8e3, 0x5135a348d8b795f2, 0x6a41e661597b2bb5, 0x2e67a9c3008cd0eb
        .quad   0x938c42667deec543, 0xcf912ca246d5414a, 0x1da0180cacff56eb, 0x0b1c3d1f78c7744c
        .quad   0xb491ceb55c9202bc, 0x373d24eead8d7fba, 0xca19718b2aa725ae, 0x06c4fa96cf29f26c
        .quad   0x170c0d020805161d, 0x1d1c121402010c13, 0x1904070f081f140e, 0x0b030b0d10130917
        .quad   0x061510071106101b, 0x0e1f060909130215, 0x1a0113170407051e, 0x1c19011b100a0a03
        .quad   0x1d08131401111714, 0x050a040419101f04, 0x000f021618180914, 0x050c060611171a16
        .quad   0x111f07121115160b, 0x1a1b190113140015, 0x0116150d0e161b0e, 0x0f08050e1f031610
        .quad   0x0d0c0e0b0a1d1407, 0x171f000a13171001, 0x0c1d090f130b1203, 0x0300060c1e0f1211
        .quad   0x1e1c05140119121a, 0x1b100c0505180b1c, 0x1a1e0b0202141c09, 0x0d0e0a05191e0606
        .quad   0x1a18160d190a000f, 0x1b1908101511191c, 0x15180803080a071c, 0x030a0d1104020c17
        .quad   0x1d10041402021b00, 0x180217180a160416, 0x171106061c0b1808, 0x1e161e1f0e160f03
        .quad   0xd000f898d0a860b8, 0x189828c8b840d880, 0xb8c0f06068882810, 0x9838e098b0986048
        .quad   0xc89088f800c860e0, 0x304030504868f890, 0x08b82890482838a8, 0x68b0a028d010c8a8
        .quad   0x88101050f038a858, 0x30a8b828389068d0, 0x5020e01808880870, 0x88a0f8f8a880d050
        .quad   0x702068c8681840a8, 0x80e838d0004070b0, 0x60b0904888c8e0f0, 0xf840d88800b07098
        .quad   0xb078f0f84010a850, 0x507828f868401860, 0xd0a8607880c03008, 0xf0880818f030a088
        .quad   0x4818e07048789828, 0x90985880188098f0, 0x90d060786810f028, 0x58107040009078b8
        .quad   0x3020c860805048e8, 0xa058a800d8185008, 0x60c810b09048a000, 0x18c8b0a050c83028
        .quad   0xc8a0e0d8b8b8f860, 0x6018007858e83068, 0x1898382078b80048, 0x0028d0b01020d0c8
        .quad   0xeef681280799faac, 0x33197357a0627e27, 0xfb4606761d325aa7, 0x3c7bf04ff19d8fdd
        .quad   0xcf3d1e8054dbc8a2, 0xcb99d863a822e6f9, 0x74fd39f28bddc7e6, 0xe8022f8874461774
        .quad   0x5e06f7646cf0180b, 0x1428c35af606e05a, 0x82aafb69d0512f50, 0x72f9103c4926bb66
        .quad   0x3aea8a45abf1b1cb, 0xae62f8ab602adc8a, 0x8a9dd259cd9724d9, 0xfd476476cf225d2a
        .quad   0xafc852f8942522d9, 0x848deec845f1e34f, 0xd8c6473d183a593c, 0x619bdb5815320a3d
        .quad   0x9d135d07a0f8edde, 0x8634875675689c8e, 0x021d6f6b015aa56a, 0x1bd12c86abc1469a
        .quad   0xd929effdf9e67ac8, 0x45804f1c9c8e09a9, 0xe79cbcb7353028e5, 0xa91f16289f649893
        .quad   0x2949950b4c455470, 0xcb592711b8cef990, 0x4e11c9e9de9ddc8b, 0x96177eeb968eba94
        .quad   0x369421ec2bb6800e, 0xda812d6ce5204244, 0x0e89c1dfcbbfefa2, 0x0ffb618484bb39c4
        .quad   0x6a2cba7e33570c51, 0x4008d0c4b3937ba4, 0xdd317e4edaa8072a, 0x49ae760700feedf6
        .quad   0xfbbd5863f7c83b02, 0xfe7a2f51f2b8a76f, 0x92b307b740e120fb, 0x6ca06e36a9c678a8
        .quad   0x18df06f5cba6db65, 0x2ba6187365c898ab, 0xa2f29cb3557dbb4a, 0xa92995c4adffe923
        .quad   0xe8922a873821406b, 0x6117aa51a2659c9c, 0x56a1ac0b22110802, 0x2575b1efa93e5b50
        .quad   0xea870839cb3c20b2, 0x5e268d5d76fb8d4d, 0x5359dd1ea5357dbf, 0xc0c4ea19cebd40e7
        .quad   0x37524789400ddfd8, 0xe3146d91ac7bbf61, 0xd4480c81aaebf183, 0x23c821da63dc8103
        .quad   0x40c8e35d09b19648, 0xc7051ac4d07910ad, 0x236311567051c123, 0x8681cd666a507717
        .quad   0x3d868fd8bc952e63, 0xedee878846cb664d, 0x5b032fcd146fe970, 0x5d462dc8ee7bcc04
        .quad   0xa3f4eb08d9f900a8, 0xdaec656cac4d8b81, 0x86f158904270f3c2, 0xff7e2d1d35cad86f
        .quad   0x22f5c8a7d33655fd, 0x2d0524a9d09efb56, 0x4fd43c132945730b, 0x940e6e0ab4088044
        .quad   0xd056f88abf53f305, 0x28915aafd2da2a31, 0x0084fd12f6902113, 0x77d45cce14e81792
        .quad   0xec106d246a3aefcc, 0xa5387f5bce545e71, 0x7a8117486c272c10, 0x96f358741b2dc48f
        .quad   0x0e65c1d4a37fba56, 0xb69a02f43cbb2698, 0xb9dd9b4bd714da4a, 0x94022f4d1ba340d2
        .quad   0x0fe0a03a86db6fce, 0x0bd36b926a79faab, 0x8ccd362a5776bcfe, 0x63646bef584acfec
        .quad   0x1536f82e29e52872, 0xff927df38cc250bc, 0x3dc92c0b191f0f92, 0xd4e24ce923b3d5c3
        .quad   0xb634874f7c7cce8f, 0x169f1f1987149f2c, 0x106fac79b53cfc5a, 0x17947abb6bdb9fba
        .quad   0x4d08162151ed43d8, 0x2425ab8aca412de9, 0x894dc282ccfdf3e1, 0x3537335d6bd4d41f
        .quad   0x79932ac189083b22, 0x15aef90f601f1636, 0x371a73475016e481, 0xba8cd3a32a229e87
        .quad   0xe6aa5bece89b95d9, 0x463aa6a221c1d988, 0xf886d04074b2e0dd, 0xab544cc8e1016ccb
        .quad   0x8fbc0ec991d3cd88, 0xde9d5fe7ec01d17b, 0x6e1d51ae34cf31ce, 0xd0d76d6b101ecbfc
        .quad   0x26a5ee278add1e2e, 0x12ad07e8ff68494e, 0xae6b697d15d2c1f8, 0x8942be0ed34e03d1
        .quad   0x16f733f9a9f79236, 0x1402664e888ffa45, 0x5e6edbcea3c1fe4f, 0x48328bd0a9d1fd01
        .quad   0xa0fd6851f580adc9, 0x207961ed6c6a99df, 0xefa7614fa7804dea, 0x9da852de58a07fef
        .quad   0x59f467d2543fe990, 0x01e1ddff646ff026, 0xdee3ceb6e974bb38, 0xe69964b83bc073f3
        .quad   0x460fc5e91c5abac1, 0x5866ebde9063d3f0, 0xced8bdd80e3710a9, 0x204fde491a42e935
        .quad   0x3a5ff85be7018bc2, 0x59a77bd8f60ba57d, 0x378f09565de4712d, 0x3b2b26aaa07514a3
        .quad   0x4f156a25a73f66a7, 0xd522b87670132739, 0x39048615b5caa725, 0xd3a333efc3b15916
        .quad   0x0936ed9be846e553, 0xa53951ee00ec4ba2, 0x69e5dcb0dcd419cb, 0xadeca531b0acc089
        .quad   0xbb9e559e7fed40ae, 0x5244f5500cd9c67d, 0x57a4478d65c347ef, 0x5f5460ca851ef6a4
        .quad   0xa0174f6aa82d24ce, 0x46f5d1fb353b4548, 0x6af3050a18124162, 0xa286741178175265
        .quad   0x2da2166bf7dfd56d, 0xe49277a385b0675a, 0x1c385534fff811c9, 0x9e6866dfdd6897f3
        .quad   0x1164dadce0811985, 0x772b9500a602d1a4, 0x7910635a7c6793bb, 0xe6d0583a55131e99
        .quad   0x53a2d7e08ee17ee4, 0xcb9579b200b138fa, 0x043405ee026bbef6, 0x65ff5a99a65277b2
        .quad   0x322cd1b3e2ad8508, 0x470f45960f1040df, 0x5f7fde63a5ff3dfa, 0x7a879d5119052009
        .quad   0xa6243809bc182e05, 0xd696a7f5ab5c875a, 0x439de4569c32a3d0, 0x05d482f4b0a78eb0
        .quad   0x2ec76a3be8cdad22, 0x9d359deb7fb77a46, 0xdf26f1951e23198e, 0xbad5dfc968805b98
        .quad   0x0bd41d115283d5d1, 0x406d9e92dba0640e, 0xe0ca0a8aaee3d3ee, 0xf034cf2c2d4117b7
        .quad   0xcb19352c326400a4, 0x6efdb66a881479c3, 0x1da2e873155e8e06, 0x2182496261dc7abe
        .quad   0x5f751fb47e6cc24c, 0x82a616a919733bee, 0xff53a5c187ebf821, 0xa2f9b489069d9a2c
        .quad   0x0816130f12111615, 0x07121b170202191e, 0x0e1210161b1e0b09, 0x011e1606171e1601
        .quad   0x0d0a141612040012, 0x100008131d171e09, 0x1318081e07060105, 0x10120c1703151502
        .quad   0x1a1d191f1a0e0003, 0x1f0d160b111e070e, 0x1619160a011b1810, 0x12190c1f021f0510
        .quad   0x18071e0f170a1316, 0x090118010a081b12, 0x08181e0306051d12, 0x1107090316181409
        .quad   0x17001410091f1105, 0x0d091c0c1403021a, 0x0a0d130c03031e04, 0x1601030b1f0f061d
        .quad   0x180a040b081e141f, 0x0606181018170b16, 0x170c1d0c0a09020a, 0x1d0209111d011a05
        .quad   0x1f01181615171800, 0x101d1e17051f011a, 0x0b051517030d131a, 0x1e1209100f100a02
        .quad   0x140d120b0f040305, 0x1f150c0718180b07, 0x031f01161a111c11, 0x1f12191b16081a15
        .quad   0xb0d090c8a0289030, 0xe010c850d0a89808, 0x38d0f8305810a8f8, 0x00d0705808202060
        .quad   0x90d0d8a8d8484860, 0x70c06080a0b0d820, 0x68a0e828c8600870, 0xd06880d81878e8d0
        .quad   0xf860903080986028, 0x28e8a8901050f038, 0xf8680800e0a80088, 0x3048e830d070e068
        .quad   0x201868c0e8e08848, 0xe0d85000804048b0, 0xd0c090e8d88880a0, 0x40784840f8a0a0c8
        .quad   0x00e0a8a85858f848, 0xd880984868f0f878, 0x087878e0d8b89850, 0xc8f8f030d050f010
        .quad   0xa878a808b0508830, 0xc8f01060a0f8f0e8, 0x88b07810d8188078, 0x1078306810c078e0
        .quad   0x2868e08858f810f8, 0xb84810d0e010d8c0, 0x005848d0c8b0b830, 0xd040d070b8c03830
        .quad   0x68c03078c0a060d0, 0x10203800b0d8e048, 0x50b8f050c030b0d0, 0x18f090b818a88088
        .quad   0xee786f9b9da08230, 0xea27208a0571f98a, 0x16ccdabc8ed7563c, 0x2773982ba6bafa4e
        .quad   0x3371ee2337d23e95, 0xac1bb3ffc8c2c09f, 0x77c29c3548f73c74, 0x1ac75282b9cc5579
        .quad   0xf36162d5ed3a2976, 0x09b73cd753bfd5a0, 0x7a8e59e8f596e0f1, 0xe4520302d9725e19
        .quad   0x60fc6b6f8e900c5f, 0x41e70326b05ec282, 0x746c1e92a4104dd3, 0xff8041fb21303fb8
        .quad   0x112759d623b8a3d1, 0x3bf79bb375175f5a, 0x5e4fdbf4a22baa66, 0x80280c86a2ff554d
        .quad   0x6d684da64b0ecdf9, 0x625990aa81a841b1, 0x19e392d86d6a036d, 0x251cea4094a0495a
        .quad   0x83674eb67d27b7d2, 0x3224577d5d3c484f, 0x61a51bf69e5cc8ee, 0x9832c4b5c56ccf49
        .quad   0xeec625f09a6a8c05, 0x699051f6ae043139, 0x90ef6c880a23173d, 0x67588dba43ea463b
        .quad   0x5ebbc1bc1b334be1, 0x60e228d26c78caec, 0x26b94cf350823356, 0x0a92849807bcd5f1
        .quad   0xd717ba471098a88a, 0xa558c151dca66de8, 0x18f3bb56ba9bf0ca, 0x79d3f080940b28f4
        .quad   0x9d857310e2c1a613, 0x5f25377890943763, 0xc5559455748419b1, 0x6d17981a92b1c9b9
        .quad   0xd67c4b60a06e0d5a, 0x6fd5ad97b75cfd5a, 0xf3d524ca4a71eddd, 0x863af9728cf54039
        .quad   0x8c58e2f329c3c47a, 0x5a6e03463f9809e8, 0xfb5e8e04c7c04213, 0xddba9ef05555f8e9
        .quad   0xcdefbb82ddc75833, 0xc72c15799480dc61, 0x16c62406da2e49ed, 0x164b4a8f0ca2e27b
        .quad   0xa2771570b68560c9, 0xb237efe6040b5de9, 0x7a9875d7214a9e47, 0x1b7f1b99f814b28a
        .quad   0x2d096d09bf1dbb68, 0xfe8e5fb1eae5533c, 0x8ee56c68dbc5da5e, 0xfaece9517f4895c4
        .quad   0xc3fa53b2a3696b55, 0x6a2ad13d1ace9d92, 0x088b562293eb1680, 0xd36da064e5e05f61
        .quad   0xca30ce7bb9207994, 0x13c0e8d1dde69ec2, 0x936575a9ded33ff9, 0xbd413a5298be951e
        .quad   0x714f78411adbea96, 0x5663f628a3a8a4af, 0x25559f0840b6352d, 0x449c2e12b777487e
        .quad   0x0758e692af100e95, 0x19c9e81e369ebe7e, 0x92d3d9a8d52a3856, 0x34ed5436fe5a0120
        .quad   0xed3d2e58f147f212, 0xd3b14f38ac76e658, 0x02f2b2f283b0dedc, 0x8a7f7a9b62341b32
        .quad   0x5d494969beb2b6c3, 0xf3fcf8f57e80364d, 0x2c339ec42658048f, 0x2b14e037661e9316
        .quad   0xeb8ce97658d84867, 0xa6253ada92367383, 0x534a25d9b198d928, 0xca65bf695086657a
        .quad   0x92d2644d3ecc8001, 0x19e3bb075226d3c4, 0x0aa0b05214729f3c, 0x454d4651bfeae6db
        .quad   0x30fb84a91a0c2fc7, 0x70ac21a9315a4d10, 0xe6958c9b971dddb8, 0xdcd208921ce9ca7e
        .quad   0x57bc864607c05505, 0x28d825f908e897f5, 0x0e4c4d7977572bd6, 0x98cdbfb90918bc45
        .quad   0xb4a0aa3583830193, 0x137a59ccce4a7023, 0xa63aca37fd0f00eb, 0xb5b2cd98b9d98d88
        .quad   0x0c6db37e841f9bd0, 0xb5abe46bc035475c, 0x94a908ba06db0dbc, 0x9dc986ed5b4a9c66
        .quad   0x3d05c4e9d8b59d14, 0x4fbd093175e92a71, 0x8636188a72fb8433, 0x461b01b45fcba865
        .quad   0x8dece943ea48fccc, 0xc14bb438a31b7fe5, 0x102a14e92868fbb3, 0x53f27d8adb44e3b0
        .quad   0xc8e9c5614d7e9061, 0xfabc83898f0c3170, 0x1448e7e2592fc497, 0x7b545d803be3afa1
        .quad   0x90632a2d6d1878c7, 0x4ec9bbfde6d4787d, 0x7585686a191d4743, 0x924b174bbb5eb1f2
        .quad   0x70edba97b30740dd, 0xbbc26cfd766a564d, 0xd5f9d521c487b73a, 0x1da544cecaee9c4a
        .quad   0x5371e5286b9da2b1, 0x0c3ee21114708493, 0x556224245c749633, 0xaee8d20f1984d23a
        .quad   0x0bec00ef6daaab87, 0xb9cfd10db29d6eaf, 0x552a59fed9650bbd, 0x2f577dd55ca66fc1
        .quad   0xb01ebccfcd2006a3, 0x815365ebcc20acac, 0xb4a370693b4f9216, 0x60870ba304050e82
        .quad   0x3b1b4c5c31f98854, 0x4066424e959f8e5a, 0x6ccf78fccf9d79eb, 0x2b0609a7085dd88a
        .quad   0x81443c6b3daa2959, 0xac2c9a322a6021e5, 0x9f80f92466f348ae, 0x869b7e28bf2b3af8
        .quad   0x4899095a42e71db7, 0x785c646d455ebe2e, 0xdb42ca216116242f, 0x52e8427ea23422a1
        .quad   0xec53dc14a4ec5763, 0x0495730a4afb9d89, 0x34ee9e605dad6363, 0x8b9cf358e3ad3725
        .quad   0x8d4a1efbbb897e6d, 0xf4215bf7e231609b, 0x94a9a80c5eed3c4e, 0x7962a1716e48b210
        .quad   0x271b843fa159d26d, 0x15336e356d84acf2, 0x60303df3fe4d6c21, 0x7b91b4ce94c2867c
        .quad   0x3b85bdd4a62c9cb4, 0x57884c1d2131cce6, 0xdea31775499cdf13, 0x29df863475078d2c
        .quad   0x7e4ffe85158dd0c8, 0x2e5a74c42d057ef9, 0x1f6006944c1a172b, 0x79893c832239f255
        .quad   0x4eb0c5ad54e7c8b3, 0xb77902a86ce657f3, 0x5d2f0d4239fc21ff, 0xafd02e99b0398c69
        .quad   0x4b72a1afad581e81, 0xad5415084df63567, 0xda45cbc6c2ca5d9c, 0xcbe61574af3db615
        .quad   0x5cd6e5b586ea1994, 0xbbc9d0fa29c7cc0a, 0xa3a542e101c9dc01, 0x033b43dd598e1977
        .quad   0x8fd51a90e21db61a, 0xb3bcd92d5061be5d, 0x575d7d790b94355e, 0x7eac31ba9a522c1f
        .quad   0x0c04161e0e131301, 0x0115100b05020812, 0x1c1604120e0b1909, 0x1a15021a070a0012
        .quad   0x170f0e071211030f, 0x1e180b191e190c03, 0x0b071f0d191b0919, 0x031506100e141016
        .quad   0x1a181b1e1d02001a, 0x061b001c0c121102, 0x1612110201030017, 0x05031602170b1418
        .quad   0x010f1113011c0b15, 0x0b19131a06090a01, 0x1b1307101a1d081a, 0x190604011d1b0312
        .quad   0x181f180c161c1e0d, 0x0b090208061d0c07, 0x17031c0811111913, 0x090e060907190500
        .quad   0x150d18050a110c12, 0x0215070108101210, 0x0c11051f071b000d, 0x0114150b02110f06
        .quad   0x171f081a16030919, 0x000d1119041b1b1d, 0x1a131b1d1a131707, 0x0000090015100a0c
        .quad   0x19010a020a0c1604, 0x120e1c1713061915, 0x1510140013171505, 0x15141b1219191c00
        .quad   0x1008d088f0b820d0, 0x88b0a0d8a8102090, 0xd040805080609090, 0x1810704828181060
        .quad   0x40e078b0f800f8e8, 0xd818e0b0e0e03828, 0xc8a8b0a0685800c8, 0x10a878c04848b850
        .quad   0x58f028c0b0b808b8, 0xd068283068e8a090, 0xe05888a090385808, 0xa8201038306030e0
        .quad   0x6890b0e8a0c02038, 0x685840a0a8805018, 0x7020482838806098, 0x00186050d8587830
        .quad   0x3818c858e878a020, 0xa89020e060e09830, 0xd040405048b80868, 0x88c0185040600048
        .quad   0x20a878b0f8884058, 0xd0600008909830f0, 0xe0c828f0d88060f0, 0x98d87830f8f8a0b0
        .quad   0xa898907068a0a0d8, 0xc858108890081078, 0xd8807860c0a870e8, 0x70b03088709058f8
        .quad   0x80c0083050988890, 0xe09808f0f060d0a8, 0x9018387898c858b8, 0x7008106010b8f868
        .quad   0x1b413641013230ca, 0xb14183faf1bf7b17, 0x99881df6cc983870, 0x5c7217b572e3f626
        .quad   0xcbc97f739e63e42e, 0xafd1d1b68161c948, 0x21c74da784f009c4, 0xafc515c8688010c8
        .quad   0x128f61373475160a, 0x7c69ef922bc13db7, 0x04c73bbd6504f944, 0x6fa16a5e4b3430a2
        .quad   0x77c378e0b82a4e36, 0xe3a9bc9da2468bed, 0x2e86a2f3077adf75, 0x1ba617ca953e1fb7
        .quad   0xcfb7edbd00910b96, 0x727621bd5d73d534, 0x8c40f2a0069df4c6, 0x6c923d94a78095e8
        .quad   0xa9b0bf9cc77e2e37, 0xc31fe8d83fafce28, 0x96982dc90fffaeb8, 0x4e92b1d850e004d3
        .quad   0x329aa831681d5cf9, 0x3e22307995bc9bb4, 0xfcd6a95632dc4fb9, 0xeb6182ed7e180b37
        .quad   0x36738f57a6216ae2, 0x85a2434b23e062fc, 0x3e8372e2e64e1e1c, 0xa9ff52f91301ddf4
        .quad   0x1fcf0b600b4c799a, 0x85ae296f64788009, 0xb0b28e00c1f278cd, 0x1027ea8060a6d7ed
        .quad   0xdd8595e1af3ba437, 0x0cca5ec400acfaf7, 0x933b3a4ee3f5fddd, 0xbcbfa54cb4849294
        .quad   0xc066315edbda8935, 0xedce9f3ff1f2aaff, 0x70e36c74825f18ad, 0x81d7a009a0ebe098
        .quad   0x5b19931816f8ae19, 0xee371c539d782808, 0x0ddef7120d618b7d, 0xfcc75bd514219123
        .quad   0x91c2f239c3bb6e7c, 0xa1c89d2528fa1dc3, 0x941ff9fb6e3b74f2, 0x3cd7cc7c0e19a099
        .quad   0x00356f1dd95e7923, 0x36e17bfa382f1a1d, 0x0a01002897302c16, 0xc8e934d84327a805
        .quad   0x12fef9427985c586, 0xf042e5bc60b1cb2a, 0x60f33ade2afd0c26, 0x05dfd1425ad3973f
        .quad   0xd32db5142bf007b7, 0x23fbc2492b4450b6, 0xdf6b048a985d0d3a, 0x0abf1122bba13d4b
        .quad   0x9a5a69ac64976bab, 0x8db95a4853498150, 0x29e78424f1c223cf, 0x21601415b1df0443
        .quad   0xa425f2269b2d7d48, 0x68e63c0f62205184, 0x3acc58dc2b720134, 0xec4e4c54daed07bc
        .quad   0x2732410c778245fc, 0x5638e632ea9045fd, 0xb89a6456091ff316, 0x145b0d80b8f2712b
        .quad   0xbd120571d51a3586, 0x04acf7fc5e9b7e8b, 0x9a6fdcdbadafb4f7, 0x7fe8a167a58a8e52
        .quad   0x77d51679ef58ee78, 0x8666265dcd8d5572, 0x926995bb8e369020, 0x4f2f2b80b760fbde
        .quad   0x1873f95636f2d194, 0x3e1f2c32357a6aaf, 0xfd78b09682dcbe7d, 0xf13930246608af57
        .quad   0x787f0bfb2e50ee87, 0xad504a829070e835, 0x69d46f5d6d317e46, 0xf708e9a2a666b56d
        .quad   0x284375d6a70cb3b9, 0xe345381a9ca54297, 0xe0525c705f1c8b04, 0xa4f2fdd53b9760da
        .quad   0xf0d3685d0df39b1a, 0xdec7c9b3ec60c405, 0x237b01682786312e, 0x6b7e77299bf5a9fe
        .quad   0x292be67655a3d22b, 0x0f481213868f8926, 0xcbd56160998b6f8c, 0xb28d35be8c957162
        .quad   0x70ca07439534f4a6, 0x56520d648fe78ac7, 0x1cd157a553d800af, 0x41351fb0f4115925
        .quad   0x09823cb2229d7f68, 0x88263e899f0e11bb, 0x148b5c17b5babe7b, 0x7d3e74b96ec34de2
        .quad   0xc40b5e73c798049a, 0xe6f2680003162720, 0x34876e0d167087fa, 0x31b182b83035b957
        .quad   0x59bef32ecf985d77, 0x69ee5569ac4b4da1, 0x8c689310254a10b7, 0x1ffbbf729ff14c08
        .quad   0x96fa950c647d6c68, 0xe6709f464a235f0b, 0x5330be8942dc14d8, 0xb5dc3a9e195f6139
        .quad   0x4bd9b131e6328d90, 0xeedcc5a160f13f39, 0xabe281148d844842, 0x9a41a134e4444b95
        .quad   0x6cbe7085fcff9368, 0xd1f33f158f0faa86, 0xf4aa56665c7430c1, 0x2b87b43c8c6214f3
        .quad   0xc16e556054890f11, 0xe7c06c178af9da0a, 0x21503675ace1153c, 0xfb8352b37dabc995
        .quad   0x022a03eb3d38d57d, 0xcf492862038465f0, 0x4f5397d751fa7d7c, 0x77f57a805f34281d
        .quad   0x8f717be8354f1b2e, 0x615e5e7f1a0cee5d, 0x0b40506154f11bf9, 0xec84e57ddc177ca8
        .quad   0x7e2d0d41c8919a77, 0xcece62ca6e46ae89, 0x91b23464915315d6, 0x45554cfa9b5017e4
        .quad   0x616ab8ad8ee41d6b, 0x3ee631b744042095, 0xe64962a69350e9f0, 0x3a5172e44a4d7b43
        .quad   0x4d0339382d6b3eb9, 0x82dc77699f3e259a, 0x598e86f54ee362b2, 0xed73a6f8d9e5e1db
        .quad   0xc47f868e8d03670b, 0x95f113c55655b4da, 0x61c836eb8fd1286d, 0x53749b97fecb6d6d
        .quad   0xa2aa65660582e0ad, 0x4e9dfae0cefd8e24, 0x96b1f484efb1d836, 0x5c85d588345aa2b0
        .quad   0xfcac879a9e4d8f27, 0x425c52386d8407fd, 0x83fd67f4f8964ca0, 0xead6faf41b435cdd
        .quad   0x44aac8fb340b64a9, 0xe91c9acfe1f1d3e1, 0x50f97c8af9c1b860, 0x0ac9c829911e3860
        .quad   0x7e0c148d325d9952, 0x3d34be81e2ead733, 0xe42dd4b192fb8d0a, 0x0d0dc21fb7ac99d0
        .quad   0x79cc5983dd960c93, 0x5b88de1ae21e10d4, 0xc7dff857412567fc, 0x9d4a27b4ef7c1bb9
        .quad   0x8a856cc42b5a7aae, 0xdb5f541f44da2978, 0x3bdfb4bfe6df29fe, 0x963748cd096cb4f0
        .quad   0xc6760e7389a14f4b, 0x5991b8ca8855e7bf, 0xd97802272e1a3d8f, 0x7fac8ec423e18fa7
        .quad   0xaea7c1b6c7ced10d, 0xcb8a17ce490651ce, 0x5f4f05808aac40fb, 0x0f50623f54091a49
        .quad   0x0c0e0e1d0e0f1c09, 0x1300121a0a1e1907, 0x050e19031c150411, 0x011f0d0505001812
        .quad   0x070e0f1d1f0a0b1b, 0x151f030519120300, 0x06001b101d02001b, 0x00121a071f0a140b
        .quad   0x09160109080e1b1e, 0x1c0c111f010b1902, 0x1a090105150f1f0a, 0x0d0c06160e1e110a
        .quad   0x18161f1205131910, 0x06190719131c1816, 0x10061a1118180c13, 0x0901111b1b0a1c07
        .quad   0x1f1f0a1907081c06, 0x1c161c00080a0f0c, 0x04041c020b030c00, 0x07161b18161d1808
        .quad   0x0a1416051b19011a, 0x020705130a16111a, 0x1c0513031a1d0103, 0x071f1b0f16091603
        .quad   0x18191f1f1d19161f, 0x031d1e180f160013, 0x1313130802061c18, 0x08020d1f1701031c
        .quad   0x06101c080c1b090d, 0x0615171f17141e13, 0x1d170001060e1706, 0x06171e1416180918
        .quad   0xe070a8a050681098, 0xf048301068a8f840, 0xb840909848502820, 0xd0c0d038b0601038
        .quad   0x60d818b870a81058, 0xe86880e0385878e8, 0x00c07038880818e8, 0x1848a81848981018
        .quad   0x30e8c8f830f898c0, 0xe0280010003860d8, 0x10f0d0f8409028a8, 0x80d00018e880d0b0
        .quad   0x903038785080c0f8, 0x70d0381090f80040, 0xd890404850604830, 0x20681840d0f0f060
        .quad   0x6838a8e010a06868, 0x50c088d83070e8b8, 0x88b8901890806010, 0x48d0685028e860e0
        .quad   0x0078e0e84050f040, 0x68b00020a890d098, 0x28d03800a890f868, 0x20109838f8684088
        .quad   0x70f030d840a89060, 0xf85830a0c020e898, 0xc8589840f0880060, 0xa020d0d010289018
        .quad   0x380090a8a0f800b0, 0xa820c08020607808, 0xc04838b89830c890, 0x20e07838681018b8
        .quad   0xe73eb57b19534d83, 0x9c3cf9784b53687a, 0x7663cd2f4b514fc1, 0xfb743bce7faf4592
        .quad   0x413b4d9fcf7b708c, 0x8b5254fd092f7c4f, 0x3f71489ddaa3aadc, 0x63d823beb8e85f58
        .quad   0xab1e99e48197791d, 0x91476c5854674470, 0x2c28513e11d6c285, 0x21230a30a8ae7409
        .quad   0xb071b36f8ada0820, 0x03411b11343e8b48, 0x225e5d69b0714d3e, 0xb6a8fda24df04e08
        .quad   0x09356ef8f09b6a28, 0xdcbb687bc52282eb, 0xb6cf2fa9be63e869, 0x736d11e13db33173
        .quad   0x0f839bfca77d6835, 0x1241b5d7e0184901, 0xc81ee55da17b8078, 0x5a5e94a4aab10300
        .quad   0xeac2e3f9132d112d, 0x7071afed48973301, 0x115515f4143045f2, 0x9f7bd1c01fabdefe
        .quad   0x8d55a51cfae7f0b2, 0x2412f0783fd2f6ce, 0x4494a3a2a9ca8c09, 0x192b81c6b212361f
        .quad   0xda1ecf2443efdf8c, 0x7cf71f74834580a3, 0xa627009b849f3fbc, 0xdcfd274214fbd21c
        .quad   0xb2c5c59c096de558, 0xc0c81ca3aefb76aa, 0x6c2ef9e148647b86, 0xd3df4b2a7d5f88e4
        .quad   0x46d840691024badf, 0x77c29a7c75a167f2, 0xa3ae9724d53b899d, 0xdea36c74bc45f7e2
        .quad   0xc7e7676293480fe3, 0xbfc3b49b4277ff6f, 0x9fde1d44baf5a233, 0xbc53464045553165
        .quad   0xcfab0650a25eb7ba, 0x0e862fa31c1457a4, 0x29d2eb9f67584faa, 0x8767aabbee2e5a43
        .quad   0x27396d0918a9f61d, 0x1d96399e63eaa4ee, 0x66ac01cad9c599f5, 0x87d28f0c90530322
        .quad   0xc4c3f43797e2d4f7, 0xbad45061563734ef, 0x32530d297cb0118c, 0xd5d9c333c44000ac
        .quad   0xa7165a8661bad3c9, 0x008012081bd271bc, 0x0a79fd3fee7e6085, 0x5460a1dde0b52cd4
        .quad   0x5d85d2e146256fb8, 0x514b531a05bbc7e6, 0x5e9aff7b9811d89f, 0x7fa9da9b01017901
        .quad   0x5dcdc4d3cafea2f7, 0x06ded71a2e2d1c74, 0xe9c5080bd19f983c, 0xd202f955f539a840
        .quad   0x812fe1558ee68611, 0xfd7692aad41f3746, 0x8abf6a88bfb3b749, 0xd015400048fb1852
        .quad   0xf17eafe4778dfaf2, 0x770cfc64436d2b38, 0x5fed3141cae8deda, 0x35f8dd21e9c368d7
        .quad   0xc83ca84d1736f25b, 0xa6919928a5cfd060, 0xc95829242ea3e20e, 0x62326f311a7f3831
        .quad   0xdfcb3c172a5e4e47, 0x3ede926dd032646c, 0xf404bd0a7d05efb9, 0x97000782f4c3e349
        .quad   0xf254280fe7ac5453, 0xa7f4b6653ad769bb, 0x0c8ac69d7c193f13, 0xe9edc4ad78cde785
        .quad   0x0a465878efc2cc18, 0xae79a59cf34559e0, 0x7d48377e9fcbfd01, 0x800c776a37d2b58c
        .quad   0xbb619907c363381a, 0x102ab22e38beb849, 0xff6bd87d6add0e4a, 0x15cd13c5b536c300
        .quad   0xfd6ff8f65cd7fff6, 0x01424fcc3afe4547, 0x1c6b879b6b639e23, 0x4d6670698c56dc2c
        .quad   0xac85505357b365b8, 0x6d74326ea03d6100, 0x6fd68a172d0f119c, 0x1162e2d2864d9ab4
        .quad   0xd70c13268bb3aa88, 0x3a3e5e8c5fd3e873, 0x9bafc6a3cabf754b, 0x33d7c5a5242fe478
        .quad   0xa4768c2ce55edf6f, 0x31449b0b3511a200, 0xc28261ade4ee6a68, 0x159cdd3e616d2fe8
        .quad   0xb4725949826037e8, 0xd2ae3b8dc84a84d8, 0xb2d4c16e39dd8ae0, 0x40338b181c182ae3
        .quad   0x22b457b59e7cca81, 0xb845c3c31cd2cd43, 0x8975ae18d6a5ca82, 0xbd8187788bdd4c77
        .quad   0x56d15fefa7af273e, 0xfcffaabd05773694, 0x4f1f85880d5a2b25, 0xd7fabec3fdca4b82
        .quad   0x9cd536beed01baf8, 0x5cefa178b907672a, 0x9d50f7ad5994c8e9, 0x63ebad62b1251305
        .quad   0x8da2200e49b4b1db, 0x3dda9ea4310fb7ab, 0x3b17564a418ff678, 0x56329bb096808cff
        .quad   0xb5dbb5504dd2bf37, 0x543f4764168f5c63, 0x8414213f06118039, 0x24c09bdde4c3694b
        .quad   0x76152ba817d1d3f1, 0x88cc4b3ef250a333, 0xdbcf191ab52dabda, 0x9769ce8fe0ad0d3b
        .quad   0xe9fcbf35625e23f6, 0xccec513d22ec7a2a, 0x457df1d3b5a37e00, 0x94cdea30044cf6b4
        .quad   0xd6f6e8ab6441d1dd, 0x9e148fb95fc10d5c, 0xef8434d69c6e8f2e, 0x36ec527df96ccedf
        .quad   0x98bb10c880aaa9f6, 0xb71fd1f6ffa14036, 0xcfb17ab0472d60c3, 0x660ab721e0be06fc
        .quad   0x5c29f85845af846a, 0xa07c6abaa29d7803, 0x2271286651045580, 0xc80a8fa5f2308ddb
        .quad   0xd1a6c65c951f1586, 0xaa313b8808ccfc1d, 0xba2c280179f42e49, 0xd953b2b37b9cf340
        .quad   0x74ab0c7094bf3ff6, 0x36d23d8d3110f77b, 0x1681d21339421ff1, 0x7d77f62ab6318b8a
        .quad   0x561530369ef9d778, 0xa7197f7891bcfe15, 0xcdfdb61bc0d99dff, 0x82250311d24886ec
        .quad   0xccc282875093fc20, 0xc82f37f4d25735bb, 0x4434ada23946fbbf, 0xcddaaa7893efc6b4
        .quad   0xb220f688c8074b4a, 0xdfdc85de8068c744, 0xa4c8b34acb5e3887, 0xe4e69cecfc49466d
        .quad   0x6d1bae3d8e6174dd, 0x46bb0e5597c4beb3, 0xdfc807087021d418, 0x24d1bf37a95f8ff4
        .quad   0x7c0f60b9b4316db8, 0x255d11e0b6f46d59, 0x2917acb44e204df3, 0x492162d68ddcbace
        .quad   0x04326acadc490b1f, 0x9ac18cede3ae2289, 0x65d8c42bd926cec0, 0x3f7a8a783eb5352d
        .quad   0x1c021202121f1314, 0x05061204121c0003, 0x0912180a1d08040e, 0x171812190d020a0c
        .quad   0x1500121b00041204, 0x151011110e150207, 0x1114090a0710081a, 0x101a05081a1e1519
        .quad   0x021e0e181404170d, 0x1b0b19120c130b09, 0x0b141e021a110501, 0x0e16191d1d120e01
        .quad   0x1007161119001011, 0x0319110500100f17, 0x14070a0b0b1b1d02, 0x11051d191c170f0a
        .quad   0x111e11001f0d081d, 0x17050517001d1d08, 0x040a1018131d181c, 0x091f160b0a0d0100
        .quad   0x0605021019051805, 0x011c0605050d1719, 0x05101816030e0317, 0x0c040a021f0a0905
        .quad   0x0112140009191c02, 0x13120e0512130e05, 0x09130b051a1e190f, 0x0e180d120408160a
        .quad   0x0e000a111d1a1002, 0x131707031d0c010f, 0x100108161a000e17, 0x03111b070b0e1c1c
        .quad   0x8818e080a09880d0, 0xa010e8b8c0984090, 0x48980828504868a8, 0x90b0c06898201018
        .quad   0x70c02860f0304010, 0x18d0c03060509800, 0x50302830c07818f8, 0xf0a06040c0b8e810
        .quad   0xd8c0d0b028989050, 0x5818c8e038b83850, 0x7810385030c01098, 0xf070801060b828e0
        .quad   0xc0601828c86018b8, 0x486088a8b0108808, 0x28d00800f8887018, 0xc048a84858d84828
        .quad   0xa078b0f888b0b8f0, 0x987810a870e050b0, 0x1848301010d028a8, 0x20d848e078082028
        .quad   0x2058401830901048, 0x106848d088005830, 0x08180068b0e8e8b0, 0x2858206058a890a0
        .quad   0xc820602040a87850, 0x5848a870d0a0f850, 0x08a8c818309068d8, 0xe818d018309048f0
        .quad   0xc8503868b0b0e8a8, 0xb0c85830b05000f0, 0xc0b818f088580088, 0x807088e878f8e808
        .quad   0x8098bf24c22ce4ee, 0x1677eaa2f20e6ef6, 0xdab4f61693df2d19, 0xa7a27c17635dc2b0
        .quad   0x631082eaacf6c64c, 0xd704277a95c15bd7, 0xa894815f099d7630, 0x10cd54051cd61f6b
        .quad   0x67dc33ef223bde71, 0xde4b3f371ae79f5a, 0x0cf754631688bfb5, 0x25ff1779b75a7423
        .quad   0x722dc0fc11a02b98, 0x549d43d923adf490, 0xcf2f012aed9fb2ae, 0x918d0bfe26c8919d
        .quad   0xe4f55390601d575f, 0x86074be699b04b0f, 0xef5b3beadc7ee2a2, 0x89a708c0fbe63cad
        .quad   0x9232a5f2f3ee9e49, 0x7e205fc31025188e, 0xaddf1fb7c686d607, 0xa8874836c227a972
        .quad   0x69dacf6cf7259234, 0x710afa2d36fab3a7, 0x8b0f23e04d45b6e3, 0x6c9ac8119bacb975
        .quad   0xad8808b90d4a8e3f, 0x5e16c488f51970bb, 0x254c10132676c915, 0xd60f8ee19b203399
        .quad   0x08102cd656038240, 0xb36abda93efba293, 0xfe3c3b95d82c5c10, 0x3563c44b27f03ddb
        .quad   0x506754675dfc7ce4, 0x4c07eeb12d38fc47, 0x2c79f11a6565f36d, 0x2985d91714f7f80b
        .quad   0x9481839138f82e91, 0xf346d6c14143f905, 0x46413343ec712872, 0x31a2e3738c450084
        .quad   0x32cdfe9323728b5b, 0x5938f8c5f93e0941, 0x43a6cc0ff33bd2ee, 0xd2cc8dcb690ffe42
        .quad   0x8790c8706ddeb65f, 0x0601443b6aa2e5d4, 0x3c1c391c933f9533, 0x68e0cfc77d63b758
        .quad   0xa99fe22e2ab1be41, 0x1dca2572bc90d75a, 0x7b4ab05b6ba1dd2c, 0xf66acbdf7def2f62
        .quad   0xe354fe2309f438ed, 0x8ba5f68df1d08a39, 0xa01ae6c217b80a42, 0xba34e86d33fd7d63
        .quad   0x98d2584b943664d3, 0x2ff9adcede7e7eaa, 0x21c3b4d3ba8d6fb5, 0x1a0a4d579d1f505c
        .quad   0xe18f1c783286f19b, 0xfb434beebe152a3e, 0x66fddd277e67d2d6, 0xa971fb3976f30d11
        .quad   0x5470cb44b37db6fd, 0xf21f6c14b71e808a, 0xaa4c5497f179ed74, 0x5c0c201c07d6a5e2
        .quad   0xa1d726e6b39f1d1f, 0x790aa568ef851682, 0xc8c6f91a9a909083, 0x9d8db307c336d30c
        .quad   0x833cab3728e4691d, 0x74cf0a5c8748e469, 0x17d3b4b9ec0d2992, 0xf8102f4503be563f
        .quad   0x7db6eb32f039fb33, 0x6f89bb4d8dabb42b, 0x2ca4ce34833b6f88, 0x4e1f78cfba0e0fdb
        .quad   0xf5a1c0ba58ffd90a, 0x1b840a2e50aae959, 0x5b9a2496e851a80e, 0xc9504261fff3b304
        .quad   0xcae18e62c95cde0c, 0x4f82c9c67c1ee106, 0xc424ae71320a3dcb, 0x030ef24cde7a50cf
        .quad   0x0e2b29fcadcbd573, 0x1e8559f36d790c6f, 0x35ed5cde9671124d, 0x2dd074c23240de5a
        .quad   0xa9d3aa4a1737d9e8, 0x4d1cff440251f3bf, 0x9f77c3901c415e92, 0xf29e1e847e8c9a95
        .quad   0xd84ca3b413b9da12, 0x5e6630ce1184456c, 0xb308a6507720f19a, 0xc37d6573bd444248
        .quad   0x6e27dad94df48456, 0xc716569ad3745f80, 0x28aa5d8092f70dc8, 0x4a62c645aa72bc25
        .quad   0x87d08cd5ae0693c7, 0x29e78f9829fdcf74, 0x9ce9995d63a89318, 0xd8832d34019797b3
        .quad   0x8e8b520634bbedfe, 0xd853ec48d086478a, 0xdf3e8a2e4996ac28, 0x6bae899a3c470e3e
        .quad   0x087381fe39a5ab46, 0x04193141bd1cdbab, 0xd6f5990d0e8f6d30, 0xd2e9949080e6f9ea
        .quad   0xd042fe953c87be8d, 0x3df84d7fbbf32878, 0x9649b0473f01d828, 0x4c44cdfc389db1e8
        .quad   0x53496d7537874f17, 0x399669ad3117d376, 0xbb9729530e03751f, 0xb70798733c5fa401
        .quad   0x9ad6cb49c09fdcd7, 0x97211cc9cbe25a2c, 0xdd0252e73c32d48b, 0xdb39ee2b4098c256
        .quad   0x8af99fead65ffcd6, 0xdc54f60f7284225b, 0x68d3fec2cc39588b, 0xbf4efb672a4ca7e7
        .quad   0x6847496e51a68888, 0xcaa74d4dc508bfef, 0xfde738efb60d9bac, 0x71972d25dfb546f5
        .quad   0x334f3dc28521dd87, 0x3c13d0ea512d31d1, 0x9433f5638f1b0941, 0xc63702838ebc9a5b
        .quad   0xbb8c5ce4de230bc9, 0x6a2ddceab8a4c5e9, 0xeeed9e71a60bc86a, 0xe91bacfc7dc14b82
        .quad   0xf0bc53d17641b948, 0x2dedff5841bde2ec, 0x9abf863876c1187a, 0x24227e2e5fcc51da
        .quad   0xf58e5e7b28c950fa, 0xe88962bcdd1af265, 0x6719eac59eaed3e4, 0x4fb1f9284c6dc82d
        .quad   0xfe14b6fcdbe06565, 0x3d1e39fe974b9c9d, 0x3c69b7f8f047bcec, 0x292c085d21ff1d82
        .quad   0x537ff80c8d7ed48c, 0x2f089354fd21fad6, 0x6520af78915bc0a1, 0x42ed51b860e5f956
        .quad   0xf9dcef2d6afb8d66, 0x630171f11faace3c, 0x9b4be630efb302a0, 0x691abaa07fe12aa8
        .quad   0x6e2fc51ae9a8ce72, 0x15657b707cdb6c3b, 0x64e1252f23b29e7f, 0x05c70b41ea2bcb7f
        .quad   0x2e984b67d469c07f, 0x6e2e85fdc5361202, 0x6e9426e4f79d38b1, 0xdc41cdd4bc38eadf
        .quad   0x23b8a5d42f24743c, 0x41aa6c4c6177c33a, 0xaeffdd353b10b445, 0x78ca5fd486606145
        .quad   0x261d120ec8f91ab4, 0xd379b15acf1a0bee, 0x9638241060b2774e, 0x1738a5df06b447bd
        .quad   0x26c2e5a94404f96c, 0x26fb47a6f8260ef1, 0xcd7316a7bd912c7e, 0x9854affb7e3d49e0
        .quad   0xa2af45fbfa1024ff, 0x0513326a331231d4, 0x42e928301ff0bf76, 0xc03c413da7c42310
        .quad   0x0b0f070f0e0e0a0d, 0x030a0f0c0f010d0b, 0x0e03000b03040402, 0x00030c0c0e05050d
        .quad   0x0e070c010801040f, 0x0903000e09020501, 0x0a080e040a0b0c0d, 0x0f010b05030a0a0d
        .quad   0x030d0e070c070104, 0x0e0f0a0903030f07, 0x0e0709060d070200, 0x0105070f06030a0f
        .quad   0x060b0306020d0806, 0x000102090901040c, 0x0c00090f0801060a, 0x0505090e03010f00
        .quad   0x08040a09000d0002, 0x00090d0b02060204, 0x0b010d0d030a0408, 0x0d0f05060f050706
        .quad   0x05060709080d0a04, 0x0401070807020b0b, 0x010704060f090b02, 0x0d0c0c0d0b08010e
        .quad   0x0d010808040d0e02, 0x040f070901070e06, 0x070f040502020400, 0x0408090502030303
        .quad   0x0f0404010107050b, 0x020f0c04080b010b, 0x090a030008010a00, 0x0f0a06020f090d09
