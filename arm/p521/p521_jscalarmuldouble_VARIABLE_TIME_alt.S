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

#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p521_jscalarmuldouble_VARIABLE_TIME_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p521_jscalarmuldouble_VARIABLE_TIME_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p521_jscalarmuldouble_VARIABLE_TIME_alt)

        .text
        .balign 4

// Size of individual field elements and points

#define NUMSIZE 72
#define JACSIZE (3*NUMSIZE)
#define AFFSIZE (2*NUMSIZE)

// Variables kept in callee-saved registers across the local subroutine
// calls

#define gtab x19
#define j x20
#define res x21

// Intermediate variables on the stack. The accumulator "acc" and the
// Jacobian table "jtab" are in radix 2^58 (see the local subroutines below);
// the affine tables (the one built here, "atab", and the static one of
// multiples of G) are saturated and fully reduced mod p_521. The first five
// variables are the ones used by the local subroutine "addchk" (checked
// mixed addition). Inside addchk the stack pointer is 16 lower because of
// the pushed return address, so those five also have "_c" versions with the
// offsets adjusted.

#define acc sp, #0
#define tmp sp, #216
#define tabent sp, #432
#define zz2 sp, #576
#define zz3 sp, #648

#define acc_c sp, #(16+0)
#define tmp_c sp, #(16+216)
#define tabent_c sp, #(16+432)
#define zz2_c sp, #(16+576)
#define zz3_c sp, #(16+648)

// The table of P, 3 * P, ..., 15 * P in affine form and the same points in
// Jacobian form, the prefix products of their z coordinates, and the
// temporaries used for the conversion to affine form: the running inverse
// and the inverse of the current z coordinate together with its square and
// cube. These four share the space of tabent, zz2 and zz3, which are only
// used in the main loop.

#define atab sp, #720
#define jtab sp, #1872
#define prodz sp, #3600
#define invp sp, #432
#define invz sp, #504
#define invz2 sp, #576
#define invz3 sp, #648

// The scalars reduced modulo n_521, which share the space of acc until they
// are recoded, and their wNAF digits (one signed byte per digit, 522 digits
// each), which share the space of jtab once the table is in affine form

#define scalarq sp, #0
#define scalarg sp, #72
#define digq sp, #1872
#define digg sp, #2394

#define NSPACE 4032

S2N_BN_SYMBOL(p521_jscalarmuldouble_VARIABLE_TIME_alt):
        CFI_START
        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x22)
        CFI_PUSH2(x23,x30)
        CFI_DEC_SP(NSPACE)

// Preserve the "res" input argument, keep the "point" and "bscalar" ones
// in x22 and x23 for now, and point at the table of G multiples

        mov     res, x0
        mov     x22, x2
        mov     x23, x3

#if defined(__ELF__)
        adrp    gtab, S2N_BN_SYMBOL(p521_jscalarmuldouble_VARIABLE_TIME_alt_table)
        add     gtab, gtab, :lo12:S2N_BN_SYMBOL(p521_jscalarmuldouble_VARIABLE_TIME_alt_table)
#else
        adrp    gtab, S2N_BN_SYMBOL(p521_jscalarmuldouble_VARIABLE_TIME_alt_table)@PAGE
        add     gtab, gtab, S2N_BN_SYMBOL(p521_jscalarmuldouble_VARIABLE_TIME_alt_table)@PAGEOFF
#endif

// Reduce the scalars modulo n_521, writing them to "scalarq" and "scalarg"

        add     x0, scalarq
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mod_n521_9)

        add     x0, scalarg
        mov     x1, x23
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mod_n521_9)

// Test whether the input point is the point at infinity (z = 0). In that
// case replace the point by G and the scalar by 0: this gives the same
// result, and the point used for the table then always has order n_521.
// The flags are "eq" in that case.

        ldp     x4, x5, [x22, #144]
        ldp     x6, x7, [x22, #160]
        ldp     x8, x9, [x22, #176]
        ldp     x10, x11, [x22, #192]
        ldr     x12, [x22, #208]
        orr     x13, x4, x5
        orr     x14, x6, x7
        orr     x15, x8, x9
        orr     x16, x10, x11
        orr     x13, x13, x14
        orr     x15, x15, x16
        orr     x13, x13, x15
        orr     x13, x13, x12
        cmp     x13, xzr

// Replace the reduced scalar by 0 in that case
        ldp     x13, x14, [scalarq]
        csel    x13, x13, xzr, ne
        csel    x14, x14, xzr, ne
        stp     x13, x14, [scalarq]
        ldp     x13, x14, [scalarq+16]
        csel    x13, x13, xzr, ne
        csel    x14, x14, xzr, ne
        stp     x13, x14, [scalarq+16]
        ldp     x13, x14, [scalarq+32]
        csel    x13, x13, xzr, ne
        csel    x14, x14, xzr, ne
        stp     x13, x14, [scalarq+32]
        ldp     x13, x14, [scalarq+48]
        csel    x13, x13, xzr, ne
        csel    x14, x14, xzr, ne
        stp     x13, x14, [scalarq+48]
        ldr     x13, [scalarq+64]
        csel    x13, x13, xzr, ne
        str     x13, [scalarq+64]

// Set "tmp" to the point, or to G with z = 1

        add     x15, tmp
        ldp     x13, x14, [x22]
        ldp     x16, x17, [gtab]
        csel    x13, x13, x16, ne
        csel    x14, x14, x17, ne
        stp     x13, x14, [x15]
        ldp     x13, x14, [x22, #16]
        ldp     x16, x17, [gtab, #16]
        csel    x13, x13, x16, ne
        csel    x14, x14, x17, ne
        stp     x13, x14, [x15, #16]
        ldp     x13, x14, [x22, #32]
        ldp     x16, x17, [gtab, #32]
        csel    x13, x13, x16, ne
        csel    x14, x14, x17, ne
        stp     x13, x14, [x15, #32]
        ldp     x13, x14, [x22, #48]
        ldp     x16, x17, [gtab, #48]
        csel    x13, x13, x16, ne
        csel    x14, x14, x17, ne
        stp     x13, x14, [x15, #48]
        ldp     x13, x14, [x22, #64]
        ldp     x16, x17, [gtab, #64]
        csel    x13, x13, x16, ne
        csel    x14, x14, x17, ne
        stp     x13, x14, [x15, #64]
        ldp     x13, x14, [x22, #80]
        ldp     x16, x17, [gtab, #80]
        csel    x13, x13, x16, ne
        csel    x14, x14, x17, ne
        stp     x13, x14, [x15, #80]
        ldp     x13, x14, [x22, #96]
        ldp     x16, x17, [gtab, #96]
        csel    x13, x13, x16, ne
        csel    x14, x14, x17, ne
        stp     x13, x14, [x15, #96]
        ldp     x13, x14, [x22, #112]
        ldp     x16, x17, [gtab, #112]
        csel    x13, x13, x16, ne
        csel    x14, x14, x17, ne
        stp     x13, x14, [x15, #112]
        ldp     x13, x14, [x22, #128]
        ldp     x16, x17, [gtab, #128]
        csel    x13, x13, x16, ne
        csel    x14, x14, x17, ne
        stp     x13, x14, [x15, #128]
        mov     x16, #1
        csel    x4, x4, x16, ne
        csel    x5, x5, xzr, ne
        csel    x6, x6, xzr, ne
        csel    x7, x7, xzr, ne
        csel    x8, x8, xzr, ne
        csel    x9, x9, xzr, ne
        csel    x10, x10, xzr, ne
        csel    x11, x11, xzr, ne
        csel    x12, x12, xzr, ne
        stp     x4, x5, [x15, #144]
        stp     x6, x7, [x15, #160]
        stp     x8, x9, [x15, #176]
        stp     x10, x11, [x15, #192]
        str     x12, [x15, #208]

// Convert the point in "tmp" to radix 2^58 as the first Jacobian table entry,
// then compute the odd multiples P, 3 * P, ..., 15 * P in Jacobian form as
// successive sums with 2 * P, which is put in "tmp". Since P has order
// n_521, none of these additions is exceptional.

        add     x0, jtab
        add     x1, tmp
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_fromsat)

        add     x0, tmp
        add     x1, jtab
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_jdouble)

        add     x0, jtab+JACSIZE*1
        add     x1, jtab
        add     x2, tmp
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_jadd)

        add     x0, jtab+JACSIZE*2
        add     x1, jtab+JACSIZE*1
        add     x2, tmp
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_jadd)

        add     x0, jtab+JACSIZE*3
        add     x1, jtab+JACSIZE*2
        add     x2, tmp
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_jadd)

        add     x0, jtab+JACSIZE*4
        add     x1, jtab+JACSIZE*3
        add     x2, tmp
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_jadd)

        add     x0, jtab+JACSIZE*5
        add     x1, jtab+JACSIZE*4
        add     x2, tmp
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_jadd)

        add     x0, jtab+JACSIZE*6
        add     x1, jtab+JACSIZE*5
        add     x2, tmp
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_jadd)

        add     x0, jtab+JACSIZE*7
        add     x1, jtab+JACSIZE*6
        add     x2, tmp
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_jadd)

// Convert the table entries to affine form in "atab" with a single modular
// inversion (Montgomery's simultaneous inversion trick). All of them are
// finite, so all their z coordinates are nonzero. First compute the prefix
// products z_0 * ... * z_k for k = 1, ..., 6 (modular multiplications).

        add     x0, prodz
        add     x1, jtab+2*NUMSIZE
        add     x2, jtab+JACSIZE*1+2*NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, prodz+NUMSIZE*1
        add     x1, prodz
        add     x2, jtab+JACSIZE*2+2*NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, prodz+NUMSIZE*2
        add     x1, prodz+NUMSIZE*1
        add     x2, jtab+JACSIZE*3+2*NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, prodz+NUMSIZE*3
        add     x1, prodz+NUMSIZE*2
        add     x2, jtab+JACSIZE*4+2*NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, prodz+NUMSIZE*4
        add     x1, prodz+NUMSIZE*3
        add     x2, jtab+JACSIZE*5+2*NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, prodz+NUMSIZE*5
        add     x1, prodz+NUMSIZE*4
        add     x2, jtab+JACSIZE*6+2*NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

// Invert the full product z_0 * ... * z_7, computed in "invz": convert it to
// saturated form in "invz2", reduced mod p_521, invert that into "invz3" and
// convert the inverse back to radix 2^58 in "invp"

        add     x0, invz
        add     x1, prodz+NUMSIZE*5
        add     x2, jtab+JACSIZE*7+2*NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, invz2
        add     x1, invz
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_tosat1)

        add     x0, invz3
        add     x1, invz2
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_inv_p521)

        add     x0, invp
        add     x1, invz3
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_fromsat1)

// Now for k = 7, ..., 1 get the inverse of z_k as invp * (z_0 * ... * z_{k-1})
// and update invp := invp * z_k, the inverse of z_0 * ... * z_{k-1}. Use the
// inverse of z_k to convert entry k: x := x / z_k^2 and y := y / z_k^3 are
// computed in place in "jtab" and converted to saturated form in "atab".
// Finally convert entry 0 the same way using invp = 1 / z_0.

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*5
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*7+2*NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

// Convert entry 7

        add     x0, invz2
        add     x1, invz
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_sqr)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, jtab+JACSIZE*7
        add     x1, jtab+JACSIZE*7
        add     x2, invz2
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, atab+AFFSIZE*7
        add     x1, jtab+JACSIZE*7
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_tosat1)

        add     x0, jtab+JACSIZE*7+NUMSIZE
        add     x1, jtab+JACSIZE*7+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, atab+AFFSIZE*7+NUMSIZE
        add     x1, jtab+JACSIZE*7+NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_tosat1)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*4
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*6+2*NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

// Convert entry 6

        add     x0, invz2
        add     x1, invz
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_sqr)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, jtab+JACSIZE*6
        add     x1, jtab+JACSIZE*6
        add     x2, invz2
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, atab+AFFSIZE*6
        add     x1, jtab+JACSIZE*6
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_tosat1)

        add     x0, jtab+JACSIZE*6+NUMSIZE
        add     x1, jtab+JACSIZE*6+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, atab+AFFSIZE*6+NUMSIZE
        add     x1, jtab+JACSIZE*6+NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_tosat1)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*3
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*5+2*NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

// Convert entry 5

        add     x0, invz2
        add     x1, invz
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_sqr)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, jtab+JACSIZE*5
        add     x1, jtab+JACSIZE*5
        add     x2, invz2
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, atab+AFFSIZE*5
        add     x1, jtab+JACSIZE*5
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_tosat1)

        add     x0, jtab+JACSIZE*5+NUMSIZE
        add     x1, jtab+JACSIZE*5+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, atab+AFFSIZE*5+NUMSIZE
        add     x1, jtab+JACSIZE*5+NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_tosat1)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*2
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*4+2*NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

// Convert entry 4

        add     x0, invz2
        add     x1, invz
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_sqr)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, jtab+JACSIZE*4
        add     x1, jtab+JACSIZE*4
        add     x2, invz2
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, atab+AFFSIZE*4
        add     x1, jtab+JACSIZE*4
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_tosat1)

        add     x0, jtab+JACSIZE*4+NUMSIZE
        add     x1, jtab+JACSIZE*4+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, atab+AFFSIZE*4+NUMSIZE
        add     x1, jtab+JACSIZE*4+NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_tosat1)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*1
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*3+2*NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

// Convert entry 3

        add     x0, invz2
        add     x1, invz
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_sqr)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, jtab+JACSIZE*3
        add     x1, jtab+JACSIZE*3
        add     x2, invz2
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, atab+AFFSIZE*3
        add     x1, jtab+JACSIZE*3
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_tosat1)

        add     x0, jtab+JACSIZE*3+NUMSIZE
        add     x1, jtab+JACSIZE*3+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, atab+AFFSIZE*3+NUMSIZE
        add     x1, jtab+JACSIZE*3+NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_tosat1)

        add     x0, invz
        add     x1, invp
        add     x2, prodz
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*2+2*NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

// Convert entry 2

        add     x0, invz2
        add     x1, invz
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_sqr)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, jtab+JACSIZE*2
        add     x1, jtab+JACSIZE*2
        add     x2, invz2
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, atab+AFFSIZE*2
        add     x1, jtab+JACSIZE*2
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_tosat1)

        add     x0, jtab+JACSIZE*2+NUMSIZE
        add     x1, jtab+JACSIZE*2+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, atab+AFFSIZE*2+NUMSIZE
        add     x1, jtab+JACSIZE*2+NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_tosat1)

        add     x0, invz
        add     x1, invp
        add     x2, jtab+2*NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*1+2*NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

// Convert entry 1

        add     x0, invz2
        add     x1, invz
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_sqr)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, jtab+JACSIZE*1
        add     x1, jtab+JACSIZE*1
        add     x2, invz2
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, atab+AFFSIZE*1
        add     x1, jtab+JACSIZE*1
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_tosat1)

        add     x0, jtab+JACSIZE*1+NUMSIZE
        add     x1, jtab+JACSIZE*1+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, atab+AFFSIZE*1+NUMSIZE
        add     x1, jtab+JACSIZE*1+NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_tosat1)

// Convert entry 0

        add     x0, invz2
        add     x1, invp
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_sqr)

        add     x0, invz3
        add     x1, invz2
        add     x2, invp
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, jtab
        add     x1, jtab
        add     x2, invz2
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, atab
        add     x1, jtab
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_tosat1)

        add     x0, jtab+NUMSIZE
        add     x1, jtab+NUMSIZE
        add     x2, invz3
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, atab+NUMSIZE
        add     x1, jtab+NUMSIZE
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_tosat1)

// Recode the scalars in wNAF form, width 5 for scalar and 7 for bscalar

        add     x0, digq
        add     x1, scalarq
        mov     x2, #5
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode)

        add     x0, digg
        add     x1, scalarg
        mov     x2, #7
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode)

// Initialize the accumulator to the point at infinity (all zeros, which is
// also its radix-2^58 form)
        stp     xzr, xzr, [acc]
        stp     xzr, xzr, [acc+16]
        stp     xzr, xzr, [acc+32]
        stp     xzr, xzr, [acc+48]
        stp     xzr, xzr, [acc+64]
        stp     xzr, xzr, [acc+80]
        stp     xzr, xzr, [acc+96]
        stp     xzr, xzr, [acc+112]
        stp     xzr, xzr, [acc+128]
        stp     xzr, xzr, [acc+144]
        stp     xzr, xzr, [acc+160]
        stp     xzr, xzr, [acc+176]
        stp     xzr, xzr, [acc+192]
        str     xzr, [acc+208]

// Main loop over the digit positions from the top, j = 521, ..., 0: double
// the accumulator, then add the signed table entries for the two digits
// at position j (if they are nonzero) with checked mixed additions.

        mov     j, #521

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mainloop:
        add     x0, acc
        add     x1, acc
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_jdouble)

        add     x0, digq
        ldrsb   x1, [x0, j]
        cbz     x1, Lp521_jscalarmuldouble_VARIABLE_TIME_alt_skipq
        add     x0, atab
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_addchk)
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_skipq:

        add     x0, digg
        ldrsb   x1, [x0, j]
        cbz     x1, Lp521_jscalarmuldouble_VARIABLE_TIME_alt_skipg
        mov     x0, gtab
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_addchk)
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_skipg:

        subs    j, j, #1
        bcs     Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mainloop

// Convert the accumulator to the saturated output, reduced mod p_521, so
// that its z coordinate is 0 exactly for the point at infinity

        mov     x0, res
        add     x1, acc
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_tosat)

// Restore stack and registers and return

        CFI_INC_SP(NSPACE)
        CFI_POP2(x23,x30)
        CFI_POP2(x21,x22)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(p521_jscalarmuldouble_VARIABLE_TIME_alt)

// ----------------------------------------------------------------------------
// Local subroutine: wNAF recoding of a scalar k < 2^521. X0 points at the
// output, 522 signed bytes d_0, ..., d_521; X1 at k as 9 words; X2 is the
// width w (2 <= w <= 8). The digits are each zero or odd with
// |d_i| < 2^(w-1), and k = sum_i d_i * 2^i. A window "win" of bits of the
// remaining number (between 0 and 2^w) is kept: if it is odd the digit is
// its signed residue mod 2^w and the window becomes 0 or 2^w, otherwise the
// digit is 0; then it is halved and the next bit of k added at the top.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode)

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode:
        CFI_START
        mov     x3, #1
        lsl     x4, x3, x2
        sub     x5, x2, #1
        lsl     x5, x3, x5
        sub     x6, x4, #1
        ldr     x7, [x1]
        and     x7, x7, x6
        mov     x8, xzr
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode_loop:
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
        cmp     x8, #522
        bne     Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode_loop
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode)

// ----------------------------------------------------------------------------
// Local subroutine: checked mixed addition acc := acc + T or acc - T, where
// X0 points at an affine table whose entry i (at X0 + 144 * i) is (2 * i + 1)
// times some point, X1 is a nonzero odd digit d, and T is the entry
// (|d| - 1) / 2, subtracted if d < 0. All cases are handled (in variable
// time): the mixed addition gives z = 0 (mod p_521) exactly when acc = T or
// acc = -T, and those two cases are distinguished by comparing the y
// coordinates. The accumulator, the sum "tmp" and the temporaries zz2 and
// zz3 below are in radix 2^58, the table entries saturated.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_addchk)

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_addchk:
        CFI_START
        CFI_PUSH1Z(x30)

// Point at the table entry, X0 + 144 * (|d| >> 1)

        cmp     x1, xzr
        cneg    x2, x1, mi
        lsr     x2, x2, #1
        add     x2, x2, x2, lsl #3
        add     x0, x0, x2, lsl #4

// Copy it to "tabent", with y replaced by p_521 - y if d < 0. Since y is
// at most p_521 = 2^521 - 1, p_521 - y is y with its 521 bits complemented,
// i.e. the XOR of the low 8 words with the mask m = -1 (if d < 0, else 0)
// and of the top one with m AND 0x1FF.

        add     x15, tabent_c
        ldp     x2, x3, [x0]
        stp     x2, x3, [x15]
        ldp     x2, x3, [x0, #16]
        stp     x2, x3, [x15, #16]
        ldp     x2, x3, [x0, #32]
        stp     x2, x3, [x15, #32]
        ldp     x2, x3, [x0, #48]
        stp     x2, x3, [x15, #48]
        ldr     x2, [x0, #64]
        str     x2, [x15, #64]
        asr     x4, x1, #63
        ldp     x2, x3, [x0, #72]
        eor     x2, x2, x4
        eor     x3, x3, x4
        stp     x2, x3, [x15, #72]
        ldp     x2, x3, [x0, #88]
        eor     x2, x2, x4
        eor     x3, x3, x4
        stp     x2, x3, [x15, #88]
        ldp     x2, x3, [x0, #104]
        eor     x2, x2, x4
        eor     x3, x3, x4
        stp     x2, x3, [x15, #104]
        ldp     x2, x3, [x0, #120]
        eor     x2, x2, x4
        eor     x3, x3, x4
        stp     x2, x3, [x15, #120]
        ldr     x2, [x0, #136]
        and     x4, x4, #0x1ff
        eor     x2, x2, x4
        str     x2, [x15, #136]

// Mixed addition tmp := acc + tabent

        add     x0, tmp_c
        add     x1, acc_c
        add     x2, tabent_c
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_jmixadd)

// If its z coordinate is nonzero mod p_521, it is the sum: copy it to acc.
// In radix 2^58 as produced by the point operations, z is 0 mod p_521 iff its
// limbs are all 0 or are exactly those of p_521 (2^58 - 1 except the top one,
// 2^57 - 1); x9 = 1 iff neither is the case.

        ldp     x0, x1, [tmp_c+144]
        ldp     x2, x3, [tmp_c+160]
        ldp     x4, x5, [tmp_c+176]
        ldp     x6, x7, [tmp_c+192]
        ldr     x8, [tmp_c+208]
        orr     x9, x0, x1
        orr     x10, x2, x3
        orr     x11, x4, x5
        orr     x12, x6, x7
        orr     x9, x9, x10
        orr     x11, x11, x12
        orr     x9, x9, x11
        orr     x9, x9, x8
        and     x10, x0, x1
        and     x11, x2, x3
        and     x12, x4, x5
        and     x13, x6, x7
        and     x10, x10, x11
        and     x12, x12, x13
        and     x10, x10, x12
        eor     x10, x10, #0x3ffffffffffffff
        eor     x11, x8, #0x1ffffffffffffff
        orr     x10, x10, x11
        cmp     x9, #0
        ccmp    x10, #0, #4, ne
        cset    x9, ne
        cbnz    x9, Lp521_jscalarmuldouble_VARIABLE_TIME_alt_addchk_copy

// Otherwise acc = T or acc = -T. If y(acc) = y(T) * z(acc)^3 (mod p_521)
// then acc = T and the sum is 2 * acc, computed in place. Otherwise
// acc = -T and the sum is the point at infinity, which "tmp" already
// represents (z = 0 mod p_521). The comparison is of the saturated forms,
// reduced mod p_521, of y(acc) and y(T) * z(acc)^3.

        add     x0, zz2_c
        add     x1, tabent_c+72
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_fromsat1)

        add     x0, zz3_c
        add     x1, acc_c+144
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_sqr)

        add     x0, zz3_c
        add     x1, zz3_c
        add     x2, acc_c+144
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, zz2_c
        add     x1, zz2_c
        add     x2, zz3_c
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        add     x0, zz3_c
        add     x1, zz2_c
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_tosat1)

        add     x0, zz2_c
        add     x1, acc_c+72
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_tosat1)

        add     x5, zz2_c
        add     x6, zz3_c
        ldp     x0, x1, [x5]
        ldp     x2, x3, [x6]
        eor     x0, x0, x2
        eor     x1, x1, x3
        orr     x4, x0, x1
        ldp     x0, x1, [x5, #16]
        ldp     x2, x3, [x6, #16]
        eor     x0, x0, x2
        eor     x1, x1, x3
        orr     x0, x0, x1
        orr     x4, x4, x0
        ldp     x0, x1, [x5, #32]
        ldp     x2, x3, [x6, #32]
        eor     x0, x0, x2
        eor     x1, x1, x3
        orr     x0, x0, x1
        orr     x4, x4, x0
        ldp     x0, x1, [x5, #48]
        ldp     x2, x3, [x6, #48]
        eor     x0, x0, x2
        eor     x1, x1, x3
        orr     x0, x0, x1
        orr     x4, x4, x0
        ldr     x0, [x5, #64]
        ldr     x2, [x6, #64]
        eor     x0, x0, x2
        orr     x4, x4, x0
        cbnz    x4, Lp521_jscalarmuldouble_VARIABLE_TIME_alt_addchk_copy

        add     x0, acc_c
        add     x1, acc_c
        CFI_BL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_jdouble)
        b       Lp521_jscalarmuldouble_VARIABLE_TIME_alt_addchk_end

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_addchk_copy:
        ldp     x0, x1, [tmp_c]
        stp     x0, x1, [acc_c]
        ldp     x0, x1, [tmp_c+16]
        stp     x0, x1, [acc_c+16]
        ldp     x0, x1, [tmp_c+32]
        stp     x0, x1, [acc_c+32]
        ldp     x0, x1, [tmp_c+48]
        stp     x0, x1, [acc_c+48]
        ldp     x0, x1, [tmp_c+64]
        stp     x0, x1, [acc_c+64]
        ldp     x0, x1, [tmp_c+80]
        stp     x0, x1, [acc_c+80]
        ldp     x0, x1, [tmp_c+96]
        stp     x0, x1, [acc_c+96]
        ldp     x0, x1, [tmp_c+112]
        stp     x0, x1, [acc_c+112]
        ldp     x0, x1, [tmp_c+128]
        stp     x0, x1, [acc_c+128]
        ldp     x0, x1, [tmp_c+144]
        stp     x0, x1, [acc_c+144]
        ldp     x0, x1, [tmp_c+160]
        stp     x0, x1, [acc_c+160]
        ldp     x0, x1, [tmp_c+176]
        stp     x0, x1, [acc_c+176]
        ldp     x0, x1, [tmp_c+192]
        stp     x0, x1, [acc_c+192]
        ldr     x0, [tmp_c+208]
        str     x0, [acc_c+208]
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_addchk_end:
        CFI_POP1Z(x30)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_addchk)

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
// Local subroutines for the point and field operations in radix 2^58. A field
// element is 9 words (limbs) x_0, ..., x_8 with value x_0 + 2^58 * x_1 + ...
// + 2^464 * x_8, each limb of about 58 bits (57 for x_8), not necessarily
// fully reduced, and a point in Jacobian form is 27 words (x,y,z). The point
// operations are straight-line code generated in the same way as
// p521_jdouble_alt, p521_jadd_alt and p521_jmixadd_alt (see there for the
// techniques used), but working in radix 2^58 throughout. Each of these local
// subroutines starts at a 64-byte boundary.
// ----------------------------------------------------------------------------

// Point doubling p3 := 2 * p1 with p1 and p3 in radix 2^58 Jacobian form.
// All reads of p1 come before the first write to p3, so p3 may overlap p1
// arbitrarily, in particular p3 = p1 is allowed. Standard ARM ABI:
// X0 = p3, X1 = p1.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_jdouble)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_jdouble:
        CFI_START

// Save registers and make room on the stack for temporaries

        CFI_PUSH2N(x19,x20,96)
        CFI_STACKSAVE2X(x21,x22,16,24)
        CFI_STACKSAVE2X(x23,x24,32,40)
        CFI_STACKSAVE2X(x25,x26,48,56)
        CFI_STACKSAVE2X(x27,x28,64,72)
        CFI_STACKSAVE2X(x29,x30,80,88)
        CFI_DEC_SP(432)

// delta = z1^2

        ldp     x2, x3, [x1, #144]
        ldp     x4, x5, [x1, #160]
        ldp     x6, x7, [x1, #176]
        ldp     x8, x9, [x1, #192]
        ldr     x10, [x1, #208]
        lsl     x11, x3, #1
        lsl     x12, x4, #1
        lsl     x13, x5, #1
        lsl     x14, x6, #1
        lsl     x15, x7, #1
        lsl     x16, x8, #1
        lsl     x17, x9, #1
        lsl     x19, x10, #1
        mul     x20, x2, x2
        umulh   x21, x2, x2
        mul     x22, x11, x19
        umulh   x23, x11, x19
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x12, x17
        umulh   x23, x12, x17
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x13, x16
        umulh   x23, x13, x16
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x14, x15
        umulh   x23, x14, x15
        adds    x20, x20, x22
        adc     x21, x21, x23
        and     x22, x20, #0x3ffffffffffffff
        lsr     x20, x20, #58
        orr     x20, x20, x21, lsl #6
        mul     x21, x7, x15
        umulh   x7, x7, x15
        mul     x23, x2, x11
        umulh   x11, x2, x11
        adds    x21, x21, x23
        adc     x7, x7, x11
        mul     x11, x12, x19
        umulh   x23, x12, x19
        adds    x11, x21, x11
        adc     x7, x7, x23
        mul     x21, x13, x17
        umulh   x23, x13, x17
        adds    x11, x11, x21
        adc     x7, x7, x23
        mul     x21, x14, x16
        umulh   x23, x14, x16
        adds    x11, x11, x21
        adc     x7, x7, x23
        adds    x11, x11, x20
        adc     x7, x7, xzr
        and     x20, x11, #0x3ffffffffffffff
        lsr     x11, x11, #58
        orr     x7, x11, x7, lsl #6
        mul     x11, x3, x3
        umulh   x21, x3, x3
        mul     x23, x2, x12
        umulh   x24, x2, x12
        adds    x11, x11, x23
        adc     x21, x21, x24
        mul     x23, x13, x19
        umulh   x24, x13, x19
        adds    x11, x11, x23
        adc     x21, x21, x24
        mul     x23, x14, x17
        umulh   x24, x14, x17
        adds    x11, x11, x23
        adc     x21, x21, x24
        mul     x23, x15, x16
        umulh   x24, x15, x16
        adds    x11, x11, x23
        adc     x21, x21, x24
        adds    x7, x11, x7
        adc     x11, x21, xzr
        and     x21, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        orr     x7, x7, x11, lsl #6
        mul     x11, x8, x16
        umulh   x8, x8, x16
        mul     x23, x2, x13
        umulh   x24, x2, x13
        adds    x11, x11, x23
        adc     x8, x8, x24
        mul     x23, x3, x12
        umulh   x12, x3, x12
        adds    x11, x11, x23
        adc     x8, x8, x12
        mul     x12, x14, x19
        umulh   x23, x14, x19
        adds    x11, x11, x12
        adc     x8, x8, x23
        mul     x12, x15, x17
        umulh   x23, x15, x17
        adds    x11, x11, x12
        adc     x8, x8, x23
        adds    x7, x11, x7
        adc     x8, x8, xzr
        and     x11, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        orr     x7, x7, x8, lsl #6
        stp     x21, x11, [sp, #160]
        mul     x8, x4, x4
        umulh   x11, x4, x4
        mul     x12, x2, x14
        umulh   x21, x2, x14
        adds    x8, x8, x12
        adc     x11, x11, x21
        mul     x12, x3, x13
        umulh   x21, x3, x13
        adds    x8, x8, x12
        adc     x11, x11, x21
        mul     x12, x15, x19
        umulh   x21, x15, x19
        adds    x8, x8, x12
        adc     x11, x11, x21
        mul     x12, x16, x17
        umulh   x21, x16, x17
        adds    x8, x8, x12
        adc     x11, x11, x21
        adds    x7, x8, x7
        adc     x8, x11, xzr
        and     x11, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        orr     x7, x7, x8, lsl #6
        mul     x8, x9, x17
        umulh   x9, x9, x17
        mul     x12, x2, x15
        umulh   x21, x2, x15
        adds    x8, x8, x12
        adc     x9, x9, x21
        mul     x12, x3, x14
        umulh   x21, x3, x14
        adds    x8, x8, x12
        adc     x9, x9, x21
        mul     x12, x4, x13
        umulh   x13, x4, x13
        adds    x8, x8, x12
        adc     x9, x9, x13
        mul     x12, x16, x19
        umulh   x13, x16, x19
        adds    x8, x8, x12
        adc     x9, x9, x13
        adds    x7, x8, x7
        adc     x8, x9, xzr
        and     x9, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        orr     x7, x7, x8, lsl #6
        stp     x11, x9, [sp, #176]
        mul     x8, x5, x5
        umulh   x9, x5, x5
        mul     x11, x2, x16
        umulh   x12, x2, x16
        adds    x8, x8, x11
        adc     x9, x9, x12
        mul     x11, x3, x15
        umulh   x12, x3, x15
        adds    x8, x8, x11
        adc     x9, x9, x12
        mul     x11, x4, x14
        umulh   x12, x4, x14
        adds    x8, x8, x11
        adc     x9, x9, x12
        mul     x11, x17, x19
        umulh   x12, x17, x19
        adds    x8, x8, x11
        adc     x9, x9, x12
        adds    x7, x8, x7
        adc     x8, x9, xzr
        and     x9, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        orr     x7, x7, x8, lsl #6
        mul     x8, x10, x19
        umulh   x10, x10, x19
        mul     x11, x2, x17
        umulh   x12, x2, x17
        adds    x8, x8, x11
        adc     x10, x10, x12
        mul     x11, x3, x16
        umulh   x12, x3, x16
        adds    x8, x8, x11
        adc     x10, x10, x12
        mul     x11, x4, x15
        umulh   x12, x4, x15
        adds    x8, x8, x11
        adc     x10, x10, x12
        mul     x11, x5, x14
        umulh   x12, x5, x14
        adds    x8, x8, x11
        adc     x10, x10, x12
        adds    x7, x8, x7
        adc     x8, x10, xzr
        and     x10, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        orr     x7, x7, x8, lsl #6
        stp     x9, x10, [sp, #192]
        mul     x8, x6, x6
        umulh   x6, x6, x6
        mul     x9, x2, x19
        umulh   x2, x2, x19
        adds    x8, x8, x9
        adc     x2, x6, x2
        mul     x6, x3, x17
        umulh   x3, x3, x17
        adds    x6, x8, x6
        adc     x2, x2, x3
        mul     x3, x4, x16
        umulh   x4, x4, x16
        adds    x3, x6, x3
        adc     x2, x2, x4
        mul     x4, x5, x15
        umulh   x5, x5, x15
        adds    x3, x3, x4
        adc     x2, x2, x5
        adds    x3, x3, x7
        adc     x2, x2, xzr
        and     x4, x3, #0x1ffffffffffffff
        lsr     x3, x3, #57
        orr     x2, x3, x2, lsl #7
        add     x2, x22, x2
        and     x3, x2, #0x3ffffffffffffff
        lsr     x2, x2, #58
        add     x2, x20, x2
        stp     x3, x2, [sp, #144]
        str     x4, [sp, #208]

// gamma = y1^2

        ldp     x2, x3, [x1, #72]
        ldp     x4, x5, [x1, #88]
        ldp     x6, x7, [x1, #104]
        ldp     x8, x9, [x1, #120]
        ldr     x10, [x1, #136]
        lsl     x11, x3, #1
        lsl     x12, x4, #1
        lsl     x13, x5, #1
        lsl     x14, x6, #1
        lsl     x15, x7, #1
        lsl     x16, x8, #1
        lsl     x17, x9, #1
        lsl     x19, x10, #1
        mul     x20, x2, x2
        umulh   x21, x2, x2
        mul     x22, x11, x19
        umulh   x23, x11, x19
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x12, x17
        umulh   x23, x12, x17
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x13, x16
        umulh   x23, x13, x16
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x14, x15
        umulh   x23, x14, x15
        adds    x20, x20, x22
        adc     x21, x21, x23
        and     x22, x20, #0x3ffffffffffffff
        lsr     x20, x20, #58
        orr     x20, x20, x21, lsl #6
        mul     x21, x7, x15
        umulh   x7, x7, x15
        mul     x23, x2, x11
        umulh   x11, x2, x11
        adds    x21, x21, x23
        adc     x7, x7, x11
        mul     x11, x12, x19
        umulh   x23, x12, x19
        adds    x11, x21, x11
        adc     x7, x7, x23
        mul     x21, x13, x17
        umulh   x23, x13, x17
        adds    x11, x11, x21
        adc     x7, x7, x23
        mul     x21, x14, x16
        umulh   x23, x14, x16
        adds    x11, x11, x21
        adc     x7, x7, x23
        adds    x11, x11, x20
        adc     x7, x7, xzr
        and     x20, x11, #0x3ffffffffffffff
        lsr     x11, x11, #58
        orr     x7, x11, x7, lsl #6
        mul     x11, x3, x3
        umulh   x21, x3, x3
        mul     x23, x2, x12
        umulh   x24, x2, x12
        adds    x11, x11, x23
        adc     x21, x21, x24
        mul     x23, x13, x19
        umulh   x24, x13, x19
        adds    x11, x11, x23
        adc     x21, x21, x24
        mul     x23, x14, x17
        umulh   x24, x14, x17
        adds    x11, x11, x23
        adc     x21, x21, x24
        mul     x23, x15, x16
        umulh   x24, x15, x16
        adds    x11, x11, x23
        adc     x21, x21, x24
        adds    x7, x11, x7
        adc     x11, x21, xzr
        and     x21, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        orr     x7, x7, x11, lsl #6
        mul     x11, x8, x16
        umulh   x8, x8, x16
        mul     x23, x2, x13
        umulh   x24, x2, x13
        adds    x11, x11, x23
        adc     x8, x8, x24
        mul     x23, x3, x12
        umulh   x12, x3, x12
        adds    x11, x11, x23
        adc     x8, x8, x12
        mul     x12, x14, x19
        umulh   x23, x14, x19
        adds    x11, x11, x12
        adc     x8, x8, x23
        mul     x12, x15, x17
        umulh   x23, x15, x17
        adds    x11, x11, x12
        adc     x8, x8, x23
        adds    x7, x11, x7
        adc     x8, x8, xzr
        and     x11, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        orr     x7, x7, x8, lsl #6
        stp     x21, x11, [sp, #232]
        mul     x8, x4, x4
        umulh   x11, x4, x4
        mul     x12, x2, x14
        umulh   x21, x2, x14
        adds    x8, x8, x12
        adc     x11, x11, x21
        mul     x12, x3, x13
        umulh   x21, x3, x13
        adds    x8, x8, x12
        adc     x11, x11, x21
        mul     x12, x15, x19
        umulh   x21, x15, x19
        adds    x8, x8, x12
        adc     x11, x11, x21
        mul     x12, x16, x17
        umulh   x21, x16, x17
        adds    x8, x8, x12
        adc     x11, x11, x21
        adds    x7, x8, x7
        adc     x8, x11, xzr
        and     x11, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        orr     x7, x7, x8, lsl #6
        mul     x8, x9, x17
        umulh   x9, x9, x17
        mul     x12, x2, x15
        umulh   x21, x2, x15
        adds    x8, x8, x12
        adc     x9, x9, x21
        mul     x12, x3, x14
        umulh   x21, x3, x14
        adds    x8, x8, x12
        adc     x9, x9, x21
        mul     x12, x4, x13
        umulh   x13, x4, x13
        adds    x8, x8, x12
        adc     x9, x9, x13
        mul     x12, x16, x19
        umulh   x13, x16, x19
        adds    x8, x8, x12
        adc     x9, x9, x13
        adds    x7, x8, x7
        adc     x8, x9, xzr
        and     x9, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        orr     x7, x7, x8, lsl #6
        stp     x11, x9, [sp, #248]
        mul     x8, x5, x5
        umulh   x9, x5, x5
        mul     x11, x2, x16
        umulh   x12, x2, x16
        adds    x8, x8, x11
        adc     x9, x9, x12
        mul     x11, x3, x15
        umulh   x12, x3, x15
        adds    x8, x8, x11
        adc     x9, x9, x12
        mul     x11, x4, x14
        umulh   x12, x4, x14
        adds    x8, x8, x11
        adc     x9, x9, x12
        mul     x11, x17, x19
        umulh   x12, x17, x19
        adds    x8, x8, x11
        adc     x9, x9, x12
        adds    x7, x8, x7
        adc     x8, x9, xzr
        and     x9, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        orr     x7, x7, x8, lsl #6
        mul     x8, x10, x19
        umulh   x10, x10, x19
        mul     x11, x2, x17
        umulh   x12, x2, x17
        adds    x8, x8, x11
        adc     x10, x10, x12
        mul     x11, x3, x16
        umulh   x12, x3, x16
        adds    x8, x8, x11
        adc     x10, x10, x12
        mul     x11, x4, x15
        umulh   x12, x4, x15
        adds    x8, x8, x11
        adc     x10, x10, x12
        mul     x11, x5, x14
        umulh   x12, x5, x14
        adds    x8, x8, x11
        adc     x10, x10, x12
        adds    x7, x8, x7
        adc     x8, x10, xzr
        and     x10, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        orr     x7, x7, x8, lsl #6
        stp     x9, x10, [sp, #264]
        mul     x8, x6, x6
        umulh   x6, x6, x6
        mul     x9, x2, x19
        umulh   x2, x2, x19
        adds    x8, x8, x9
        adc     x2, x6, x2
        mul     x6, x3, x17
        umulh   x3, x3, x17
        adds    x6, x8, x6
        adc     x2, x2, x3
        mul     x3, x4, x16
        umulh   x4, x4, x16
        adds    x3, x6, x3
        adc     x2, x2, x4
        mul     x4, x5, x15
        umulh   x5, x5, x15
        adds    x3, x3, x4
        adc     x2, x2, x5
        adds    x3, x3, x7
        adc     x2, x2, xzr
        and     x4, x3, #0x1ffffffffffffff
        lsr     x3, x3, #57
        orr     x2, x3, x2, lsl #7
        add     x2, x22, x2
        and     x3, x2, #0x3ffffffffffffff
        lsr     x2, x2, #58
        add     x2, x20, x2
        stp     x3, x2, [sp, #216]
        str     x4, [sp, #280]

// beta = x1 * gamma

        ldp     x2, x3, [x1]
        ldp     x4, x5, [x1, #16]
        ldp     x6, x7, [x1, #32]
        ldp     x8, x9, [x1, #48]
        ldr     x10, [x1, #64]
        ldp     x11, x12, [sp, #216]
        ldp     x13, x14, [sp, #232]
        ldp     x15, x16, [sp, #248]
        ldp     x17, x19, [sp, #264]
        ldr     x20, [sp, #280]
        mul     x21, x3, x12
        umulh   x22, x3, x12
        stp     x21, x22, [sp, #0]
        mul     x23, x4, x13
        umulh   x24, x4, x13
        stp     x23, x24, [sp, #16]
        adds    x21, x21, x23
        adc     x22, x22, x24
        mul     x23, x5, x14
        umulh   x24, x5, x14
        stp     x23, x24, [sp, #32]
        adds    x21, x21, x23
        adc     x22, x22, x24
        mul     x23, x6, x15
        umulh   x24, x6, x15
        stp     x23, x24, [sp, #48]
        adds    x21, x21, x23
        adc     x22, x22, x24
        mul     x23, x7, x16
        umulh   x24, x7, x16
        stp     x23, x24, [sp, #64]
        adds    x21, x21, x23
        adc     x22, x22, x24
        mul     x23, x8, x17
        umulh   x24, x8, x17
        stp     x23, x24, [sp, #80]
        adds    x21, x21, x23
        adc     x22, x22, x24
        mul     x23, x9, x19
        umulh   x24, x9, x19
        stp     x23, x24, [sp, #96]
        adds    x21, x21, x23
        adc     x22, x22, x24
        mul     x23, x10, x20
        umulh   x24, x10, x20
        stp     x23, x24, [sp, #112]
        adds    x21, x21, x23
        adc     x22, x22, x24
        mul     x23, x2, x11
        umulh   x24, x2, x11
        adds    x23, x21, x23
        adc     x24, x22, x24
        adds    x21, x23, x21
        adc     x22, x24, x22
        sub     x23, x3, x10
        sub     x24, x20, x12
        mul     x25, x23, x24
        smulh   x23, x23, x24
        sub     x24, x4, x9
        sub     x26, x19, x13
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x23, x23, x24
        sub     x24, x5, x8
        sub     x26, x17, x14
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x23, x23, x24
        sub     x24, x6, x7
        sub     x26, x16, x15
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x23, x23, x24
        adds    x24, x25, x25
        adc     x23, x23, x23
        adds    x24, x24, x21
        adc     x23, x23, x22
        and     x25, x24, #0x3ffffffffffffff
        lsr     x24, x24, #58
        orr     x23, x24, x23, lsl #6
        ldp     x24, x26, [sp, #0]
        subs    x21, x21, x24
        sbc     x22, x22, x26
        sub     x24, x4, x10
        sub     x26, x20, x13
        mul     x27, x24, x26
        smulh   x24, x24, x26
        sub     x26, x5, x9
        sub     x28, x19, x14
        mul     x29, x26, x28
        smulh   x26, x26, x28
        adds    x27, x27, x29
        adc     x24, x24, x26
        sub     x26, x6, x8
        sub     x28, x17, x15
        mul     x29, x26, x28
        smulh   x26, x26, x28
        adds    x27, x27, x29
        adc     x24, x24, x26
        adds    x26, x27, x27
        adc     x24, x24, x24
        sub     x27, x2, x3
        sub     x28, x12, x11
        mul     x29, x27, x28
        smulh   x27, x27, x28
        adds    x26, x26, x29
        adc     x24, x24, x27
        adds    x26, x26, x21
        adc     x24, x24, x22
        adds    x23, x26, x23
        adc     x24, x24, xzr
        and     x26, x23, #0x3ffffffffffffff
        lsr     x23, x23, #58
        orr     x23, x23, x24, lsl #6
        stp     x25, x26, [sp, #128]
        ldp     x24, x25, [sp, #16]
        subs    x21, x21, x24
        sbc     x22, x22, x25
        sub     x24, x5, x10
        sub     x25, x20, x14
        mul     x26, x24, x25
        smulh   x24, x24, x25
        sub     x25, x6, x9
        sub     x27, x19, x15
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x24, x24, x25
        sub     x25, x7, x8
        sub     x27, x17, x16
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x24, x24, x25
        adds    x25, x26, x26
        adc     x24, x24, x24
        sub     x26, x2, x4
        sub     x27, x13, x11
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x24, x24, x26
        adds    x25, x25, x21
        adc     x24, x24, x22
        adds    x23, x25, x23
        adc     x24, x24, xzr
        and     x25, x23, #0x3ffffffffffffff
        lsr     x23, x23, #58
        orr     x23, x23, x24, lsl #6
        ldp     x24, x26, [sp, #32]
        subs    x21, x21, x24
        sbc     x22, x22, x26
        sub     x24, x6, x10
        sub     x26, x20, x15
        mul     x27, x24, x26
        smulh   x24, x24, x26
        sub     x26, x7, x9
        sub     x28, x19, x16
        mul     x29, x26, x28
        smulh   x26, x26, x28
        adds    x27, x27, x29
        adc     x24, x24, x26
        adds    x26, x27, x27
        adc     x24, x24, x24
        sub     x27, x2, x5
        sub     x28, x14, x11
        mul     x29, x27, x28
        smulh   x27, x27, x28
        adds    x26, x26, x29
        adc     x24, x24, x27
        sub     x27, x3, x4
        sub     x28, x13, x12
        mul     x29, x27, x28
        smulh   x27, x27, x28
        adds    x26, x26, x29
        adc     x24, x24, x27
        adds    x26, x26, x21
        adc     x24, x24, x22
        adds    x23, x26, x23
        adc     x24, x24, xzr
        and     x26, x23, #0x3ffffffffffffff
        lsr     x23, x23, #58
        orr     x23, x23, x24, lsl #6
        stp     x25, x26, [sp, #304]
        ldp     x24, x25, [sp, #48]
        subs    x21, x21, x24
        sbc     x22, x22, x25
        sub     x24, x7, x10
        sub     x25, x20, x16
        mul     x26, x24, x25
        smulh   x24, x24, x25
        sub     x25, x8, x9
        sub     x27, x19, x17
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x24, x24, x25
        adds    x25, x26, x26
        adc     x24, x24, x24
        sub     x26, x2, x6
        sub     x27, x15, x11
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x24, x24, x26
        sub     x26, x3, x5
        sub     x27, x14, x12
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x24, x24, x26
        adds    x25, x25, x21
        adc     x24, x24, x22
        adds    x23, x25, x23
        adc     x24, x24, xzr
        and     x25, x23, #0x3ffffffffffffff
        lsr     x23, x23, #58
        orr     x23, x23, x24, lsl #6
        ldp     x24, x26, [sp, #64]
        subs    x21, x21, x24
        sbc     x22, x22, x26
        sub     x24, x8, x10
        sub     x26, x20, x17
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x26, x27, x27
        adc     x24, x24, x24
        sub     x27, x2, x7
        sub     x28, x16, x11
        mul     x29, x27, x28
        smulh   x27, x27, x28
        adds    x26, x26, x29
        adc     x24, x24, x27
        sub     x27, x3, x6
        sub     x28, x15, x12
        mul     x29, x27, x28
        smulh   x27, x27, x28
        adds    x26, x26, x29
        adc     x24, x24, x27
        sub     x27, x4, x5
        sub     x28, x14, x13
        mul     x29, x27, x28
        smulh   x27, x27, x28
        adds    x26, x26, x29
        adc     x24, x24, x27
        adds    x26, x26, x21
        adc     x24, x24, x22
        adds    x23, x26, x23
        adc     x24, x24, xzr
        and     x26, x23, #0x3ffffffffffffff
        lsr     x23, x23, #58
        orr     x23, x23, x24, lsl #6
        stp     x25, x26, [sp, #320]
        ldp     x24, x25, [sp, #80]
        subs    x21, x21, x24
        sbc     x22, x22, x25
        sub     x24, x9, x10
        sub     x25, x20, x19
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x25, x26, x26
        adc     x24, x24, x24
        sub     x26, x2, x8
        sub     x27, x17, x11
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x24, x24, x26
        sub     x26, x3, x7
        sub     x27, x16, x12
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x24, x24, x26
        sub     x26, x4, x6
        sub     x27, x15, x13
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x24, x24, x26
        adds    x25, x25, x21
        adc     x24, x24, x22
        adds    x23, x25, x23
        adc     x24, x24, xzr
        and     x25, x23, #0x3ffffffffffffff
        lsr     x23, x23, #58
        orr     x23, x23, x24, lsl #6
        ldp     x24, x26, [sp, #96]
        subs    x21, x21, x24
        sbc     x22, x22, x26
        sub     x24, x2, x9
        sub     x26, x19, x11
        mul     x27, x24, x26
        smulh   x24, x24, x26
        sub     x26, x3, x8
        sub     x28, x17, x12
        mul     x29, x26, x28
        smulh   x26, x26, x28
        adds    x27, x27, x29
        adc     x24, x24, x26
        sub     x26, x4, x7
        sub     x28, x16, x13
        mul     x29, x26, x28
        smulh   x26, x26, x28
        adds    x27, x27, x29
        adc     x24, x24, x26
        sub     x6, x5, x6
        sub     x15, x15, x14
        mul     x26, x6, x15
        smulh   x6, x6, x15
        adds    x15, x27, x26
        adc     x6, x24, x6
        adds    x15, x15, x21
        adc     x6, x6, x22
        adds    x15, x15, x23
        adc     x6, x6, xzr
        and     x23, x15, #0x3ffffffffffffff
        lsr     x15, x15, #58
        orr     x6, x15, x6, lsl #6
        stp     x25, x23, [sp, #336]
        ldp     x15, x23, [sp, #112]
        subs    x15, x21, x15
        sbc     x21, x22, x23
        sub     x2, x2, x10
        sub     x10, x20, x11
        mul     x11, x2, x10
        smulh   x2, x2, x10
        sub     x3, x3, x9
        sub     x9, x19, x12
        mul     x10, x3, x9
        smulh   x3, x3, x9
        adds    x9, x11, x10
        adc     x2, x2, x3
        sub     x3, x4, x8
        sub     x4, x17, x13
        mul     x8, x3, x4
        smulh   x3, x3, x4
        adds    x4, x9, x8
        adc     x2, x2, x3
        sub     x3, x5, x7
        sub     x5, x16, x14
        mul     x7, x3, x5
        smulh   x3, x3, x5
        adds    x4, x4, x7
        adc     x2, x2, x3
        adds    x3, x4, x15
        adc     x2, x2, x21
        adds    x3, x3, x6
        adc     x2, x2, xzr
        and     x4, x3, #0x1ffffffffffffff
        lsr     x3, x3, #57
        orr     x2, x3, x2, lsl #7
        ldp     x3, x5, [sp, #128]
        add     x2, x3, x2
        and     x3, x2, #0x3ffffffffffffff
        lsr     x2, x2, #58
        add     x2, x5, x2
        stp     x3, x2, [sp, #288]
        str     x4, [sp, #352]

// alpha = 3 * (x1 - delta) * (x1 + delta)

        ldp     x2, x3, [x1]
        ldp     x4, x5, [x1, #16]
        ldp     x6, x7, [x1, #32]
        ldp     x8, x9, [x1, #48]
        ldr     x10, [x1, #64]
        ldp     x11, x12, [sp, #144]
        ldp     x13, x14, [sp, #160]
        ldp     x15, x16, [sp, #176]
        ldp     x17, x19, [sp, #192]
        ldr     x20, [sp, #208]
        mov     x21, #0x7fffffffffffffe
        mov     x22, #0x3fffffffffffffe
        add     x23, x2, x21
        sub     x23, x23, x11
        add     x23, x23, x23, lsl #1
        add     x24, x3, x21
        sub     x24, x24, x12
        add     x24, x24, x24, lsl #1
        add     x25, x4, x21
        sub     x25, x25, x13
        add     x25, x25, x25, lsl #1
        add     x26, x5, x21
        sub     x26, x26, x14
        add     x26, x26, x26, lsl #1
        add     x27, x6, x21
        sub     x27, x27, x15
        add     x27, x27, x27, lsl #1
        add     x28, x7, x21
        sub     x28, x28, x16
        add     x28, x28, x28, lsl #1
        add     x29, x8, x21
        sub     x29, x29, x17
        add     x29, x29, x29, lsl #1
        add     x21, x9, x21
        sub     x21, x21, x19
        add     x21, x21, x21, lsl #1
        add     x22, x10, x22
        sub     x22, x22, x20
        add     x22, x22, x22, lsl #1
        add     x2, x2, x11
        add     x3, x3, x12
        add     x4, x4, x13
        add     x5, x5, x14
        add     x6, x6, x15
        add     x7, x7, x16
        add     x8, x8, x17
        add     x9, x9, x19
        add     x10, x10, x20
        mul     x11, x24, x3
        umulh   x12, x24, x3
        stp     x11, x12, [sp, #0]
        mul     x13, x25, x4
        umulh   x14, x25, x4
        stp     x13, x14, [sp, #16]
        adds    x11, x11, x13
        adc     x12, x12, x14
        mul     x13, x26, x5
        umulh   x14, x26, x5
        stp     x13, x14, [sp, #32]
        adds    x11, x11, x13
        adc     x12, x12, x14
        mul     x13, x27, x6
        umulh   x14, x27, x6
        stp     x13, x14, [sp, #48]
        adds    x11, x11, x13
        adc     x12, x12, x14
        mul     x13, x28, x7
        umulh   x14, x28, x7
        stp     x13, x14, [sp, #64]
        adds    x11, x11, x13
        adc     x12, x12, x14
        mul     x13, x29, x8
        umulh   x14, x29, x8
        stp     x13, x14, [sp, #80]
        adds    x11, x11, x13
        adc     x12, x12, x14
        mul     x13, x21, x9
        umulh   x14, x21, x9
        stp     x13, x14, [sp, #96]
        adds    x11, x11, x13
        adc     x12, x12, x14
        mul     x13, x22, x10
        umulh   x14, x22, x10
        stp     x13, x14, [sp, #112]
        adds    x11, x11, x13
        adc     x12, x12, x14
        mul     x13, x23, x2
        umulh   x14, x23, x2
        adds    x13, x11, x13
        adc     x14, x12, x14
        adds    x11, x13, x11
        adc     x12, x14, x12
        sub     x13, x24, x22
        sub     x14, x10, x3
        mul     x15, x13, x14
        smulh   x13, x13, x14
        sub     x14, x25, x21
        sub     x16, x9, x4
        mul     x17, x14, x16
        smulh   x14, x14, x16
        adds    x15, x15, x17
        adc     x13, x13, x14
        sub     x14, x26, x29
        sub     x16, x8, x5
        mul     x17, x14, x16
        smulh   x14, x14, x16
        adds    x15, x15, x17
        adc     x13, x13, x14
        sub     x14, x27, x28
        sub     x16, x7, x6
        mul     x17, x14, x16
        smulh   x14, x14, x16
        adds    x15, x15, x17
        adc     x13, x13, x14
        adds    x14, x15, x15
        adc     x13, x13, x13
        adds    x14, x14, x11
        adc     x13, x13, x12
        and     x15, x14, #0x3ffffffffffffff
        lsr     x14, x14, #58
        orr     x14, x14, x13, lsl #6
        lsr     x13, x13, #58
        ldp     x16, x17, [sp, #0]
        subs    x11, x11, x16
        sbc     x12, x12, x17
        sub     x16, x25, x22
        sub     x17, x10, x4
        mul     x19, x16, x17
        smulh   x16, x16, x17
        sub     x17, x26, x21
        sub     x20, x9, x5
        mul     x30, x17, x20
        smulh   x17, x17, x20
        adds    x19, x19, x30
        adc     x16, x16, x17
        sub     x17, x27, x29
        sub     x20, x8, x6
        mul     x30, x17, x20
        smulh   x17, x17, x20
        adds    x19, x19, x30
        adc     x16, x16, x17
        adds    x17, x19, x19
        adc     x16, x16, x16
        sub     x19, x23, x24
        sub     x20, x3, x2
        mul     x30, x19, x20
        smulh   x19, x19, x20
        adds    x17, x17, x30
        adc     x16, x16, x19
        adds    x17, x17, x11
        adc     x16, x16, x12
        adds    x14, x17, x14
        adc     x13, x16, x13
        and     x16, x14, #0x3ffffffffffffff
        lsr     x14, x14, #58
        orr     x14, x14, x13, lsl #6
        lsr     x13, x13, #58
        stp     x15, x16, [sp, #128]
        ldp     x15, x16, [sp, #16]
        subs    x11, x11, x15
        sbc     x12, x12, x16
        sub     x15, x26, x22
        sub     x16, x10, x5
        mul     x17, x15, x16
        smulh   x15, x15, x16
        sub     x16, x27, x21
        sub     x19, x9, x6
        mul     x20, x16, x19
        smulh   x16, x16, x19
        adds    x17, x17, x20
        adc     x15, x15, x16
        sub     x16, x28, x29
        sub     x19, x8, x7
        mul     x20, x16, x19
        smulh   x16, x16, x19
        adds    x17, x17, x20
        adc     x15, x15, x16
        adds    x16, x17, x17
        adc     x15, x15, x15
        sub     x17, x23, x25
        sub     x19, x4, x2
        mul     x20, x17, x19
        smulh   x17, x17, x19
        adds    x16, x16, x20
        adc     x15, x15, x17
        adds    x16, x16, x11
        adc     x15, x15, x12
        adds    x14, x16, x14
        adc     x13, x15, x13
        and     x15, x14, #0x3ffffffffffffff
        lsr     x14, x14, #58
        orr     x14, x14, x13, lsl #6
        lsr     x13, x13, #58
        ldp     x16, x17, [sp, #32]
        subs    x11, x11, x16
        sbc     x12, x12, x17
        sub     x16, x27, x22
        sub     x17, x10, x6
        mul     x19, x16, x17
        smulh   x16, x16, x17
        sub     x17, x28, x21
        sub     x20, x9, x7
        mul     x30, x17, x20
        smulh   x17, x17, x20
        adds    x19, x19, x30
        adc     x16, x16, x17
        adds    x17, x19, x19
        adc     x16, x16, x16
        sub     x19, x23, x26
        sub     x20, x5, x2
        mul     x30, x19, x20
        smulh   x19, x19, x20
        adds    x17, x17, x30
        adc     x16, x16, x19
        sub     x19, x24, x25
        sub     x20, x4, x3
        mul     x30, x19, x20
        smulh   x19, x19, x20
        adds    x17, x17, x30
        adc     x16, x16, x19
        adds    x17, x17, x11
        adc     x16, x16, x12
        adds    x14, x17, x14
        adc     x13, x16, x13
        and     x16, x14, #0x3ffffffffffffff
        lsr     x14, x14, #58
        orr     x14, x14, x13, lsl #6
        lsr     x13, x13, #58
        stp     x15, x16, [sp, #376]
        ldp     x15, x16, [sp, #48]
        subs    x11, x11, x15
        sbc     x12, x12, x16
        sub     x15, x28, x22
        sub     x16, x10, x7
        mul     x17, x15, x16
        smulh   x15, x15, x16
        sub     x16, x29, x21
        sub     x19, x9, x8
        mul     x20, x16, x19
        smulh   x16, x16, x19
        adds    x17, x17, x20
        adc     x15, x15, x16
        adds    x16, x17, x17
        adc     x15, x15, x15
        sub     x17, x23, x27
        sub     x19, x6, x2
        mul     x20, x17, x19
        smulh   x17, x17, x19
        adds    x16, x16, x20
        adc     x15, x15, x17
        sub     x17, x24, x26
        sub     x19, x5, x3
        mul     x20, x17, x19
        smulh   x17, x17, x19
        adds    x16, x16, x20
        adc     x15, x15, x17
        adds    x16, x16, x11
        adc     x15, x15, x12
        adds    x14, x16, x14
        adc     x13, x15, x13
        and     x15, x14, #0x3ffffffffffffff
        lsr     x14, x14, #58
        orr     x14, x14, x13, lsl #6
        lsr     x13, x13, #58
        ldp     x16, x17, [sp, #64]
        subs    x11, x11, x16
        sbc     x12, x12, x17
        sub     x16, x29, x22
        sub     x17, x10, x8
        mul     x19, x16, x17
        smulh   x16, x16, x17
        adds    x17, x19, x19
        adc     x16, x16, x16
        sub     x19, x23, x28
        sub     x20, x7, x2
        mul     x30, x19, x20
        smulh   x19, x19, x20
        adds    x17, x17, x30
        adc     x16, x16, x19
        sub     x19, x24, x27
        sub     x20, x6, x3
        mul     x30, x19, x20
        smulh   x19, x19, x20
        adds    x17, x17, x30
        adc     x16, x16, x19
        sub     x19, x25, x26
        sub     x20, x5, x4
        mul     x30, x19, x20
        smulh   x19, x19, x20
        adds    x17, x17, x30
        adc     x16, x16, x19
        adds    x17, x17, x11
        adc     x16, x16, x12
        adds    x14, x17, x14
        adc     x13, x16, x13
        and     x16, x14, #0x3ffffffffffffff
        lsr     x14, x14, #58
        orr     x14, x14, x13, lsl #6
        lsr     x13, x13, #58
        stp     x15, x16, [sp, #392]
        ldp     x15, x16, [sp, #80]
        subs    x11, x11, x15
        sbc     x12, x12, x16
        sub     x15, x21, x22
        sub     x16, x10, x9
        mul     x17, x15, x16
        smulh   x15, x15, x16
        adds    x16, x17, x17
        adc     x15, x15, x15
        sub     x17, x23, x29
        sub     x19, x8, x2
        mul     x20, x17, x19
        smulh   x17, x17, x19
        adds    x16, x16, x20
        adc     x15, x15, x17
        sub     x17, x24, x28
        sub     x19, x7, x3
        mul     x20, x17, x19
        smulh   x17, x17, x19
        adds    x16, x16, x20
        adc     x15, x15, x17
        sub     x17, x25, x27
        sub     x19, x6, x4
        mul     x20, x17, x19
        smulh   x17, x17, x19
        adds    x16, x16, x20
        adc     x15, x15, x17
        adds    x16, x16, x11
        adc     x15, x15, x12
        adds    x14, x16, x14
        adc     x13, x15, x13
        and     x15, x14, #0x3ffffffffffffff
        lsr     x14, x14, #58
        orr     x14, x14, x13, lsl #6
        lsr     x13, x13, #58
        ldp     x16, x17, [sp, #96]
        subs    x11, x11, x16
        sbc     x12, x12, x17
        sub     x16, x23, x21
        sub     x17, x9, x2
        mul     x19, x16, x17
        smulh   x16, x16, x17
        sub     x17, x24, x29
        sub     x20, x8, x3
        mul     x30, x17, x20
        smulh   x17, x17, x20
        adds    x19, x19, x30
        adc     x16, x16, x17
        sub     x17, x25, x28
        sub     x20, x7, x4
        mul     x30, x17, x20
        smulh   x17, x17, x20
        adds    x19, x19, x30
        adc     x16, x16, x17
        sub     x17, x26, x27
        sub     x6, x6, x5
        mul     x20, x17, x6
        smulh   x6, x17, x6
        adds    x17, x19, x20
        adc     x6, x16, x6
        adds    x16, x17, x11
        adc     x6, x6, x12
        adds    x14, x16, x14
        adc     x6, x6, x13
        and     x13, x14, #0x3ffffffffffffff
        lsr     x14, x14, #58
        orr     x14, x14, x6, lsl #6
        lsr     x6, x6, #58
        stp     x15, x13, [sp, #408]
        ldp     x13, x15, [sp, #112]
        subs    x11, x11, x13
        sbc     x12, x12, x15
        sub     x13, x23, x22
        sub     x2, x10, x2
        mul     x10, x13, x2
        smulh   x2, x13, x2
        sub     x13, x24, x21
        sub     x3, x9, x3
        mul     x9, x13, x3
        smulh   x3, x13, x3
        adds    x9, x10, x9
        adc     x2, x2, x3
        sub     x3, x25, x29
        sub     x4, x8, x4
        mul     x8, x3, x4
        smulh   x3, x3, x4
        adds    x4, x9, x8
        adc     x2, x2, x3
        sub     x3, x26, x28
        sub     x5, x7, x5
        mul     x7, x3, x5
        smulh   x3, x3, x5
        adds    x4, x4, x7
        adc     x2, x2, x3
        adds    x3, x4, x11
        adc     x2, x2, x12
        adds    x3, x3, x14
        adc     x2, x2, x6
        and     x4, x3, #0x1ffffffffffffff
        lsr     x3, x3, #57
        orr     x3, x3, x2, lsl #7
        lsr     x2, x2, #57
        ldp     x5, x6, [sp, #128]
        adds    x3, x5, x3
        adc     x2, xzr, x2
        and     x5, x3, #0x3ffffffffffffff
        lsr     x3, x3, #58
        orr     x2, x3, x2, lsl #6
        add     x2, x6, x2
        stp     x5, x2, [sp, #360]
        str     x4, [sp, #424]

// z3 = (y1 + z1)^2 - gamma - delta

        ldp     x2, x3, [x1, #72]
        ldp     x4, x5, [x1, #88]
        ldp     x6, x7, [x1, #104]
        ldp     x8, x9, [x1, #120]
        ldr     x10, [x1, #136]
        ldp     x11, x12, [x1, #144]
        ldp     x13, x14, [x1, #160]
        ldp     x15, x16, [x1, #176]
        ldp     x17, x19, [x1, #192]
        ldr     x1, [x1, #208]
        add     x2, x2, x11
        add     x3, x3, x12
        add     x4, x4, x13
        add     x5, x5, x14
        add     x6, x6, x15
        add     x7, x7, x16
        add     x8, x8, x17
        add     x9, x9, x19
        add     x1, x10, x1
        lsl     x10, x3, #1
        lsl     x11, x4, #1
        lsl     x12, x5, #1
        lsl     x13, x6, #1
        lsl     x14, x7, #1
        lsl     x15, x8, #1
        lsl     x16, x9, #1
        lsl     x17, x1, #1
        mul     x19, x2, x2
        umulh   x20, x2, x2
        mul     x21, x10, x17
        umulh   x22, x10, x17
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x11, x16
        umulh   x22, x11, x16
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x12, x15
        umulh   x22, x12, x15
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x13, x14
        umulh   x22, x13, x14
        adds    x19, x19, x21
        adc     x20, x20, x22
        ldr     x21, [sp, #216]
        mov     x22, #0xffffffffffffffc
        sub     x21, x22, x21
        ldr     x22, [sp, #144]
        sub     x21, x21, x22
        adds    x19, x19, x21
        adc     x20, x20, xzr
        and     x21, x19, #0x3ffffffffffffff
        lsr     x19, x19, #58
        orr     x19, x19, x20, lsl #6
        lsr     x20, x20, #58
        mul     x22, x7, x14
        umulh   x7, x7, x14
        mul     x23, x2, x10
        umulh   x10, x2, x10
        adds    x22, x22, x23
        adc     x7, x7, x10
        mul     x10, x11, x17
        umulh   x23, x11, x17
        adds    x10, x22, x10
        adc     x7, x7, x23
        mul     x22, x12, x16
        umulh   x23, x12, x16
        adds    x10, x10, x22
        adc     x7, x7, x23
        mul     x22, x13, x15
        umulh   x23, x13, x15
        adds    x10, x10, x22
        adc     x7, x7, x23
        ldr     x22, [sp, #224]
        mov     x23, #0xffffffffffffffc
        sub     x22, x23, x22
        ldr     x23, [sp, #152]
        sub     x22, x22, x23
        adds    x10, x10, x19
        adc     x7, x7, x20
        adds    x10, x10, x22
        adc     x7, x7, xzr
        and     x19, x10, #0x3ffffffffffffff
        lsr     x10, x10, #58
        orr     x10, x10, x7, lsl #6
        lsr     x7, x7, #58
        mul     x20, x3, x3
        umulh   x22, x3, x3
        mul     x23, x2, x11
        umulh   x24, x2, x11
        adds    x20, x20, x23
        adc     x22, x22, x24
        mul     x23, x12, x17
        umulh   x24, x12, x17
        adds    x20, x20, x23
        adc     x22, x22, x24
        mul     x23, x13, x16
        umulh   x24, x13, x16
        adds    x20, x20, x23
        adc     x22, x22, x24
        mul     x23, x14, x15
        umulh   x24, x14, x15
        adds    x20, x20, x23
        adc     x22, x22, x24
        ldr     x23, [sp, #232]
        mov     x24, #0xffffffffffffffc
        sub     x23, x24, x23
        ldr     x24, [sp, #160]
        sub     x23, x23, x24
        adds    x10, x20, x10
        adc     x7, x22, x7
        adds    x10, x10, x23
        adc     x7, x7, xzr
        and     x20, x10, #0x3ffffffffffffff
        lsr     x10, x10, #58
        orr     x10, x10, x7, lsl #6
        lsr     x7, x7, #58
        mul     x22, x8, x15
        umulh   x8, x8, x15
        mul     x23, x2, x12
        umulh   x24, x2, x12
        adds    x22, x22, x23
        adc     x8, x8, x24
        mul     x23, x3, x11
        umulh   x11, x3, x11
        adds    x22, x22, x23
        adc     x8, x8, x11
        mul     x11, x13, x17
        umulh   x23, x13, x17
        adds    x11, x22, x11
        adc     x8, x8, x23
        mul     x22, x14, x16
        umulh   x23, x14, x16
        adds    x11, x11, x22
        adc     x8, x8, x23
        ldr     x22, [sp, #240]
        mov     x23, #0xffffffffffffffc
        sub     x22, x23, x22
        ldr     x23, [sp, #168]
        sub     x22, x22, x23
        adds    x10, x11, x10
        adc     x7, x8, x7
        adds    x8, x10, x22
        adc     x7, x7, xzr
        and     x10, x8, #0x3ffffffffffffff
        lsr     x8, x8, #58
        orr     x8, x8, x7, lsl #6
        lsr     x7, x7, #58
        stp     x20, x10, [x0, #160]
        mul     x10, x4, x4
        umulh   x11, x4, x4
        mul     x20, x2, x13
        umulh   x22, x2, x13
        adds    x10, x10, x20
        adc     x11, x11, x22
        mul     x20, x3, x12
        umulh   x22, x3, x12
        adds    x10, x10, x20
        adc     x11, x11, x22
        mul     x20, x14, x17
        umulh   x22, x14, x17
        adds    x10, x10, x20
        adc     x11, x11, x22
        mul     x20, x15, x16
        umulh   x22, x15, x16
        adds    x10, x10, x20
        adc     x11, x11, x22
        ldr     x20, [sp, #248]
        mov     x22, #0xffffffffffffffc
        sub     x20, x22, x20
        ldr     x22, [sp, #176]
        sub     x20, x20, x22
        adds    x8, x10, x8
        adc     x7, x11, x7
        adds    x8, x8, x20
        adc     x7, x7, xzr
        and     x10, x8, #0x3ffffffffffffff
        lsr     x8, x8, #58
        orr     x8, x8, x7, lsl #6
        lsr     x7, x7, #58
        mul     x11, x9, x16
        umulh   x9, x9, x16
        mul     x20, x2, x14
        umulh   x22, x2, x14
        adds    x11, x11, x20
        adc     x9, x9, x22
        mul     x20, x3, x13
        umulh   x22, x3, x13
        adds    x11, x11, x20
        adc     x9, x9, x22
        mul     x20, x4, x12
        umulh   x12, x4, x12
        adds    x11, x11, x20
        adc     x9, x9, x12
        mul     x12, x15, x17
        umulh   x20, x15, x17
        adds    x11, x11, x12
        adc     x9, x9, x20
        ldr     x12, [sp, #256]
        mov     x20, #0xffffffffffffffc
        sub     x12, x20, x12
        ldr     x20, [sp, #184]
        sub     x12, x12, x20
        adds    x8, x11, x8
        adc     x7, x9, x7
        adds    x8, x8, x12
        adc     x7, x7, xzr
        and     x9, x8, #0x3ffffffffffffff
        lsr     x8, x8, #58
        orr     x8, x8, x7, lsl #6
        lsr     x7, x7, #58
        stp     x10, x9, [x0, #176]
        mul     x9, x5, x5
        umulh   x10, x5, x5
        mul     x11, x2, x15
        umulh   x12, x2, x15
        adds    x9, x9, x11
        adc     x10, x10, x12
        mul     x11, x3, x14
        umulh   x12, x3, x14
        adds    x9, x9, x11
        adc     x10, x10, x12
        mul     x11, x4, x13
        umulh   x12, x4, x13
        adds    x9, x9, x11
        adc     x10, x10, x12
        mul     x11, x16, x17
        umulh   x12, x16, x17
        adds    x9, x9, x11
        adc     x10, x10, x12
        ldr     x11, [sp, #264]
        mov     x12, #0xffffffffffffffc
        sub     x11, x12, x11
        ldr     x12, [sp, #192]
        sub     x11, x11, x12
        adds    x8, x9, x8
        adc     x7, x10, x7
        adds    x8, x8, x11
        adc     x7, x7, xzr
        and     x9, x8, #0x3ffffffffffffff
        lsr     x8, x8, #58
        orr     x8, x8, x7, lsl #6
        lsr     x7, x7, #58
        mul     x10, x1, x17
        umulh   x1, x1, x17
        mul     x11, x2, x16
        umulh   x12, x2, x16
        adds    x10, x10, x11
        adc     x1, x1, x12
        mul     x11, x3, x15
        umulh   x12, x3, x15
        adds    x10, x10, x11
        adc     x1, x1, x12
        mul     x11, x4, x14
        umulh   x12, x4, x14
        adds    x10, x10, x11
        adc     x1, x1, x12
        mul     x11, x5, x13
        umulh   x12, x5, x13
        adds    x10, x10, x11
        adc     x1, x1, x12
        ldr     x11, [sp, #272]
        mov     x12, #0xffffffffffffffc
        sub     x11, x12, x11
        ldr     x12, [sp, #200]
        sub     x11, x11, x12
        adds    x8, x10, x8
        adc     x1, x1, x7
        adds    x7, x8, x11
        adc     x1, x1, xzr
        and     x8, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        orr     x7, x7, x1, lsl #6
        lsr     x1, x1, #58
        stp     x9, x8, [x0, #192]
        mul     x8, x6, x6
        umulh   x6, x6, x6
        mul     x9, x2, x17
        umulh   x2, x2, x17
        adds    x8, x8, x9
        adc     x2, x6, x2
        mul     x6, x3, x16
        umulh   x3, x3, x16
        adds    x6, x8, x6
        adc     x2, x2, x3
        mul     x3, x4, x15
        umulh   x4, x4, x15
        adds    x3, x6, x3
        adc     x2, x2, x4
        mul     x4, x5, x14
        umulh   x5, x5, x14
        adds    x3, x3, x4
        adc     x2, x2, x5
        ldr     x4, [sp, #280]
        mov     x5, #0x7fffffffffffffc
        sub     x4, x5, x4
        ldr     x5, [sp, #208]
        sub     x4, x4, x5
        adds    x3, x3, x7
        adc     x1, x2, x1
        adds    x2, x3, x4
        adc     x1, x1, xzr
        and     x3, x2, #0x1ffffffffffffff
        lsr     x2, x2, #57
        orr     x2, x2, x1, lsl #7
        lsr     x1, x1, #57
        adds    x2, x21, x2
        adc     x1, xzr, x1
        and     x4, x2, #0x3ffffffffffffff
        lsr     x2, x2, #58
        orr     x1, x2, x1, lsl #6
        add     x1, x19, x1
        stp     x4, x1, [x0, #144]
        str     x3, [x0, #208]

// x3 = alpha^2 - 8 * beta

        ldp     x1, x2, [sp, #360]
        ldp     x3, x4, [sp, #376]
        ldp     x5, x6, [sp, #392]
        ldp     x7, x8, [sp, #408]
        ldr     x9, [sp, #424]
        lsl     x10, x2, #1
        lsl     x11, x3, #1
        lsl     x12, x4, #1
        lsl     x13, x5, #1
        lsl     x14, x6, #1
        lsl     x15, x7, #1
        lsl     x16, x8, #1
        lsl     x17, x9, #1
        mul     x19, x1, x1
        umulh   x20, x1, x1
        mul     x21, x10, x17
        umulh   x22, x10, x17
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x11, x16
        umulh   x22, x11, x16
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x12, x15
        umulh   x22, x12, x15
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x13, x14
        umulh   x22, x13, x14
        adds    x19, x19, x21
        adc     x20, x20, x22
        and     x21, x19, #0x3ffffffffffffff
        lsr     x19, x19, #58
        orr     x19, x19, x20, lsl #6
        mul     x20, x6, x14
        umulh   x6, x6, x14
        mul     x22, x1, x10
        umulh   x10, x1, x10
        adds    x20, x20, x22
        adc     x6, x6, x10
        mul     x10, x11, x17
        umulh   x22, x11, x17
        adds    x10, x20, x10
        adc     x6, x6, x22
        mul     x20, x12, x16
        umulh   x22, x12, x16
        adds    x10, x10, x20
        adc     x6, x6, x22
        mul     x20, x13, x15
        umulh   x22, x13, x15
        adds    x10, x10, x20
        adc     x6, x6, x22
        ldr     x20, [sp, #296]
        mov     x22, #0x3ffffffffffffff0
        sub     x20, x22, x20, lsl #3
        add     x19, x19, x20
        adds    x10, x10, x19
        adc     x6, x6, xzr
        and     x19, x10, #0x3ffffffffffffff
        lsr     x10, x10, #58
        orr     x6, x10, x6, lsl #6
        mul     x10, x2, x2
        umulh   x20, x2, x2
        mul     x22, x1, x11
        umulh   x23, x1, x11
        adds    x10, x10, x22
        adc     x20, x20, x23
        mul     x22, x12, x17
        umulh   x23, x12, x17
        adds    x10, x10, x22
        adc     x20, x20, x23
        mul     x22, x13, x16
        umulh   x23, x13, x16
        adds    x10, x10, x22
        adc     x20, x20, x23
        mul     x22, x14, x15
        umulh   x23, x14, x15
        adds    x10, x10, x22
        adc     x20, x20, x23
        ldr     x22, [sp, #304]
        mov     x23, #0x3ffffffffffffff0
        sub     x22, x23, x22, lsl #3
        add     x6, x6, x22
        adds    x6, x10, x6
        adc     x10, x20, xzr
        and     x20, x6, #0x3ffffffffffffff
        lsr     x6, x6, #58
        orr     x6, x6, x10, lsl #6
        mul     x10, x7, x15
        umulh   x7, x7, x15
        mul     x22, x1, x12
        umulh   x23, x1, x12
        adds    x10, x10, x22
        adc     x7, x7, x23
        mul     x22, x2, x11
        umulh   x11, x2, x11
        adds    x10, x10, x22
        adc     x7, x7, x11
        mul     x11, x13, x17
        umulh   x22, x13, x17
        adds    x10, x10, x11
        adc     x7, x7, x22
        mul     x11, x14, x16
        umulh   x22, x14, x16
        adds    x10, x10, x11
        adc     x7, x7, x22
        ldr     x11, [sp, #312]
        mov     x22, #0x3ffffffffffffff0
        sub     x11, x22, x11, lsl #3
        add     x6, x6, x11
        adds    x6, x10, x6
        adc     x7, x7, xzr
        and     x10, x6, #0x3ffffffffffffff
        lsr     x6, x6, #58
        orr     x6, x6, x7, lsl #6
        stp     x20, x10, [x0, #16]
        mul     x7, x3, x3
        umulh   x10, x3, x3
        mul     x11, x1, x13
        umulh   x20, x1, x13
        adds    x7, x7, x11
        adc     x10, x10, x20
        mul     x11, x2, x12
        umulh   x20, x2, x12
        adds    x7, x7, x11
        adc     x10, x10, x20
        mul     x11, x14, x17
        umulh   x20, x14, x17
        adds    x7, x7, x11
        adc     x10, x10, x20
        mul     x11, x15, x16
        umulh   x20, x15, x16
        adds    x7, x7, x11
        adc     x10, x10, x20
        ldr     x11, [sp, #320]
        mov     x20, #0x3ffffffffffffff0
        sub     x11, x20, x11, lsl #3
        add     x6, x6, x11
        adds    x6, x7, x6
        adc     x7, x10, xzr
        and     x10, x6, #0x3ffffffffffffff
        lsr     x6, x6, #58
        orr     x6, x6, x7, lsl #6
        mul     x7, x8, x16
        umulh   x8, x8, x16
        mul     x11, x1, x14
        umulh   x20, x1, x14
        adds    x7, x7, x11
        adc     x8, x8, x20
        mul     x11, x2, x13
        umulh   x20, x2, x13
        adds    x7, x7, x11
        adc     x8, x8, x20
        mul     x11, x3, x12
        umulh   x12, x3, x12
        adds    x7, x7, x11
        adc     x8, x8, x12
        mul     x11, x15, x17
        umulh   x12, x15, x17
        adds    x7, x7, x11
        adc     x8, x8, x12
        ldr     x11, [sp, #328]
        mov     x12, #0x3ffffffffffffff0
        sub     x11, x12, x11, lsl #3
        add     x6, x6, x11
        adds    x6, x7, x6
        adc     x7, x8, xzr
        and     x8, x6, #0x3ffffffffffffff
        lsr     x6, x6, #58
        orr     x6, x6, x7, lsl #6
        stp     x10, x8, [x0, #32]
        mul     x7, x4, x4
        umulh   x8, x4, x4
        mul     x10, x1, x15
        umulh   x11, x1, x15
        adds    x7, x7, x10
        adc     x8, x8, x11
        mul     x10, x2, x14
        umulh   x11, x2, x14
        adds    x7, x7, x10
        adc     x8, x8, x11
        mul     x10, x3, x13
        umulh   x11, x3, x13
        adds    x7, x7, x10
        adc     x8, x8, x11
        mul     x10, x16, x17
        umulh   x11, x16, x17
        adds    x7, x7, x10
        adc     x8, x8, x11
        ldr     x10, [sp, #336]
        mov     x11, #0x3ffffffffffffff0
        sub     x10, x11, x10, lsl #3
        add     x6, x6, x10
        adds    x6, x7, x6
        adc     x7, x8, xzr
        and     x8, x6, #0x3ffffffffffffff
        lsr     x6, x6, #58
        orr     x6, x6, x7, lsl #6
        mul     x7, x9, x17
        umulh   x9, x9, x17
        mul     x10, x1, x16
        umulh   x11, x1, x16
        adds    x7, x7, x10
        adc     x9, x9, x11
        mul     x10, x2, x15
        umulh   x11, x2, x15
        adds    x7, x7, x10
        adc     x9, x9, x11
        mul     x10, x3, x14
        umulh   x11, x3, x14
        adds    x7, x7, x10
        adc     x9, x9, x11
        mul     x10, x4, x13
        umulh   x11, x4, x13
        adds    x7, x7, x10
        adc     x9, x9, x11
        ldr     x10, [sp, #344]
        mov     x11, #0x3ffffffffffffff0
        sub     x10, x11, x10, lsl #3
        add     x6, x6, x10
        adds    x6, x7, x6
        adc     x7, x9, xzr
        and     x9, x6, #0x3ffffffffffffff
        lsr     x6, x6, #58
        orr     x6, x6, x7, lsl #6
        stp     x8, x9, [x0, #48]
        mul     x7, x5, x5
        umulh   x5, x5, x5
        mul     x8, x1, x17
        umulh   x1, x1, x17
        adds    x7, x7, x8
        adc     x1, x5, x1
        mul     x5, x2, x16
        umulh   x2, x2, x16
        adds    x5, x7, x5
        adc     x1, x1, x2
        mul     x2, x3, x15
        umulh   x3, x3, x15
        adds    x2, x5, x2
        adc     x1, x1, x3
        mul     x3, x4, x14
        umulh   x4, x4, x14
        adds    x2, x2, x3
        adc     x1, x1, x4
        ldr     x3, [sp, #352]
        mov     x4, #0x1ffffffffffffff0
        sub     x3, x4, x3, lsl #3
        add     x3, x6, x3
        adds    x2, x2, x3
        adc     x1, x1, xzr
        and     x3, x2, #0x1ffffffffffffff
        lsr     x2, x2, #57
        orr     x1, x2, x1, lsl #7
        add     x1, x21, x1
        ldr     x2, [sp, #288]
        mov     x4, #0x3ffffffffffffff0
        sub     x2, x4, x2, lsl #3
        add     x1, x1, x2
        and     x2, x1, #0x3ffffffffffffff
        lsr     x1, x1, #58
        add     x1, x19, x1
        stp     x2, x1, [x0]
        str     x3, [x0, #64]

// y4 = gamma^2

        ldp     x1, x2, [sp, #216]
        ldp     x3, x4, [sp, #232]
        ldp     x5, x6, [sp, #248]
        ldp     x7, x8, [sp, #264]
        ldr     x9, [sp, #280]
        lsl     x10, x2, #1
        lsl     x11, x3, #1
        lsl     x12, x4, #1
        lsl     x13, x5, #1
        lsl     x14, x6, #1
        lsl     x15, x7, #1
        lsl     x16, x8, #1
        lsl     x17, x9, #1
        mul     x19, x1, x1
        umulh   x20, x1, x1
        mul     x21, x10, x17
        umulh   x22, x10, x17
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x11, x16
        umulh   x22, x11, x16
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x12, x15
        umulh   x22, x12, x15
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x13, x14
        umulh   x22, x13, x14
        adds    x19, x19, x21
        adc     x20, x20, x22
        and     x21, x19, #0x3ffffffffffffff
        lsr     x19, x19, #58
        orr     x19, x19, x20, lsl #6
        mul     x20, x6, x14
        umulh   x6, x6, x14
        mul     x22, x1, x10
        umulh   x10, x1, x10
        adds    x20, x20, x22
        adc     x6, x6, x10
        mul     x10, x11, x17
        umulh   x22, x11, x17
        adds    x10, x20, x10
        adc     x6, x6, x22
        mul     x20, x12, x16
        umulh   x22, x12, x16
        adds    x10, x10, x20
        adc     x6, x6, x22
        mul     x20, x13, x15
        umulh   x22, x13, x15
        adds    x10, x10, x20
        adc     x6, x6, x22
        adds    x10, x10, x19
        adc     x6, x6, xzr
        and     x19, x10, #0x3ffffffffffffff
        lsr     x10, x10, #58
        orr     x6, x10, x6, lsl #6
        mul     x10, x2, x2
        umulh   x20, x2, x2
        mul     x22, x1, x11
        umulh   x23, x1, x11
        adds    x10, x10, x22
        adc     x20, x20, x23
        mul     x22, x12, x17
        umulh   x23, x12, x17
        adds    x10, x10, x22
        adc     x20, x20, x23
        mul     x22, x13, x16
        umulh   x23, x13, x16
        adds    x10, x10, x22
        adc     x20, x20, x23
        mul     x22, x14, x15
        umulh   x23, x14, x15
        adds    x10, x10, x22
        adc     x20, x20, x23
        adds    x6, x10, x6
        adc     x10, x20, xzr
        and     x20, x6, #0x3ffffffffffffff
        lsr     x6, x6, #58
        orr     x6, x6, x10, lsl #6
        mul     x10, x7, x15
        umulh   x7, x7, x15
        mul     x22, x1, x12
        umulh   x23, x1, x12
        adds    x10, x10, x22
        adc     x7, x7, x23
        mul     x22, x2, x11
        umulh   x11, x2, x11
        adds    x10, x10, x22
        adc     x7, x7, x11
        mul     x11, x13, x17
        umulh   x22, x13, x17
        adds    x10, x10, x11
        adc     x7, x7, x22
        mul     x11, x14, x16
        umulh   x22, x14, x16
        adds    x10, x10, x11
        adc     x7, x7, x22
        adds    x6, x10, x6
        adc     x7, x7, xzr
        and     x10, x6, #0x3ffffffffffffff
        lsr     x6, x6, #58
        orr     x6, x6, x7, lsl #6
        stp     x20, x10, [sp, #160]
        mul     x7, x3, x3
        umulh   x10, x3, x3
        mul     x11, x1, x13
        umulh   x20, x1, x13
        adds    x7, x7, x11
        adc     x10, x10, x20
        mul     x11, x2, x12
        umulh   x20, x2, x12
        adds    x7, x7, x11
        adc     x10, x10, x20
        mul     x11, x14, x17
        umulh   x20, x14, x17
        adds    x7, x7, x11
        adc     x10, x10, x20
        mul     x11, x15, x16
        umulh   x20, x15, x16
        adds    x7, x7, x11
        adc     x10, x10, x20
        adds    x6, x7, x6
        adc     x7, x10, xzr
        and     x10, x6, #0x3ffffffffffffff
        lsr     x6, x6, #58
        orr     x6, x6, x7, lsl #6
        mul     x7, x8, x16
        umulh   x8, x8, x16
        mul     x11, x1, x14
        umulh   x20, x1, x14
        adds    x7, x7, x11
        adc     x8, x8, x20
        mul     x11, x2, x13
        umulh   x20, x2, x13
        adds    x7, x7, x11
        adc     x8, x8, x20
        mul     x11, x3, x12
        umulh   x12, x3, x12
        adds    x7, x7, x11
        adc     x8, x8, x12
        mul     x11, x15, x17
        umulh   x12, x15, x17
        adds    x7, x7, x11
        adc     x8, x8, x12
        adds    x6, x7, x6
        adc     x7, x8, xzr
        and     x8, x6, #0x3ffffffffffffff
        lsr     x6, x6, #58
        orr     x6, x6, x7, lsl #6
        stp     x10, x8, [sp, #176]
        mul     x7, x4, x4
        umulh   x8, x4, x4
        mul     x10, x1, x15
        umulh   x11, x1, x15
        adds    x7, x7, x10
        adc     x8, x8, x11
        mul     x10, x2, x14
        umulh   x11, x2, x14
        adds    x7, x7, x10
        adc     x8, x8, x11
        mul     x10, x3, x13
        umulh   x11, x3, x13
        adds    x7, x7, x10
        adc     x8, x8, x11
        mul     x10, x16, x17
        umulh   x11, x16, x17
        adds    x7, x7, x10
        adc     x8, x8, x11
        adds    x6, x7, x6
        adc     x7, x8, xzr
        and     x8, x6, #0x3ffffffffffffff
        lsr     x6, x6, #58
        orr     x6, x6, x7, lsl #6
        mul     x7, x9, x17
        umulh   x9, x9, x17
        mul     x10, x1, x16
        umulh   x11, x1, x16
        adds    x7, x7, x10
        adc     x9, x9, x11
        mul     x10, x2, x15
        umulh   x11, x2, x15
        adds    x7, x7, x10
        adc     x9, x9, x11
        mul     x10, x3, x14
        umulh   x11, x3, x14
        adds    x7, x7, x10
        adc     x9, x9, x11
        mul     x10, x4, x13
        umulh   x11, x4, x13
        adds    x7, x7, x10
        adc     x9, x9, x11
        adds    x6, x7, x6
        adc     x7, x9, xzr
        and     x9, x6, #0x3ffffffffffffff
        lsr     x6, x6, #58
        orr     x6, x6, x7, lsl #6
        stp     x8, x9, [sp, #192]
        mul     x7, x5, x5
        umulh   x5, x5, x5
        mul     x8, x1, x17
        umulh   x1, x1, x17
        adds    x7, x7, x8
        adc     x1, x5, x1
        mul     x5, x2, x16
        umulh   x2, x2, x16
        adds    x5, x7, x5
        adc     x1, x1, x2
        mul     x2, x3, x15
        umulh   x3, x3, x15
        adds    x2, x5, x2
        adc     x1, x1, x3
        mul     x3, x4, x14
        umulh   x4, x4, x14
        adds    x2, x2, x3
        adc     x1, x1, x4
        adds    x2, x2, x6
        adc     x1, x1, xzr
        and     x3, x2, #0x1ffffffffffffff
        lsr     x2, x2, #57
        orr     x1, x2, x1, lsl #7
        add     x1, x21, x1
        and     x2, x1, #0x3ffffffffffffff
        lsr     x1, x1, #58
        add     x1, x19, x1
        stp     x2, x1, [sp, #144]
        str     x3, [sp, #208]

// y3 = alpha * (4 * beta - x3) - 8 * y4

        ldp     x1, x2, [sp, #288]
        ldp     x3, x4, [sp, #304]
        ldp     x5, x6, [sp, #320]
        ldp     x7, x8, [sp, #336]
        ldr     x9, [sp, #352]
        ldp     x10, x11, [x0]
        ldp     x12, x13, [x0, #16]
        ldp     x14, x15, [x0, #32]
        ldp     x16, x17, [x0, #48]
        ldr     x19, [x0, #64]
        mov     x20, #0x7fffffffffffffe
        mov     x21, #0x3fffffffffffffe
        add     x1, x20, x1, lsl #2
        sub     x1, x1, x10
        add     x2, x20, x2, lsl #2
        sub     x2, x2, x11
        add     x3, x20, x3, lsl #2
        sub     x3, x3, x12
        add     x4, x20, x4, lsl #2
        sub     x4, x4, x13
        add     x5, x20, x5, lsl #2
        sub     x5, x5, x14
        add     x6, x20, x6, lsl #2
        sub     x6, x6, x15
        add     x7, x20, x7, lsl #2
        sub     x7, x7, x16
        add     x8, x20, x8, lsl #2
        sub     x8, x8, x17
        add     x9, x21, x9, lsl #2
        sub     x9, x9, x19
        ldp     x10, x11, [sp, #360]
        ldp     x12, x13, [sp, #376]
        ldp     x14, x15, [sp, #392]
        ldp     x16, x17, [sp, #408]
        ldr     x19, [sp, #424]
        mul     x20, x11, x2
        umulh   x21, x11, x2
        stp     x20, x21, [sp, #0]
        mul     x22, x12, x3
        umulh   x23, x12, x3
        stp     x22, x23, [sp, #16]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x13, x4
        umulh   x23, x13, x4
        stp     x22, x23, [sp, #32]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x14, x5
        umulh   x23, x14, x5
        stp     x22, x23, [sp, #48]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x15, x6
        umulh   x23, x15, x6
        stp     x22, x23, [sp, #64]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x16, x7
        umulh   x23, x16, x7
        stp     x22, x23, [sp, #80]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x17, x8
        umulh   x23, x17, x8
        stp     x22, x23, [sp, #96]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x19, x9
        umulh   x23, x19, x9
        stp     x22, x23, [sp, #112]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x10, x1
        umulh   x23, x10, x1
        adds    x22, x20, x22
        adc     x23, x21, x23
        adds    x20, x22, x20
        adc     x21, x23, x21
        sub     x22, x11, x19
        sub     x23, x9, x2
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x12, x17
        sub     x25, x8, x3
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x13, x16
        sub     x25, x7, x4
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x14, x15
        sub     x25, x6, x5
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        adds    x23, x23, x20
        adc     x22, x22, x21
        ldr     x24, [sp, #144]
        mov     x25, #0x3ffffffffffffff0
        sub     x24, x25, x24, lsl #3
        adds    x23, x23, x24
        adc     x22, x22, xzr
        and     x24, x23, #0x3ffffffffffffff
        lsr     x23, x23, #58
        orr     x23, x23, x22, lsl #6
        lsr     x22, x22, #58
        ldp     x25, x26, [sp, #0]
        subs    x20, x20, x25
        sbc     x21, x21, x26
        sub     x25, x12, x19
        sub     x26, x9, x3
        mul     x27, x25, x26
        smulh   x25, x25, x26
        sub     x26, x13, x17
        sub     x28, x8, x4
        mul     x29, x26, x28
        smulh   x26, x26, x28
        adds    x27, x27, x29
        adc     x25, x25, x26
        sub     x26, x14, x16
        sub     x28, x7, x5
        mul     x29, x26, x28
        smulh   x26, x26, x28
        adds    x27, x27, x29
        adc     x25, x25, x26
        adds    x26, x27, x27
        adc     x25, x25, x25
        sub     x27, x10, x11
        sub     x28, x2, x1
        mul     x29, x27, x28
        smulh   x27, x27, x28
        adds    x26, x26, x29
        adc     x25, x25, x27
        adds    x26, x26, x20
        adc     x25, x25, x21
        ldr     x27, [sp, #152]
        mov     x28, #0x3ffffffffffffff0
        sub     x27, x28, x27, lsl #3
        adds    x23, x26, x23
        adc     x22, x25, x22
        adds    x23, x23, x27
        adc     x22, x22, xzr
        and     x25, x23, #0x3ffffffffffffff
        lsr     x23, x23, #58
        orr     x23, x23, x22, lsl #6
        lsr     x22, x22, #58
        stp     x24, x25, [sp, #128]
        ldp     x24, x25, [sp, #16]
        subs    x20, x20, x24
        sbc     x21, x21, x25
        sub     x24, x13, x19
        sub     x25, x9, x4
        mul     x26, x24, x25
        smulh   x24, x24, x25
        sub     x25, x14, x17
        sub     x27, x8, x5
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x24, x24, x25
        sub     x25, x15, x16
        sub     x27, x7, x6
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x24, x24, x25
        adds    x25, x26, x26
        adc     x24, x24, x24
        sub     x26, x10, x12
        sub     x27, x3, x1
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x24, x24, x26
        adds    x25, x25, x20
        adc     x24, x24, x21
        ldr     x26, [sp, #160]
        mov     x27, #0x3ffffffffffffff0
        sub     x26, x27, x26, lsl #3
        adds    x23, x25, x23
        adc     x22, x24, x22
        adds    x23, x23, x26
        adc     x22, x22, xzr
        and     x24, x23, #0x3ffffffffffffff
        lsr     x23, x23, #58
        orr     x23, x23, x22, lsl #6
        lsr     x22, x22, #58
        ldp     x25, x26, [sp, #32]
        subs    x20, x20, x25
        sbc     x21, x21, x26
        sub     x25, x14, x19
        sub     x26, x9, x5
        mul     x27, x25, x26
        smulh   x25, x25, x26
        sub     x26, x15, x17
        sub     x28, x8, x6
        mul     x29, x26, x28
        smulh   x26, x26, x28
        adds    x27, x27, x29
        adc     x25, x25, x26
        adds    x26, x27, x27
        adc     x25, x25, x25
        sub     x27, x10, x13
        sub     x28, x4, x1
        mul     x29, x27, x28
        smulh   x27, x27, x28
        adds    x26, x26, x29
        adc     x25, x25, x27
        sub     x27, x11, x12
        sub     x28, x3, x2
        mul     x29, x27, x28
        smulh   x27, x27, x28
        adds    x26, x26, x29
        adc     x25, x25, x27
        adds    x26, x26, x20
        adc     x25, x25, x21
        ldr     x27, [sp, #168]
        mov     x28, #0x3ffffffffffffff0
        sub     x27, x28, x27, lsl #3
        adds    x23, x26, x23
        adc     x22, x25, x22
        adds    x23, x23, x27
        adc     x22, x22, xzr
        and     x25, x23, #0x3ffffffffffffff
        lsr     x23, x23, #58
        orr     x23, x23, x22, lsl #6
        lsr     x22, x22, #58
        stp     x24, x25, [x0, #88]
        ldp     x24, x25, [sp, #48]
        subs    x20, x20, x24
        sbc     x21, x21, x25
        sub     x24, x15, x19
        sub     x25, x9, x6
        mul     x26, x24, x25
        smulh   x24, x24, x25
        sub     x25, x16, x17
        sub     x27, x8, x7
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x24, x24, x25
        adds    x25, x26, x26
        adc     x24, x24, x24
        sub     x26, x10, x14
        sub     x27, x5, x1
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x24, x24, x26
        sub     x26, x11, x13
        sub     x27, x4, x2
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x24, x24, x26
        adds    x25, x25, x20
        adc     x24, x24, x21
        ldr     x26, [sp, #176]
        mov     x27, #0x3ffffffffffffff0
        sub     x26, x27, x26, lsl #3
        adds    x23, x25, x23
        adc     x22, x24, x22
        adds    x23, x23, x26
        adc     x22, x22, xzr
        and     x24, x23, #0x3ffffffffffffff
        lsr     x23, x23, #58
        orr     x23, x23, x22, lsl #6
        lsr     x22, x22, #58
        ldp     x25, x26, [sp, #64]
        subs    x20, x20, x25
        sbc     x21, x21, x26
        sub     x25, x16, x19
        sub     x26, x9, x7
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x26, x27, x27
        adc     x25, x25, x25
        sub     x27, x10, x15
        sub     x28, x6, x1
        mul     x29, x27, x28
        smulh   x27, x27, x28
        adds    x26, x26, x29
        adc     x25, x25, x27
        sub     x27, x11, x14
        sub     x28, x5, x2
        mul     x29, x27, x28
        smulh   x27, x27, x28
        adds    x26, x26, x29
        adc     x25, x25, x27
        sub     x27, x12, x13
        sub     x28, x4, x3
        mul     x29, x27, x28
        smulh   x27, x27, x28
        adds    x26, x26, x29
        adc     x25, x25, x27
        adds    x26, x26, x20
        adc     x25, x25, x21
        ldr     x27, [sp, #184]
        mov     x28, #0x3ffffffffffffff0
        sub     x27, x28, x27, lsl #3
        adds    x23, x26, x23
        adc     x22, x25, x22
        adds    x23, x23, x27
        adc     x22, x22, xzr
        and     x25, x23, #0x3ffffffffffffff
        lsr     x23, x23, #58
        orr     x23, x23, x22, lsl #6
        lsr     x22, x22, #58
        stp     x24, x25, [x0, #104]
        ldp     x24, x25, [sp, #80]
        subs    x20, x20, x24
        sbc     x21, x21, x25
        sub     x24, x17, x19
        sub     x25, x9, x8
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x25, x26, x26
        adc     x24, x24, x24
        sub     x26, x10, x16
        sub     x27, x7, x1
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x24, x24, x26
        sub     x26, x11, x15
        sub     x27, x6, x2
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x24, x24, x26
        sub     x26, x12, x14
        sub     x27, x5, x3
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x24, x24, x26
        adds    x25, x25, x20
        adc     x24, x24, x21
        ldr     x26, [sp, #192]
        mov     x27, #0x3ffffffffffffff0
        sub     x26, x27, x26, lsl #3
        adds    x23, x25, x23
        adc     x22, x24, x22
        adds    x23, x23, x26
        adc     x22, x22, xzr
        and     x24, x23, #0x3ffffffffffffff
        lsr     x23, x23, #58
        orr     x23, x23, x22, lsl #6
        lsr     x22, x22, #58
        ldp     x25, x26, [sp, #96]
        subs    x20, x20, x25
        sbc     x21, x21, x26
        sub     x25, x10, x17
        sub     x26, x8, x1
        mul     x27, x25, x26
        smulh   x25, x25, x26
        sub     x26, x11, x16
        sub     x28, x7, x2
        mul     x29, x26, x28
        smulh   x26, x26, x28
        adds    x27, x27, x29
        adc     x25, x25, x26
        sub     x26, x12, x15
        sub     x28, x6, x3
        mul     x29, x26, x28
        smulh   x26, x26, x28
        adds    x27, x27, x29
        adc     x25, x25, x26
        sub     x14, x13, x14
        sub     x5, x5, x4
        mul     x26, x14, x5
        smulh   x5, x14, x5
        adds    x14, x27, x26
        adc     x5, x25, x5
        adds    x14, x14, x20
        adc     x5, x5, x21
        ldr     x25, [sp, #200]
        mov     x26, #0x3ffffffffffffff0
        sub     x25, x26, x25, lsl #3
        adds    x14, x14, x23
        adc     x5, x5, x22
        adds    x14, x14, x25
        adc     x5, x5, xzr
        and     x22, x14, #0x3ffffffffffffff
        lsr     x14, x14, #58
        orr     x14, x14, x5, lsl #6
        lsr     x5, x5, #58
        stp     x24, x22, [x0, #120]
        ldp     x22, x23, [sp, #112]
        subs    x20, x20, x22
        sbc     x21, x21, x23
        sub     x10, x10, x19
        sub     x1, x9, x1
        mul     x9, x10, x1
        smulh   x1, x10, x1
        sub     x10, x11, x17
        sub     x2, x8, x2
        mul     x8, x10, x2
        smulh   x2, x10, x2
        adds    x8, x9, x8
        adc     x1, x1, x2
        sub     x2, x12, x16
        sub     x3, x7, x3
        mul     x7, x2, x3
        smulh   x2, x2, x3
        adds    x3, x8, x7
        adc     x1, x1, x2
        sub     x2, x13, x15
        sub     x4, x6, x4
        mul     x6, x2, x4
        smulh   x2, x2, x4
        adds    x3, x3, x6
        adc     x1, x1, x2
        adds    x2, x3, x20
        adc     x1, x1, x21
        ldr     x3, [sp, #208]
        mov     x4, #0x1ffffffffffffff0
        sub     x3, x4, x3, lsl #3
        adds    x2, x2, x14
        adc     x1, x1, x5
        adds    x2, x2, x3
        adc     x1, x1, xzr
        and     x3, x2, #0x1ffffffffffffff
        lsr     x2, x2, #57
        orr     x2, x2, x1, lsl #7
        lsr     x1, x1, #57
        ldp     x4, x5, [sp, #128]
        adds    x2, x4, x2
        adc     x1, xzr, x1
        and     x4, x2, #0x3ffffffffffffff
        lsr     x2, x2, #58
        orr     x1, x2, x1, lsl #6
        add     x1, x5, x1
        stp     x4, x1, [x0, #72]
        str     x3, [x0, #136]

// Restore stack and registers

        CFI_INC_SP(432)
        CFI_STACKLOAD2(x29,x30,80)
        CFI_STACKLOAD2(x27,x28,64)
        CFI_STACKLOAD2(x25,x26,48)
        CFI_STACKLOAD2(x23,x24,32)
        CFI_STACKLOAD2(x21,x22,16)
        CFI_POP2N(x19,x20,96)

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_jdouble)

// Point addition p3 := p1 + p2 with p1, p2 and p3 in radix 2^58 Jacobian
// form, with the z = 0 cases handled as in p521_jadd_alt. The results are
// multiplexed on the stack and copied out at the end, so p3 may overlap
// p1 or p2 arbitrarily. Used only to build the table. Standard ARM ABI:
// X0 = p3, X1 = p1, X2 = p2.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_jadd)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_jadd:
        CFI_START

// Save registers and make room on the stack for temporaries

        CFI_PUSH2N(x19,x20,80)
        CFI_STACKSAVE2X(x21,x22,16,24)
        CFI_STACKSAVE2X(x23,x24,32,40)
        CFI_STACKSAVE2X(x25,x26,48,56)
        CFI_STACKSAVE2X(x27,x28,64,72)
        CFI_DEC_SP(688)

// Save the pointer arguments on the stack

        str     x0, [sp, #144]
        str     x1, [sp, #152]
        str     x2, [sp, #160]

// z1sq = z1^2

        ldr     x0, [sp, #152]
        ldp     x1, x2, [x0, #144]
        ldp     x3, x4, [x0, #160]
        ldp     x5, x6, [x0, #176]
        ldp     x7, x8, [x0, #192]
        ldr     x0, [x0, #208]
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

        ldr     x0, [sp, #160]
        ldp     x1, x2, [x0, #144]
        ldp     x3, x4, [x0, #160]
        ldp     x5, x6, [x0, #176]
        ldp     x7, x8, [x0, #192]
        ldr     x0, [x0, #208]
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

        ldr     x0, [sp, #160]
        ldp     x1, x2, [x0, #144]
        ldp     x3, x4, [x0, #160]
        ldp     x5, x6, [x0, #176]
        ldp     x7, x8, [x0, #192]
        ldr     x0, [x0, #208]
        ldr     x9, [sp, #152]
        ldp     x10, x11, [x9, #72]
        ldp     x12, x13, [x9, #88]
        ldp     x14, x15, [x9, #104]
        ldp     x16, x17, [x9, #120]
        ldr     x9, [x9, #136]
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
        stp     x23, x24, [sp, #408]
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
        stp     x23, x24, [sp, #424]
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
        stp     x23, x21, [sp, #440]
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
        stp     x1, x0, [sp, #392]
        str     x2, [sp, #456]

// y2a = z1 * y2

        ldr     x0, [sp, #152]
        ldp     x1, x2, [x0, #144]
        ldp     x3, x4, [x0, #160]
        ldp     x5, x6, [x0, #176]
        ldp     x7, x8, [x0, #192]
        ldr     x0, [x0, #208]
        ldr     x9, [sp, #160]
        ldp     x10, x11, [x9, #72]
        ldp     x12, x13, [x9, #88]
        ldp     x14, x15, [x9, #104]
        ldp     x16, x17, [x9, #120]
        ldr     x9, [x9, #136]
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
        add     x22, sp, #464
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
        add     x22, sp, #464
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
        add     x14, sp, #464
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
        add     x22, sp, #536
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
        add     x22, sp, #536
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
        add     x14, sp, #536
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
        add     x22, sp, #608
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
        add     x22, sp, #608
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
        add     x14, sp, #608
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
        ldr     x2, [sp, #152]
        ldp     x3, x11, [x2, #144]
        ldp     x12, x13, [x2, #160]
        ldp     x14, x15, [x2, #176]
        ldp     x16, x17, [x2, #192]
        ldr     x2, [x2, #208]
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
        ldr     x9, [sp, #160]
        ldp     x10, x11, [x9, #144]
        ldp     x12, x13, [x9, #160]
        ldp     x14, x15, [x9, #176]
        ldp     x16, x17, [x9, #192]
        ldr     x9, [x9, #208]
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

// Test whether z1 = 0 and whether z2 = 0 (mod p_521) and multiplex x3, y3
// and z3 with p1 and p2 into the stack: the result is p1 if z2 = 0 and
// z1 != 0, p2 if z1 = 0 and z2 != 0, else the computed sum

        ldr     x0, [sp, #152]
        ldp     x1, x2, [x0, #144]
        ldp     x3, x4, [x0, #160]
        ldp     x5, x6, [x0, #176]
        ldp     x7, x8, [x0, #192]
        ldr     x0, [x0, #208]
        orr     x9, x1, x2
        orr     x10, x3, x4
        orr     x11, x5, x6
        orr     x12, x7, x8
        orr     x9, x9, x10
        orr     x10, x11, x12
        orr     x9, x9, x10
        orr     x9, x9, x0
        and     x1, x1, x2
        and     x2, x3, x4
        and     x3, x5, x6
        and     x4, x7, x8
        and     x1, x1, x2
        and     x2, x3, x4
        and     x1, x1, x2
        eor     x1, x1, #0x3ffffffffffffff
        eor     x0, x0, #0x1ffffffffffffff
        orr     x0, x1, x0
        cmp     x9, #0
        ccmp    x0, #0, #4, ne
        cset    x0, ne
        ldr     x1, [sp, #160]
        ldp     x2, x3, [x1, #144]
        ldp     x4, x5, [x1, #160]
        ldp     x6, x7, [x1, #176]
        ldp     x8, x9, [x1, #192]
        ldr     x1, [x1, #208]
        orr     x10, x2, x3
        orr     x11, x4, x5
        orr     x12, x6, x7
        orr     x13, x8, x9
        orr     x10, x10, x11
        orr     x11, x12, x13
        orr     x10, x10, x11
        orr     x10, x10, x1
        and     x2, x2, x3
        and     x3, x4, x5
        and     x4, x6, x7
        and     x5, x8, x9
        and     x2, x2, x3
        and     x3, x4, x5
        and     x2, x2, x3
        eor     x2, x2, #0x3ffffffffffffff
        eor     x1, x1, #0x1ffffffffffffff
        orr     x1, x2, x1
        cmp     x10, #0
        ccmp    x1, #0, #4, ne
        cset    x1, ne
        cmp     x1, x0
        ldp     x0, x1, [sp, #320]
        ldp     x2, x3, [sp, #336]
        ldp     x4, x5, [sp, #352]
        ldp     x6, x7, [sp, #368]
        ldr     x8, [sp, #384]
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

        CFI_INC_SP(688)
        CFI_STACKLOAD2(x27,x28,64)
        CFI_STACKLOAD2(x25,x26,48)
        CFI_STACKLOAD2(x23,x24,32)
        CFI_STACKLOAD2(x21,x22,16)
        CFI_POP2N(x19,x20,80)

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_jadd)

// Mixed point addition p3 := p1 + p2 with p1 and p3 in radix 2^58
// Jacobian form and p2 = (x2,y2) affine, saturated and reduced mod p_521,
// where p2 = (0,0) stands for the point at infinity and gives exactly p1.
// Otherwise if z1 = 0 (mod p_521) the result is (x2,y2,1), as in
// p521_jmixadd_alt. p3 may overlap p1 or p2 arbitrarily. Standard ARM
// ABI: X0 = p3, X1 = p1, X2 = p2.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_jmixadd)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_jmixadd:
        CFI_START

// Save registers and make room on the stack for temporaries

        CFI_PUSH2N(x19,x20,80)
        CFI_STACKSAVE2X(x21,x22,16,24)
        CFI_STACKSAVE2X(x23,x24,32,40)
        CFI_STACKSAVE2X(x25,x26,48,56)
        CFI_STACKSAVE2X(x27,x28,64,72)
        CFI_DEC_SP(752)

// Save the pointer arguments on the stack

        str     x0, [sp, #144]
        str     x1, [sp, #152]
        str     x2, [sp, #160]

// Convert x2 and y2 to radix 2^58, keeping them on the stack

        ldr     x0, [sp, #160]
        ldp     x1, x2, [x0]
        ldp     x3, x4, [x0, #16]
        ldp     x5, x6, [x0, #32]
        ldp     x7, x8, [x0, #48]
        ldr     x0, [x0, #64]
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
        add     x8, sp, #608
        stp     x9, x1, [x8]
        stp     x2, x3, [x8, #16]
        stp     x4, x5, [x8, #32]
        stp     x6, x7, [x8, #48]
        str     x0, [x8, #64]
        ldr     x0, [sp, #160]
        ldp     x1, x2, [x0, #72]
        ldp     x3, x4, [x0, #88]
        ldp     x5, x6, [x0, #104]
        ldp     x7, x8, [x0, #120]
        ldr     x0, [x0, #136]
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

// z1sq = z1^2

        ldr     x0, [sp, #152]
        ldp     x1, x2, [x0, #144]
        ldp     x3, x4, [x0, #160]
        ldp     x5, x6, [x0, #176]
        ldp     x7, x8, [x0, #192]
        ldr     x0, [x0, #208]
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

// y2a = z1 * y2

        ldr     x0, [sp, #152]
        ldp     x1, x2, [x0, #144]
        ldp     x3, x4, [x0, #160]
        ldp     x5, x6, [x0, #176]
        ldp     x7, x8, [x0, #192]
        ldr     x0, [x0, #208]
        add     x9, sp, #680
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
        stp     x23, x24, [sp, #408]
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
        stp     x23, x24, [sp, #424]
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
        stp     x23, x21, [sp, #440]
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
        stp     x1, x0, [sp, #392]
        str     x2, [sp, #456]

// u2 = z1sq * x2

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

// s2 = z1sq * y2a

        ldp     x0, x1, [sp, #320]
        ldp     x2, x3, [sp, #336]
        ldp     x4, x5, [sp, #352]
        ldp     x6, x7, [sp, #368]
        ldr     x8, [sp, #384]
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

// zz = h^2 where h = u2 - x1

        mov     x0, #0x7fffffffffffffe
        mov     x1, #0x3fffffffffffffe
        add     x2, sp, #464
        ldr     x3, [sp, #152]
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

// zzx1 = zz * x1

        ldp     x0, x1, [sp, #320]
        ldp     x2, x3, [sp, #336]
        ldp     x4, x5, [sp, #352]
        ldp     x6, x7, [sp, #368]
        ldr     x8, [sp, #384]
        ldr     x9, [sp, #152]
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

// x3 = r^2 - zzx1 - zzx2 where r = s2 - y1

        mov     x0, #0x7fffffffffffffe
        mov     x1, #0x3fffffffffffffe
        ldr     x2, [sp, #152]
        ldp     x3, x4, [sp, #392]
        ldp     x5, x6, [x2, #72]
        add     x3, x3, x0
        sub     x3, x3, x5
        add     x4, x4, x0
        sub     x4, x4, x6
        ldp     x5, x6, [sp, #408]
        ldp     x7, x8, [x2, #88]
        add     x5, x5, x0
        sub     x5, x5, x7
        add     x6, x6, x0
        sub     x6, x6, x8
        ldp     x7, x8, [sp, #424]
        ldp     x9, x10, [x2, #104]
        add     x7, x7, x0
        sub     x7, x7, x9
        add     x8, x8, x0
        sub     x8, x8, x10
        ldp     x9, x10, [sp, #440]
        ldp     x11, x12, [x2, #120]
        add     x9, x9, x0
        sub     x9, x9, x11
        add     x0, x10, x0
        sub     x0, x0, x12
        ldr     x10, [sp, #456]
        ldr     x2, [x2, #136]
        add     x1, x10, x1
        sub     x1, x1, x2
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

// t1 = (zzx2 - zzx1) * y1 = h^3 * y1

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
        ldr     x9, [sp, #152]
        ldp     x10, x11, [x9, #72]
        ldp     x12, x13, [x9, #88]
        ldp     x14, x15, [x9, #104]
        ldp     x16, x17, [x9, #120]
        ldr     x9, [x9, #136]
        mul     x19, x3, x11
        umulh   x20, x3, x11
        stp     x19, x20, [sp, #0]
        mul     x21, x4, x12
        umulh   x22, x4, x12
        stp     x21, x22, [sp, #16]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x5, x13
        umulh   x22, x5, x13
        stp     x21, x22, [sp, #32]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x6, x14
        umulh   x22, x6, x14
        stp     x21, x22, [sp, #48]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x7, x15
        umulh   x22, x7, x15
        stp     x21, x22, [sp, #64]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x8, x16
        umulh   x22, x8, x16
        stp     x21, x22, [sp, #80]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x0, x17
        umulh   x22, x0, x17
        stp     x21, x22, [sp, #96]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x1, x9
        umulh   x22, x1, x9
        stp     x21, x22, [sp, #112]
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x2, x10
        umulh   x22, x2, x10
        adds    x21, x19, x21
        adc     x22, x20, x22
        adds    x19, x21, x19
        adc     x20, x22, x20
        sub     x21, x3, x1
        sub     x22, x9, x11
        mul     x23, x21, x22
        smulh   x21, x21, x22
        sub     x22, x4, x0
        sub     x24, x17, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x5, x8
        sub     x24, x16, x13
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x23, x23, x25
        adc     x21, x21, x22
        sub     x22, x6, x7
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
        sub     x22, x4, x1
        sub     x24, x9, x12
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x5, x0
        sub     x26, x17, x13
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x6, x8
        sub     x26, x16, x14
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x2, x3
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
        sub     x22, x5, x1
        sub     x23, x9, x13
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x6, x0
        sub     x25, x17, x14
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x7, x8
        sub     x25, x16, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x2, x4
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
        sub     x22, x6, x1
        sub     x24, x9, x14
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x7, x0
        sub     x26, x17, x15
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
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
        sub     x23, x9, x15
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x8, x0
        sub     x25, x17, x16
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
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
        sub     x24, x9, x16
        mul     x25, x22, x24
        smulh   x22, x22, x24
        adds    x24, x25, x25
        adc     x22, x22, x22
        sub     x25, x2, x7
        sub     x26, x15, x10
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x3, x6
        sub     x26, x14, x11
        mul     x27, x25, x26
        smulh   x25, x25, x26
        adds    x24, x24, x27
        adc     x22, x22, x25
        sub     x25, x4, x5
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
        sub     x22, x0, x1
        sub     x23, x9, x17
        mul     x24, x22, x23
        smulh   x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        sub     x24, x2, x8
        sub     x25, x16, x10
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x3, x7
        sub     x25, x15, x11
        mul     x26, x24, x25
        smulh   x24, x24, x25
        adds    x23, x23, x26
        adc     x22, x22, x24
        sub     x24, x4, x6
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
        sub     x22, x2, x0
        sub     x24, x17, x10
        mul     x25, x22, x24
        smulh   x22, x22, x24
        sub     x24, x3, x8
        sub     x26, x16, x11
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x24, x4, x7
        sub     x26, x15, x12
        mul     x27, x24, x26
        smulh   x24, x24, x26
        adds    x25, x25, x27
        adc     x22, x22, x24
        sub     x6, x5, x6
        sub     x14, x14, x13
        mul     x24, x6, x14
        smulh   x6, x6, x14
        adds    x14, x25, x24
        adc     x6, x22, x6
        adds    x14, x14, x19
        adc     x6, x6, x20
        adds    x14, x14, x21
        adc     x6, x6, xzr
        and     x21, x14, #0x3ffffffffffffff
        lsr     x14, x14, #58
        orr     x6, x14, x6, lsl #6
        stp     x23, x21, [sp, #296]
        ldp     x14, x21, [sp, #112]
        subs    x14, x19, x14
        sbc     x19, x20, x21
        sub     x1, x2, x1
        sub     x2, x9, x10
        mul     x9, x1, x2
        smulh   x1, x1, x2
        sub     x0, x3, x0
        sub     x2, x17, x11
        mul     x3, x0, x2
        smulh   x0, x0, x2
        adds    x2, x9, x3
        adc     x0, x1, x0
        sub     x1, x4, x8
        sub     x3, x16, x12
        mul     x4, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x4
        adc     x0, x0, x1
        sub     x1, x5, x7
        sub     x3, x15, x13
        mul     x4, x1, x3
        smulh   x1, x1, x3
        adds    x2, x2, x4
        adc     x0, x0, x1
        adds    x1, x2, x14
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

// z3 = h * z1

        mov     x0, #0x7fffffffffffffe
        mov     x1, #0x3fffffffffffffe
        add     x2, sp, #464
        ldr     x3, [sp, #152]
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
        ldr     x2, [sp, #152]
        ldp     x3, x11, [x2, #144]
        ldp     x12, x13, [x2, #160]
        ldp     x14, x15, [x2, #176]
        ldp     x16, x17, [x2, #192]
        ldr     x2, [x2, #208]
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

// y3 = r * (zzx1 - x3) - t1

        mov     x0, #0x7fffffffffffffe
        mov     x1, #0x3fffffffffffffe
        ldr     x2, [sp, #152]
        ldp     x3, x4, [sp, #392]
        ldp     x5, x6, [x2, #72]
        add     x3, x3, x0
        sub     x3, x3, x5
        add     x4, x4, x0
        sub     x4, x4, x6
        ldp     x5, x6, [sp, #408]
        ldp     x7, x8, [x2, #88]
        add     x5, x5, x0
        sub     x5, x5, x7
        add     x6, x6, x0
        sub     x6, x6, x8
        ldp     x7, x8, [sp, #424]
        ldp     x9, x10, [x2, #104]
        add     x7, x7, x0
        sub     x7, x7, x9
        add     x8, x8, x0
        sub     x8, x8, x10
        ldp     x9, x10, [sp, #440]
        ldp     x11, x12, [x2, #120]
        add     x9, x9, x0
        sub     x9, x9, x11
        add     x0, x10, x0
        sub     x0, x0, x12
        ldr     x10, [sp, #456]
        ldr     x2, [x2, #136]
        add     x1, x10, x1
        sub     x1, x1, x2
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
        add     x25, sp, #464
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
        add     x25, sp, #464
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
        add     x22, sp, #464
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
        add     x1, sp, #464
        stp     x3, x0, [x1]
        str     x2, [x1, #64]

// Test whether z1 = 0 (mod p_521) and whether p2 = (0,0) and multiplex
// x3, y3 and z3 into the stack: the result is p1 if p2 = (0,0), else
// (x2,y2,1) if z1 = 0, else the computed sum

        ldr     x0, [sp, #152]
        ldp     x1, x2, [x0, #144]
        ldp     x3, x4, [x0, #160]
        ldp     x5, x6, [x0, #176]
        ldp     x7, x8, [x0, #192]
        ldr     x0, [x0, #208]
        orr     x9, x1, x2
        orr     x10, x3, x4
        orr     x11, x5, x6
        orr     x12, x7, x8
        orr     x9, x9, x10
        orr     x10, x11, x12
        orr     x9, x9, x10
        orr     x9, x9, x0
        and     x1, x1, x2
        and     x2, x3, x4
        and     x3, x5, x6
        and     x4, x7, x8
        and     x1, x1, x2
        and     x2, x3, x4
        and     x1, x1, x2
        eor     x1, x1, #0x3ffffffffffffff
        eor     x0, x0, #0x1ffffffffffffff
        orr     x0, x1, x0
        cmp     x9, #0
        ccmp    x0, #0, #4, ne
        cset    x0, ne
        ldr     x1, [sp, #160]
        ldp     x2, x3, [x1]
        orr     x2, x2, x3
        ldp     x3, x4, [x1, #16]
        orr     x3, x3, x4
        ldp     x4, x5, [x1, #32]
        orr     x4, x4, x5
        ldp     x5, x6, [x1, #48]
        orr     x5, x5, x6
        ldr     x1, [x1, #64]
        ldr     x6, [sp, #160]
        ldp     x7, x8, [x6, #72]
        orr     x7, x7, x8
        ldp     x8, x9, [x6, #88]
        orr     x8, x8, x9
        ldp     x9, x10, [x6, #104]
        orr     x9, x9, x10
        ldp     x10, x11, [x6, #120]
        orr     x10, x10, x11
        ldr     x6, [x6, #136]
        orr     x2, x2, x3
        orr     x3, x4, x5
        orr     x1, x1, x7
        orr     x4, x8, x9
        orr     x5, x10, x6
        orr     x2, x2, x3
        orr     x1, x1, x4
        orr     x1, x2, x1
        orr     x1, x1, x5
        cmp     x1, #0
        cset    x1, ne
        eor     x2, x1, #1
        orr     x0, x0, x2
        cmp     x1, x0
        ldp     x0, x1, [sp, #320]
        ldp     x2, x3, [sp, #336]
        ldp     x4, x5, [sp, #352]
        ldp     x6, x7, [sp, #368]
        ldr     x8, [sp, #384]
        ldr     x9, [sp, #152]
        add     x10, sp, #608
        ldp     x11, x12, [x10]
        ldp     x13, x14, [x9]
        csel    x0, x13, x0, lo
        csel    x0, x11, x0, hi
        csel    x1, x14, x1, lo
        csel    x1, x12, x1, hi
        stp     x0, x1, [sp, #320]
        ldp     x0, x1, [x10, #16]
        ldp     x11, x12, [x9, #16]
        csel    x2, x11, x2, lo
        csel    x0, x0, x2, hi
        csel    x2, x12, x3, lo
        csel    x1, x1, x2, hi
        stp     x0, x1, [sp, #336]
        ldp     x0, x1, [x10, #32]
        ldp     x2, x3, [x9, #32]
        csel    x2, x2, x4, lo
        csel    x0, x0, x2, hi
        csel    x2, x3, x5, lo
        csel    x1, x1, x2, hi
        stp     x0, x1, [sp, #352]
        ldp     x0, x1, [x10, #48]
        ldp     x2, x3, [x9, #48]
        csel    x2, x2, x6, lo
        csel    x0, x0, x2, hi
        csel    x2, x3, x7, lo
        csel    x1, x1, x2, hi
        stp     x0, x1, [sp, #368]
        ldr     x0, [x10, #64]
        ldr     x1, [x9, #64]
        csel    x1, x1, x8, lo
        csel    x0, x0, x1, hi
        str     x0, [sp, #384]
        add     x0, sp, #464
        ldp     x1, x2, [x0]
        ldp     x3, x4, [x0, #16]
        ldp     x5, x6, [x0, #32]
        ldp     x7, x8, [x0, #48]
        ldr     x0, [x0, #64]
        add     x9, sp, #464
        ldr     x10, [sp, #152]
        add     x11, sp, #680
        ldp     x12, x13, [x11]
        ldp     x14, x15, [x10, #72]
        csel    x1, x14, x1, lo
        csel    x1, x12, x1, hi
        csel    x2, x15, x2, lo
        csel    x2, x13, x2, hi
        stp     x1, x2, [x9]
        ldp     x1, x2, [x11, #16]
        ldp     x12, x13, [x10, #88]
        csel    x3, x12, x3, lo
        csel    x1, x1, x3, hi
        csel    x3, x13, x4, lo
        csel    x2, x2, x3, hi
        stp     x1, x2, [x9, #16]
        ldp     x1, x2, [x11, #32]
        ldp     x3, x4, [x10, #104]
        csel    x3, x3, x5, lo
        csel    x1, x1, x3, hi
        csel    x3, x4, x6, lo
        csel    x2, x2, x3, hi
        stp     x1, x2, [x9, #32]
        ldp     x1, x2, [x11, #48]
        ldp     x3, x4, [x10, #120]
        csel    x3, x3, x7, lo
        csel    x1, x1, x3, hi
        csel    x3, x4, x8, lo
        csel    x2, x2, x3, hi
        stp     x1, x2, [x9, #48]
        ldr     x1, [x11, #64]
        ldr     x2, [x10, #136]
        csel    x0, x2, x0, lo
        csel    x0, x1, x0, hi
        str     x0, [x9, #64]
        add     x0, sp, #536
        ldp     x1, x2, [x0]
        ldp     x3, x4, [x0, #16]
        ldp     x5, x6, [x0, #32]
        ldp     x7, x8, [x0, #48]
        ldr     x0, [x0, #64]
        add     x9, sp, #536
        ldr     x10, [sp, #152]
        mov     x11, #1
        ldp     x12, x13, [x10, #144]
        csel    x1, x12, x1, lo
        csel    x1, x11, x1, hi
        csel    x2, x13, x2, lo
        csel    x2, xzr, x2, hi
        stp     x1, x2, [x9]
        ldp     x1, x2, [x10, #160]
        csel    x1, x1, x3, lo
        csel    x1, xzr, x1, hi
        csel    x2, x2, x4, lo
        csel    x2, xzr, x2, hi
        stp     x1, x2, [x9, #16]
        ldp     x1, x2, [x10, #176]
        csel    x1, x1, x5, lo
        csel    x1, xzr, x1, hi
        csel    x2, x2, x6, lo
        csel    x2, xzr, x2, hi
        stp     x1, x2, [x9, #32]
        ldp     x1, x2, [x10, #192]
        csel    x1, x1, x7, lo
        csel    x1, xzr, x1, hi
        csel    x2, x2, x8, lo
        csel    x2, xzr, x2, hi
        stp     x1, x2, [x9, #48]
        ldr     x1, [x10, #208]
        csel    x0, x1, x0, lo
        csel    x0, xzr, x0, hi
        str     x0, [x9, #64]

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
        add     x1, sp, #464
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
        add     x1, sp, #536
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

        CFI_INC_SP(752)
        CFI_STACKLOAD2(x27,x28,64)
        CFI_STACKLOAD2(x25,x26,48)
        CFI_STACKLOAD2(x23,x24,32)
        CFI_STACKLOAD2(x21,x22,16)
        CFI_POP2N(x19,x20,80)

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_jmixadd)

// Convert a point (27 words) from saturated form, each coordinate < 2^521,
// to radix 2^58. Standard ARM ABI: X0 = output, X1 = input.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_fromsat)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_fromsat:
        CFI_START
        ldp     x2, x3, [x1]
        ldp     x4, x5, [x1, #16]
        ldp     x6, x7, [x1, #32]
        ldp     x8, x9, [x1, #48]
        ldr     x10, [x1, #64]
        and     x11, x2, #0x3ffffffffffffff
        lsr     x2, x2, #58
        orr     x2, x2, x3, lsl #6
        and     x2, x2, #0x3ffffffffffffff
        lsr     x3, x3, #52
        orr     x3, x3, x4, lsl #12
        and     x3, x3, #0x3ffffffffffffff
        lsr     x4, x4, #46
        orr     x4, x4, x5, lsl #18
        and     x4, x4, #0x3ffffffffffffff
        lsr     x5, x5, #40
        orr     x5, x5, x6, lsl #24
        and     x5, x5, #0x3ffffffffffffff
        lsr     x6, x6, #34
        orr     x6, x6, x7, lsl #30
        and     x6, x6, #0x3ffffffffffffff
        lsr     x7, x7, #28
        orr     x7, x7, x8, lsl #36
        and     x7, x7, #0x3ffffffffffffff
        lsr     x8, x8, #22
        orr     x8, x8, x9, lsl #42
        and     x8, x8, #0x3ffffffffffffff
        lsr     x9, x9, #16
        orr     x9, x9, x10, lsl #48
        stp     x11, x2, [x0]
        stp     x3, x4, [x0, #16]
        stp     x5, x6, [x0, #32]
        stp     x7, x8, [x0, #48]
        str     x9, [x0, #64]
        ldp     x2, x3, [x1, #72]
        ldp     x4, x5, [x1, #88]
        ldp     x6, x7, [x1, #104]
        ldp     x8, x9, [x1, #120]
        ldr     x10, [x1, #136]
        and     x11, x2, #0x3ffffffffffffff
        lsr     x2, x2, #58
        orr     x2, x2, x3, lsl #6
        and     x2, x2, #0x3ffffffffffffff
        lsr     x3, x3, #52
        orr     x3, x3, x4, lsl #12
        and     x3, x3, #0x3ffffffffffffff
        lsr     x4, x4, #46
        orr     x4, x4, x5, lsl #18
        and     x4, x4, #0x3ffffffffffffff
        lsr     x5, x5, #40
        orr     x5, x5, x6, lsl #24
        and     x5, x5, #0x3ffffffffffffff
        lsr     x6, x6, #34
        orr     x6, x6, x7, lsl #30
        and     x6, x6, #0x3ffffffffffffff
        lsr     x7, x7, #28
        orr     x7, x7, x8, lsl #36
        and     x7, x7, #0x3ffffffffffffff
        lsr     x8, x8, #22
        orr     x8, x8, x9, lsl #42
        and     x8, x8, #0x3ffffffffffffff
        lsr     x9, x9, #16
        orr     x9, x9, x10, lsl #48
        stp     x11, x2, [x0, #72]
        stp     x3, x4, [x0, #88]
        stp     x5, x6, [x0, #104]
        stp     x7, x8, [x0, #120]
        str     x9, [x0, #136]
        ldp     x2, x3, [x1, #144]
        ldp     x4, x5, [x1, #160]
        ldp     x6, x7, [x1, #176]
        ldp     x8, x9, [x1, #192]
        ldr     x1, [x1, #208]
        and     x10, x2, #0x3ffffffffffffff
        lsr     x2, x2, #58
        orr     x2, x2, x3, lsl #6
        and     x2, x2, #0x3ffffffffffffff
        lsr     x3, x3, #52
        orr     x3, x3, x4, lsl #12
        and     x3, x3, #0x3ffffffffffffff
        lsr     x4, x4, #46
        orr     x4, x4, x5, lsl #18
        and     x4, x4, #0x3ffffffffffffff
        lsr     x5, x5, #40
        orr     x5, x5, x6, lsl #24
        and     x5, x5, #0x3ffffffffffffff
        lsr     x6, x6, #34
        orr     x6, x6, x7, lsl #30
        and     x6, x6, #0x3ffffffffffffff
        lsr     x7, x7, #28
        orr     x7, x7, x8, lsl #36
        and     x7, x7, #0x3ffffffffffffff
        lsr     x8, x8, #22
        orr     x8, x8, x9, lsl #42
        and     x8, x8, #0x3ffffffffffffff
        lsr     x9, x9, #16
        orr     x1, x9, x1, lsl #48
        stp     x10, x2, [x0, #144]
        stp     x3, x4, [x0, #160]
        stp     x5, x6, [x0, #176]
        stp     x7, x8, [x0, #192]
        str     x1, [x0, #208]

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_fromsat)

// Convert a point (27 words) from radix 2^58 to saturated form, each
// coordinate fully reduced mod p_521. Standard ARM ABI: X0 = output,
// X1 = input.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_tosat)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_tosat:
        CFI_START

        CFI_PUSH2(x19,x20)

        ldp     x2, x3, [x1]
        ldp     x4, x5, [x1, #16]
        ldp     x6, x7, [x1, #32]
        ldp     x8, x9, [x1, #48]
        ldr     x10, [x1, #64]
        add     x2, x2, #1
        lsl     x11, x4, #52
        lsr     x4, x4, #12
        lsl     x12, x6, #40
        lsr     x6, x6, #24
        lsl     x13, x8, #28
        lsr     x8, x8, #36
        lsl     x14, x10, #16
        lsr     x15, x3, #6
        lsl     x16, x5, #46
        lsr     x5, x5, #18
        lsl     x17, x7, #34
        lsr     x7, x7, #30
        lsl     x19, x9, #22
        lsr     x9, x9, #42
        lsr     x10, x10, #48
        orr     x10, x10, #0xfffffffffffffe00
        adds    x2, x2, x3, lsl #58
        adcs    x3, x11, x15
        adcs    x4, x4, x16
        adcs    x5, x12, x5
        adcs    x6, x6, x17
        adcs    x7, x13, x7
        adcs    x8, x8, x19
        adcs    x9, x14, x9
        adcs    x10, x10, xzr
        sbcs    x2, x2, xzr
        sbcs    x3, x3, xzr
        sbcs    x4, x4, xzr
        sbcs    x5, x5, xzr
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbcs    x8, x8, xzr
        sbcs    x9, x9, xzr
        sbc     x10, x10, xzr
        and     x10, x10, #0x1ff
        stp     x2, x3, [x0]
        stp     x4, x5, [x0, #16]
        stp     x6, x7, [x0, #32]
        stp     x8, x9, [x0, #48]
        str     x10, [x0, #64]
        ldp     x2, x3, [x1, #72]
        ldp     x4, x5, [x1, #88]
        ldp     x6, x7, [x1, #104]
        ldp     x8, x9, [x1, #120]
        ldr     x10, [x1, #136]
        add     x2, x2, #1
        lsl     x11, x4, #52
        lsr     x4, x4, #12
        lsl     x12, x6, #40
        lsr     x6, x6, #24
        lsl     x13, x8, #28
        lsr     x8, x8, #36
        lsl     x14, x10, #16
        lsr     x15, x3, #6
        lsl     x16, x5, #46
        lsr     x5, x5, #18
        lsl     x17, x7, #34
        lsr     x7, x7, #30
        lsl     x19, x9, #22
        lsr     x9, x9, #42
        lsr     x10, x10, #48
        orr     x10, x10, #0xfffffffffffffe00
        adds    x2, x2, x3, lsl #58
        adcs    x3, x11, x15
        adcs    x4, x4, x16
        adcs    x5, x12, x5
        adcs    x6, x6, x17
        adcs    x7, x13, x7
        adcs    x8, x8, x19
        adcs    x9, x14, x9
        adcs    x10, x10, xzr
        sbcs    x2, x2, xzr
        sbcs    x3, x3, xzr
        sbcs    x4, x4, xzr
        sbcs    x5, x5, xzr
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbcs    x8, x8, xzr
        sbcs    x9, x9, xzr
        sbc     x10, x10, xzr
        and     x10, x10, #0x1ff
        stp     x2, x3, [x0, #72]
        stp     x4, x5, [x0, #88]
        stp     x6, x7, [x0, #104]
        stp     x8, x9, [x0, #120]
        str     x10, [x0, #136]
        ldp     x2, x3, [x1, #144]
        ldp     x4, x5, [x1, #160]
        ldp     x6, x7, [x1, #176]
        ldp     x8, x9, [x1, #192]
        ldr     x1, [x1, #208]
        add     x2, x2, #1
        lsl     x10, x4, #52
        lsr     x4, x4, #12
        lsl     x11, x6, #40
        lsr     x6, x6, #24
        lsl     x12, x8, #28
        lsr     x8, x8, #36
        lsl     x13, x1, #16
        lsr     x14, x3, #6
        lsl     x15, x5, #46
        lsr     x5, x5, #18
        lsl     x16, x7, #34
        lsr     x7, x7, #30
        lsl     x17, x9, #22
        lsr     x9, x9, #42
        lsr     x1, x1, #48
        orr     x1, x1, #0xfffffffffffffe00
        adds    x2, x2, x3, lsl #58
        adcs    x3, x10, x14
        adcs    x4, x4, x15
        adcs    x5, x11, x5
        adcs    x6, x6, x16
        adcs    x7, x12, x7
        adcs    x8, x8, x17
        adcs    x9, x13, x9
        adcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbcs    x3, x3, xzr
        sbcs    x4, x4, xzr
        sbcs    x5, x5, xzr
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbcs    x8, x8, xzr
        sbcs    x9, x9, xzr
        sbc     x1, x1, xzr
        and     x1, x1, #0x1ff
        stp     x2, x3, [x0, #144]
        stp     x4, x5, [x0, #160]
        stp     x6, x7, [x0, #176]
        stp     x8, x9, [x0, #192]
        str     x1, [x0, #208]

// Restore stack and registers

        CFI_POP2(x19,x20)

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_tosat)

// Field multiplication z := x * y (mod p_521) in radix 2^58, the result
// not necessarily reduced but with the same limb bounds as the point
// coordinates. Standard ARM ABI: X0 = z, X1 = x, X2 = y.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul:
        CFI_START

        CFI_PUSH2N(x19,x20,80)
        CFI_STACKSAVE2X(x21,x22,16,24)
        CFI_STACKSAVE2X(x23,x24,32,40)
        CFI_STACKSAVE2X(x25,x26,48,56)
        CFI_STACKSAVE2X(x27,x28,64,72)
        CFI_DEC_SP(144)

        ldp     x3, x4, [x1]
        ldp     x5, x6, [x1, #16]
        ldp     x7, x8, [x1, #32]
        ldp     x9, x10, [x1, #48]
        ldr     x1, [x1, #64]
        ldp     x11, x12, [x2]
        ldp     x13, x14, [x2, #16]
        ldp     x15, x16, [x2, #32]
        ldp     x17, x19, [x2, #48]
        ldr     x2, [x2, #64]
        mul     x20, x4, x12
        umulh   x21, x4, x12
        stp     x20, x21, [sp, #0]
        mul     x22, x5, x13
        umulh   x23, x5, x13
        stp     x22, x23, [sp, #16]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x6, x14
        umulh   x23, x6, x14
        stp     x22, x23, [sp, #32]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x7, x15
        umulh   x23, x7, x15
        stp     x22, x23, [sp, #48]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x8, x16
        umulh   x23, x8, x16
        stp     x22, x23, [sp, #64]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x9, x17
        umulh   x23, x9, x17
        stp     x22, x23, [sp, #80]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x10, x19
        umulh   x23, x10, x19
        stp     x22, x23, [sp, #96]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x1, x2
        umulh   x23, x1, x2
        stp     x22, x23, [sp, #112]
        adds    x20, x20, x22
        adc     x21, x21, x23
        mul     x22, x3, x11
        umulh   x23, x3, x11
        adds    x22, x20, x22
        adc     x23, x21, x23
        adds    x20, x22, x20
        adc     x21, x23, x21
        sub     x22, x4, x1
        sub     x23, x2, x12
        mul     x24, x22, x23
        smulh   x22, x22, x23
        sub     x23, x5, x10
        sub     x25, x19, x13
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x6, x9
        sub     x25, x17, x14
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        sub     x23, x7, x8
        sub     x25, x16, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x24, x24, x26
        adc     x22, x22, x23
        adds    x23, x24, x24
        adc     x22, x22, x22
        adds    x23, x23, x20
        adc     x22, x22, x21
        and     x24, x23, #0x3ffffffffffffff
        lsr     x23, x23, #58
        orr     x22, x23, x22, lsl #6
        ldp     x23, x25, [sp, #0]
        subs    x20, x20, x23
        sbc     x21, x21, x25
        sub     x23, x5, x1
        sub     x25, x2, x13
        mul     x26, x23, x25
        smulh   x23, x23, x25
        sub     x25, x6, x10
        sub     x27, x19, x14
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x23, x23, x25
        sub     x25, x7, x9
        sub     x27, x17, x15
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x23, x23, x25
        adds    x25, x26, x26
        adc     x23, x23, x23
        sub     x26, x3, x4
        sub     x27, x12, x11
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        adds    x25, x25, x20
        adc     x23, x23, x21
        adds    x22, x25, x22
        adc     x23, x23, xzr
        and     x25, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        stp     x24, x25, [sp, #128]
        ldp     x23, x24, [sp, #16]
        subs    x20, x20, x23
        sbc     x21, x21, x24
        sub     x23, x6, x1
        sub     x24, x2, x14
        mul     x25, x23, x24
        smulh   x23, x23, x24
        sub     x24, x7, x10
        sub     x26, x19, x15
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
        adds    x24, x24, x20
        adc     x23, x23, x21
        adds    x22, x24, x22
        adc     x23, x23, xzr
        and     x24, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        ldp     x23, x25, [sp, #32]
        subs    x20, x20, x23
        sbc     x21, x21, x25
        sub     x23, x7, x1
        sub     x25, x2, x15
        mul     x26, x23, x25
        smulh   x23, x23, x25
        sub     x25, x8, x10
        sub     x27, x19, x16
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x23, x23, x25
        adds    x25, x26, x26
        adc     x23, x23, x23
        sub     x26, x3, x6
        sub     x27, x14, x11
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        sub     x26, x4, x5
        sub     x27, x13, x12
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        adds    x25, x25, x20
        adc     x23, x23, x21
        adds    x22, x25, x22
        adc     x23, x23, xzr
        and     x25, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        stp     x24, x25, [x0, #16]
        ldp     x23, x24, [sp, #48]
        subs    x20, x20, x23
        sbc     x21, x21, x24
        sub     x23, x8, x1
        sub     x24, x2, x16
        mul     x25, x23, x24
        smulh   x23, x23, x24
        sub     x24, x9, x10
        sub     x26, x19, x17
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
        adds    x24, x24, x20
        adc     x23, x23, x21
        adds    x22, x24, x22
        adc     x23, x23, xzr
        and     x24, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        ldp     x23, x25, [sp, #64]
        subs    x20, x20, x23
        sbc     x21, x21, x25
        sub     x23, x9, x1
        sub     x25, x2, x17
        mul     x26, x23, x25
        smulh   x23, x23, x25
        adds    x25, x26, x26
        adc     x23, x23, x23
        sub     x26, x3, x8
        sub     x27, x16, x11
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        sub     x26, x4, x7
        sub     x27, x15, x12
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        sub     x26, x5, x6
        sub     x27, x14, x13
        mul     x28, x26, x27
        smulh   x26, x26, x27
        adds    x25, x25, x28
        adc     x23, x23, x26
        adds    x25, x25, x20
        adc     x23, x23, x21
        adds    x22, x25, x22
        adc     x23, x23, xzr
        and     x25, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        stp     x24, x25, [x0, #32]
        ldp     x23, x24, [sp, #80]
        subs    x20, x20, x23
        sbc     x21, x21, x24
        sub     x23, x10, x1
        sub     x24, x2, x19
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
        adds    x24, x24, x20
        adc     x23, x23, x21
        adds    x22, x24, x22
        adc     x23, x23, xzr
        and     x24, x22, #0x3ffffffffffffff
        lsr     x22, x22, #58
        orr     x22, x22, x23, lsl #6
        ldp     x23, x25, [sp, #96]
        subs    x20, x20, x23
        sbc     x21, x21, x25
        sub     x23, x3, x10
        sub     x25, x19, x11
        mul     x26, x23, x25
        smulh   x23, x23, x25
        sub     x25, x4, x9
        sub     x27, x17, x12
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x23, x23, x25
        sub     x25, x5, x8
        sub     x27, x16, x13
        mul     x28, x25, x27
        smulh   x25, x25, x27
        adds    x26, x26, x28
        adc     x23, x23, x25
        sub     x7, x6, x7
        sub     x15, x15, x14
        mul     x25, x7, x15
        smulh   x7, x7, x15
        adds    x15, x26, x25
        adc     x7, x23, x7
        adds    x15, x15, x20
        adc     x7, x7, x21
        adds    x15, x15, x22
        adc     x7, x7, xzr
        and     x22, x15, #0x3ffffffffffffff
        lsr     x15, x15, #58
        orr     x7, x15, x7, lsl #6
        stp     x24, x22, [x0, #48]
        ldp     x15, x22, [sp, #112]
        subs    x15, x20, x15
        sbc     x20, x21, x22
        sub     x1, x3, x1
        sub     x2, x2, x11
        mul     x3, x1, x2
        smulh   x1, x1, x2
        sub     x2, x4, x10
        sub     x4, x19, x12
        mul     x10, x2, x4
        smulh   x2, x2, x4
        adds    x3, x3, x10
        adc     x1, x1, x2
        sub     x2, x5, x9
        sub     x4, x17, x13
        mul     x5, x2, x4
        smulh   x2, x2, x4
        adds    x3, x3, x5
        adc     x1, x1, x2
        sub     x2, x6, x8
        sub     x4, x16, x14
        mul     x5, x2, x4
        smulh   x2, x2, x4
        adds    x3, x3, x5
        adc     x1, x1, x2
        adds    x2, x3, x15
        adc     x1, x1, x20
        adds    x2, x2, x7
        adc     x1, x1, xzr
        and     x3, x2, #0x1ffffffffffffff
        lsr     x2, x2, #57
        orr     x1, x2, x1, lsl #7
        ldp     x2, x4, [sp, #128]
        add     x1, x2, x1
        and     x2, x1, #0x3ffffffffffffff
        lsr     x1, x1, #58
        add     x1, x4, x1
        stp     x2, x1, [x0]
        str     x3, [x0, #64]

// Restore stack and registers

        CFI_INC_SP(144)
        CFI_STACKLOAD2(x27,x28,64)
        CFI_STACKLOAD2(x25,x26,48)
        CFI_STACKLOAD2(x23,x24,32)
        CFI_STACKLOAD2(x21,x22,16)
        CFI_POP2N(x19,x20,80)

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mul)

// Field squaring z := x^2 (mod p_521) in radix 2^58, as for the
// multiplication. Standard ARM ABI: X0 = z, X1 = x.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_sqr)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_sqr:
        CFI_START

        CFI_PUSH2N(x19,x20,48)
        CFI_STACKSAVE2X(x21,x22,16,24)
        CFI_STACKSAVE2X(x23,x24,32,40)

        ldp     x2, x3, [x1]
        ldp     x4, x5, [x1, #16]
        ldp     x6, x7, [x1, #32]
        ldp     x8, x9, [x1, #48]
        ldr     x1, [x1, #64]
        lsl     x10, x3, #1
        lsl     x11, x4, #1
        lsl     x12, x5, #1
        lsl     x13, x6, #1
        lsl     x14, x7, #1
        lsl     x15, x8, #1
        lsl     x16, x9, #1
        lsl     x17, x1, #1
        mul     x19, x2, x2
        umulh   x20, x2, x2
        mul     x21, x10, x17
        umulh   x22, x10, x17
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x11, x16
        umulh   x22, x11, x16
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x12, x15
        umulh   x22, x12, x15
        adds    x19, x19, x21
        adc     x20, x20, x22
        mul     x21, x13, x14
        umulh   x22, x13, x14
        adds    x19, x19, x21
        adc     x20, x20, x22
        and     x21, x19, #0x3ffffffffffffff
        lsr     x19, x19, #58
        orr     x19, x19, x20, lsl #6
        mul     x20, x7, x14
        umulh   x7, x7, x14
        mul     x22, x2, x10
        umulh   x10, x2, x10
        adds    x20, x20, x22
        adc     x7, x7, x10
        mul     x10, x11, x17
        umulh   x22, x11, x17
        adds    x10, x20, x10
        adc     x7, x7, x22
        mul     x20, x12, x16
        umulh   x22, x12, x16
        adds    x10, x10, x20
        adc     x7, x7, x22
        mul     x20, x13, x15
        umulh   x22, x13, x15
        adds    x10, x10, x20
        adc     x7, x7, x22
        adds    x10, x10, x19
        adc     x7, x7, xzr
        and     x19, x10, #0x3ffffffffffffff
        lsr     x10, x10, #58
        orr     x7, x10, x7, lsl #6
        mul     x10, x3, x3
        umulh   x20, x3, x3
        mul     x22, x2, x11
        umulh   x23, x2, x11
        adds    x10, x10, x22
        adc     x20, x20, x23
        mul     x22, x12, x17
        umulh   x23, x12, x17
        adds    x10, x10, x22
        adc     x20, x20, x23
        mul     x22, x13, x16
        umulh   x23, x13, x16
        adds    x10, x10, x22
        adc     x20, x20, x23
        mul     x22, x14, x15
        umulh   x23, x14, x15
        adds    x10, x10, x22
        adc     x20, x20, x23
        adds    x7, x10, x7
        adc     x10, x20, xzr
        and     x20, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        orr     x7, x7, x10, lsl #6
        mul     x10, x8, x15
        umulh   x8, x8, x15
        mul     x22, x2, x12
        umulh   x23, x2, x12
        adds    x10, x10, x22
        adc     x8, x8, x23
        mul     x22, x3, x11
        umulh   x11, x3, x11
        adds    x10, x10, x22
        adc     x8, x8, x11
        mul     x11, x13, x17
        umulh   x22, x13, x17
        adds    x10, x10, x11
        adc     x8, x8, x22
        mul     x11, x14, x16
        umulh   x22, x14, x16
        adds    x10, x10, x11
        adc     x8, x8, x22
        adds    x7, x10, x7
        adc     x8, x8, xzr
        and     x10, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        orr     x7, x7, x8, lsl #6
        stp     x20, x10, [x0, #16]
        mul     x8, x4, x4
        umulh   x10, x4, x4
        mul     x11, x2, x13
        umulh   x20, x2, x13
        adds    x8, x8, x11
        adc     x10, x10, x20
        mul     x11, x3, x12
        umulh   x20, x3, x12
        adds    x8, x8, x11
        adc     x10, x10, x20
        mul     x11, x14, x17
        umulh   x20, x14, x17
        adds    x8, x8, x11
        adc     x10, x10, x20
        mul     x11, x15, x16
        umulh   x20, x15, x16
        adds    x8, x8, x11
        adc     x10, x10, x20
        adds    x7, x8, x7
        adc     x8, x10, xzr
        and     x10, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        orr     x7, x7, x8, lsl #6
        mul     x8, x9, x16
        umulh   x9, x9, x16
        mul     x11, x2, x14
        umulh   x20, x2, x14
        adds    x8, x8, x11
        adc     x9, x9, x20
        mul     x11, x3, x13
        umulh   x20, x3, x13
        adds    x8, x8, x11
        adc     x9, x9, x20
        mul     x11, x4, x12
        umulh   x12, x4, x12
        adds    x8, x8, x11
        adc     x9, x9, x12
        mul     x11, x15, x17
        umulh   x12, x15, x17
        adds    x8, x8, x11
        adc     x9, x9, x12
        adds    x7, x8, x7
        adc     x8, x9, xzr
        and     x9, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        orr     x7, x7, x8, lsl #6
        stp     x10, x9, [x0, #32]
        mul     x8, x5, x5
        umulh   x9, x5, x5
        mul     x10, x2, x15
        umulh   x11, x2, x15
        adds    x8, x8, x10
        adc     x9, x9, x11
        mul     x10, x3, x14
        umulh   x11, x3, x14
        adds    x8, x8, x10
        adc     x9, x9, x11
        mul     x10, x4, x13
        umulh   x11, x4, x13
        adds    x8, x8, x10
        adc     x9, x9, x11
        mul     x10, x16, x17
        umulh   x11, x16, x17
        adds    x8, x8, x10
        adc     x9, x9, x11
        adds    x7, x8, x7
        adc     x8, x9, xzr
        and     x9, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        orr     x7, x7, x8, lsl #6
        mul     x8, x1, x17
        umulh   x1, x1, x17
        mul     x10, x2, x16
        umulh   x11, x2, x16
        adds    x8, x8, x10
        adc     x1, x1, x11
        mul     x10, x3, x15
        umulh   x11, x3, x15
        adds    x8, x8, x10
        adc     x1, x1, x11
        mul     x10, x4, x14
        umulh   x11, x4, x14
        adds    x8, x8, x10
        adc     x1, x1, x11
        mul     x10, x5, x13
        umulh   x11, x5, x13
        adds    x8, x8, x10
        adc     x1, x1, x11
        adds    x7, x8, x7
        adc     x1, x1, xzr
        and     x8, x7, #0x3ffffffffffffff
        lsr     x7, x7, #58
        orr     x1, x7, x1, lsl #6
        stp     x9, x8, [x0, #48]
        mul     x7, x6, x6
        umulh   x6, x6, x6
        mul     x8, x2, x17
        umulh   x2, x2, x17
        adds    x7, x7, x8
        adc     x2, x6, x2
        mul     x6, x3, x16
        umulh   x3, x3, x16
        adds    x6, x7, x6
        adc     x2, x2, x3
        mul     x3, x4, x15
        umulh   x4, x4, x15
        adds    x3, x6, x3
        adc     x2, x2, x4
        mul     x4, x5, x14
        umulh   x5, x5, x14
        adds    x3, x3, x4
        adc     x2, x2, x5
        adds    x1, x3, x1
        adc     x2, x2, xzr
        and     x3, x1, #0x1ffffffffffffff
        lsr     x1, x1, #57
        orr     x1, x1, x2, lsl #7
        add     x1, x21, x1
        and     x2, x1, #0x3ffffffffffffff
        lsr     x1, x1, #58
        add     x1, x19, x1
        stp     x2, x1, [x0]
        str     x3, [x0, #64]

// Restore stack and registers

        CFI_STACKLOAD2(x23,x24,32)
        CFI_STACKLOAD2(x21,x22,16)
        CFI_POP2N(x19,x20,48)

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_sqr)

// Convert a field element from saturated form (< 2^521) to radix 2^58.
// Standard ARM ABI: X0 = output, X1 = input.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_fromsat1)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_fromsat1:
        CFI_START
        ldp     x2, x3, [x1]
        ldp     x4, x5, [x1, #16]
        ldp     x6, x7, [x1, #32]
        ldp     x8, x9, [x1, #48]
        ldr     x1, [x1, #64]
        and     x10, x2, #0x3ffffffffffffff
        lsr     x2, x2, #58
        orr     x2, x2, x3, lsl #6
        and     x2, x2, #0x3ffffffffffffff
        lsr     x3, x3, #52
        orr     x3, x3, x4, lsl #12
        and     x3, x3, #0x3ffffffffffffff
        lsr     x4, x4, #46
        orr     x4, x4, x5, lsl #18
        and     x4, x4, #0x3ffffffffffffff
        lsr     x5, x5, #40
        orr     x5, x5, x6, lsl #24
        and     x5, x5, #0x3ffffffffffffff
        lsr     x6, x6, #34
        orr     x6, x6, x7, lsl #30
        and     x6, x6, #0x3ffffffffffffff
        lsr     x7, x7, #28
        orr     x7, x7, x8, lsl #36
        and     x7, x7, #0x3ffffffffffffff
        lsr     x8, x8, #22
        orr     x8, x8, x9, lsl #42
        and     x8, x8, #0x3ffffffffffffff
        lsr     x9, x9, #16
        orr     x1, x9, x1, lsl #48
        stp     x10, x2, [x0]
        stp     x3, x4, [x0, #16]
        stp     x5, x6, [x0, #32]
        stp     x7, x8, [x0, #48]
        str     x1, [x0, #64]

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_fromsat1)

// Convert a field element from radix 2^58 to saturated form, fully
// reduced mod p_521. Standard ARM ABI: X0 = output, X1 = input.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_tosat1)

        .balign 64
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_tosat1:
        CFI_START
        ldp     x2, x3, [x1]
        ldp     x4, x5, [x1, #16]
        ldp     x6, x7, [x1, #32]
        ldp     x8, x9, [x1, #48]
        ldr     x1, [x1, #64]
        add     x2, x2, #1
        lsl     x10, x4, #52
        lsr     x4, x4, #12
        lsl     x11, x6, #40
        lsr     x6, x6, #24
        lsl     x12, x8, #28
        lsr     x8, x8, #36
        lsl     x13, x1, #16
        lsr     x14, x3, #6
        lsl     x15, x5, #46
        lsr     x5, x5, #18
        lsl     x16, x7, #34
        lsr     x7, x7, #30
        lsl     x17, x9, #22
        lsr     x9, x9, #42
        lsr     x1, x1, #48
        orr     x1, x1, #0xfffffffffffffe00
        adds    x2, x2, x3, lsl #58
        adcs    x3, x10, x14
        adcs    x4, x4, x15
        adcs    x5, x11, x5
        adcs    x6, x6, x16
        adcs    x7, x12, x7
        adcs    x8, x8, x17
        adcs    x9, x13, x9
        adcs    x1, x1, xzr
        sbcs    x2, x2, xzr
        sbcs    x3, x3, xzr
        sbcs    x4, x4, xzr
        sbcs    x5, x5, xzr
        sbcs    x6, x6, xzr
        sbcs    x7, x7, xzr
        sbcs    x8, x8, xzr
        sbcs    x9, x9, xzr
        sbc     x1, x1, xzr
        and     x1, x1, #0x1ff
        stp     x2, x3, [x0]
        stp     x4, x5, [x0, #16]
        stp     x6, x7, [x0, #32]
        stp     x8, x9, [x0, #48]
        str     x1, [x0, #64]

        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_tosat1)

// ----------------------------------------------------------------------------
// Local copy of bignum_inv_p521, identical except for the labels
// ----------------------------------------------------------------------------

#undef N
#undef NSPACE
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
#undef movbig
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

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_inv_p521)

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

#define f sp, #0
#define g sp, #(9*N)
#define u sp, #(18*N)
#define v sp, #(27*N)

// Total size to reserve on the stack

#define NSPACE 36*N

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

// Loading large constants

#define movbig(nn,n3,n2,n1,n0)                                      \
        movz    nn, n0 __LF                                            \
        movk    nn, n1, lsl #16 __LF                                   \
        movk    nn, n2, lsl #32 __LF                                   \
        movk    nn, n3, lsl #48

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_inv_p521:
        CFI_START

// Save registers and make room for temporaries

        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x22)
        CFI_DEC_SP(NSPACE)

// Save the return pointer for the end so we can overwrite x0 later

        mov     res, x0

// Copy the prime p_521 = 2^521 - 1 into the f variable

        mov     x10, #0xFFFFFFFFFFFFFFFF
        stp     x10, x10, [f]
        stp     x10, x10, [f+16]
        stp     x10, x10, [f+32]
        stp     x10, x10, [f+48]
        mov     x11, #0x1FF
        str     x11, [f+64]

// Copy the input into the g variable, but reduce it strictly mod p_521
// so that g <= f as assumed in the bound proof. This code fragment is
// very similar to bignum_mod_p521_9 complete with carry condensation.

        ldr     x8, [x1, #64]
        lsr     x9, x8, #9

        subs    xzr, xzr, xzr
        ldp     x10, x11, [x1]
        adcs    xzr, x10, x9
        adcs    xzr, x11, xzr
        ldp     x12, x13, [x1, #16]
        and     x7, x12, x13
        adcs    xzr, x7, xzr
        ldp     x14, x15, [x1, #32]
        and     x7, x14, x15
        adcs    xzr, x7, xzr
        ldp     x16, x17, [x1, #48]
        and     x7, x16, x17
        adcs    xzr, x7, xzr
        orr     x7, x8, #~0x1FF
        adcs    x7, x7, xzr

        adcs    x10, x10, x9
        adcs    x11, x11, xzr
        adcs    x12, x12, xzr
        adcs    x13, x13, xzr
        adcs    x14, x14, xzr
        adcs    x15, x15, xzr
        adcs    x16, x16, xzr
        adcs    x17, x17, xzr
        adc     x8, x8, xzr
        and     x8, x8, #0x1FF

        stp     x10, x11, [g]
        stp     x12, x13, [g+16]
        stp     x14, x15, [g+32]
        stp     x16, x17, [g+48]
        str     x8, [g+64]

// Also maintain weakly reduced < 2*p_521 vector [u,v] such that
// [f,g] == x * 2^{1239-59*i} * [u,v] (mod p_521)
// starting with [p_521,x] == x * 2^{1239-59*0} * [0,2^-1239] (mod p_521)
// Note that because (2^{a+521} == 2^a) (mod p_521) we simply have
// (2^-1239 == 2^324) (mod p_521) so the constant initializer is simple.
//
// Based on the standard divstep bound, for inputs <= 2^b we need at least
// n >= (9437 * b + 1) / 4096. Since b is 521, that means 1201 iterations.
// Since we package divstep in multiples of 59 bits, we do 21 blocks of 59
// making *1239* total. (With a bit more effort we could avoid the full 59
// divsteps and use a shorter tail computation, but we keep it simple.)
// Hence, after the 21st iteration we have [f,g] == x * [u,v] and since
// |f| = 1 we get the modular inverse from u by flipping its sign with f.

        stp     xzr, xzr, [u]
        stp     xzr, xzr, [u+16]
        stp     xzr, xzr, [u+32]
        stp     xzr, xzr, [u+48]
        str     xzr, [u+64]

        mov     x10, #16
        stp     xzr, xzr, [v]
        stp     xzr, xzr, [v+16]
        stp     xzr, x10, [v+32]
        stp     xzr, xzr, [v+48]
        str     xzr, [v+64]

// Start of main loop. We jump into the middle so that the divstep
// portion is common to the special 21st iteration after a uniform
// first 20.

        mov     i, #21
        mov     d, #1
        b       Lp521_jscalarmuldouble_VARIABLE_TIME_alt_inv_midloop

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_inv_loop:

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

// Digit 6 of [f,g]

        ldr     x7, [f+6*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x2, x2, x0
        adc     x6, xzr, x1
        ldr     x8, [g+6*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x2, x2, x0
        adc     x6, x6, x1
        extr    x4, x2, x4, #59
        str     x4, [f+5*N]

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
        str     x5, [g+5*N]

// Digit 7 of [f,g]

        ldr     x7, [f+7*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x6, x6, x0
        adc     x5, xzr, x1
        ldr     x8, [g+7*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x6, x6, x0
        adc     x5, x5, x1
        extr    x2, x6, x2, #59
        str     x2, [f+6*N]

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
        str     x3, [g+6*N]

// Digits 8 and 9 of [f,g]

        ldr     x7, [f+8*N]
        eor     x1, x7, s00
        asr     x3, x1, #63
        and     x3, x3, m00
        neg     x3, x3
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x5, x5, x0
        adc     x3, x3, x1
        ldr     x8, [g+8*N]
        eor     x1, x8, s01
        asr     x0, x1, #63
        and     x0, x0, m01
        sub     x3, x3, x0
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x5, x5, x0
        adc     x3, x3, x1
        extr    x6, x5, x6, #59
        str     x6, [f+7*N]
        extr    x5, x3, x5, #59
        str     x5, [f+8*N]

        eor     x1, x7, s10
        asr     x5, x1, #63
        and     x5, x5, m10
        neg     x5, x5
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x2, x2, x0
        adc     x5, x5, x1
        eor     x1, x8, s11
        asr     x0, x1, #63
        and     x0, x0, m11
        sub     x5, x5, x0
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x2, x2, x0
        adc     x5, x5, x1
        extr    x4, x2, x4, #59
        str     x4, [g+7*N]
        extr    x2, x5, x2, #59
        str     x2, [g+8*N]

// Now the computation of the updated u and v values and their
// modular reductions. A very similar accumulation except that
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

// Digit 6 of [u,v]

        ldr     x7, [u+6*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x2, x2, x0
        adc     x6, xzr, x1
        ldr     x8, [v+6*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x2, x2, x0
        str     x2, [u+6*N]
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
        str     x3, [v+6*N]
        adc     x4, x4, x1

// Digit 7 of [u,v]

        ldr     x7, [u+7*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x6, x6, x0
        adc     x5, xzr, x1
        ldr     x8, [v+7*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x6, x6, x0
        str     x6, [u+7*N]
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
        str     x4, [v+7*N]
        adc     x2, x2, x1

// Digits 8 and 9 of u (top is unsigned)

        ldr     x7, [u+8*N]
        eor     x1, x7, s00
        and     x3, s00, m00
        neg     x3, x3
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x5, x5, x0
        adc     x3, x3, x1
        ldr     x8, [v+8*N]
        eor     x1, x8, s01
        and     x0, s01, m01
        sub     x3, x3, x0
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x5, x5, x0
        adc     x3, x3, x1

// Modular reduction of u, reloading as needed from u[0],...,u[7],x5,x3

        extr    x6, x3, x5, #9
        ldp     x0, x1, [u]
        add     x6, x6, x3, asr #63
        sub     x5, x5, x6, lsl #9
        adds    x0, x0, x6
        asr     x6, x6, #63
        adcs    x1, x1, x6
        stp     x0, x1, [u]
        ldp     x0, x1, [u+16]
        adcs    x0, x0, x6
        adcs    x1, x1, x6
        stp     x0, x1, [u+16]
        ldp     x0, x1, [u+32]
        adcs    x0, x0, x6
        adcs    x1, x1, x6
        stp     x0, x1, [u+32]
        ldp     x0, x1, [u+48]
        adcs    x0, x0, x6
        adcs    x1, x1, x6
        stp     x0, x1, [u+48]
        adc     x5, x5, x6
        str     x5, [u+64]

// Digits 8 and 9 of v (top is unsigned)

        eor     x1, x7, s10
        and     x5, s10, m10
        neg     x5, x5
        mul     x0, x1, m10
        umulh   x1, x1, m10
        adds    x2, x2, x0
        adc     x5, x5, x1
        eor     x1, x8, s11
        and     x0, s11, m11
        sub     x5, x5, x0
        mul     x0, x1, m11
        umulh   x1, x1, m11
        adds    x2, x2, x0
        adc     x5, x5, x1

// Modular reduction of v, reloading as needed from v[0],...,v[7],x2,x5

        extr    x6, x5, x2, #9
        ldp     x0, x1, [v]
        add     x6, x6, x5, asr #63
        sub     x2, x2, x6, lsl #9
        adds    x0, x0, x6
        asr     x6, x6, #63
        adcs    x1, x1, x6
        stp     x0, x1, [v]
        ldp     x0, x1, [v+16]
        adcs    x0, x0, x6
        adcs    x1, x1, x6
        stp     x0, x1, [v+16]
        ldp     x0, x1, [v+32]
        adcs    x0, x0, x6
        adcs    x1, x1, x6
        stp     x0, x1, [v+32]
        ldp     x0, x1, [v+48]
        adcs    x0, x0, x6
        adcs    x1, x1, x6
        stp     x0, x1, [v+48]
        adc     x2, x2, x6
        str     x2, [v+64]

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_inv_midloop:

        mov     x1, d
        ldr     x2, [f]
        ldr     x3, [g]
        divstep59()
        mov     d, x1

// Next iteration

        subs    i, i, #1
        bne     Lp521_jscalarmuldouble_VARIABLE_TIME_alt_inv_loop

// The 21st and last iteration does not need anything except the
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
// sign above, so then since [f,0] == x * [u,v] (mod p_521)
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

// Digit 6 of [u]

        ldr     x7, [u+6*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x2, x2, x0
        adc     x6, xzr, x1
        ldr     x8, [v+6*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x2, x2, x0
        str     x2, [u+6*N]
        adc     x6, x6, x1

// Digit 7 of [u]

        ldr     x7, [u+7*N]
        eor     x1, x7, s00
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x6, x6, x0
        adc     x5, xzr, x1
        ldr     x8, [v+7*N]
        eor     x1, x8, s01
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x6, x6, x0
        str     x6, [u+7*N]
        adc     x5, x5, x1

// Digits 8 and 9 of u (top is unsigned)

        ldr     x7, [u+8*N]
        eor     x1, x7, s00
        and     x3, s00, m00
        neg     x3, x3
        mul     x0, x1, m00
        umulh   x1, x1, m00
        adds    x5, x5, x0
        adc     x3, x3, x1
        ldr     x8, [v+8*N]
        eor     x1, x8, s01
        and     x0, s01, m01
        sub     x3, x3, x0
        mul     x0, x1, m01
        umulh   x1, x1, m01
        adds    x5, x5, x0
        adc     x3, x3, x1

// Modular reduction of u, reloading as needed from u[0],...,u[7],x5,x3

        extr    x6, x3, x5, #9
        ldp     x10, x11, [u]
        add     x6, x6, x3, asr #63
        sub     x5, x5, x6, lsl #9
        adds    x10, x10, x6
        asr     x6, x6, #63
        adcs    x11, x11, x6
        ldp     x12, x13, [u+16]
        adcs    x12, x12, x6
        adcs    x13, x13, x6
        ldp     x14, x15, [u+32]
        adcs    x14, x14, x6
        adcs    x15, x15, x6
        ldp     x16, x17, [u+48]
        adcs    x16, x16, x6
        adcs    x17, x17, x6
        adc     x19, x5, x6

// Further strict reduction ready for the output, which just means
// a conditional subtraction of p_521

        subs    x0, x10, #-1
        adcs    x1, x11, xzr
        adcs    x2, x12, xzr
        adcs    x3, x13, xzr
        adcs    x4, x14, xzr
        adcs    x5, x15, xzr
        adcs    x6, x16, xzr
        adcs    x7, x17, xzr
        mov     x8, #0x1FF
        sbcs    x8, x19, x8

        csel    x0, x0, x10, cs
        csel    x1, x1, x11, cs
        csel    x2, x2, x12, cs
        csel    x3, x3, x13, cs
        csel    x4, x4, x14, cs
        csel    x5, x5, x15, cs
        csel    x6, x6, x16, cs
        csel    x7, x7, x17, cs
        csel    x8, x8, x19, cs

// Store it back to the final output

        stp     x0, x1, [res]
        stp     x2, x3, [res, #16]
        stp     x4, x5, [res, #32]
        stp     x6, x7, [res, #48]
        str     x8, [res, #64]

// Restore stack and registers

        CFI_INC_SP(NSPACE)
        CFI_POP2(x21,x22)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_inv_p521)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif

// ****************************************************************************
// The precomputed table (read-only): the 32 affine points (2 * i + 1) * G for
// i = 0, ..., 31, each as x then y (9 little-endian words each), 4608
// bytes in all.
// ****************************************************************************

#if defined(__ELF__)
.section .rodata
.type S2N_BN_SYMBOL(p521_jscalarmuldouble_VARIABLE_TIME_alt_table), %object
.size S2N_BN_SYMBOL(p521_jscalarmuldouble_VARIABLE_TIME_alt_table), 4608
#elif defined(__APPLE__)
.const_data
#endif

.balign 16
S2N_BN_SYMBOL(p521_jscalarmuldouble_VARIABLE_TIME_alt_table):

// 1 * G

        .quad   0xf97e7e31c2e5bd66, 0x3348b3c1856a429b
        .quad   0xfe1dc127a2ffa8de, 0xa14b5e77efe75928
        .quad   0xf828af606b4d3dba, 0x9c648139053fb521
        .quad   0x9e3ecb662395b442, 0x858e06b70404e9cd
        .quad   0x00000000000000c6, 0x88be94769fd16650
        .quad   0x353c7086a272c240, 0xc550b9013fad0761
        .quad   0x97ee72995ef42640, 0x17afbd17273e662c
        .quad   0x98f54449579b4468, 0x5c8a5fb42c7d1bd9
        .quad   0x39296a789a3bc004, 0x0000000000000118

// 3 * G

        .quad   0xa5919d2ede37ad7d, 0xaeb490862c32ea05
        .quad   0x1da6bd16b59fe21b, 0xad3f164a3a483205
        .quad   0xe5ad7a112d7a8dd1, 0xb52a6e5b123d9ab9
        .quad   0xd91d6a64b5959479, 0x3d352443de29195d
        .quad   0x00000000000001a7, 0x5f588ca1ee86c0e5
        .quad   0xf105c9bc93a59042, 0x2d5aced1dec3c70c
        .quad   0x2e2dd4cf8dc575b0, 0xd2f8ab1fa355ceec
        .quad   0xf1557fa82a9d0317, 0x979f86c6cab814f2
        .quad   0x9b03b97dfa62ddd9, 0x000000000000013e

// 5 * G

        .quad   0xd5ab5096ec8f3078, 0x29d7e1e6d8931738
        .quad   0x7112feaf137e79a3, 0x383c0c6d5e301423
        .quad   0xcf03dab8f177ace4, 0x7a596efdb53f0d24
        .quad   0x3dbc3391c04eb0bf, 0x2bf3c52927a432c7
        .quad   0x0000000000000065, 0x173cc3e8deb090cb
        .quad   0xd1f007257354f7f8, 0x311540211cf5ff79
        .quad   0xbb6897c9072cf374, 0xedd817c9a0347087
        .quad   0x1cd8fe8e872e0051, 0x8a2b73114a811291
        .quad   0xe6ef1bdd6601d6ec, 0x000000000000015b

// 7 * G

        .quad   0x01cead882816ecd4, 0x6f953f50fdc2619a
        .quad   0xc9a6df30dce3bbc4, 0x8c308d0abfc698d8
        .quad   0xf018d2c2f7114c5d, 0x5f22e0e8f5483228
        .quad   0xeeb65fda0b073a0c, 0xd5d1d99d5b7f6346
        .quad   0x0000000000000056, 0x5c6b8bc90525251b
        .quad   0x9e76712a5ddefc7b, 0x9523a34591ce1a5f
        .quad   0x6bd0f293cdec9e2b, 0x71dbd98a26cbde55
        .quad   0xb5c582d02824f0dd, 0xd1d8317a39d68478
        .quad   0x2d1b7d9baaa2a110, 0x000000000000003d

// 9 * G

        .quad   0x1f45627967cbe207, 0x4f50babd85cd2866
        .quad   0xf3c556df725a318f, 0x7429e1396134da35
        .quad   0x2c4ab145b8c6b665, 0xed34541b98874699
        .quad   0xa2f5bf157156d488, 0x5389e359e1e21826
        .quad   0x0000000000000158, 0x3aa0ea86b9ad2a4e
        .quad   0x736c2ae928880f34, 0x0ff56ecf4abfd87d
        .quad   0x0d69e5756057ac84, 0xc825ba263ddb446e
        .quad   0x3088a654ee1cebb6, 0x0b55557a27ae938e
        .quad   0x2e618c9a8aedf39f, 0x000000000000002a

// 11 * G

        .quad   0xecc0e02dda0cdb9a, 0x015c024fa4c9a902
        .quad   0xd19b1aebe3191085, 0xf3dbc5332663da1b
        .quad   0x43ef2c54f2991652, 0xed5dc7ed7c178495
        .quad   0x6f1a39573b4315cf, 0x75841259fdedff54
        .quad   0x000000000000008a, 0x58874f92ce48c808
        .quad   0xdcac80e3f4819b5d, 0x3892331914a95336
        .quad   0x1bc8a90e8b42a4ab, 0xed2e95d4e0b9b82b
        .quad   0x3add566210bd0493, 0x9d0ca877054fb229
        .quad   0xfb303fcbba212984, 0x0000000000000096

// 13 * G

        .quad   0x1887848d32fbcda7, 0x4bec3b00ab38eff8
        .quad   0x3550a5e79ab88ee9, 0x32c45908e03c996a
        .quad   0x4eedd2beaf5b8661, 0x93f736cde1b4c238
        .quad   0xd7865d2b4924861a, 0x3e98f984c396ad9c
        .quad   0x000000000000007e, 0x291a01fb022a71c9
        .quad   0x6199eaaf9117e9f7, 0x26dfdd351cbfbbc3
        .quad   0xc1bd5d5838bc763f, 0x9c7a67ae5c1e212a
        .quad   0xced50a386d5421c6, 0x1a1926daa3ed5a08
        .quad   0xee58eb6d781feda9, 0x0000000000000108

// 15 * G

        .quad   0xe9afe337bcb8db55, 0x9b8d96981e3f92bd
        .quad   0x7875bd1c8fc0331d, 0xb91cce27dbd00ffe
        .quad   0xd697b532df128e11, 0xb8fbcc30b40a0852
        .quad   0x41558fc546d4300f, 0x6ad89abcb92465f0
        .quad   0x000000000000006b, 0x56343480a1475465
        .quad   0x46fd90cc446abdd9, 0x2148e2232c96c992
        .quad   0x7e9062c899470a80, 0x4b62106997485ed5
        .quad   0xdf0496a9bad20cba, 0x7ce64d2333edbf63
        .quad   0x68da271571391d6a, 0x00000000000001b4

// 17 * G

        .quad   0x76f817a853110ae0, 0xf8c3042af0d1a410
        .quad   0xdf4e799b5681380f, 0x760a69e674fe0287
        .quad   0xd66524f269250858, 0x99ee9e269fa2b3b4
        .quad   0xa0b874645923906a, 0x0ddb707f130eda13
        .quad   0x00000000000001b0, 0x35b9cb7c70e64647
        .quad   0xe6905594c2b755f5, 0xd2f6757f16adf420
        .quad   0xf9da564ef6dd0bf0, 0x8d68ac2b22a1323d
        .quad   0xb799534cf69910a9, 0xc111d4e4aeddd106
        .quad   0x683f1d7db16576db, 0x0000000000000085

// 19 * G

        .quad   0x78ff0b2418d6a19b, 0xfecf431e725bbde4
        .quad   0x9232557d7a45970d, 0xfa3b309636266967
        .quad   0xfff0acdb3790e7f1, 0x45b77e0755df547e
        .quad   0xc0f948c2d5a1a072, 0x8dcce486419c3487
        .quad   0x0000000000000099, 0xa9091a695bfd0575
        .quad   0xf5a4d89ea9fbfe44, 0xb0ec39991631c377
        .quad   0x73ad963ff2eb8cf9, 0xcc50eee365457727
        .quad   0x67d28aee2b7bcf4a, 0xc3942497535b245d
        .quad   0xd5da0626a021ed5c, 0x0000000000000137

// 21 * G

        .quad   0x42ef399693c8c9ed, 0x37ac920393a46d2d
        .quad   0xd9497eaed827d75b, 0x46257eae4d62a309
        .quad   0x19523e759c467fa9, 0x268bb98c2ed15e98
        .quad   0x3cc8550859ed3b10, 0xcbb2c11a742bd2fb
        .quad   0x00000000000001a1, 0xe60bc43c9cba4df5
        .quad   0x7c9b0f17649ccb61, 0xbeb43a372c63eec5
        .quad   0xdf741a53da483295, 0x180a296f6bafa7f7
        .quad   0xe83c0059c5193e6c, 0x2c12da7c5e40ce62
        .quad   0x209d7d4f8eeb3d48, 0x000000000000011a

// 23 * G

        .quad   0xa1c6a5ece2af535c, 0x07e1f1ac26ae5806
        .quad   0xe9e3f8e9a5ec53e2, 0x1f6f83fc9af5b0af
        .quad   0x490d234d0cdd4510, 0xee7a39ba785fb282
        .quad   0xdb1cacec5f547b8e, 0x0b275d7290159376
        .quad   0x00000000000001ae, 0xd815c3536fa0d000
        .quad   0x213b4450a8d23856, 0x3c27b27bb07dd0c2
        .quad   0x10843361ee97fcf4, 0xb431647844c2dc0e
        .quad   0x7d759ff890d05832, 0x68a2858fc068471c
        .quad   0xc97a825e53853806, 0x00000000000000f2

// 25 * G

        .quad   0x3f8c2460bf70ace0, 0xe41e0eb1c25d3fb1
        .quad   0x56e87e2aa648ff27, 0xa91856917c36ee4d
        .quad   0x1c772c8c5499994a, 0x0073102651b107b1
        .quad   0xa35874a6f5dff9d2, 0xe84c6d5c5a9a1834
        .quad   0x0000000000000154, 0x4325bce404c78230
        .quad   0xeede2a54672e6b6d, 0xd1e2370a6a5972f5
        .quad   0xdee3543572fbc1a0, 0xf66c2888151666a6
        .quad   0x15a923eb0022a0c7, 0xe22a28f80bb60d3f
        .quad   0x0fdce9171910473a, 0x00000000000000cd

// 27 * G

        .quad   0x357643017002d68b, 0xb215604492ec4568
        .quad   0x51353aeda0d3163c, 0x80b2123da719d483
        .quad   0x33f35187e135854d, 0x8739535d0e4f862c
        .quad   0x62a4d4eb889e646f, 0x373edf8218f9b6a7
        .quad   0x0000000000000160, 0xf3e6aeca5d90b740
        .quad   0x463ffe709d45acb3, 0x13b874f4a8bb572e
        .quad   0x1efa491ed92ebc54, 0x4a56f78e1a1b2201
        .quad   0x9fd193c5cf52c3bb, 0xe5828401ac06a3fa
        .quad   0x597050014dcfe1c5, 0x00000000000000f1

// 29 * G

        .quad   0x2c3927618eda25dc, 0xf33d8595d51f6d96
        .quad   0x4003ab8e847ffb9e, 0x5ca9bc06876d7291
        .quad   0x28bef38f7664a130, 0xf9f45131e86265ec
        .quad   0xb3c1fbfcb65a085f, 0xc644d6c94b68287d
        .quad   0x0000000000000174, 0x187bbbc4821a0c30
        .quad   0x0679927c26ebbfbd, 0x50c2732d706d303f
        .quad   0xbe0e21952ce0d90b, 0xb5cf5eb795ad34b7
        .quad   0x0233ef8fcb6441fc, 0x05acc95b41b7b782
        .quad   0xf3a7c2f87f419e68, 0x000000000000011a

// 31 * G

        .quad   0x2257d0e0c16a8803, 0x0dcfb5e488e24812
        .quad   0xfc14c1ac09cd6b22, 0xd65543a904c9d429
        .quad   0x7260a83ca5e7726c, 0xb574589657c2a661
        .quad   0x006a58cdb7307b7d, 0xe9920cf30f0c6615
        .quad   0x00000000000000d8, 0xca4677c739792d19
        .quad   0xaa1bd97c7b54318a, 0x139a868cae4cc263
        .quad   0xf76b8c3244d14790, 0x0aefb72cbed1aa30
        .quad   0x8b5406328f10c806, 0xdf09c13a214a30ec
        .quad   0xb023b5454a663987, 0x0000000000000127

// 33 * G

        .quad   0x5ea2e1fc649f308d, 0xa5ec59186b2ed12d
        .quad   0xe9a519a57aa53ac2, 0xabdbea7e2b77ef1a
        .quad   0xf381421a74236df0, 0x52086d482be92613
        .quad   0x8c76eb4e3c76f58e, 0x4195f0978fb969e6
        .quad   0x0000000000000028, 0x6be95a3dd3e11c4d
        .quad   0x88effd5c228b58f3, 0x00bd7216c16deb3a
        .quad   0xe7656ecbf3d138bf, 0x9e016769614ac5f2
        .quad   0x24d513abe063c663, 0x7b7a3bc869056d3a
        .quad   0x43eb08c656dc636b, 0x000000000000007e

// 35 * G

        .quad   0xdc1039c9ccd7d718, 0xa92ff614b5dcc8d8
        .quad   0xee4a618608f6b2ce, 0xb4806c84fda74023
        .quad   0xc4a780b56f97392b, 0xa267a642b593e0bf
        .quad   0x398b62069e0ba392, 0xc300757549630a78
        .quad   0x00000000000000dd, 0x3eb1d3ef241e07f4
        .quad   0xdeba4db422640a4d, 0x5c212522ee69e797
        .quad   0x9ab1178bd2c70142, 0x462796591a31db50
        .quad   0xa510936cb5d85bcf, 0x1b83431f0c30dbbf
        .quad   0xbd2d07f6ac7fc5cc, 0x00000000000000c1

// 37 * G

        .quad   0xf1ac4d59b557a36f, 0x8c64e76ae4780273
        .quad   0x0e58e26ee0980df2, 0xbd445763a2885604
        .quad   0x29ed0ae6af9d5749, 0xc35c5d56c1d59e42
        .quad   0x39e798352ded5867, 0x4f64a6c21832b671
        .quad   0x0000000000000094, 0x312bf98394fb2a03
        .quad   0x31a4be4056988296, 0xb85c564995a057c3
        .quad   0xdcbdbc2471c83f81, 0x26317da6b7991305
        .quad   0xfe4e6ff21865f859, 0x0c4b9624f26cb192
        .quad   0xb7ee1b02028ab741, 0x0000000000000150

// 39 * G

        .quad   0x0b704119ee33b77c, 0x5b4fa1d48083af67
        .quad   0xac0bf434e5fa3179, 0x256b0cc58626a1e2
        .quad   0x38d9fd62359c6ea7, 0x9e9661a49b5b9072
        .quad   0x5264126356a49902, 0xa0b8f411fbad6075
        .quad   0x0000000000000124, 0xd8dcdc61228b61a6
        .quad   0xf212e74b698e40ab, 0xa3caf2415944e762
        .quad   0x18dc59feb96825aa, 0xdc0b1240c690db48
        .quad   0x68937baa8796154c, 0x602a9a406bbd399c
        .quad   0x29616edc7335dce3, 0x0000000000000010

// 41 * G

        .quad   0x8e00ce952624381e, 0xddfda1a522cc2af6
        .quad   0x4c08c3ddc8297bfa, 0x16b931eaf495ccce
        .quad   0x85b85f23864a60c8, 0x52a523e4b28998a6
        .quad   0x63ebfd9d28830825, 0xa140ed79e85e24a7
        .quad   0x0000000000000175, 0xebeb760ec1028ecf
        .quad   0xf75dd758e7f3a3ec, 0x052a6e551fa28ebd
        .quad   0xb39e0e11ecf327da, 0x23de821b22c82111
        .quad   0xab59e580e9ee5632, 0x36f21343ca399be7
        .quad   0x9696d71855e2d4ed, 0x00000000000001b0

// 43 * G

        .quad   0x713e3083224f497e, 0x51f0b62fdee07d20
        .quad   0xa3a74e7a9b3d85ca, 0xfc66ad7aed7d37dd
        .quad   0x8ef0f94438fea396, 0x70678aa2ec1419af
        .quad   0xd55022d90544d8a0, 0x0148a165ec58e4fe
        .quad   0x000000000000018c, 0x895829067683adbf
        .quad   0x94edb92f76b688d2, 0x932d602b547ce17a
        .quad   0x67fd6098879b1cf1, 0x7a3037819f1a0bec
        .quad   0x2677e91db1d144cd, 0xebf7a83c7aa3bf24
        .quad   0xbbaa1f099e78869a, 0x000000000000010a

// 45 * G

        .quad   0xa32dec600fc95c1a, 0xc2954607b66b70c4
        .quad   0xdc8ea1ace5703f0f, 0x79189b7df8a1f2d9
        .quad   0x7b2df5e3f1972867, 0x7a58f7f28c147cc0
        .quad   0x79596b8fff2bc020, 0x69d186aca09e53b8
        .quad   0x0000000000000049, 0x9498a7cd000903a9
        .quad   0x3463f5d90b37564f, 0xe6ed9e879be328e1
        .quad   0xb8d5b2802eadae85, 0x35584a1bbcdb40a9
        .quad   0x15862a4232708841, 0x4d6ac21f3149fc7b
        .quad   0x1ec9b50cd8d3847d, 0x00000000000001e8

// 47 * G

        .quad   0x2fda63c9abd59d11, 0x0a56a130d1ecbb67
        .quad   0x9cee75a3a9c4dd66, 0x381864a0b9e922ac
        .quad   0x97233106c71dd0b2, 0xe4e4fe2714033ff8
        .quad   0x9cf5083ecc35882c, 0xe31f8907048afd5f
        .quad   0x00000000000000af, 0xd3065d2f1d90e1d6
        .quad   0x11ca41599f10673b, 0xebb760f478d825e7
        .quad   0x9276080b904982a6, 0xecea7f3276f06497
        .quad   0x605f079349209f88, 0xb4290cbbb54ff69a
        .quad   0xf95dc8657275fe9d, 0x0000000000000012

// 49 * G

        .quad   0x0c8cb45049efc0ad, 0x7258dab1ac4c04ca
        .quad   0x91d8c84e2e345fa8, 0x6bc2a2df52f62842
        .quad   0xf581b8b111dea9eb, 0x9d45c347ae499839
        .quad   0xcba40a63bbaba0d3, 0xcb98fa3c0b8c1d57
        .quad   0x00000000000000a5, 0x0b9bf46a2c8884b4
        .quad   0x4b963fbfb0b88b1d, 0x0c10f2ceebb72bb4
        .quad   0x5dd9775543d575c2, 0xb072c39d9da8bf83
        .quad   0x749ee467877e5b7e, 0x1409b01bf72e151b
        .quad   0xdc95654090d77b97, 0x0000000000000015

// 51 * G

        .quad   0xa8d916fffbcc9504, 0xfba689ef1d7be2dd
        .quad   0x1321ae1b1054cbc0, 0xc2edfe6af07390df
        .quad   0x3ba316cbf9beea26, 0xfdf9f5bde34fe9ba
        .quad   0x025d93b68145f3cc, 0x395ba51e278415a2
        .quad   0x0000000000000168, 0x8eb9c45edd5c087b
        .quad   0x0600aabed3a89e18, 0x849c36096e3aeba5
        .quad   0x97bc2b68badb600c, 0x24e5b174adeb9b3c
        .quad   0x52dd878f21c480ce, 0x39d9531942d3f579
        .quad   0xcc10f3ca041a2456, 0x0000000000000071

// 53 * G

        .quad   0x6285684cccb69906, 0x08153da9c9880816
        .quad   0xd3af581fba4fe12b, 0x4e210e637209a78e
        .quad   0x27e82f6f948100c4, 0xf8688be916895fb7
        .quad   0x7b3d0ffd310306df, 0xf6e249195ee693f7
        .quad   0x0000000000000143, 0xfd6ddaddd40c7861
        .quad   0x040a3dfbc4abee6a, 0x0f6a7a9de3b4cf8c
        .quad   0x4fdf64f503cf3bb3, 0x35437e8053d10cb1
        .quad   0x7dc73fdde42c2169, 0xc5611a0257510987
        .quad   0x3e8fcc9618eb2a74, 0x0000000000000105

// 55 * G

        .quad   0x84ad7ccebd470f5e, 0x7fe9ab4bda96ac4e
        .quad   0xbe17486b1e0b549a, 0x8cca93917cad27e6
        .quad   0x6472d4028e8da1a1, 0x7cb03e9fd9d0a79d
        .quad   0xb551e4155c6daca9, 0x52fc4b6d310ce7c4
        .quad   0x000000000000004b, 0x7a196cd230a36ef2
        .quad   0xfa03a23006a096ea, 0xd69609e345b53586
        .quad   0x10aa85895c5a084c, 0x00fb114a7dbae155
        .quad   0x619f44311a16a0b6, 0x385ea7907a1a7b2e
        .quad   0x85e54fe81461ae21, 0x0000000000000035

// 57 * G

        .quad   0x3475330a4e9a13e2, 0x8372c8fff95c8450
        .quad   0xf66fd5bc64b8a520, 0x4af300bbde9118b2
        .quad   0xef3c6d77a521b9f8, 0x5a8defe72e6dbf85
        .quad   0x4463da75efb25ffa, 0x53c3e7fcf3c902e0
        .quad   0x00000000000000dc, 0x33ad7f7fd9c4248f
        .quad   0xa9493190c62a5532, 0x4a3f82056a929f73
        .quad   0x3482530d0d3bd86a, 0xb62e7eb390dff3ea
        .quad   0xb13d0dd2caf9d989, 0x68073ee6c4d4f8f7
        .quad   0xe88fccd4fdbd992b, 0x0000000000000074

// 59 * G

        .quad   0x63be8a26eb16686b, 0xcba8524ec3472088
        .quad   0x1a90342d64373a8a, 0x055693c9b1344c69
        .quad   0xaae5c2934c222920, 0xc7223c5d98901999
        .quad   0x063c60342df29ead, 0xaeb454ad31876773
        .quad   0x0000000000000035, 0xcf4aa03c5381fa2e
        .quad   0xfd82c38cfaffe51a, 0xc9fd5fddd64ffec3
        .quad   0xb8cf8c44bc83d0b8, 0xe22f2ef3cb6efd45
        .quad   0x15a48db3660903f4, 0xdb0b0ca0aff1ba7f
        .quad   0x7ecbec147e7e43b4, 0x0000000000000018

// 61 * G

        .quad   0xcb53d8cfcfc376a1, 0x952bad1671543c41
        .quad   0xa5e7fce59a7b32d7, 0x7193c11a77dc0b39
        .quad   0x4cd724b1be8b1717, 0x8b6cd17d5b660d1a
        .quad   0x92ca7c732a1c7d8f, 0x544c4a011407425c
        .quad   0x0000000000000115, 0xb8eff8cd4a17604b
        .quad   0x56f22ee9c3fe5e24, 0xa834ff603afa032b
        .quad   0x03f78d54b7f553a8, 0xec097a3aed58c6a0
        .quad   0x79af485fef422cbf, 0x07996d2a399c872c
        .quad   0x3df9c6c0ac6485b3, 0x0000000000000115

// 63 * G

        .quad   0x0f5beb6fce8888e5, 0x75af7d025770ac8d
        .quad   0xc63996847586265e, 0x3ae99661308e125e
        .quad   0xe7f54fe4d51b0845, 0x1ca21b5affa0ddc1
        .quad   0xe82f799acb0a6e8e, 0x32753b64640c457f
        .quad   0x00000000000001c1, 0xe9d15ad2a03dba15
        .quad   0xaf657b5bf664a2ac, 0x13f78f82f0071283
        .quad   0x05d3dbdcec1896bc, 0x595e8c353aa22380
        .quad   0x1a9e093286414006, 0x6d81ac89b205d796
        .quad   0x47e184197a053817, 0x0000000000000153
