// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Double scalar multiplication for GM/T 0003-2012 curve SM2, variable time,
// scalar * point + bscalar * G for the standard generator G
// Inputs scalar[4], point[12], bscalar[4]; output res[12]
//
// extern void sm2_montjscalarmuldouble_VARIABLE_TIME
//   (uint64_t res[static 12],
//    const uint64_t scalar[static 4],
//    const uint64_t point[static 12],
//    const uint64_t bscalar[static 4]);
//
// Input and output points are assumed to be in Jacobian form with
// their coordinates in the Montgomery domain, as for sm2_montjscalarmul.
// Thus, if priming indicates Montgomery form, x' = (2^256 * x) mod p_sm2
// etc., each point argument is a triple (x',y',z') representing the affine
// point (x/z^2,y/z^3) when z' is nonzero or the point at infinity (group
// identity) if z' = 0.
//
// Given scalar = n, point = P and bscalar = m, with P assumed to be on
// the elliptic curve SM2, returns a representation of n * P + m * G, where
// G is the standard generator. The scalars can be any 256-bit numbers (they
// are not reduced modulo n_sm2). If the result is the point at infinity, the
// output is guaranteed to represent it, i.e. to have its z coordinate zero.
//
// This function is NOT constant-time: its run time and its memory access
// pattern depend on all the inputs. It is intended for public data only,
// as in SM2 signature verification.
//
// Standard ARM ABI: X0 = res, X1 = scalar, X2 = point, X3 = bscalar
// ----------------------------------------------------------------------------


#include "_internal_s2n_bignum_arm.h"

        S2N_BN_SYM_VISIBILITY_DIRECTIVE(sm2_montjscalarmuldouble_VARIABLE_TIME)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(sm2_montjscalarmuldouble_VARIABLE_TIME)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(sm2_montjscalarmuldouble_VARIABLE_TIME)


        .text
        .balign 4

// Size of individual field elements and points

#define NUMSIZE 32
#define JACSIZE (3*NUMSIZE)
#define AFFSIZE (2*NUMSIZE)

// Variables kept in registers across the local subroutine calls

#define gtab x19
#define j x24
#define res x25

// Intermediate variables on the stack. The first five are the ones used by
// the local subroutine "addchk" (checked mixed addition), zz2 and zz3 only
// there. Inside addchk the stack pointer is 16 lower because of the pushed
// return address, so it uses the "_c" versions, with the offsets adjusted.

#define ACC 0
#define TMP 96
#define TABENT 192
#define ZZ2 256
#define ZZ3 288

#define acc sp, #ACC
#define tmp sp, #TMP
#define tabent sp, #TABENT

#define acc_c sp, #(16+ACC)
#define tmp_c sp, #(16+TMP)
#define tabent_c sp, #(16+TABENT)
#define zz2_c sp, #(16+ZZ2)
#define zz3_c sp, #(16+ZZ3)

// The Jacobian table of P, 3 * P, ..., 15 * P, the same points in affine form,
// and the temporaries used for the conversion to affine form: the prefix
// products of the z coordinates, the running inverse and the inverse of the
// current z coordinate together with its square and cube.

#define jtab sp, #320
#define atab sp, #1088
#define prodz sp, #1600
#define invp sp, #1824
#define invz sp, #1856
#define invz2 sp, #1888
#define invz3 sp, #1920

// Copies of the scalars, zero-extended to 5 words, and their wNAF digits
// (one signed byte per digit, 257 digits each)

#define scalarq sp, #1952
#define scalarg sp, #1992
#define digq sp, #2032
#define digg sp, #2289

#define NSPACE 2560

S2N_BN_SYMBOL(sm2_montjscalarmuldouble_VARIABLE_TIME):
        CFI_START
        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x22)
        CFI_PUSH2(x23,x24)
        CFI_PUSH2(x25,x30)
        CFI_DEC_SP(NSPACE)

// Preserve the "res" input argument and point at the table of G multiples

        mov     res, x0

#if defined(__ELF__)
        adrp    gtab, S2N_BN_SYMBOL(sm2_montjscalarmuldouble_VARIABLE_TIME_table)
        add     gtab, gtab, :lo12:S2N_BN_SYMBOL(sm2_montjscalarmuldouble_VARIABLE_TIME_table)
#else
        adrp    gtab, S2N_BN_SYMBOL(sm2_montjscalarmuldouble_VARIABLE_TIME_table)@PAGE
        add     gtab, gtab, S2N_BN_SYMBOL(sm2_montjscalarmuldouble_VARIABLE_TIME_table)@PAGEOFF
#endif

// Copy bscalar to "scalarg", zero-extended to 5 words

        add     x15, scalarg
        ldp     x4, x5, [x3]
        stp     x4, x5, [x15]
        ldp     x4, x5, [x3, #16]
        stp     x4, x5, [x15, #16]
        str     xzr, [x15, #32]

// Test whether the input point is the point at infinity (z = 0). In that
// case replace the point by G and the scalar by 0: this gives the same
// result, and the point used for the table then always has order n_sm2.

        ldp     x4, x5, [x2, #64]
        ldp     x6, x7, [x2, #80]
        orr     x10, x4, x5
        orr     x11, x6, x7
        orr     x10, x10, x11
        cmp     x10, xzr

// Copy the scalar, or 0, to "scalarq", zero-extended to 5 words

        add     x15, scalarq
        ldp     x10, x11, [x1]
        csel    x10, x10, xzr, ne
        csel    x11, x11, xzr, ne
        stp     x10, x11, [x15]
        ldp     x10, x11, [x1, #16]
        csel    x10, x10, xzr, ne
        csel    x11, x11, xzr, ne
        stp     x10, x11, [x15, #16]
        str     xzr, [x15, #32]

// Set the first Jacobian table entry to the point, or to G with z = 1 in
// Montgomery form (2^256 mod p_sm2)

        add     x15, jtab
        ldp     x10, x11, [x2]
        ldp     x12, x13, [gtab]
        csel    x10, x10, x12, ne
        csel    x11, x11, x13, ne
        stp     x10, x11, [x15]
        ldp     x10, x11, [x2, #16]
        ldp     x12, x13, [gtab, #16]
        csel    x10, x10, x12, ne
        csel    x11, x11, x13, ne
        stp     x10, x11, [x15, #16]
        ldp     x10, x11, [x2, #32]
        ldp     x12, x13, [gtab, #32]
        csel    x10, x10, x12, ne
        csel    x11, x11, x13, ne
        stp     x10, x11, [x15, #32]
        ldp     x10, x11, [x2, #48]
        ldp     x12, x13, [gtab, #48]
        csel    x10, x10, x12, ne
        csel    x11, x11, x13, ne
        stp     x10, x11, [x15, #48]
        mov     x12, #0x0000000000000001
        mov     x13, #0x00000000ffffffff
        mov     x14, xzr
        mov     x16, #0x0000000100000000
        csel    x4, x4, x12, ne
        csel    x5, x5, x13, ne
        csel    x6, x6, x14, ne
        csel    x7, x7, x16, ne
        stp     x4, x5, [x15, #64]
        stp     x6, x7, [x15, #80]

// Recode the scalars in wNAF form, width 5 for scalar and 8 for bscalar

        add     x0, digq
        add     x1, scalarq
        mov     x2, #5
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_recode)

        add     x0, digg
        add     x1, scalarg
        mov     x2, #8
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_recode)

// Compute the odd multiples P, 3 * P, ..., 15 * P in Jacobian form as
// successive sums with 2 * P, which is put in "tmp". Since P has order
// n_sm2, none of these additions is exceptional.

        add     x0, tmp
        add     x1, jtab
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_sm2_montjdouble)

        add     x0, jtab+JACSIZE*1
        add     x1, jtab
        add     x2, tmp
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_sm2_montjadd)

        add     x0, jtab+JACSIZE*2
        add     x1, jtab+JACSIZE*1
        add     x2, tmp
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_sm2_montjadd)

        add     x0, jtab+JACSIZE*3
        add     x1, jtab+JACSIZE*2
        add     x2, tmp
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_sm2_montjadd)

        add     x0, jtab+JACSIZE*4
        add     x1, jtab+JACSIZE*3
        add     x2, tmp
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_sm2_montjadd)

        add     x0, jtab+JACSIZE*5
        add     x1, jtab+JACSIZE*4
        add     x2, tmp
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_sm2_montjadd)

        add     x0, jtab+JACSIZE*6
        add     x1, jtab+JACSIZE*5
        add     x2, tmp
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_sm2_montjadd)

        add     x0, jtab+JACSIZE*7
        add     x1, jtab+JACSIZE*6
        add     x2, tmp
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_sm2_montjadd)
// Convert the table entries to affine form in "atab" with a single modular
// inversion (Montgomery's simultaneous inversion trick). All of them are
// finite, so all their z coordinates are nonzero. First compute the prefix
// products z_0 * ... * z_k for k = 1, ..., 7 (Montgomery multiplications).

        add     x0, prodz
        add     x1, jtab+2*NUMSIZE
        add     x2, jtab+JACSIZE*1+2*NUMSIZE
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, prodz+NUMSIZE*1
        add     x1, prodz
        add     x2, jtab+JACSIZE*2+2*NUMSIZE
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, prodz+NUMSIZE*2
        add     x1, prodz+NUMSIZE*1
        add     x2, jtab+JACSIZE*3+2*NUMSIZE
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, prodz+NUMSIZE*3
        add     x1, prodz+NUMSIZE*2
        add     x2, jtab+JACSIZE*4+2*NUMSIZE
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, prodz+NUMSIZE*4
        add     x1, prodz+NUMSIZE*3
        add     x2, jtab+JACSIZE*5+2*NUMSIZE
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, prodz+NUMSIZE*5
        add     x1, prodz+NUMSIZE*4
        add     x2, jtab+JACSIZE*6+2*NUMSIZE
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, prodz+NUMSIZE*6
        add     x1, prodz+NUMSIZE*5
        add     x2, jtab+JACSIZE*7+2*NUMSIZE
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)
// Invert the full product

        add     x0, invp
        add     x1, prodz+NUMSIZE*6
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montinv_sm2)

// Now for k = 7, ..., 1 get the inverse of z_k as invp * (z_0 * ... * z_{k-1})
// and update invp := invp * z_k, the inverse of z_0 * ... * z_{k-1}. Use the
// inverse of z_k to convert the table entry, x / z_k^2 and y / z_k^3.
// Finally convert the entry 0 the same way using invp = 1 / z_0.

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*5
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*7+2*NUMSIZE
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

// Convert entry 7

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, atab+AFFSIZE*7
        add     x1, jtab+JACSIZE*7
        add     x2, invz2
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, atab+AFFSIZE*7+NUMSIZE
        add     x1, jtab+JACSIZE*7+NUMSIZE
        add     x2, invz3
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*4
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*6+2*NUMSIZE
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

// Convert entry 6

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, atab+AFFSIZE*6
        add     x1, jtab+JACSIZE*6
        add     x2, invz2
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, atab+AFFSIZE*6+NUMSIZE
        add     x1, jtab+JACSIZE*6+NUMSIZE
        add     x2, invz3
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*3
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*5+2*NUMSIZE
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

// Convert entry 5

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, atab+AFFSIZE*5
        add     x1, jtab+JACSIZE*5
        add     x2, invz2
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, atab+AFFSIZE*5+NUMSIZE
        add     x1, jtab+JACSIZE*5+NUMSIZE
        add     x2, invz3
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*2
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*4+2*NUMSIZE
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

// Convert entry 4

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, atab+AFFSIZE*4
        add     x1, jtab+JACSIZE*4
        add     x2, invz2
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, atab+AFFSIZE*4+NUMSIZE
        add     x1, jtab+JACSIZE*4+NUMSIZE
        add     x2, invz3
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, invz
        add     x1, invp
        add     x2, prodz+NUMSIZE*1
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*3+2*NUMSIZE
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

// Convert entry 3

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, atab+AFFSIZE*3
        add     x1, jtab+JACSIZE*3
        add     x2, invz2
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, atab+AFFSIZE*3+NUMSIZE
        add     x1, jtab+JACSIZE*3+NUMSIZE
        add     x2, invz3
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, invz
        add     x1, invp
        add     x2, prodz
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*2+2*NUMSIZE
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

// Convert entry 2

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, atab+AFFSIZE*2
        add     x1, jtab+JACSIZE*2
        add     x2, invz2
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, atab+AFFSIZE*2+NUMSIZE
        add     x1, jtab+JACSIZE*2+NUMSIZE
        add     x2, invz3
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, invz
        add     x1, invp
        add     x2, jtab+2*NUMSIZE
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, invp
        add     x1, invp
        add     x2, jtab+JACSIZE*1+2*NUMSIZE
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

// Convert entry 1

        add     x0, invz2
        add     x1, invz
        add     x2, invz
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, invz3
        add     x1, invz2
        add     x2, invz
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, atab+AFFSIZE*1
        add     x1, jtab+JACSIZE*1
        add     x2, invz2
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, atab+AFFSIZE*1+NUMSIZE
        add     x1, jtab+JACSIZE*1+NUMSIZE
        add     x2, invz3
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

// Convert entry 0

        add     x0, invz2
        add     x1, invp
        add     x2, invp
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, invz3
        add     x1, invz2
        add     x2, invp
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, atab
        add     x1, jtab
        add     x2, invz2
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        add     x0, atab+NUMSIZE
        add     x1, jtab+NUMSIZE
        add     x2, invz3
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)
// Initialize the accumulator to the point at infinity (all zeros)

        stp     xzr, xzr, [acc]
        stp     xzr, xzr, [acc+16]
        stp     xzr, xzr, [acc+32]
        stp     xzr, xzr, [acc+48]
        stp     xzr, xzr, [acc+64]
        stp     xzr, xzr, [acc+80]

// Main loop over the digit positions from the top, j = 256, ..., 0: double
// the accumulator, then add the signed table entries for the two digits
// at position j (if they are nonzero) with checked mixed additions.

        mov     j, #256

Lsm2_montjscalarmuldouble_VARIABLE_TIME_mainloop:
        add     x0, acc
        add     x1, acc
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_sm2_montjdouble)

        add     x0, digq
        ldrsb   x1, [x0, j]
        cbz     x1, Lsm2_montjscalarmuldouble_VARIABLE_TIME_skipq
        add     x0, atab
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_addchk)
Lsm2_montjscalarmuldouble_VARIABLE_TIME_skipq:

        add     x0, digg
        ldrsb   x1, [x0, j]
        cbz     x1, Lsm2_montjscalarmuldouble_VARIABLE_TIME_skipg
        mov     x0, gtab
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_addchk)
Lsm2_montjscalarmuldouble_VARIABLE_TIME_skipg:

        subs    j, j, #1
        bcs     Lsm2_montjscalarmuldouble_VARIABLE_TIME_mainloop

// Copy the result to the output

        ldp     x0, x1, [acc]
        stp     x0, x1, [res]
        ldp     x0, x1, [acc+16]
        stp     x0, x1, [res, #16]
        ldp     x0, x1, [acc+32]
        stp     x0, x1, [res, #32]
        ldp     x0, x1, [acc+48]
        stp     x0, x1, [res, #48]
        ldp     x0, x1, [acc+64]
        stp     x0, x1, [res, #64]
        ldp     x0, x1, [acc+80]
        stp     x0, x1, [res, #80]

// Restore stack and registers and return

        CFI_INC_SP(NSPACE)
        CFI_POP2(x25,x30)
        CFI_POP2(x23,x24)
        CFI_POP2(x21,x22)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(sm2_montjscalarmuldouble_VARIABLE_TIME)

// ----------------------------------------------------------------------------
// Local subroutine: wNAF recoding of a scalar k < 2^256. X0 points at the
// output, 257 signed bytes d_0, ..., d_256; X1 at k as 5 words, the top one
// zero; X2 is the width w (2 <= w <= 8). The digits are each zero or odd
// with |d_i| < 2^(w-1), and k = sum_i d_i * 2^i. A window "win" of bits of
// the remaining number (between 0 and 2^w) is kept: if it is odd the digit
// is its signed residue mod 2^w and the window becomes 0 or 2^w, otherwise
// the digit is 0; then it is halved and the next bit of k added at the top.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_recode)

Lsm2_montjscalarmuldouble_VARIABLE_TIME_recode:
        CFI_START
        mov     x3, #1
        lsl     x4, x3, x2
        sub     x5, x2, #1
        lsl     x5, x3, x5
        sub     x6, x4, #1
        ldr     x7, [x1]
        and     x7, x7, x6
        mov     x8, xzr

Lsm2_montjscalarmuldouble_VARIABLE_TIME_recode_loop:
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
        cmp     x8, #257
        bne     Lsm2_montjscalarmuldouble_VARIABLE_TIME_recode_loop
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_recode)

// ----------------------------------------------------------------------------
// Local subroutine: checked mixed addition acc := acc + T or acc - T, where
// X0 points at an affine table whose entry i (at X0 + 64 * i) is (2 * i + 1)
// times some point, X1 is a nonzero odd digit d, and T is the entry
// (|d| - 1) / 2, subtracted if d < 0. All cases are handled (in variable
// time): the mixed addition gives z = 0 exactly when acc = T or acc = -T,
// and those two cases are distinguished by comparing the y coordinates.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_addchk)

Lsm2_montjscalarmuldouble_VARIABLE_TIME_addchk:
        CFI_START
        CFI_PUSH1Z(x30)

// Point at the table entry, X0 + 64 * (|d| >> 1)

        cmp     x1, xzr
        cneg    x2, x1, mi
        lsr     x2, x2, #1
        add     x0, x0, x2, lsl #6

// Copy it to "tabent", with y replaced by p_sm2 - y if d < 0

        ldp     x2, x3, [x0]
        stp     x2, x3, [tabent_c]
        ldp     x2, x3, [x0, #16]
        stp     x2, x3, [tabent_c+16]

        ldp     x2, x3, [x0, #32]
        ldp     x4, x5, [x0, #48]
        mov     x12, #0xffffffffffffffff
        subs    x8, x12, x2
        mov     x9, #0xffffffff00000000
        sbcs    x9, x9, x3
        sbcs    x10, x12, x4
        mov     x11, #0xfffffffeffffffff
        sbcs    x11, x11, x5
        cmp     x1, xzr
        csel    x2, x8, x2, mi
        csel    x3, x9, x3, mi
        csel    x4, x10, x4, mi
        csel    x5, x11, x5, mi
        stp     x2, x3, [tabent_c+32]
        stp     x4, x5, [tabent_c+48]

// Mixed addition tmp := acc + tabent

        add     x0, tmp_c
        add     x1, acc_c
        add     x2, tabent_c
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_sm2_montjmixadd)

// If its z coordinate is nonzero, it is the sum: copy it to acc

        ldp     x0, x1, [tmp_c+64]
        ldp     x2, x3, [tmp_c+80]
        orr     x0, x0, x1
        orr     x2, x2, x3
        orr     x0, x0, x2
        cbnz    x0, Lsm2_montjscalarmuldouble_VARIABLE_TIME_addchk_copy

// Otherwise acc = T or acc = -T. If y(acc) = y(T) * z(acc)^3 then acc = T
// and the sum is 2 * acc, computed in place. Otherwise acc = -T and the sum
// is the point at infinity, which "tmp" already represents (z = 0).

        add     x0, zz2_c
        add     x1, acc_c+64
        add     x2, acc_c+64
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)
        add     x0, zz3_c
        add     x1, zz2_c
        add     x2, acc_c+64
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)
        add     x0, zz2_c
        add     x1, tabent_c+32
        add     x2, zz3_c
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

        ldp     x0, x1, [zz2_c]
        ldp     x2, x3, [acc_c+32]
        eor     x0, x0, x2
        eor     x1, x1, x3
        orr     x4, x0, x1
        ldp     x0, x1, [zz2_c+16]
        ldp     x2, x3, [acc_c+48]
        eor     x0, x0, x2
        eor     x1, x1, x3
        orr     x0, x0, x1
        orr     x4, x4, x0
        cbnz    x4, Lsm2_montjscalarmuldouble_VARIABLE_TIME_addchk_copy

        add     x0, acc_c
        add     x1, acc_c
        CFI_BL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_sm2_montjdouble)
        b       Lsm2_montjscalarmuldouble_VARIABLE_TIME_addchk_end

Lsm2_montjscalarmuldouble_VARIABLE_TIME_addchk_copy:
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
Lsm2_montjscalarmuldouble_VARIABLE_TIME_addchk_end:
        CFI_POP1Z(x30)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_addchk)

// Local copies of the library subroutines sm2_montjadd,
// sm2_montjdouble, sm2_montjmixadd, bignum_montinv_sm2 and
// bignum_montmul_sm2, in that order. They are the same instructions as
// the library code, so the proofs use the library theorems for them.

// Copy of sm2_montjadd

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_sm2_montjadd)

Lsm2_montjscalarmuldouble_VARIABLE_TIME_sm2_montjadd:
        CFI_START
        CFI_PUSH2(x19,x20)
        CFI_DEC_SP(224)
        mov     x17, x0
        mov     x19, x1
        mov     x20, x2
        ldp     x2, x3, [x19, #64]
        ldp     x4, x5, [x19, #80]
        umull   x15, w2, w2
        lsr     x11, x2, #32
        umull   x16, w11, w11
        umull   x11, w2, w11
        adds    x15, x15, x11, lsl #33
        lsr     x11, x11, #31
        adc     x16, x16, x11
        umull   x0, w3, w3
        lsr     x11, x3, #32
        umull   x1, w11, w11
        umull   x11, w3, w11
        mul     x12, x2, x3
        umulh   x13, x2, x3
        adds    x0, x0, x11, lsl #33
        lsr     x11, x11, #31
        adc     x1, x1, x11
        adds    x12, x12, x12
        adcs    x13, x13, x13
        adc     x1, x1, xzr
        adds    x16, x16, x12
        adcs    x0, x0, x13
        adc     x1, x1, xzr
        lsl     x12, x15, #32
        lsr     x11, x15, #32
        subs    x14, x12, x15
        sbc     x13, x11, xzr
        subs    x16, x16, x14
        sbcs    x0, x0, x13
        sbcs    x1, x1, x12
        sbc     x15, x15, x11
        lsl     x12, x16, #32
        lsr     x11, x16, #32
        subs    x14, x12, x16
        sbc     x13, x11, xzr
        subs    x0, x0, x14
        sbcs    x1, x1, x13
        sbcs    x15, x15, x12
        sbc     x16, x16, x11
        mul     x6, x2, x4
        mul     x14, x3, x5
        umulh   x8, x2, x4
        subs    x10, x2, x3
        cneg    x10, x10, lo
        csetm   x13, lo
        subs    x12, x5, x4
        cneg    x12, x12, lo
        mul     x11, x10, x12
        umulh   x12, x10, x12
        cinv    x13, x13, lo
        eor     x11, x11, x13
        eor     x12, x12, x13
        adds    x7, x6, x8
        adc     x8, x8, xzr
        umulh   x9, x3, x5
        adds    x7, x7, x14
        adcs    x8, x8, x9
        adc     x9, x9, xzr
        adds    x8, x8, x14
        adc     x9, x9, xzr
        cmn     x13, #1
        adcs    x7, x7, x11
        adcs    x8, x8, x12
        adc     x9, x9, x13
        adds    x6, x6, x6
        adcs    x7, x7, x7
        adcs    x8, x8, x8
        adcs    x9, x9, x9
        adc     x10, xzr, xzr
        adds    x6, x6, x0
        adcs    x7, x7, x1
        adcs    x8, x8, x15
        adcs    x9, x9, x16
        adc     x10, x10, xzr
        lsl     x12, x6, #32
        lsr     x11, x6, #32
        subs    x14, x12, x6
        sbc     x13, x11, xzr
        subs    x7, x7, x14
        sbcs    x8, x8, x13
        sbcs    x9, x9, x12
        sbc     x14, x6, x11
        adds    x10, x10, x14
        adc     x6, xzr, xzr
        lsl     x12, x7, #32
        lsr     x11, x7, #32
        subs    x14, x12, x7
        sbc     x13, x11, xzr
        subs    x8, x8, x14
        sbcs    x9, x9, x13
        sbcs    x10, x10, x12
        sbc     x14, x7, x11
        adds    x6, x6, x14
        adc     x7, xzr, xzr
        mul     x11, x4, x4
        adds    x8, x8, x11
        mul     x12, x5, x5
        umulh   x11, x4, x4
        adcs    x9, x9, x11
        adcs    x10, x10, x12
        umulh   x12, x5, x5
        adcs    x6, x6, x12
        adc     x7, x7, xzr
        mul     x11, x4, x5
        umulh   x12, x4, x5
        adds    x11, x11, x11
        adcs    x12, x12, x12
        adc     x13, xzr, xzr
        adds    x9, x9, x11
        adcs    x10, x10, x12
        adcs    x6, x6, x13
        adcs    x7, x7, xzr
        mov     x11, #-4294967296
        adds    x5, x8, #1
        sbcs    x11, x9, x11
        mov     x13, #-4294967297
        adcs    x12, x10, xzr
        sbcs    x13, x6, x13
        sbcs    xzr, x7, xzr
        csel    x8, x5, x8, hs
        csel    x9, x11, x9, hs
        csel    x10, x12, x10, hs
        csel    x6, x13, x6, hs
        stp     x8, x9, [sp, #0]
        stp     x10, x6, [sp, #16]
        ldp     x2, x3, [x20, #64]
        ldp     x4, x5, [x20, #80]
        umull   x15, w2, w2
        lsr     x11, x2, #32
        umull   x16, w11, w11
        umull   x11, w2, w11
        adds    x15, x15, x11, lsl #33
        lsr     x11, x11, #31
        adc     x16, x16, x11
        umull   x0, w3, w3
        lsr     x11, x3, #32
        umull   x1, w11, w11
        umull   x11, w3, w11
        mul     x12, x2, x3
        umulh   x13, x2, x3
        adds    x0, x0, x11, lsl #33
        lsr     x11, x11, #31
        adc     x1, x1, x11
        adds    x12, x12, x12
        adcs    x13, x13, x13
        adc     x1, x1, xzr
        adds    x16, x16, x12
        adcs    x0, x0, x13
        adc     x1, x1, xzr
        lsl     x12, x15, #32
        lsr     x11, x15, #32
        subs    x14, x12, x15
        sbc     x13, x11, xzr
        subs    x16, x16, x14
        sbcs    x0, x0, x13
        sbcs    x1, x1, x12
        sbc     x15, x15, x11
        lsl     x12, x16, #32
        lsr     x11, x16, #32
        subs    x14, x12, x16
        sbc     x13, x11, xzr
        subs    x0, x0, x14
        sbcs    x1, x1, x13
        sbcs    x15, x15, x12
        sbc     x16, x16, x11
        mul     x6, x2, x4
        mul     x14, x3, x5
        umulh   x8, x2, x4
        subs    x10, x2, x3
        cneg    x10, x10, lo
        csetm   x13, lo
        subs    x12, x5, x4
        cneg    x12, x12, lo
        mul     x11, x10, x12
        umulh   x12, x10, x12
        cinv    x13, x13, lo
        eor     x11, x11, x13
        eor     x12, x12, x13
        adds    x7, x6, x8
        adc     x8, x8, xzr
        umulh   x9, x3, x5
        adds    x7, x7, x14
        adcs    x8, x8, x9
        adc     x9, x9, xzr
        adds    x8, x8, x14
        adc     x9, x9, xzr
        cmn     x13, #1
        adcs    x7, x7, x11
        adcs    x8, x8, x12
        adc     x9, x9, x13
        adds    x6, x6, x6
        adcs    x7, x7, x7
        adcs    x8, x8, x8
        adcs    x9, x9, x9
        adc     x10, xzr, xzr
        adds    x6, x6, x0
        adcs    x7, x7, x1
        adcs    x8, x8, x15
        adcs    x9, x9, x16
        adc     x10, x10, xzr
        lsl     x12, x6, #32
        lsr     x11, x6, #32
        subs    x14, x12, x6
        sbc     x13, x11, xzr
        subs    x7, x7, x14
        sbcs    x8, x8, x13
        sbcs    x9, x9, x12
        sbc     x14, x6, x11
        adds    x10, x10, x14
        adc     x6, xzr, xzr
        lsl     x12, x7, #32
        lsr     x11, x7, #32
        subs    x14, x12, x7
        sbc     x13, x11, xzr
        subs    x8, x8, x14
        sbcs    x9, x9, x13
        sbcs    x10, x10, x12
        sbc     x14, x7, x11
        adds    x6, x6, x14
        adc     x7, xzr, xzr
        mul     x11, x4, x4
        adds    x8, x8, x11
        mul     x12, x5, x5
        umulh   x11, x4, x4
        adcs    x9, x9, x11
        adcs    x10, x10, x12
        umulh   x12, x5, x5
        adcs    x6, x6, x12
        adc     x7, x7, xzr
        mul     x11, x4, x5
        umulh   x12, x4, x5
        adds    x11, x11, x11
        adcs    x12, x12, x12
        adc     x13, xzr, xzr
        adds    x9, x9, x11
        adcs    x10, x10, x12
        adcs    x6, x6, x13
        adcs    x7, x7, xzr
        mov     x11, #-4294967296
        adds    x5, x8, #1
        sbcs    x11, x9, x11
        mov     x13, #-4294967297
        adcs    x12, x10, xzr
        sbcs    x13, x6, x13
        sbcs    xzr, x7, xzr
        csel    x8, x5, x8, hs
        csel    x9, x11, x9, hs
        csel    x10, x12, x10, hs
        csel    x6, x13, x6, hs
        stp     x8, x9, [sp, #160]
        stp     x10, x6, [sp, #176]
        ldp     x3, x4, [x20, #64]
        ldp     x5, x6, [x20, #80]
        ldp     x7, x8, [x19, #32]
        ldp     x9, x10, [x19, #48]
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x3, x4
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        stp     x13, x14, [sp, #192]
        stp     x11, x12, [sp, #208]
        mul     x11, x5, x9
        mul     x13, x6, x10
        umulh   x12, x5, x9
        adds    x16, x11, x13
        umulh   x14, x6, x10
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x5, x6
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x10, x9
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        subs    x3, x5, x3
        sbcs    x4, x6, x4
        ngc     x5, xzr
        cmn     x5, #1
        eor     x3, x3, x5
        adcs    x3, x3, xzr
        eor     x4, x4, x5
        adcs    x4, x4, xzr
        subs    x7, x7, x9
        sbcs    x8, x8, x10
        ngc     x9, xzr
        cmn     x9, #1
        eor     x7, x7, x9
        adcs    x7, x7, xzr
        eor     x8, x8, x9
        adcs    x8, x8, xzr
        eor     x10, x5, x9
        ldp     x15, x1, [sp, #192]
        adds    x15, x11, x15
        adcs    x1, x12, x1
        ldp     x5, x9, [sp, #208]
        adcs    x5, x13, x5
        adcs    x9, x14, x9
        adc     x2, xzr, xzr
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        cneg    x3, x3, lo
        csetm   x4, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x3, x0
        umulh   x0, x3, x0
        cinv    x4, x4, lo
        eor     x16, x16, x4
        eor     x0, x0, x4
        cmn     x4, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x4
        cmn     x10, #1
        eor     x11, x11, x10
        adcs    x11, x11, x15
        eor     x12, x12, x10
        adcs    x12, x12, x1
        eor     x13, x13, x10
        adcs    x13, x13, x5
        eor     x14, x14, x10
        adcs    x14, x14, x9
        adcs    x3, x2, x10
        adcs    x4, x10, xzr
        adc     x10, x10, xzr
        adds    x13, x13, x15
        adcs    x14, x14, x1
        adcs    x3, x3, x5
        adcs    x4, x4, x9
        adc     x10, x10, x2
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        adds    x3, x3, x11
        adcs    x4, x4, x12
        adc     x10, x10, xzr
        add     x2, x10, #1
        lsl     x15, x2, #32
        sub     x16, x15, x2
        adds    x13, x13, x2
        adcs    x14, x14, x16
        adcs    x3, x3, xzr
        adcs    x4, x4, x15
        csetm   x7, lo
        adds    x13, x13, x7
        and     x16, x7, #0xffffffff00000000
        adcs    x14, x14, x16
        adcs    x3, x3, x7
        and     x15, x7, #0xfffffffeffffffff
        adc     x4, x4, x15
        stp     x13, x14, [sp, #192]
        stp     x3, x4, [sp, #208]
        ldp     x3, x4, [x19, #64]
        ldp     x5, x6, [x19, #80]
        ldp     x7, x8, [x20, #32]
        ldp     x9, x10, [x20, #48]
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x3, x4
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        stp     x13, x14, [sp, #32]
        stp     x11, x12, [sp, #48]
        mul     x11, x5, x9
        mul     x13, x6, x10
        umulh   x12, x5, x9
        adds    x16, x11, x13
        umulh   x14, x6, x10
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x5, x6
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x10, x9
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        subs    x3, x5, x3
        sbcs    x4, x6, x4
        ngc     x5, xzr
        cmn     x5, #1
        eor     x3, x3, x5
        adcs    x3, x3, xzr
        eor     x4, x4, x5
        adcs    x4, x4, xzr
        subs    x7, x7, x9
        sbcs    x8, x8, x10
        ngc     x9, xzr
        cmn     x9, #1
        eor     x7, x7, x9
        adcs    x7, x7, xzr
        eor     x8, x8, x9
        adcs    x8, x8, xzr
        eor     x10, x5, x9
        ldp     x15, x1, [sp, #32]
        adds    x15, x11, x15
        adcs    x1, x12, x1
        ldp     x5, x9, [sp, #48]
        adcs    x5, x13, x5
        adcs    x9, x14, x9
        adc     x2, xzr, xzr
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        cneg    x3, x3, lo
        csetm   x4, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x3, x0
        umulh   x0, x3, x0
        cinv    x4, x4, lo
        eor     x16, x16, x4
        eor     x0, x0, x4
        cmn     x4, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x4
        cmn     x10, #1
        eor     x11, x11, x10
        adcs    x11, x11, x15
        eor     x12, x12, x10
        adcs    x12, x12, x1
        eor     x13, x13, x10
        adcs    x13, x13, x5
        eor     x14, x14, x10
        adcs    x14, x14, x9
        adcs    x3, x2, x10
        adcs    x4, x10, xzr
        adc     x10, x10, xzr
        adds    x13, x13, x15
        adcs    x14, x14, x1
        adcs    x3, x3, x5
        adcs    x4, x4, x9
        adc     x10, x10, x2
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        adds    x3, x3, x11
        adcs    x4, x4, x12
        adc     x10, x10, xzr
        add     x2, x10, #1
        lsl     x15, x2, #32
        sub     x16, x15, x2
        adds    x13, x13, x2
        adcs    x14, x14, x16
        adcs    x3, x3, xzr
        adcs    x4, x4, x15
        csetm   x7, lo
        adds    x13, x13, x7
        and     x16, x7, #0xffffffff00000000
        adcs    x14, x14, x16
        adcs    x3, x3, x7
        and     x15, x7, #0xfffffffeffffffff
        adc     x4, x4, x15
        stp     x13, x14, [sp, #32]
        stp     x3, x4, [sp, #48]
        ldp     x3, x4, [sp, #0]
        ldp     x5, x6, [sp, #16]
        ldp     x7, x8, [x20]
        ldp     x9, x10, [x20, #16]
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x3, x4
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        stp     x13, x14, [sp, #64]
        stp     x11, x12, [sp, #80]
        mul     x11, x5, x9
        mul     x13, x6, x10
        umulh   x12, x5, x9
        adds    x16, x11, x13
        umulh   x14, x6, x10
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x5, x6
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x10, x9
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        subs    x3, x5, x3
        sbcs    x4, x6, x4
        ngc     x5, xzr
        cmn     x5, #1
        eor     x3, x3, x5
        adcs    x3, x3, xzr
        eor     x4, x4, x5
        adcs    x4, x4, xzr
        subs    x7, x7, x9
        sbcs    x8, x8, x10
        ngc     x9, xzr
        cmn     x9, #1
        eor     x7, x7, x9
        adcs    x7, x7, xzr
        eor     x8, x8, x9
        adcs    x8, x8, xzr
        eor     x10, x5, x9
        ldp     x15, x1, [sp, #64]
        adds    x15, x11, x15
        adcs    x1, x12, x1
        ldp     x5, x9, [sp, #80]
        adcs    x5, x13, x5
        adcs    x9, x14, x9
        adc     x2, xzr, xzr
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        cneg    x3, x3, lo
        csetm   x4, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x3, x0
        umulh   x0, x3, x0
        cinv    x4, x4, lo
        eor     x16, x16, x4
        eor     x0, x0, x4
        cmn     x4, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x4
        cmn     x10, #1
        eor     x11, x11, x10
        adcs    x11, x11, x15
        eor     x12, x12, x10
        adcs    x12, x12, x1
        eor     x13, x13, x10
        adcs    x13, x13, x5
        eor     x14, x14, x10
        adcs    x14, x14, x9
        adcs    x3, x2, x10
        adcs    x4, x10, xzr
        adc     x10, x10, xzr
        adds    x13, x13, x15
        adcs    x14, x14, x1
        adcs    x3, x3, x5
        adcs    x4, x4, x9
        adc     x10, x10, x2
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        adds    x3, x3, x11
        adcs    x4, x4, x12
        adc     x10, x10, xzr
        add     x2, x10, #1
        lsl     x15, x2, #32
        sub     x16, x15, x2
        adds    x13, x13, x2
        adcs    x14, x14, x16
        adcs    x3, x3, xzr
        adcs    x4, x4, x15
        csetm   x7, lo
        adds    x13, x13, x7
        and     x16, x7, #0xffffffff00000000
        adcs    x14, x14, x16
        adcs    x3, x3, x7
        and     x15, x7, #0xfffffffeffffffff
        adc     x4, x4, x15
        stp     x13, x14, [sp, #64]
        stp     x3, x4, [sp, #80]
        ldp     x3, x4, [sp, #160]
        ldp     x5, x6, [sp, #176]
        ldp     x7, x8, [x19]
        ldp     x9, x10, [x19, #16]
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x3, x4
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        stp     x13, x14, [sp, #128]
        stp     x11, x12, [sp, #144]
        mul     x11, x5, x9
        mul     x13, x6, x10
        umulh   x12, x5, x9
        adds    x16, x11, x13
        umulh   x14, x6, x10
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x5, x6
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x10, x9
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        subs    x3, x5, x3
        sbcs    x4, x6, x4
        ngc     x5, xzr
        cmn     x5, #1
        eor     x3, x3, x5
        adcs    x3, x3, xzr
        eor     x4, x4, x5
        adcs    x4, x4, xzr
        subs    x7, x7, x9
        sbcs    x8, x8, x10
        ngc     x9, xzr
        cmn     x9, #1
        eor     x7, x7, x9
        adcs    x7, x7, xzr
        eor     x8, x8, x9
        adcs    x8, x8, xzr
        eor     x10, x5, x9
        ldp     x15, x1, [sp, #128]
        adds    x15, x11, x15
        adcs    x1, x12, x1
        ldp     x5, x9, [sp, #144]
        adcs    x5, x13, x5
        adcs    x9, x14, x9
        adc     x2, xzr, xzr
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        cneg    x3, x3, lo
        csetm   x4, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x3, x0
        umulh   x0, x3, x0
        cinv    x4, x4, lo
        eor     x16, x16, x4
        eor     x0, x0, x4
        cmn     x4, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x4
        cmn     x10, #1
        eor     x11, x11, x10
        adcs    x11, x11, x15
        eor     x12, x12, x10
        adcs    x12, x12, x1
        eor     x13, x13, x10
        adcs    x13, x13, x5
        eor     x14, x14, x10
        adcs    x14, x14, x9
        adcs    x3, x2, x10
        adcs    x4, x10, xzr
        adc     x10, x10, xzr
        adds    x13, x13, x15
        adcs    x14, x14, x1
        adcs    x3, x3, x5
        adcs    x4, x4, x9
        adc     x10, x10, x2
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        adds    x3, x3, x11
        adcs    x4, x4, x12
        adc     x10, x10, xzr
        add     x2, x10, #1
        lsl     x15, x2, #32
        sub     x16, x15, x2
        adds    x13, x13, x2
        adcs    x14, x14, x16
        adcs    x3, x3, xzr
        adcs    x4, x4, x15
        csetm   x7, lo
        adds    x13, x13, x7
        and     x16, x7, #0xffffffff00000000
        adcs    x14, x14, x16
        adcs    x3, x3, x7
        and     x15, x7, #0xfffffffeffffffff
        adc     x4, x4, x15
        stp     x13, x14, [sp, #128]
        stp     x3, x4, [sp, #144]
        ldp     x3, x4, [sp, #0]
        ldp     x5, x6, [sp, #16]
        ldp     x7, x8, [sp, #32]
        ldp     x9, x10, [sp, #48]
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x3, x4
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        stp     x13, x14, [sp, #32]
        stp     x11, x12, [sp, #48]
        mul     x11, x5, x9
        mul     x13, x6, x10
        umulh   x12, x5, x9
        adds    x16, x11, x13
        umulh   x14, x6, x10
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x5, x6
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x10, x9
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        subs    x3, x5, x3
        sbcs    x4, x6, x4
        ngc     x5, xzr
        cmn     x5, #1
        eor     x3, x3, x5
        adcs    x3, x3, xzr
        eor     x4, x4, x5
        adcs    x4, x4, xzr
        subs    x7, x7, x9
        sbcs    x8, x8, x10
        ngc     x9, xzr
        cmn     x9, #1
        eor     x7, x7, x9
        adcs    x7, x7, xzr
        eor     x8, x8, x9
        adcs    x8, x8, xzr
        eor     x10, x5, x9
        ldp     x15, x1, [sp, #32]
        adds    x15, x11, x15
        adcs    x1, x12, x1
        ldp     x5, x9, [sp, #48]
        adcs    x5, x13, x5
        adcs    x9, x14, x9
        adc     x2, xzr, xzr
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        cneg    x3, x3, lo
        csetm   x4, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x3, x0
        umulh   x0, x3, x0
        cinv    x4, x4, lo
        eor     x16, x16, x4
        eor     x0, x0, x4
        cmn     x4, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x4
        cmn     x10, #1
        eor     x11, x11, x10
        adcs    x11, x11, x15
        eor     x12, x12, x10
        adcs    x12, x12, x1
        eor     x13, x13, x10
        adcs    x13, x13, x5
        eor     x14, x14, x10
        adcs    x14, x14, x9
        adcs    x3, x2, x10
        adcs    x4, x10, xzr
        adc     x10, x10, xzr
        adds    x13, x13, x15
        adcs    x14, x14, x1
        adcs    x3, x3, x5
        adcs    x4, x4, x9
        adc     x10, x10, x2
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        adds    x3, x3, x11
        adcs    x4, x4, x12
        adc     x10, x10, xzr
        add     x2, x10, #1
        lsl     x15, x2, #32
        sub     x16, x15, x2
        adds    x13, x13, x2
        adcs    x14, x14, x16
        adcs    x3, x3, xzr
        adcs    x4, x4, x15
        csetm   x7, lo
        adds    x13, x13, x7
        and     x16, x7, #0xffffffff00000000
        adcs    x14, x14, x16
        adcs    x3, x3, x7
        and     x15, x7, #0xfffffffeffffffff
        adc     x4, x4, x15
        stp     x13, x14, [sp, #32]
        stp     x3, x4, [sp, #48]
        ldp     x3, x4, [sp, #160]
        ldp     x5, x6, [sp, #176]
        ldp     x7, x8, [sp, #192]
        ldp     x9, x10, [sp, #208]
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x3, x4
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        stp     x13, x14, [sp, #192]
        stp     x11, x12, [sp, #208]
        mul     x11, x5, x9
        mul     x13, x6, x10
        umulh   x12, x5, x9
        adds    x16, x11, x13
        umulh   x14, x6, x10
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x5, x6
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x10, x9
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        subs    x3, x5, x3
        sbcs    x4, x6, x4
        ngc     x5, xzr
        cmn     x5, #1
        eor     x3, x3, x5
        adcs    x3, x3, xzr
        eor     x4, x4, x5
        adcs    x4, x4, xzr
        subs    x7, x7, x9
        sbcs    x8, x8, x10
        ngc     x9, xzr
        cmn     x9, #1
        eor     x7, x7, x9
        adcs    x7, x7, xzr
        eor     x8, x8, x9
        adcs    x8, x8, xzr
        eor     x10, x5, x9
        ldp     x15, x1, [sp, #192]
        adds    x15, x11, x15
        adcs    x1, x12, x1
        ldp     x5, x9, [sp, #208]
        adcs    x5, x13, x5
        adcs    x9, x14, x9
        adc     x2, xzr, xzr
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        cneg    x3, x3, lo
        csetm   x4, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x3, x0
        umulh   x0, x3, x0
        cinv    x4, x4, lo
        eor     x16, x16, x4
        eor     x0, x0, x4
        cmn     x4, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x4
        cmn     x10, #1
        eor     x11, x11, x10
        adcs    x11, x11, x15
        eor     x12, x12, x10
        adcs    x12, x12, x1
        eor     x13, x13, x10
        adcs    x13, x13, x5
        eor     x14, x14, x10
        adcs    x14, x14, x9
        adcs    x3, x2, x10
        adcs    x4, x10, xzr
        adc     x10, x10, xzr
        adds    x13, x13, x15
        adcs    x14, x14, x1
        adcs    x3, x3, x5
        adcs    x4, x4, x9
        adc     x10, x10, x2
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        adds    x3, x3, x11
        adcs    x4, x4, x12
        adc     x10, x10, xzr
        add     x2, x10, #1
        lsl     x15, x2, #32
        sub     x16, x15, x2
        adds    x13, x13, x2
        adcs    x14, x14, x16
        adcs    x3, x3, xzr
        adcs    x4, x4, x15
        csetm   x7, lo
        adds    x13, x13, x7
        and     x16, x7, #0xffffffff00000000
        adcs    x14, x14, x16
        adcs    x3, x3, x7
        and     x15, x7, #0xfffffffeffffffff
        adc     x4, x4, x15
        stp     x13, x14, [sp, #192]
        stp     x3, x4, [sp, #208]
        ldp     x5, x6, [sp, #64]
        ldp     x4, x3, [sp, #128]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #80]
        ldp     x4, x3, [sp, #144]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        csetm   x3, cc
        adds    x5, x5, x3
        and     x4, x3, #0xffffffff00000000
        adcs    x6, x6, x4
        adcs    x7, x7, x3
        and     x4, x3, #0xfffffffeffffffff
        adc     x8, x8, x4
        stp     x5, x6, [sp, #160]
        stp     x7, x8, [sp, #176]
        ldp     x5, x6, [sp, #32]
        ldp     x4, x3, [sp, #192]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #48]
        ldp     x4, x3, [sp, #208]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        csetm   x3, cc
        adds    x5, x5, x3
        and     x4, x3, #0xffffffff00000000
        adcs    x6, x6, x4
        adcs    x7, x7, x3
        and     x4, x3, #0xfffffffeffffffff
        adc     x8, x8, x4
        stp     x5, x6, [sp, #32]
        stp     x7, x8, [sp, #48]
        ldp     x2, x3, [sp, #160]
        ldp     x4, x5, [sp, #176]
        umull   x15, w2, w2
        lsr     x11, x2, #32
        umull   x16, w11, w11
        umull   x11, w2, w11
        adds    x15, x15, x11, lsl #33
        lsr     x11, x11, #31
        adc     x16, x16, x11
        umull   x0, w3, w3
        lsr     x11, x3, #32
        umull   x1, w11, w11
        umull   x11, w3, w11
        mul     x12, x2, x3
        umulh   x13, x2, x3
        adds    x0, x0, x11, lsl #33
        lsr     x11, x11, #31
        adc     x1, x1, x11
        adds    x12, x12, x12
        adcs    x13, x13, x13
        adc     x1, x1, xzr
        adds    x16, x16, x12
        adcs    x0, x0, x13
        adc     x1, x1, xzr
        lsl     x12, x15, #32
        lsr     x11, x15, #32
        subs    x14, x12, x15
        sbc     x13, x11, xzr
        subs    x16, x16, x14
        sbcs    x0, x0, x13
        sbcs    x1, x1, x12
        sbc     x15, x15, x11
        lsl     x12, x16, #32
        lsr     x11, x16, #32
        subs    x14, x12, x16
        sbc     x13, x11, xzr
        subs    x0, x0, x14
        sbcs    x1, x1, x13
        sbcs    x15, x15, x12
        sbc     x16, x16, x11
        mul     x6, x2, x4
        mul     x14, x3, x5
        umulh   x8, x2, x4
        subs    x10, x2, x3
        cneg    x10, x10, lo
        csetm   x13, lo
        subs    x12, x5, x4
        cneg    x12, x12, lo
        mul     x11, x10, x12
        umulh   x12, x10, x12
        cinv    x13, x13, lo
        eor     x11, x11, x13
        eor     x12, x12, x13
        adds    x7, x6, x8
        adc     x8, x8, xzr
        umulh   x9, x3, x5
        adds    x7, x7, x14
        adcs    x8, x8, x9
        adc     x9, x9, xzr
        adds    x8, x8, x14
        adc     x9, x9, xzr
        cmn     x13, #1
        adcs    x7, x7, x11
        adcs    x8, x8, x12
        adc     x9, x9, x13
        adds    x6, x6, x6
        adcs    x7, x7, x7
        adcs    x8, x8, x8
        adcs    x9, x9, x9
        adc     x10, xzr, xzr
        adds    x6, x6, x0
        adcs    x7, x7, x1
        adcs    x8, x8, x15
        adcs    x9, x9, x16
        adc     x10, x10, xzr
        lsl     x12, x6, #32
        lsr     x11, x6, #32
        subs    x14, x12, x6
        sbc     x13, x11, xzr
        subs    x7, x7, x14
        sbcs    x8, x8, x13
        sbcs    x9, x9, x12
        sbc     x14, x6, x11
        adds    x10, x10, x14
        adc     x6, xzr, xzr
        lsl     x12, x7, #32
        lsr     x11, x7, #32
        subs    x14, x12, x7
        sbc     x13, x11, xzr
        subs    x8, x8, x14
        sbcs    x9, x9, x13
        sbcs    x10, x10, x12
        sbc     x14, x7, x11
        adds    x6, x6, x14
        adc     x7, xzr, xzr
        mul     x11, x4, x4
        adds    x8, x8, x11
        mul     x12, x5, x5
        umulh   x11, x4, x4
        adcs    x9, x9, x11
        adcs    x10, x10, x12
        umulh   x12, x5, x5
        adcs    x6, x6, x12
        adc     x7, x7, xzr
        mul     x11, x4, x5
        umulh   x12, x4, x5
        adds    x11, x11, x11
        adcs    x12, x12, x12
        adc     x13, xzr, xzr
        adds    x9, x9, x11
        adcs    x10, x10, x12
        adcs    x6, x6, x13
        adcs    x7, x7, xzr
        mov     x11, #-4294967296
        adds    x5, x8, #1
        sbcs    x11, x9, x11
        mov     x13, #-4294967297
        adcs    x12, x10, xzr
        sbcs    x13, x6, x13
        sbcs    xzr, x7, xzr
        csel    x8, x5, x8, hs
        csel    x9, x11, x9, hs
        csel    x10, x12, x10, hs
        csel    x6, x13, x6, hs
        stp     x8, x9, [sp, #96]
        stp     x10, x6, [sp, #112]
        ldp     x2, x3, [sp, #32]
        ldp     x4, x5, [sp, #48]
        umull   x15, w2, w2
        lsr     x11, x2, #32
        umull   x16, w11, w11
        umull   x11, w2, w11
        adds    x15, x15, x11, lsl #33
        lsr     x11, x11, #31
        adc     x16, x16, x11
        umull   x0, w3, w3
        lsr     x11, x3, #32
        umull   x1, w11, w11
        umull   x11, w3, w11
        mul     x12, x2, x3
        umulh   x13, x2, x3
        adds    x0, x0, x11, lsl #33
        lsr     x11, x11, #31
        adc     x1, x1, x11
        adds    x12, x12, x12
        adcs    x13, x13, x13
        adc     x1, x1, xzr
        adds    x16, x16, x12
        adcs    x0, x0, x13
        adc     x1, x1, xzr
        lsl     x12, x15, #32
        lsr     x11, x15, #32
        subs    x14, x12, x15
        sbc     x13, x11, xzr
        subs    x16, x16, x14
        sbcs    x0, x0, x13
        sbcs    x1, x1, x12
        sbc     x15, x15, x11
        lsl     x12, x16, #32
        lsr     x11, x16, #32
        subs    x14, x12, x16
        sbc     x13, x11, xzr
        subs    x0, x0, x14
        sbcs    x1, x1, x13
        sbcs    x15, x15, x12
        sbc     x16, x16, x11
        mul     x6, x2, x4
        mul     x14, x3, x5
        umulh   x8, x2, x4
        subs    x10, x2, x3
        cneg    x10, x10, lo
        csetm   x13, lo
        subs    x12, x5, x4
        cneg    x12, x12, lo
        mul     x11, x10, x12
        umulh   x12, x10, x12
        cinv    x13, x13, lo
        eor     x11, x11, x13
        eor     x12, x12, x13
        adds    x7, x6, x8
        adc     x8, x8, xzr
        umulh   x9, x3, x5
        adds    x7, x7, x14
        adcs    x8, x8, x9
        adc     x9, x9, xzr
        adds    x8, x8, x14
        adc     x9, x9, xzr
        cmn     x13, #1
        adcs    x7, x7, x11
        adcs    x8, x8, x12
        adc     x9, x9, x13
        adds    x6, x6, x6
        adcs    x7, x7, x7
        adcs    x8, x8, x8
        adcs    x9, x9, x9
        adc     x10, xzr, xzr
        adds    x6, x6, x0
        adcs    x7, x7, x1
        adcs    x8, x8, x15
        adcs    x9, x9, x16
        adc     x10, x10, xzr
        lsl     x12, x6, #32
        lsr     x11, x6, #32
        subs    x14, x12, x6
        sbc     x13, x11, xzr
        subs    x7, x7, x14
        sbcs    x8, x8, x13
        sbcs    x9, x9, x12
        sbc     x14, x6, x11
        adds    x10, x10, x14
        adc     x6, xzr, xzr
        lsl     x12, x7, #32
        lsr     x11, x7, #32
        subs    x14, x12, x7
        sbc     x13, x11, xzr
        subs    x8, x8, x14
        sbcs    x9, x9, x13
        sbcs    x10, x10, x12
        sbc     x14, x7, x11
        adds    x6, x6, x14
        adc     x7, xzr, xzr
        mul     x11, x4, x4
        adds    x8, x8, x11
        mul     x12, x5, x5
        umulh   x11, x4, x4
        adcs    x9, x9, x11
        adcs    x10, x10, x12
        umulh   x12, x5, x5
        adcs    x6, x6, x12
        adc     x7, x7, xzr
        mul     x11, x4, x5
        umulh   x12, x4, x5
        adds    x11, x11, x11
        adcs    x12, x12, x12
        adc     x13, xzr, xzr
        adds    x9, x9, x11
        adcs    x10, x10, x12
        adcs    x6, x6, x13
        adcs    x7, x7, xzr
        mov     x11, #-4294967296
        adds    x5, x8, #1
        sbcs    x11, x9, x11
        mov     x13, #-4294967297
        adcs    x12, x10, xzr
        sbcs    x13, x6, x13
        sbcs    xzr, x7, xzr
        csel    x8, x5, x8, hs
        csel    x9, x11, x9, hs
        csel    x10, x12, x10, hs
        csel    x6, x13, x6, hs
        stp     x8, x9, [sp, #0]
        stp     x10, x6, [sp, #16]
        ldp     x3, x4, [sp, #96]
        ldp     x5, x6, [sp, #112]
        ldp     x7, x8, [sp, #128]
        ldp     x9, x10, [sp, #144]
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x3, x4
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        stp     x13, x14, [sp, #128]
        stp     x11, x12, [sp, #144]
        mul     x11, x5, x9
        mul     x13, x6, x10
        umulh   x12, x5, x9
        adds    x16, x11, x13
        umulh   x14, x6, x10
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x5, x6
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x10, x9
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        subs    x3, x5, x3
        sbcs    x4, x6, x4
        ngc     x5, xzr
        cmn     x5, #1
        eor     x3, x3, x5
        adcs    x3, x3, xzr
        eor     x4, x4, x5
        adcs    x4, x4, xzr
        subs    x7, x7, x9
        sbcs    x8, x8, x10
        ngc     x9, xzr
        cmn     x9, #1
        eor     x7, x7, x9
        adcs    x7, x7, xzr
        eor     x8, x8, x9
        adcs    x8, x8, xzr
        eor     x10, x5, x9
        ldp     x15, x1, [sp, #128]
        adds    x15, x11, x15
        adcs    x1, x12, x1
        ldp     x5, x9, [sp, #144]
        adcs    x5, x13, x5
        adcs    x9, x14, x9
        adc     x2, xzr, xzr
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        cneg    x3, x3, lo
        csetm   x4, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x3, x0
        umulh   x0, x3, x0
        cinv    x4, x4, lo
        eor     x16, x16, x4
        eor     x0, x0, x4
        cmn     x4, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x4
        cmn     x10, #1
        eor     x11, x11, x10
        adcs    x11, x11, x15
        eor     x12, x12, x10
        adcs    x12, x12, x1
        eor     x13, x13, x10
        adcs    x13, x13, x5
        eor     x14, x14, x10
        adcs    x14, x14, x9
        adcs    x3, x2, x10
        adcs    x4, x10, xzr
        adc     x10, x10, xzr
        adds    x13, x13, x15
        adcs    x14, x14, x1
        adcs    x3, x3, x5
        adcs    x4, x4, x9
        adc     x10, x10, x2
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        adds    x3, x3, x11
        adcs    x4, x4, x12
        adc     x10, x10, xzr
        add     x2, x10, #1
        lsl     x15, x2, #32
        sub     x16, x15, x2
        adds    x13, x13, x2
        adcs    x14, x14, x16
        adcs    x3, x3, xzr
        adcs    x4, x4, x15
        csetm   x7, lo
        adds    x13, x13, x7
        and     x16, x7, #0xffffffff00000000
        adcs    x14, x14, x16
        adcs    x3, x3, x7
        and     x15, x7, #0xfffffffeffffffff
        adc     x4, x4, x15
        stp     x13, x14, [sp, #128]
        stp     x3, x4, [sp, #144]
        ldp     x3, x4, [sp, #96]
        ldp     x5, x6, [sp, #112]
        ldp     x7, x8, [sp, #64]
        ldp     x9, x10, [sp, #80]
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x3, x4
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        stp     x13, x14, [sp, #64]
        stp     x11, x12, [sp, #80]
        mul     x11, x5, x9
        mul     x13, x6, x10
        umulh   x12, x5, x9
        adds    x16, x11, x13
        umulh   x14, x6, x10
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x5, x6
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x10, x9
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        subs    x3, x5, x3
        sbcs    x4, x6, x4
        ngc     x5, xzr
        cmn     x5, #1
        eor     x3, x3, x5
        adcs    x3, x3, xzr
        eor     x4, x4, x5
        adcs    x4, x4, xzr
        subs    x7, x7, x9
        sbcs    x8, x8, x10
        ngc     x9, xzr
        cmn     x9, #1
        eor     x7, x7, x9
        adcs    x7, x7, xzr
        eor     x8, x8, x9
        adcs    x8, x8, xzr
        eor     x10, x5, x9
        ldp     x15, x1, [sp, #64]
        adds    x15, x11, x15
        adcs    x1, x12, x1
        ldp     x5, x9, [sp, #80]
        adcs    x5, x13, x5
        adcs    x9, x14, x9
        adc     x2, xzr, xzr
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        cneg    x3, x3, lo
        csetm   x4, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x3, x0
        umulh   x0, x3, x0
        cinv    x4, x4, lo
        eor     x16, x16, x4
        eor     x0, x0, x4
        cmn     x4, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x4
        cmn     x10, #1
        eor     x11, x11, x10
        adcs    x11, x11, x15
        eor     x12, x12, x10
        adcs    x12, x12, x1
        eor     x13, x13, x10
        adcs    x13, x13, x5
        eor     x14, x14, x10
        adcs    x14, x14, x9
        adcs    x3, x2, x10
        adcs    x4, x10, xzr
        adc     x10, x10, xzr
        adds    x13, x13, x15
        adcs    x14, x14, x1
        adcs    x3, x3, x5
        adcs    x4, x4, x9
        adc     x10, x10, x2
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        adds    x3, x3, x11
        adcs    x4, x4, x12
        adc     x10, x10, xzr
        add     x2, x10, #1
        lsl     x15, x2, #32
        sub     x16, x15, x2
        adds    x13, x13, x2
        adcs    x14, x14, x16
        adcs    x3, x3, xzr
        adcs    x4, x4, x15
        csetm   x7, lo
        adds    x13, x13, x7
        and     x16, x7, #0xffffffff00000000
        adcs    x14, x14, x16
        adcs    x3, x3, x7
        and     x15, x7, #0xfffffffeffffffff
        adc     x4, x4, x15
        stp     x13, x14, [sp, #64]
        stp     x3, x4, [sp, #80]
        ldp     x5, x6, [sp, #0]
        ldp     x4, x3, [sp, #128]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #16]
        ldp     x4, x3, [sp, #144]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        csetm   x3, cc
        adds    x5, x5, x3
        and     x4, x3, #0xffffffff00000000
        adcs    x6, x6, x4
        adcs    x7, x7, x3
        and     x4, x3, #0xfffffffeffffffff
        adc     x8, x8, x4
        stp     x5, x6, [sp, #0]
        stp     x7, x8, [sp, #16]
        ldp     x5, x6, [sp, #64]
        ldp     x4, x3, [sp, #128]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #80]
        ldp     x4, x3, [sp, #144]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        csetm   x3, cc
        adds    x5, x5, x3
        and     x4, x3, #0xffffffff00000000
        adcs    x6, x6, x4
        adcs    x7, x7, x3
        and     x4, x3, #0xfffffffeffffffff
        adc     x8, x8, x4
        stp     x5, x6, [sp, #96]
        stp     x7, x8, [sp, #112]
        ldp     x3, x4, [sp, #160]
        ldp     x5, x6, [sp, #176]
        ldp     x7, x8, [x19, #64]
        ldp     x9, x10, [x19, #80]
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x3, x4
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        stp     x13, x14, [sp, #160]
        stp     x11, x12, [sp, #176]
        mul     x11, x5, x9
        mul     x13, x6, x10
        umulh   x12, x5, x9
        adds    x16, x11, x13
        umulh   x14, x6, x10
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x5, x6
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x10, x9
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        subs    x3, x5, x3
        sbcs    x4, x6, x4
        ngc     x5, xzr
        cmn     x5, #1
        eor     x3, x3, x5
        adcs    x3, x3, xzr
        eor     x4, x4, x5
        adcs    x4, x4, xzr
        subs    x7, x7, x9
        sbcs    x8, x8, x10
        ngc     x9, xzr
        cmn     x9, #1
        eor     x7, x7, x9
        adcs    x7, x7, xzr
        eor     x8, x8, x9
        adcs    x8, x8, xzr
        eor     x10, x5, x9
        ldp     x15, x1, [sp, #160]
        adds    x15, x11, x15
        adcs    x1, x12, x1
        ldp     x5, x9, [sp, #176]
        adcs    x5, x13, x5
        adcs    x9, x14, x9
        adc     x2, xzr, xzr
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        cneg    x3, x3, lo
        csetm   x4, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x3, x0
        umulh   x0, x3, x0
        cinv    x4, x4, lo
        eor     x16, x16, x4
        eor     x0, x0, x4
        cmn     x4, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x4
        cmn     x10, #1
        eor     x11, x11, x10
        adcs    x11, x11, x15
        eor     x12, x12, x10
        adcs    x12, x12, x1
        eor     x13, x13, x10
        adcs    x13, x13, x5
        eor     x14, x14, x10
        adcs    x14, x14, x9
        adcs    x3, x2, x10
        adcs    x4, x10, xzr
        adc     x10, x10, xzr
        adds    x13, x13, x15
        adcs    x14, x14, x1
        adcs    x3, x3, x5
        adcs    x4, x4, x9
        adc     x10, x10, x2
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        adds    x3, x3, x11
        adcs    x4, x4, x12
        adc     x10, x10, xzr
        add     x2, x10, #1
        lsl     x15, x2, #32
        sub     x16, x15, x2
        adds    x13, x13, x2
        adcs    x14, x14, x16
        adcs    x3, x3, xzr
        adcs    x4, x4, x15
        csetm   x7, lo
        adds    x13, x13, x7
        and     x16, x7, #0xffffffff00000000
        adcs    x14, x14, x16
        adcs    x3, x3, x7
        and     x15, x7, #0xfffffffeffffffff
        adc     x4, x4, x15
        stp     x13, x14, [sp, #160]
        stp     x3, x4, [sp, #176]
        ldp     x5, x6, [sp, #0]
        ldp     x4, x3, [sp, #64]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #16]
        ldp     x4, x3, [sp, #80]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        csetm   x3, cc
        adds    x5, x5, x3
        and     x4, x3, #0xffffffff00000000
        adcs    x6, x6, x4
        adcs    x7, x7, x3
        and     x4, x3, #0xfffffffeffffffff
        adc     x8, x8, x4
        stp     x5, x6, [sp, #0]
        stp     x7, x8, [sp, #16]
        ldp     x5, x6, [sp, #128]
        ldp     x4, x3, [sp, #0]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #144]
        ldp     x4, x3, [sp, #16]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        csetm   x3, cc
        adds    x5, x5, x3
        and     x4, x3, #0xffffffff00000000
        adcs    x6, x6, x4
        adcs    x7, x7, x3
        and     x4, x3, #0xfffffffeffffffff
        adc     x8, x8, x4
        stp     x5, x6, [sp, #128]
        stp     x7, x8, [sp, #144]
        ldp     x3, x4, [sp, #96]
        ldp     x5, x6, [sp, #112]
        ldp     x7, x8, [sp, #192]
        ldp     x9, x10, [sp, #208]
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x3, x4
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        stp     x13, x14, [sp, #96]
        stp     x11, x12, [sp, #112]
        mul     x11, x5, x9
        mul     x13, x6, x10
        umulh   x12, x5, x9
        adds    x16, x11, x13
        umulh   x14, x6, x10
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x5, x6
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x10, x9
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        subs    x3, x5, x3
        sbcs    x4, x6, x4
        ngc     x5, xzr
        cmn     x5, #1
        eor     x3, x3, x5
        adcs    x3, x3, xzr
        eor     x4, x4, x5
        adcs    x4, x4, xzr
        subs    x7, x7, x9
        sbcs    x8, x8, x10
        ngc     x9, xzr
        cmn     x9, #1
        eor     x7, x7, x9
        adcs    x7, x7, xzr
        eor     x8, x8, x9
        adcs    x8, x8, xzr
        eor     x10, x5, x9
        ldp     x15, x1, [sp, #96]
        adds    x15, x11, x15
        adcs    x1, x12, x1
        ldp     x5, x9, [sp, #112]
        adcs    x5, x13, x5
        adcs    x9, x14, x9
        adc     x2, xzr, xzr
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        cneg    x3, x3, lo
        csetm   x4, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x3, x0
        umulh   x0, x3, x0
        cinv    x4, x4, lo
        eor     x16, x16, x4
        eor     x0, x0, x4
        cmn     x4, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x4
        cmn     x10, #1
        eor     x11, x11, x10
        adcs    x11, x11, x15
        eor     x12, x12, x10
        adcs    x12, x12, x1
        eor     x13, x13, x10
        adcs    x13, x13, x5
        eor     x14, x14, x10
        adcs    x14, x14, x9
        adcs    x3, x2, x10
        adcs    x4, x10, xzr
        adc     x10, x10, xzr
        adds    x13, x13, x15
        adcs    x14, x14, x1
        adcs    x3, x3, x5
        adcs    x4, x4, x9
        adc     x10, x10, x2
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        adds    x3, x3, x11
        adcs    x4, x4, x12
        adc     x10, x10, xzr
        add     x2, x10, #1
        lsl     x15, x2, #32
        sub     x16, x15, x2
        adds    x13, x13, x2
        adcs    x14, x14, x16
        adcs    x3, x3, xzr
        adcs    x4, x4, x15
        csetm   x7, lo
        adds    x13, x13, x7
        and     x16, x7, #0xffffffff00000000
        adcs    x14, x14, x16
        adcs    x3, x3, x7
        and     x15, x7, #0xfffffffeffffffff
        adc     x4, x4, x15
        stp     x13, x14, [sp, #96]
        stp     x3, x4, [sp, #112]
        ldp     x3, x4, [sp, #160]
        ldp     x5, x6, [sp, #176]
        ldp     x7, x8, [x20, #64]
        ldp     x9, x10, [x20, #80]
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x3, x4
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        stp     x13, x14, [sp, #160]
        stp     x11, x12, [sp, #176]
        mul     x11, x5, x9
        mul     x13, x6, x10
        umulh   x12, x5, x9
        adds    x16, x11, x13
        umulh   x14, x6, x10
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x5, x6
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x10, x9
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        subs    x3, x5, x3
        sbcs    x4, x6, x4
        ngc     x5, xzr
        cmn     x5, #1
        eor     x3, x3, x5
        adcs    x3, x3, xzr
        eor     x4, x4, x5
        adcs    x4, x4, xzr
        subs    x7, x7, x9
        sbcs    x8, x8, x10
        ngc     x9, xzr
        cmn     x9, #1
        eor     x7, x7, x9
        adcs    x7, x7, xzr
        eor     x8, x8, x9
        adcs    x8, x8, xzr
        eor     x10, x5, x9
        ldp     x15, x1, [sp, #160]
        adds    x15, x11, x15
        adcs    x1, x12, x1
        ldp     x5, x9, [sp, #176]
        adcs    x5, x13, x5
        adcs    x9, x14, x9
        adc     x2, xzr, xzr
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        cneg    x3, x3, lo
        csetm   x4, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x3, x0
        umulh   x0, x3, x0
        cinv    x4, x4, lo
        eor     x16, x16, x4
        eor     x0, x0, x4
        cmn     x4, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x4
        cmn     x10, #1
        eor     x11, x11, x10
        adcs    x11, x11, x15
        eor     x12, x12, x10
        adcs    x12, x12, x1
        eor     x13, x13, x10
        adcs    x13, x13, x5
        eor     x14, x14, x10
        adcs    x14, x14, x9
        adcs    x3, x2, x10
        adcs    x4, x10, xzr
        adc     x10, x10, xzr
        adds    x13, x13, x15
        adcs    x14, x14, x1
        adcs    x3, x3, x5
        adcs    x4, x4, x9
        adc     x10, x10, x2
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        adds    x3, x3, x11
        adcs    x4, x4, x12
        adc     x10, x10, xzr
        add     x2, x10, #1
        lsl     x15, x2, #32
        sub     x16, x15, x2
        adds    x13, x13, x2
        adcs    x14, x14, x16
        adcs    x3, x3, xzr
        adcs    x4, x4, x15
        csetm   x7, lo
        adds    x13, x13, x7
        and     x16, x7, #0xffffffff00000000
        adcs    x14, x14, x16
        adcs    x3, x3, x7
        and     x15, x7, #0xfffffffeffffffff
        adc     x4, x4, x15
        stp     x13, x14, [sp, #160]
        stp     x3, x4, [sp, #176]
        ldp     x3, x4, [sp, #32]
        ldp     x5, x6, [sp, #48]
        ldp     x7, x8, [sp, #128]
        ldp     x9, x10, [sp, #144]
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x3, x4
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        stp     x13, x14, [sp, #128]
        stp     x11, x12, [sp, #144]
        mul     x11, x5, x9
        mul     x13, x6, x10
        umulh   x12, x5, x9
        adds    x16, x11, x13
        umulh   x14, x6, x10
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x5, x6
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x10, x9
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        subs    x3, x5, x3
        sbcs    x4, x6, x4
        ngc     x5, xzr
        cmn     x5, #1
        eor     x3, x3, x5
        adcs    x3, x3, xzr
        eor     x4, x4, x5
        adcs    x4, x4, xzr
        subs    x7, x7, x9
        sbcs    x8, x8, x10
        ngc     x9, xzr
        cmn     x9, #1
        eor     x7, x7, x9
        adcs    x7, x7, xzr
        eor     x8, x8, x9
        adcs    x8, x8, xzr
        eor     x10, x5, x9
        ldp     x15, x1, [sp, #128]
        adds    x15, x11, x15
        adcs    x1, x12, x1
        ldp     x5, x9, [sp, #144]
        adcs    x5, x13, x5
        adcs    x9, x14, x9
        adc     x2, xzr, xzr
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        cneg    x3, x3, lo
        csetm   x4, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x3, x0
        umulh   x0, x3, x0
        cinv    x4, x4, lo
        eor     x16, x16, x4
        eor     x0, x0, x4
        cmn     x4, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x4
        cmn     x10, #1
        eor     x11, x11, x10
        adcs    x11, x11, x15
        eor     x12, x12, x10
        adcs    x12, x12, x1
        eor     x13, x13, x10
        adcs    x13, x13, x5
        eor     x14, x14, x10
        adcs    x14, x14, x9
        adcs    x3, x2, x10
        adcs    x4, x10, xzr
        adc     x10, x10, xzr
        adds    x13, x13, x15
        adcs    x14, x14, x1
        adcs    x3, x3, x5
        adcs    x4, x4, x9
        adc     x10, x10, x2
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        adds    x3, x3, x11
        adcs    x4, x4, x12
        adc     x10, x10, xzr
        add     x2, x10, #1
        lsl     x15, x2, #32
        sub     x16, x15, x2
        adds    x13, x13, x2
        adcs    x14, x14, x16
        adcs    x3, x3, xzr
        adcs    x4, x4, x15
        csetm   x7, lo
        adds    x13, x13, x7
        and     x16, x7, #0xffffffff00000000
        adcs    x14, x14, x16
        adcs    x3, x3, x7
        and     x15, x7, #0xfffffffeffffffff
        adc     x4, x4, x15
        stp     x13, x14, [sp, #128]
        stp     x3, x4, [sp, #144]
        ldp     x5, x6, [sp, #128]
        ldp     x4, x3, [sp, #96]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #144]
        ldp     x4, x3, [sp, #112]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        csetm   x3, cc
        adds    x5, x5, x3
        and     x4, x3, #0xffffffff00000000
        adcs    x6, x6, x4
        adcs    x7, x7, x3
        and     x4, x3, #0xfffffffeffffffff
        adc     x8, x8, x4
        stp     x5, x6, [sp, #128]
        stp     x7, x8, [sp, #144]
        ldp     x0, x1, [x19, #64]
        ldp     x2, x3, [x19, #80]
        orr     x12, x0, x1
        orr     x13, x2, x3
        orr     x12, x12, x13
        cmp     x12, xzr
        cset    x12, ne
        ldp     x4, x5, [x20, #64]
        ldp     x6, x7, [x20, #80]
        orr     x13, x4, x5
        orr     x14, x6, x7
        orr     x13, x13, x14
        cmp     x13, xzr
        cset    x13, ne
        cmp     x13, x12
        ldp     x8, x9, [sp, #160]
        csel    x8, x0, x8, lo
        csel    x9, x1, x9, lo
        csel    x8, x4, x8, hi
        csel    x9, x5, x9, hi
        ldp     x10, x11, [sp, #176]
        csel    x10, x2, x10, lo
        csel    x11, x3, x11, lo
        csel    x10, x6, x10, hi
        csel    x11, x7, x11, hi
        ldp     x12, x13, [x19]
        ldp     x0, x1, [sp, #0]
        csel    x0, x12, x0, lo
        csel    x1, x13, x1, lo
        ldp     x12, x13, [x20]
        csel    x0, x12, x0, hi
        csel    x1, x13, x1, hi
        ldp     x12, x13, [x19, #16]
        ldp     x2, x3, [sp, #16]
        csel    x2, x12, x2, lo
        csel    x3, x13, x3, lo
        ldp     x12, x13, [x20, #16]
        csel    x2, x12, x2, hi
        csel    x3, x13, x3, hi
        ldp     x12, x13, [x19, #32]
        ldp     x4, x5, [sp, #128]
        csel    x4, x12, x4, lo
        csel    x5, x13, x5, lo
        ldp     x12, x13, [x20, #32]
        csel    x4, x12, x4, hi
        csel    x5, x13, x5, hi
        ldp     x12, x13, [x19, #48]
        ldp     x6, x7, [sp, #144]
        csel    x6, x12, x6, lo
        csel    x7, x13, x7, lo
        ldp     x12, x13, [x20, #48]
        csel    x6, x12, x6, hi
        csel    x7, x13, x7, hi
        stp     x0, x1, [x17]
        stp     x2, x3, [x17, #16]
        stp     x4, x5, [x17, #32]
        stp     x6, x7, [x17, #48]
        stp     x8, x9, [x17, #64]
        stp     x10, x11, [x17, #80]
        CFI_INC_SP(224)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_sm2_montjadd)

// Copy of sm2_montjdouble

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_sm2_montjdouble)

Lsm2_montjscalarmuldouble_VARIABLE_TIME_sm2_montjdouble:
        CFI_START
        CFI_DEC_SP(208)
        CFI_STACKSAVE2X(x19,x20,192,200)
        mov     x19, x0
        mov     x20, x1
        ldp     x2, x3, [x20, #64]
        ldp     x4, x5, [x20, #80]
        umull   x15, w2, w2
        lsr     x11, x2, #32
        umull   x16, w11, w11
        umull   x11, w2, w11
        adds    x15, x15, x11, lsl #33
        lsr     x11, x11, #31
        adc     x16, x16, x11
        umull   x17, w3, w3
        lsr     x11, x3, #32
        umull   x1, w11, w11
        umull   x11, w3, w11
        mul     x12, x2, x3
        umulh   x13, x2, x3
        adds    x17, x17, x11, lsl #33
        lsr     x11, x11, #31
        adc     x1, x1, x11
        adds    x12, x12, x12
        adcs    x13, x13, x13
        adc     x1, x1, xzr
        adds    x16, x16, x12
        adcs    x17, x17, x13
        adc     x1, x1, xzr
        lsl     x12, x15, #32
        lsr     x11, x15, #32
        subs    x14, x12, x15
        sbc     x13, x11, xzr
        subs    x16, x16, x14
        sbcs    x17, x17, x13
        sbcs    x1, x1, x12
        sbc     x15, x15, x11
        lsl     x12, x16, #32
        lsr     x11, x16, #32
        subs    x14, x12, x16
        sbc     x13, x11, xzr
        subs    x17, x17, x14
        sbcs    x1, x1, x13
        sbcs    x15, x15, x12
        sbc     x16, x16, x11
        mul     x6, x2, x4
        mul     x14, x3, x5
        umulh   x8, x2, x4
        subs    x10, x2, x3
        cneg    x10, x10, lo
        csetm   x13, lo
        subs    x12, x5, x4
        cneg    x12, x12, lo
        mul     x11, x10, x12
        umulh   x12, x10, x12
        cinv    x13, x13, lo
        eor     x11, x11, x13
        eor     x12, x12, x13
        adds    x7, x6, x8
        adc     x8, x8, xzr
        umulh   x9, x3, x5
        adds    x7, x7, x14
        adcs    x8, x8, x9
        adc     x9, x9, xzr
        adds    x8, x8, x14
        adc     x9, x9, xzr
        cmn     x13, #1
        adcs    x7, x7, x11
        adcs    x8, x8, x12
        adc     x9, x9, x13
        adds    x6, x6, x6
        adcs    x7, x7, x7
        adcs    x8, x8, x8
        adcs    x9, x9, x9
        adc     x10, xzr, xzr
        adds    x6, x6, x17
        adcs    x7, x7, x1
        adcs    x8, x8, x15
        adcs    x9, x9, x16
        adc     x10, x10, xzr
        lsl     x12, x6, #32
        lsr     x11, x6, #32
        subs    x14, x12, x6
        sbc     x13, x11, xzr
        subs    x7, x7, x14
        sbcs    x8, x8, x13
        sbcs    x9, x9, x12
        sbc     x14, x6, x11
        adds    x10, x10, x14
        adc     x6, xzr, xzr
        lsl     x12, x7, #32
        lsr     x11, x7, #32
        subs    x14, x12, x7
        sbc     x13, x11, xzr
        subs    x8, x8, x14
        sbcs    x9, x9, x13
        sbcs    x10, x10, x12
        sbc     x14, x7, x11
        adds    x6, x6, x14
        adc     x7, xzr, xzr
        mul     x11, x4, x4
        adds    x8, x8, x11
        mul     x12, x5, x5
        umulh   x11, x4, x4
        adcs    x9, x9, x11
        adcs    x10, x10, x12
        umulh   x12, x5, x5
        adcs    x6, x6, x12
        adc     x7, x7, xzr
        mul     x11, x4, x5
        umulh   x12, x4, x5
        adds    x11, x11, x11
        adcs    x12, x12, x12
        adc     x13, xzr, xzr
        adds    x9, x9, x11
        adcs    x10, x10, x12
        adcs    x6, x6, x13
        adcs    x7, x7, xzr
        mov     x11, #-4294967296
        adds    x5, x8, #1
        sbcs    x11, x9, x11
        mov     x13, #-4294967297
        adcs    x12, x10, xzr
        sbcs    x13, x6, x13
        sbcs    xzr, x7, xzr
        csel    x8, x5, x8, hs
        csel    x9, x11, x9, hs
        csel    x10, x12, x10, hs
        csel    x6, x13, x6, hs
        stp     x8, x9, [sp, #0]
        stp     x10, x6, [sp, #16]
        ldp     x2, x3, [x20, #32]
        ldp     x4, x5, [x20, #48]
        umull   x15, w2, w2
        lsr     x11, x2, #32
        umull   x16, w11, w11
        umull   x11, w2, w11
        adds    x15, x15, x11, lsl #33
        lsr     x11, x11, #31
        adc     x16, x16, x11
        umull   x17, w3, w3
        lsr     x11, x3, #32
        umull   x1, w11, w11
        umull   x11, w3, w11
        mul     x12, x2, x3
        umulh   x13, x2, x3
        adds    x17, x17, x11, lsl #33
        lsr     x11, x11, #31
        adc     x1, x1, x11
        adds    x12, x12, x12
        adcs    x13, x13, x13
        adc     x1, x1, xzr
        adds    x16, x16, x12
        adcs    x17, x17, x13
        adc     x1, x1, xzr
        lsl     x12, x15, #32
        lsr     x11, x15, #32
        subs    x14, x12, x15
        sbc     x13, x11, xzr
        subs    x16, x16, x14
        sbcs    x17, x17, x13
        sbcs    x1, x1, x12
        sbc     x15, x15, x11
        lsl     x12, x16, #32
        lsr     x11, x16, #32
        subs    x14, x12, x16
        sbc     x13, x11, xzr
        subs    x17, x17, x14
        sbcs    x1, x1, x13
        sbcs    x15, x15, x12
        sbc     x16, x16, x11
        mul     x6, x2, x4
        mul     x14, x3, x5
        umulh   x8, x2, x4
        subs    x10, x2, x3
        cneg    x10, x10, lo
        csetm   x13, lo
        subs    x12, x5, x4
        cneg    x12, x12, lo
        mul     x11, x10, x12
        umulh   x12, x10, x12
        cinv    x13, x13, lo
        eor     x11, x11, x13
        eor     x12, x12, x13
        adds    x7, x6, x8
        adc     x8, x8, xzr
        umulh   x9, x3, x5
        adds    x7, x7, x14
        adcs    x8, x8, x9
        adc     x9, x9, xzr
        adds    x8, x8, x14
        adc     x9, x9, xzr
        cmn     x13, #1
        adcs    x7, x7, x11
        adcs    x8, x8, x12
        adc     x9, x9, x13
        adds    x6, x6, x6
        adcs    x7, x7, x7
        adcs    x8, x8, x8
        adcs    x9, x9, x9
        adc     x10, xzr, xzr
        adds    x6, x6, x17
        adcs    x7, x7, x1
        adcs    x8, x8, x15
        adcs    x9, x9, x16
        adc     x10, x10, xzr
        lsl     x12, x6, #32
        lsr     x11, x6, #32
        subs    x14, x12, x6
        sbc     x13, x11, xzr
        subs    x7, x7, x14
        sbcs    x8, x8, x13
        sbcs    x9, x9, x12
        sbc     x14, x6, x11
        adds    x10, x10, x14
        adc     x6, xzr, xzr
        lsl     x12, x7, #32
        lsr     x11, x7, #32
        subs    x14, x12, x7
        sbc     x13, x11, xzr
        subs    x8, x8, x14
        sbcs    x9, x9, x13
        sbcs    x10, x10, x12
        sbc     x14, x7, x11
        adds    x6, x6, x14
        adc     x7, xzr, xzr
        mul     x11, x4, x4
        adds    x8, x8, x11
        mul     x12, x5, x5
        umulh   x11, x4, x4
        adcs    x9, x9, x11
        adcs    x10, x10, x12
        umulh   x12, x5, x5
        adcs    x6, x6, x12
        adc     x7, x7, xzr
        mul     x11, x4, x5
        umulh   x12, x4, x5
        adds    x11, x11, x11
        adcs    x12, x12, x12
        adc     x13, xzr, xzr
        adds    x9, x9, x11
        adcs    x10, x10, x12
        adcs    x6, x6, x13
        adcs    x7, x7, xzr
        mov     x11, #-4294967296
        adds    x5, x8, #1
        sbcs    x11, x9, x11
        mov     x13, #-4294967297
        adcs    x12, x10, xzr
        sbcs    x13, x6, x13
        sbcs    xzr, x7, xzr
        csel    x8, x5, x8, hs
        csel    x9, x11, x9, hs
        csel    x10, x12, x10, hs
        csel    x6, x13, x6, hs
        stp     x8, x9, [sp, #32]
        stp     x10, x6, [sp, #48]
        ldp     x5, x6, [x20]
        ldp     x4, x3, [sp, #0]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [x20, #16]
        ldp     x4, x3, [sp, #16]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        csetm   x3, cc
        adds    x5, x5, x3
        and     x4, x3, #0xffffffff00000000
        adcs    x6, x6, x4
        adcs    x7, x7, x3
        and     x4, x3, #0xfffffffeffffffff
        adc     x8, x8, x4
        stp     x5, x6, [sp, #96]
        stp     x7, x8, [sp, #112]
        ldp     x4, x5, [x20]
        ldp     x8, x9, [sp, #0]
        adds    x4, x4, x8
        adcs    x5, x5, x9
        ldp     x6, x7, [x20, #16]
        ldp     x10, x11, [sp, #16]
        adcs    x6, x6, x10
        adcs    x7, x7, x11
        csetm   x2, cs
        subs    x4, x4, x2
        and     x3, x2, #0xffffffff00000000
        sbcs    x5, x5, x3
        and     x1, x2, #0xfffffffeffffffff
        sbcs    x6, x6, x2
        sbc     x7, x7, x1
        stp     x4, x5, [sp, #64]
        stp     x6, x7, [sp, #80]
        ldp     x3, x4, [sp, #64]
        ldp     x5, x6, [sp, #80]
        ldp     x7, x8, [sp, #96]
        ldp     x9, x10, [sp, #112]
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x17, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x17
        adcs    x14, x14, xzr
        subs    x15, x3, x4
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x17, x8, x7
        cneg    x17, x17, lo
        mul     x16, x15, x17
        umulh   x17, x15, x17
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x17, x17, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x17
        adc     x14, x14, x1
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x17, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x17
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x17, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x17
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        stp     x13, x14, [sp, #96]
        stp     x11, x12, [sp, #112]
        mul     x11, x5, x9
        mul     x13, x6, x10
        umulh   x12, x5, x9
        adds    x16, x11, x13
        umulh   x14, x6, x10
        adcs    x17, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x17
        adcs    x14, x14, xzr
        subs    x15, x5, x6
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x17, x10, x9
        cneg    x17, x17, lo
        mul     x16, x15, x17
        umulh   x17, x15, x17
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x17, x17, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x17
        adc     x14, x14, x1
        subs    x3, x5, x3
        sbcs    x4, x6, x4
        ngc     x5, xzr
        cmn     x5, #1
        eor     x3, x3, x5
        adcs    x3, x3, xzr
        eor     x4, x4, x5
        adcs    x4, x4, xzr
        subs    x7, x7, x9
        sbcs    x8, x8, x10
        ngc     x9, xzr
        cmn     x9, #1
        eor     x7, x7, x9
        adcs    x7, x7, xzr
        eor     x8, x8, x9
        adcs    x8, x8, xzr
        eor     x10, x5, x9
        ldp     x15, x1, [sp, #96]
        adds    x15, x11, x15
        adcs    x1, x12, x1
        ldp     x5, x9, [sp, #112]
        adcs    x5, x13, x5
        adcs    x9, x14, x9
        adc     x2, xzr, xzr
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x17, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x17
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        cneg    x3, x3, lo
        csetm   x4, lo
        subs    x17, x8, x7
        cneg    x17, x17, lo
        mul     x16, x3, x17
        umulh   x17, x3, x17
        cinv    x4, x4, lo
        eor     x16, x16, x4
        eor     x17, x17, x4
        cmn     x4, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x17
        adc     x14, x14, x4
        cmn     x10, #1
        eor     x11, x11, x10
        adcs    x11, x11, x15
        eor     x12, x12, x10
        adcs    x12, x12, x1
        eor     x13, x13, x10
        adcs    x13, x13, x5
        eor     x14, x14, x10
        adcs    x14, x14, x9
        adcs    x3, x2, x10
        adcs    x4, x10, xzr
        adc     x10, x10, xzr
        adds    x13, x13, x15
        adcs    x14, x14, x1
        adcs    x3, x3, x5
        adcs    x4, x4, x9
        adc     x10, x10, x2
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x17, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x17
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x17, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x17
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        adds    x3, x3, x11
        adcs    x4, x4, x12
        adc     x10, x10, xzr
        add     x2, x10, #1
        lsl     x15, x2, #32
        sub     x16, x15, x2
        adds    x13, x13, x2
        adcs    x14, x14, x16
        adcs    x3, x3, xzr
        adcs    x4, x4, x15
        csetm   x7, lo
        adds    x13, x13, x7
        and     x16, x7, #0xffffffff00000000
        adcs    x14, x14, x16
        adcs    x3, x3, x7
        and     x15, x7, #0xfffffffeffffffff
        adc     x4, x4, x15
        stp     x13, x14, [sp, #96]
        stp     x3, x4, [sp, #112]
        ldp     x4, x5, [x20, #32]
        ldp     x8, x9, [x20, #64]
        adds    x4, x4, x8
        adcs    x5, x5, x9
        ldp     x6, x7, [x20, #48]
        ldp     x10, x11, [x20, #80]
        adcs    x6, x6, x10
        adcs    x7, x7, x11
        adc     x3, xzr, xzr
        adds    x8, x4, #0x1
        mov     x9, #0xffffffff00000000
        sbcs    x9, x5, x9
        adcs    x10, x6, xzr
        mov     x11, #0xfffffffeffffffff
        sbcs    x11, x7, x11
        sbcs    x3, x3, xzr
        csel    x4, x4, x8, cc
        csel    x5, x5, x9, cc
        csel    x6, x6, x10, cc
        csel    x7, x7, x11, cc
        stp     x4, x5, [sp, #64]
        stp     x6, x7, [sp, #80]
        ldp     x3, x4, [x20]
        ldp     x5, x6, [x20, #16]
        ldp     x7, x8, [sp, #32]
        ldp     x9, x10, [sp, #48]
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x17, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x17
        adcs    x14, x14, xzr
        subs    x15, x3, x4
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x17, x8, x7
        cneg    x17, x17, lo
        mul     x16, x15, x17
        umulh   x17, x15, x17
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x17, x17, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x17
        adc     x14, x14, x1
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x17, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x17
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x17, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x17
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        stp     x13, x14, [sp, #128]
        stp     x11, x12, [sp, #144]
        mul     x11, x5, x9
        mul     x13, x6, x10
        umulh   x12, x5, x9
        adds    x16, x11, x13
        umulh   x14, x6, x10
        adcs    x17, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x17
        adcs    x14, x14, xzr
        subs    x15, x5, x6
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x17, x10, x9
        cneg    x17, x17, lo
        mul     x16, x15, x17
        umulh   x17, x15, x17
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x17, x17, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x17
        adc     x14, x14, x1
        subs    x3, x5, x3
        sbcs    x4, x6, x4
        ngc     x5, xzr
        cmn     x5, #1
        eor     x3, x3, x5
        adcs    x3, x3, xzr
        eor     x4, x4, x5
        adcs    x4, x4, xzr
        subs    x7, x7, x9
        sbcs    x8, x8, x10
        ngc     x9, xzr
        cmn     x9, #1
        eor     x7, x7, x9
        adcs    x7, x7, xzr
        eor     x8, x8, x9
        adcs    x8, x8, xzr
        eor     x10, x5, x9
        ldp     x15, x1, [sp, #128]
        adds    x15, x11, x15
        adcs    x1, x12, x1
        ldp     x5, x9, [sp, #144]
        adcs    x5, x13, x5
        adcs    x9, x14, x9
        adc     x2, xzr, xzr
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x17, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x17
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        cneg    x3, x3, lo
        csetm   x4, lo
        subs    x17, x8, x7
        cneg    x17, x17, lo
        mul     x16, x3, x17
        umulh   x17, x3, x17
        cinv    x4, x4, lo
        eor     x16, x16, x4
        eor     x17, x17, x4
        cmn     x4, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x17
        adc     x14, x14, x4
        cmn     x10, #1
        eor     x11, x11, x10
        adcs    x11, x11, x15
        eor     x12, x12, x10
        adcs    x12, x12, x1
        eor     x13, x13, x10
        adcs    x13, x13, x5
        eor     x14, x14, x10
        adcs    x14, x14, x9
        adcs    x3, x2, x10
        adcs    x4, x10, xzr
        adc     x10, x10, xzr
        adds    x13, x13, x15
        adcs    x14, x14, x1
        adcs    x3, x3, x5
        adcs    x4, x4, x9
        adc     x10, x10, x2
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x17, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x17
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x17, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x17
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        adds    x3, x3, x11
        adcs    x4, x4, x12
        adc     x10, x10, xzr
        add     x2, x10, #1
        lsl     x15, x2, #32
        sub     x16, x15, x2
        adds    x13, x13, x2
        adcs    x14, x14, x16
        adcs    x3, x3, xzr
        adcs    x4, x4, x15
        csetm   x7, lo
        adds    x13, x13, x7
        and     x16, x7, #0xffffffff00000000
        adcs    x14, x14, x16
        adcs    x3, x3, x7
        and     x15, x7, #0xfffffffeffffffff
        adc     x4, x4, x15
        stp     x13, x14, [sp, #128]
        stp     x3, x4, [sp, #144]
        ldp     x2, x3, [sp, #96]
        ldp     x4, x5, [sp, #112]
        umull   x15, w2, w2
        lsr     x11, x2, #32
        umull   x16, w11, w11
        umull   x11, w2, w11
        adds    x15, x15, x11, lsl #33
        lsr     x11, x11, #31
        adc     x16, x16, x11
        umull   x17, w3, w3
        lsr     x11, x3, #32
        umull   x1, w11, w11
        umull   x11, w3, w11
        mul     x12, x2, x3
        umulh   x13, x2, x3
        adds    x17, x17, x11, lsl #33
        lsr     x11, x11, #31
        adc     x1, x1, x11
        adds    x12, x12, x12
        adcs    x13, x13, x13
        adc     x1, x1, xzr
        adds    x16, x16, x12
        adcs    x17, x17, x13
        adc     x1, x1, xzr
        lsl     x12, x15, #32
        lsr     x11, x15, #32
        subs    x14, x12, x15
        sbc     x13, x11, xzr
        subs    x16, x16, x14
        sbcs    x17, x17, x13
        sbcs    x1, x1, x12
        sbc     x15, x15, x11
        lsl     x12, x16, #32
        lsr     x11, x16, #32
        subs    x14, x12, x16
        sbc     x13, x11, xzr
        subs    x17, x17, x14
        sbcs    x1, x1, x13
        sbcs    x15, x15, x12
        sbc     x16, x16, x11
        mul     x6, x2, x4
        mul     x14, x3, x5
        umulh   x8, x2, x4
        subs    x10, x2, x3
        cneg    x10, x10, lo
        csetm   x13, lo
        subs    x12, x5, x4
        cneg    x12, x12, lo
        mul     x11, x10, x12
        umulh   x12, x10, x12
        cinv    x13, x13, lo
        eor     x11, x11, x13
        eor     x12, x12, x13
        adds    x7, x6, x8
        adc     x8, x8, xzr
        umulh   x9, x3, x5
        adds    x7, x7, x14
        adcs    x8, x8, x9
        adc     x9, x9, xzr
        adds    x8, x8, x14
        adc     x9, x9, xzr
        cmn     x13, #1
        adcs    x7, x7, x11
        adcs    x8, x8, x12
        adc     x9, x9, x13
        adds    x6, x6, x6
        adcs    x7, x7, x7
        adcs    x8, x8, x8
        adcs    x9, x9, x9
        adc     x10, xzr, xzr
        adds    x6, x6, x17
        adcs    x7, x7, x1
        adcs    x8, x8, x15
        adcs    x9, x9, x16
        adc     x10, x10, xzr
        lsl     x12, x6, #32
        lsr     x11, x6, #32
        subs    x14, x12, x6
        sbc     x13, x11, xzr
        subs    x7, x7, x14
        sbcs    x8, x8, x13
        sbcs    x9, x9, x12
        sbc     x14, x6, x11
        adds    x10, x10, x14
        adc     x6, xzr, xzr
        lsl     x12, x7, #32
        lsr     x11, x7, #32
        subs    x14, x12, x7
        sbc     x13, x11, xzr
        subs    x8, x8, x14
        sbcs    x9, x9, x13
        sbcs    x10, x10, x12
        sbc     x14, x7, x11
        adds    x6, x6, x14
        adc     x7, xzr, xzr
        mul     x11, x4, x4
        adds    x8, x8, x11
        mul     x12, x5, x5
        umulh   x11, x4, x4
        adcs    x9, x9, x11
        adcs    x10, x10, x12
        umulh   x12, x5, x5
        adcs    x6, x6, x12
        adc     x7, x7, xzr
        mul     x11, x4, x5
        umulh   x12, x4, x5
        adds    x11, x11, x11
        adcs    x12, x12, x12
        adc     x13, xzr, xzr
        adds    x9, x9, x11
        adcs    x10, x10, x12
        adcs    x6, x6, x13
        adcs    x7, x7, xzr
        mov     x11, #-4294967296
        adds    x5, x8, #1
        sbcs    x11, x9, x11
        mov     x13, #-4294967297
        adcs    x12, x10, xzr
        sbcs    x13, x6, x13
        sbcs    xzr, x7, xzr
        csel    x8, x5, x8, hs
        csel    x9, x11, x9, hs
        csel    x10, x12, x10, hs
        csel    x6, x13, x6, hs
        stp     x8, x9, [sp, #160]
        stp     x10, x6, [sp, #176]
        ldp     x2, x3, [sp, #64]
        ldp     x4, x5, [sp, #80]
        umull   x15, w2, w2
        lsr     x11, x2, #32
        umull   x16, w11, w11
        umull   x11, w2, w11
        adds    x15, x15, x11, lsl #33
        lsr     x11, x11, #31
        adc     x16, x16, x11
        umull   x17, w3, w3
        lsr     x11, x3, #32
        umull   x1, w11, w11
        umull   x11, w3, w11
        mul     x12, x2, x3
        umulh   x13, x2, x3
        adds    x17, x17, x11, lsl #33
        lsr     x11, x11, #31
        adc     x1, x1, x11
        adds    x12, x12, x12
        adcs    x13, x13, x13
        adc     x1, x1, xzr
        adds    x16, x16, x12
        adcs    x17, x17, x13
        adc     x1, x1, xzr
        lsl     x12, x15, #32
        lsr     x11, x15, #32
        subs    x14, x12, x15
        sbc     x13, x11, xzr
        subs    x16, x16, x14
        sbcs    x17, x17, x13
        sbcs    x1, x1, x12
        sbc     x15, x15, x11
        lsl     x12, x16, #32
        lsr     x11, x16, #32
        subs    x14, x12, x16
        sbc     x13, x11, xzr
        subs    x17, x17, x14
        sbcs    x1, x1, x13
        sbcs    x15, x15, x12
        sbc     x16, x16, x11
        mul     x6, x2, x4
        mul     x14, x3, x5
        umulh   x8, x2, x4
        subs    x10, x2, x3
        cneg    x10, x10, lo
        csetm   x13, lo
        subs    x12, x5, x4
        cneg    x12, x12, lo
        mul     x11, x10, x12
        umulh   x12, x10, x12
        cinv    x13, x13, lo
        eor     x11, x11, x13
        eor     x12, x12, x13
        adds    x7, x6, x8
        adc     x8, x8, xzr
        umulh   x9, x3, x5
        adds    x7, x7, x14
        adcs    x8, x8, x9
        adc     x9, x9, xzr
        adds    x8, x8, x14
        adc     x9, x9, xzr
        cmn     x13, #1
        adcs    x7, x7, x11
        adcs    x8, x8, x12
        adc     x9, x9, x13
        adds    x6, x6, x6
        adcs    x7, x7, x7
        adcs    x8, x8, x8
        adcs    x9, x9, x9
        adc     x10, xzr, xzr
        adds    x6, x6, x17
        adcs    x7, x7, x1
        adcs    x8, x8, x15
        adcs    x9, x9, x16
        adc     x10, x10, xzr
        lsl     x12, x6, #32
        lsr     x11, x6, #32
        subs    x14, x12, x6
        sbc     x13, x11, xzr
        subs    x7, x7, x14
        sbcs    x8, x8, x13
        sbcs    x9, x9, x12
        sbc     x14, x6, x11
        adds    x10, x10, x14
        adc     x6, xzr, xzr
        lsl     x12, x7, #32
        lsr     x11, x7, #32
        subs    x14, x12, x7
        sbc     x13, x11, xzr
        subs    x8, x8, x14
        sbcs    x9, x9, x13
        sbcs    x10, x10, x12
        sbc     x14, x7, x11
        adds    x6, x6, x14
        adc     x7, xzr, xzr
        mul     x11, x4, x4
        adds    x8, x8, x11
        mul     x12, x5, x5
        umulh   x11, x4, x4
        adcs    x9, x9, x11
        adcs    x10, x10, x12
        umulh   x12, x5, x5
        adcs    x6, x6, x12
        adc     x7, x7, xzr
        mul     x11, x4, x5
        umulh   x12, x4, x5
        adds    x11, x11, x11
        adcs    x12, x12, x12
        adc     x13, xzr, xzr
        adds    x9, x9, x11
        adcs    x10, x10, x12
        adcs    x6, x6, x13
        adcs    x7, x7, xzr
        mov     x11, #-4294967296
        adds    x5, x8, #1
        sbcs    x11, x9, x11
        mov     x13, #-4294967297
        adcs    x12, x10, xzr
        sbcs    x13, x6, x13
        sbcs    xzr, x7, xzr
        csel    x8, x5, x8, hs
        csel    x9, x11, x9, hs
        csel    x10, x12, x10, hs
        csel    x6, x13, x6, hs
        stp     x8, x9, [sp, #64]
        stp     x10, x6, [sp, #80]
        mov     x1, 9
        mov     x2, #-1
        ldp     x9, x10, [sp, #160]
        subs    x9, x2, x9
        mov     x3, #0xffffffff00000000
        sbcs    x10, x3, x10
        ldp     x11, x12, [sp, #176]
        sbcs    x11, x2, x11
        mov     x4, #0xfffffffeffffffff
        sbc     x12, x4, x12
        mul     x3, x1, x9
        mul     x4, x1, x10
        mul     x5, x1, x11
        mul     x6, x1, x12
        umulh   x9, x1, x9
        umulh   x10, x1, x10
        umulh   x11, x1, x11
        umulh   x7, x1, x12
        adds    x4, x4, x9
        adcs    x5, x5, x10
        adcs    x6, x6, x11
        adc     x7, x7, xzr
        mov     x1, 12
        ldp     x9, x10, [sp, #128]
        mul     x8, x9, x1
        umulh   x9, x9, x1
        adds    x3, x3, x8
        mul     x8, x10, x1
        umulh   x10, x10, x1
        adcs    x4, x4, x8
        ldp     x11, x12, [sp, #144]
        mul     x8, x11, x1
        umulh   x11, x11, x1
        adcs    x5, x5, x8
        mul     x8, x12, x1
        umulh   x12, x12, x1
        adcs    x6, x6, x8
        adc     x7, x7, xzr
        adds    x4, x4, x9
        adcs    x5, x5, x10
        adcs    x6, x6, x11
        adc     x7, x7, x12
        add     x7, x7, #0x1
        lsl     x8, x7, #32
        sub     x9, x8, x7
        adds    x3, x3, x7
        adcs    x4, x4, x9
        adcs    x5, x5, xzr
        adcs    x6, x6, x8
        csetm   x7, cc
        adds    x3, x3, x7
        and     x9, x7, #0xffffffff00000000
        adcs    x4, x4, x9
        adcs    x5, x5, x7
        and     x8, x7, #0xfffffffeffffffff
        adc     x6, x6, x8
        stp     x3, x4, [sp, #160]
        stp     x5, x6, [sp, #176]
        ldp     x5, x6, [sp, #64]
        ldp     x4, x3, [sp, #0]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #80]
        ldp     x4, x3, [sp, #16]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        csetm   x3, cc
        adds    x5, x5, x3
        and     x4, x3, #0xffffffff00000000
        adcs    x6, x6, x4
        adcs    x7, x7, x3
        and     x4, x3, #0xfffffffeffffffff
        adc     x8, x8, x4
        stp     x5, x6, [sp, #64]
        stp     x7, x8, [sp, #80]
        ldp     x2, x3, [sp, #32]
        ldp     x4, x5, [sp, #48]
        umull   x15, w2, w2
        lsr     x11, x2, #32
        umull   x16, w11, w11
        umull   x11, w2, w11
        adds    x15, x15, x11, lsl #33
        lsr     x11, x11, #31
        adc     x16, x16, x11
        umull   x17, w3, w3
        lsr     x11, x3, #32
        umull   x1, w11, w11
        umull   x11, w3, w11
        mul     x12, x2, x3
        umulh   x13, x2, x3
        adds    x17, x17, x11, lsl #33
        lsr     x11, x11, #31
        adc     x1, x1, x11
        adds    x12, x12, x12
        adcs    x13, x13, x13
        adc     x1, x1, xzr
        adds    x16, x16, x12
        adcs    x17, x17, x13
        adc     x1, x1, xzr
        lsl     x12, x15, #32
        lsr     x11, x15, #32
        subs    x14, x12, x15
        sbc     x13, x11, xzr
        subs    x16, x16, x14
        sbcs    x17, x17, x13
        sbcs    x1, x1, x12
        sbc     x15, x15, x11
        lsl     x12, x16, #32
        lsr     x11, x16, #32
        subs    x14, x12, x16
        sbc     x13, x11, xzr
        subs    x17, x17, x14
        sbcs    x1, x1, x13
        sbcs    x15, x15, x12
        sbc     x16, x16, x11
        mul     x6, x2, x4
        mul     x14, x3, x5
        umulh   x8, x2, x4
        subs    x10, x2, x3
        cneg    x10, x10, lo
        csetm   x13, lo
        subs    x12, x5, x4
        cneg    x12, x12, lo
        mul     x11, x10, x12
        umulh   x12, x10, x12
        cinv    x13, x13, lo
        eor     x11, x11, x13
        eor     x12, x12, x13
        adds    x7, x6, x8
        adc     x8, x8, xzr
        umulh   x9, x3, x5
        adds    x7, x7, x14
        adcs    x8, x8, x9
        adc     x9, x9, xzr
        adds    x8, x8, x14
        adc     x9, x9, xzr
        cmn     x13, #1
        adcs    x7, x7, x11
        adcs    x8, x8, x12
        adc     x9, x9, x13
        adds    x6, x6, x6
        adcs    x7, x7, x7
        adcs    x8, x8, x8
        adcs    x9, x9, x9
        adc     x10, xzr, xzr
        adds    x6, x6, x17
        adcs    x7, x7, x1
        adcs    x8, x8, x15
        adcs    x9, x9, x16
        adc     x10, x10, xzr
        lsl     x12, x6, #32
        lsr     x11, x6, #32
        subs    x14, x12, x6
        sbc     x13, x11, xzr
        subs    x7, x7, x14
        sbcs    x8, x8, x13
        sbcs    x9, x9, x12
        sbc     x14, x6, x11
        adds    x10, x10, x14
        adc     x6, xzr, xzr
        lsl     x12, x7, #32
        lsr     x11, x7, #32
        subs    x14, x12, x7
        sbc     x13, x11, xzr
        subs    x8, x8, x14
        sbcs    x9, x9, x13
        sbcs    x10, x10, x12
        sbc     x14, x7, x11
        adds    x6, x6, x14
        adc     x7, xzr, xzr
        mul     x11, x4, x4
        adds    x8, x8, x11
        mul     x12, x5, x5
        umulh   x11, x4, x4
        adcs    x9, x9, x11
        adcs    x10, x10, x12
        umulh   x12, x5, x5
        adcs    x6, x6, x12
        adc     x7, x7, xzr
        mul     x11, x4, x5
        umulh   x12, x4, x5
        adds    x11, x11, x11
        adcs    x12, x12, x12
        adc     x13, xzr, xzr
        adds    x9, x9, x11
        adcs    x10, x10, x12
        adcs    x6, x6, x13
        adcs    x7, x7, xzr
        mov     x11, #-4294967296
        adds    x5, x8, #1
        sbcs    x11, x9, x11
        mov     x13, #-4294967297
        adcs    x12, x10, xzr
        sbcs    x13, x6, x13
        sbcs    xzr, x7, xzr
        csel    x8, x5, x8, hs
        csel    x9, x11, x9, hs
        csel    x10, x12, x10, hs
        csel    x6, x13, x6, hs
        stp     x8, x9, [sp, #0]
        stp     x10, x6, [sp, #16]
        ldp     x3, x4, [sp, #160]
        ldp     x5, x6, [sp, #176]
        ldp     x7, x8, [sp, #96]
        ldp     x9, x10, [sp, #112]
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x17, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x17
        adcs    x14, x14, xzr
        subs    x15, x3, x4
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x17, x8, x7
        cneg    x17, x17, lo
        mul     x16, x15, x17
        umulh   x17, x15, x17
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x17, x17, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x17
        adc     x14, x14, x1
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x17, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x17
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x17, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x17
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        stp     x13, x14, [sp, #96]
        stp     x11, x12, [sp, #112]
        mul     x11, x5, x9
        mul     x13, x6, x10
        umulh   x12, x5, x9
        adds    x16, x11, x13
        umulh   x14, x6, x10
        adcs    x17, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x17
        adcs    x14, x14, xzr
        subs    x15, x5, x6
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x17, x10, x9
        cneg    x17, x17, lo
        mul     x16, x15, x17
        umulh   x17, x15, x17
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x17, x17, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x17
        adc     x14, x14, x1
        subs    x3, x5, x3
        sbcs    x4, x6, x4
        ngc     x5, xzr
        cmn     x5, #1
        eor     x3, x3, x5
        adcs    x3, x3, xzr
        eor     x4, x4, x5
        adcs    x4, x4, xzr
        subs    x7, x7, x9
        sbcs    x8, x8, x10
        ngc     x9, xzr
        cmn     x9, #1
        eor     x7, x7, x9
        adcs    x7, x7, xzr
        eor     x8, x8, x9
        adcs    x8, x8, xzr
        eor     x10, x5, x9
        ldp     x15, x1, [sp, #96]
        adds    x15, x11, x15
        adcs    x1, x12, x1
        ldp     x5, x9, [sp, #112]
        adcs    x5, x13, x5
        adcs    x9, x14, x9
        adc     x2, xzr, xzr
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x17, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x17
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        cneg    x3, x3, lo
        csetm   x4, lo
        subs    x17, x8, x7
        cneg    x17, x17, lo
        mul     x16, x3, x17
        umulh   x17, x3, x17
        cinv    x4, x4, lo
        eor     x16, x16, x4
        eor     x17, x17, x4
        cmn     x4, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x17
        adc     x14, x14, x4
        cmn     x10, #1
        eor     x11, x11, x10
        adcs    x11, x11, x15
        eor     x12, x12, x10
        adcs    x12, x12, x1
        eor     x13, x13, x10
        adcs    x13, x13, x5
        eor     x14, x14, x10
        adcs    x14, x14, x9
        adcs    x3, x2, x10
        adcs    x4, x10, xzr
        adc     x10, x10, xzr
        adds    x13, x13, x15
        adcs    x14, x14, x1
        adcs    x3, x3, x5
        adcs    x4, x4, x9
        adc     x10, x10, x2
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x17, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x17
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x17, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x17
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        adds    x3, x3, x11
        adcs    x4, x4, x12
        adc     x10, x10, xzr
        add     x2, x10, #1
        lsl     x15, x2, #32
        sub     x16, x15, x2
        adds    x13, x13, x2
        adcs    x14, x14, x16
        adcs    x3, x3, xzr
        adcs    x4, x4, x15
        csetm   x7, lo
        adds    x13, x13, x7
        and     x16, x7, #0xffffffff00000000
        adcs    x14, x14, x16
        adcs    x3, x3, x7
        and     x15, x7, #0xfffffffeffffffff
        adc     x4, x4, x15
        stp     x13, x14, [sp, #96]
        stp     x3, x4, [sp, #112]
        ldp     x5, x6, [sp, #64]
        ldp     x4, x3, [sp, #32]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #80]
        ldp     x4, x3, [sp, #48]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        csetm   x3, cc
        adds    x5, x5, x3
        and     x4, x3, #0xffffffff00000000
        adcs    x6, x6, x4
        adcs    x7, x7, x3
        and     x4, x3, #0xfffffffeffffffff
        adc     x8, x8, x4
        stp     x5, x6, [x19, #64]
        stp     x7, x8, [x19, #80]
        ldp     x1, x2, [sp, #128]
        lsl     x0, x1, #2
        ldp     x6, x7, [sp, #160]
        subs    x0, x0, x6
        extr    x1, x2, x1, #62
        sbcs    x1, x1, x7
        ldp     x3, x4, [sp, #144]
        extr    x2, x3, x2, #62
        ldp     x6, x7, [sp, #176]
        sbcs    x2, x2, x6
        extr    x3, x4, x3, #62
        sbcs    x3, x3, x7
        lsr     x4, x4, #62
        sbc     x4, x4, xzr
        add     x4, x4, #0x1
        lsl     x5, x4, #32
        sub     x6, x5, x4
        adds    x0, x0, x4
        adcs    x1, x1, x6
        adcs    x2, x2, xzr
        adcs    x3, x3, x5
        csetm   x4, cc
        adds    x0, x0, x4
        and     x6, x4, #0xffffffff00000000
        adcs    x1, x1, x6
        adcs    x2, x2, x4
        and     x5, x4, #0xfffffffeffffffff
        adc     x3, x3, x5
        stp     x0, x1, [x19]
        stp     x2, x3, [x19, #16]
        mov     x1, 8
        mov     x2, #-1
        ldp     x9, x10, [sp, #0]
        subs    x9, x2, x9
        mov     x3, #0xffffffff00000000
        sbcs    x10, x3, x10
        ldp     x11, x12, [sp, #16]
        sbcs    x11, x2, x11
        mov     x4, #0xfffffffeffffffff
        sbc     x12, x4, x12
        lsl     x3, x9, #3
        extr    x4, x10, x9, #61
        extr    x5, x11, x10, #61
        extr    x6, x12, x11, #61
        lsr     x7, x12, #61
        mov     x1, 3
        ldp     x9, x10, [sp, #96]
        mul     x8, x9, x1
        umulh   x9, x9, x1
        adds    x3, x3, x8
        mul     x8, x10, x1
        umulh   x10, x10, x1
        adcs    x4, x4, x8
        ldp     x11, x12, [sp, #112]
        mul     x8, x11, x1
        umulh   x11, x11, x1
        adcs    x5, x5, x8
        mul     x8, x12, x1
        umulh   x12, x12, x1
        adcs    x6, x6, x8
        adc     x7, x7, xzr
        adds    x4, x4, x9
        adcs    x5, x5, x10
        adcs    x6, x6, x11
        adc     x7, x7, x12
        add     x7, x7, #0x1
        lsl     x8, x7, #32
        sub     x9, x8, x7
        adds    x3, x3, x7
        adcs    x4, x4, x9
        adcs    x5, x5, xzr
        adcs    x6, x6, x8
        csetm   x7, cc
        adds    x3, x3, x7
        and     x9, x7, #0xffffffff00000000
        adcs    x4, x4, x9
        adcs    x5, x5, x7
        and     x8, x7, #0xfffffffeffffffff
        adc     x6, x6, x8
        stp     x3, x4, [x19, #32]
        stp     x5, x6, [x19, #48]
        CFI_STACKLOAD2(x19,x20,192)
        CFI_INC_SP(208)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_sm2_montjdouble)

// Copy of sm2_montjmixadd

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_sm2_montjmixadd)

Lsm2_montjscalarmuldouble_VARIABLE_TIME_sm2_montjmixadd:
        CFI_START
        CFI_PUSH2(x19,x20)
        CFI_DEC_SP(192)
        mov     x17, x0
        mov     x19, x1
        mov     x20, x2
        ldp     x2, x3, [x19, #64]
        ldp     x4, x5, [x19, #80]
        umull   x15, w2, w2
        lsr     x11, x2, #32
        umull   x16, w11, w11
        umull   x11, w2, w11
        adds    x15, x15, x11, lsl #33
        lsr     x11, x11, #31
        adc     x16, x16, x11
        umull   x0, w3, w3
        lsr     x11, x3, #32
        umull   x1, w11, w11
        umull   x11, w3, w11
        mul     x12, x2, x3
        umulh   x13, x2, x3
        adds    x0, x0, x11, lsl #33
        lsr     x11, x11, #31
        adc     x1, x1, x11
        adds    x12, x12, x12
        adcs    x13, x13, x13
        adc     x1, x1, xzr
        adds    x16, x16, x12
        adcs    x0, x0, x13
        adc     x1, x1, xzr
        lsl     x12, x15, #32
        lsr     x11, x15, #32
        subs    x14, x12, x15
        sbc     x13, x11, xzr
        subs    x16, x16, x14
        sbcs    x0, x0, x13
        sbcs    x1, x1, x12
        sbc     x15, x15, x11
        lsl     x12, x16, #32
        lsr     x11, x16, #32
        subs    x14, x12, x16
        sbc     x13, x11, xzr
        subs    x0, x0, x14
        sbcs    x1, x1, x13
        sbcs    x15, x15, x12
        sbc     x16, x16, x11
        mul     x6, x2, x4
        mul     x14, x3, x5
        umulh   x8, x2, x4
        subs    x10, x2, x3
        cneg    x10, x10, lo
        csetm   x13, lo
        subs    x12, x5, x4
        cneg    x12, x12, lo
        mul     x11, x10, x12
        umulh   x12, x10, x12
        cinv    x13, x13, lo
        eor     x11, x11, x13
        eor     x12, x12, x13
        adds    x7, x6, x8
        adc     x8, x8, xzr
        umulh   x9, x3, x5
        adds    x7, x7, x14
        adcs    x8, x8, x9
        adc     x9, x9, xzr
        adds    x8, x8, x14
        adc     x9, x9, xzr
        cmn     x13, #1
        adcs    x7, x7, x11
        adcs    x8, x8, x12
        adc     x9, x9, x13
        adds    x6, x6, x6
        adcs    x7, x7, x7
        adcs    x8, x8, x8
        adcs    x9, x9, x9
        adc     x10, xzr, xzr
        adds    x6, x6, x0
        adcs    x7, x7, x1
        adcs    x8, x8, x15
        adcs    x9, x9, x16
        adc     x10, x10, xzr
        lsl     x12, x6, #32
        lsr     x11, x6, #32
        subs    x14, x12, x6
        sbc     x13, x11, xzr
        subs    x7, x7, x14
        sbcs    x8, x8, x13
        sbcs    x9, x9, x12
        sbc     x14, x6, x11
        adds    x10, x10, x14
        adc     x6, xzr, xzr
        lsl     x12, x7, #32
        lsr     x11, x7, #32
        subs    x14, x12, x7
        sbc     x13, x11, xzr
        subs    x8, x8, x14
        sbcs    x9, x9, x13
        sbcs    x10, x10, x12
        sbc     x14, x7, x11
        adds    x6, x6, x14
        adc     x7, xzr, xzr
        mul     x11, x4, x4
        adds    x8, x8, x11
        mul     x12, x5, x5
        umulh   x11, x4, x4
        adcs    x9, x9, x11
        adcs    x10, x10, x12
        umulh   x12, x5, x5
        adcs    x6, x6, x12
        adc     x7, x7, xzr
        mul     x11, x4, x5
        umulh   x12, x4, x5
        adds    x11, x11, x11
        adcs    x12, x12, x12
        adc     x13, xzr, xzr
        adds    x9, x9, x11
        adcs    x10, x10, x12
        adcs    x6, x6, x13
        adcs    x7, x7, xzr
        mov     x11, #-4294967296
        adds    x5, x8, #1
        sbcs    x11, x9, x11
        mov     x13, #-4294967297
        adcs    x12, x10, xzr
        sbcs    x13, x6, x13
        sbcs    xzr, x7, xzr
        csel    x8, x5, x8, hs
        csel    x9, x11, x9, hs
        csel    x10, x12, x10, hs
        csel    x6, x13, x6, hs
        stp     x8, x9, [sp, #0]
        stp     x10, x6, [sp, #16]
        ldp     x3, x4, [x19, #64]
        ldp     x5, x6, [x19, #80]
        ldp     x7, x8, [x20, #32]
        ldp     x9, x10, [x20, #48]
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x3, x4
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        stp     x13, x14, [sp, #32]
        stp     x11, x12, [sp, #48]
        mul     x11, x5, x9
        mul     x13, x6, x10
        umulh   x12, x5, x9
        adds    x16, x11, x13
        umulh   x14, x6, x10
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x5, x6
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x10, x9
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        subs    x3, x5, x3
        sbcs    x4, x6, x4
        ngc     x5, xzr
        cmn     x5, #1
        eor     x3, x3, x5
        adcs    x3, x3, xzr
        eor     x4, x4, x5
        adcs    x4, x4, xzr
        subs    x7, x7, x9
        sbcs    x8, x8, x10
        ngc     x9, xzr
        cmn     x9, #1
        eor     x7, x7, x9
        adcs    x7, x7, xzr
        eor     x8, x8, x9
        adcs    x8, x8, xzr
        eor     x10, x5, x9
        ldp     x15, x1, [sp, #32]
        adds    x15, x11, x15
        adcs    x1, x12, x1
        ldp     x5, x9, [sp, #48]
        adcs    x5, x13, x5
        adcs    x9, x14, x9
        adc     x2, xzr, xzr
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        cneg    x3, x3, lo
        csetm   x4, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x3, x0
        umulh   x0, x3, x0
        cinv    x4, x4, lo
        eor     x16, x16, x4
        eor     x0, x0, x4
        cmn     x4, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x4
        cmn     x10, #1
        eor     x11, x11, x10
        adcs    x11, x11, x15
        eor     x12, x12, x10
        adcs    x12, x12, x1
        eor     x13, x13, x10
        adcs    x13, x13, x5
        eor     x14, x14, x10
        adcs    x14, x14, x9
        adcs    x3, x2, x10
        adcs    x4, x10, xzr
        adc     x10, x10, xzr
        adds    x13, x13, x15
        adcs    x14, x14, x1
        adcs    x3, x3, x5
        adcs    x4, x4, x9
        adc     x10, x10, x2
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        adds    x3, x3, x11
        adcs    x4, x4, x12
        adc     x10, x10, xzr
        add     x2, x10, #1
        lsl     x15, x2, #32
        sub     x16, x15, x2
        adds    x13, x13, x2
        adcs    x14, x14, x16
        adcs    x3, x3, xzr
        adcs    x4, x4, x15
        csetm   x7, lo
        adds    x13, x13, x7
        and     x16, x7, #0xffffffff00000000
        adcs    x14, x14, x16
        adcs    x3, x3, x7
        and     x15, x7, #0xfffffffeffffffff
        adc     x4, x4, x15
        stp     x13, x14, [sp, #32]
        stp     x3, x4, [sp, #48]
        ldp     x3, x4, [sp, #0]
        ldp     x5, x6, [sp, #16]
        ldp     x7, x8, [x20]
        ldp     x9, x10, [x20, #16]
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x3, x4
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        stp     x13, x14, [sp, #64]
        stp     x11, x12, [sp, #80]
        mul     x11, x5, x9
        mul     x13, x6, x10
        umulh   x12, x5, x9
        adds    x16, x11, x13
        umulh   x14, x6, x10
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x5, x6
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x10, x9
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        subs    x3, x5, x3
        sbcs    x4, x6, x4
        ngc     x5, xzr
        cmn     x5, #1
        eor     x3, x3, x5
        adcs    x3, x3, xzr
        eor     x4, x4, x5
        adcs    x4, x4, xzr
        subs    x7, x7, x9
        sbcs    x8, x8, x10
        ngc     x9, xzr
        cmn     x9, #1
        eor     x7, x7, x9
        adcs    x7, x7, xzr
        eor     x8, x8, x9
        adcs    x8, x8, xzr
        eor     x10, x5, x9
        ldp     x15, x1, [sp, #64]
        adds    x15, x11, x15
        adcs    x1, x12, x1
        ldp     x5, x9, [sp, #80]
        adcs    x5, x13, x5
        adcs    x9, x14, x9
        adc     x2, xzr, xzr
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        cneg    x3, x3, lo
        csetm   x4, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x3, x0
        umulh   x0, x3, x0
        cinv    x4, x4, lo
        eor     x16, x16, x4
        eor     x0, x0, x4
        cmn     x4, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x4
        cmn     x10, #1
        eor     x11, x11, x10
        adcs    x11, x11, x15
        eor     x12, x12, x10
        adcs    x12, x12, x1
        eor     x13, x13, x10
        adcs    x13, x13, x5
        eor     x14, x14, x10
        adcs    x14, x14, x9
        adcs    x3, x2, x10
        adcs    x4, x10, xzr
        adc     x10, x10, xzr
        adds    x13, x13, x15
        adcs    x14, x14, x1
        adcs    x3, x3, x5
        adcs    x4, x4, x9
        adc     x10, x10, x2
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        adds    x3, x3, x11
        adcs    x4, x4, x12
        adc     x10, x10, xzr
        add     x2, x10, #1
        lsl     x15, x2, #32
        sub     x16, x15, x2
        adds    x13, x13, x2
        adcs    x14, x14, x16
        adcs    x3, x3, xzr
        adcs    x4, x4, x15
        csetm   x7, lo
        adds    x13, x13, x7
        and     x16, x7, #0xffffffff00000000
        adcs    x14, x14, x16
        adcs    x3, x3, x7
        and     x15, x7, #0xfffffffeffffffff
        adc     x4, x4, x15
        stp     x13, x14, [sp, #64]
        stp     x3, x4, [sp, #80]
        ldp     x3, x4, [sp, #0]
        ldp     x5, x6, [sp, #16]
        ldp     x7, x8, [sp, #32]
        ldp     x9, x10, [sp, #48]
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x3, x4
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        stp     x13, x14, [sp, #32]
        stp     x11, x12, [sp, #48]
        mul     x11, x5, x9
        mul     x13, x6, x10
        umulh   x12, x5, x9
        adds    x16, x11, x13
        umulh   x14, x6, x10
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x5, x6
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x10, x9
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        subs    x3, x5, x3
        sbcs    x4, x6, x4
        ngc     x5, xzr
        cmn     x5, #1
        eor     x3, x3, x5
        adcs    x3, x3, xzr
        eor     x4, x4, x5
        adcs    x4, x4, xzr
        subs    x7, x7, x9
        sbcs    x8, x8, x10
        ngc     x9, xzr
        cmn     x9, #1
        eor     x7, x7, x9
        adcs    x7, x7, xzr
        eor     x8, x8, x9
        adcs    x8, x8, xzr
        eor     x10, x5, x9
        ldp     x15, x1, [sp, #32]
        adds    x15, x11, x15
        adcs    x1, x12, x1
        ldp     x5, x9, [sp, #48]
        adcs    x5, x13, x5
        adcs    x9, x14, x9
        adc     x2, xzr, xzr
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        cneg    x3, x3, lo
        csetm   x4, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x3, x0
        umulh   x0, x3, x0
        cinv    x4, x4, lo
        eor     x16, x16, x4
        eor     x0, x0, x4
        cmn     x4, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x4
        cmn     x10, #1
        eor     x11, x11, x10
        adcs    x11, x11, x15
        eor     x12, x12, x10
        adcs    x12, x12, x1
        eor     x13, x13, x10
        adcs    x13, x13, x5
        eor     x14, x14, x10
        adcs    x14, x14, x9
        adcs    x3, x2, x10
        adcs    x4, x10, xzr
        adc     x10, x10, xzr
        adds    x13, x13, x15
        adcs    x14, x14, x1
        adcs    x3, x3, x5
        adcs    x4, x4, x9
        adc     x10, x10, x2
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        adds    x3, x3, x11
        adcs    x4, x4, x12
        adc     x10, x10, xzr
        add     x2, x10, #1
        lsl     x15, x2, #32
        sub     x16, x15, x2
        adds    x13, x13, x2
        adcs    x14, x14, x16
        adcs    x3, x3, xzr
        adcs    x4, x4, x15
        csetm   x7, lo
        adds    x13, x13, x7
        and     x16, x7, #0xffffffff00000000
        adcs    x14, x14, x16
        adcs    x3, x3, x7
        and     x15, x7, #0xfffffffeffffffff
        adc     x4, x4, x15
        stp     x13, x14, [sp, #32]
        stp     x3, x4, [sp, #48]
        ldp     x5, x6, [sp, #64]
        ldp     x4, x3, [x19]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #80]
        ldp     x4, x3, [x19, #16]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        csetm   x3, cc
        adds    x5, x5, x3
        and     x4, x3, #0xffffffff00000000
        adcs    x6, x6, x4
        adcs    x7, x7, x3
        and     x4, x3, #0xfffffffeffffffff
        adc     x8, x8, x4
        stp     x5, x6, [sp, #160]
        stp     x7, x8, [sp, #176]
        ldp     x5, x6, [sp, #32]
        ldp     x4, x3, [x19, #32]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #48]
        ldp     x4, x3, [x19, #48]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        csetm   x3, cc
        adds    x5, x5, x3
        and     x4, x3, #0xffffffff00000000
        adcs    x6, x6, x4
        adcs    x7, x7, x3
        and     x4, x3, #0xfffffffeffffffff
        adc     x8, x8, x4
        stp     x5, x6, [sp, #32]
        stp     x7, x8, [sp, #48]
        ldp     x2, x3, [sp, #160]
        ldp     x4, x5, [sp, #176]
        umull   x15, w2, w2
        lsr     x11, x2, #32
        umull   x16, w11, w11
        umull   x11, w2, w11
        adds    x15, x15, x11, lsl #33
        lsr     x11, x11, #31
        adc     x16, x16, x11
        umull   x0, w3, w3
        lsr     x11, x3, #32
        umull   x1, w11, w11
        umull   x11, w3, w11
        mul     x12, x2, x3
        umulh   x13, x2, x3
        adds    x0, x0, x11, lsl #33
        lsr     x11, x11, #31
        adc     x1, x1, x11
        adds    x12, x12, x12
        adcs    x13, x13, x13
        adc     x1, x1, xzr
        adds    x16, x16, x12
        adcs    x0, x0, x13
        adc     x1, x1, xzr
        lsl     x12, x15, #32
        lsr     x11, x15, #32
        subs    x14, x12, x15
        sbc     x13, x11, xzr
        subs    x16, x16, x14
        sbcs    x0, x0, x13
        sbcs    x1, x1, x12
        sbc     x15, x15, x11
        lsl     x12, x16, #32
        lsr     x11, x16, #32
        subs    x14, x12, x16
        sbc     x13, x11, xzr
        subs    x0, x0, x14
        sbcs    x1, x1, x13
        sbcs    x15, x15, x12
        sbc     x16, x16, x11
        mul     x6, x2, x4
        mul     x14, x3, x5
        umulh   x8, x2, x4
        subs    x10, x2, x3
        cneg    x10, x10, lo
        csetm   x13, lo
        subs    x12, x5, x4
        cneg    x12, x12, lo
        mul     x11, x10, x12
        umulh   x12, x10, x12
        cinv    x13, x13, lo
        eor     x11, x11, x13
        eor     x12, x12, x13
        adds    x7, x6, x8
        adc     x8, x8, xzr
        umulh   x9, x3, x5
        adds    x7, x7, x14
        adcs    x8, x8, x9
        adc     x9, x9, xzr
        adds    x8, x8, x14
        adc     x9, x9, xzr
        cmn     x13, #1
        adcs    x7, x7, x11
        adcs    x8, x8, x12
        adc     x9, x9, x13
        adds    x6, x6, x6
        adcs    x7, x7, x7
        adcs    x8, x8, x8
        adcs    x9, x9, x9
        adc     x10, xzr, xzr
        adds    x6, x6, x0
        adcs    x7, x7, x1
        adcs    x8, x8, x15
        adcs    x9, x9, x16
        adc     x10, x10, xzr
        lsl     x12, x6, #32
        lsr     x11, x6, #32
        subs    x14, x12, x6
        sbc     x13, x11, xzr
        subs    x7, x7, x14
        sbcs    x8, x8, x13
        sbcs    x9, x9, x12
        sbc     x14, x6, x11
        adds    x10, x10, x14
        adc     x6, xzr, xzr
        lsl     x12, x7, #32
        lsr     x11, x7, #32
        subs    x14, x12, x7
        sbc     x13, x11, xzr
        subs    x8, x8, x14
        sbcs    x9, x9, x13
        sbcs    x10, x10, x12
        sbc     x14, x7, x11
        adds    x6, x6, x14
        adc     x7, xzr, xzr
        mul     x11, x4, x4
        adds    x8, x8, x11
        mul     x12, x5, x5
        umulh   x11, x4, x4
        adcs    x9, x9, x11
        adcs    x10, x10, x12
        umulh   x12, x5, x5
        adcs    x6, x6, x12
        adc     x7, x7, xzr
        mul     x11, x4, x5
        umulh   x12, x4, x5
        adds    x11, x11, x11
        adcs    x12, x12, x12
        adc     x13, xzr, xzr
        adds    x9, x9, x11
        adcs    x10, x10, x12
        adcs    x6, x6, x13
        adcs    x7, x7, xzr
        mov     x11, #-4294967296
        adds    x5, x8, #1
        sbcs    x11, x9, x11
        mov     x13, #-4294967297
        adcs    x12, x10, xzr
        sbcs    x13, x6, x13
        sbcs    xzr, x7, xzr
        csel    x8, x5, x8, hs
        csel    x9, x11, x9, hs
        csel    x10, x12, x10, hs
        csel    x6, x13, x6, hs
        stp     x8, x9, [sp, #96]
        stp     x10, x6, [sp, #112]
        ldp     x2, x3, [sp, #32]
        ldp     x4, x5, [sp, #48]
        umull   x15, w2, w2
        lsr     x11, x2, #32
        umull   x16, w11, w11
        umull   x11, w2, w11
        adds    x15, x15, x11, lsl #33
        lsr     x11, x11, #31
        adc     x16, x16, x11
        umull   x0, w3, w3
        lsr     x11, x3, #32
        umull   x1, w11, w11
        umull   x11, w3, w11
        mul     x12, x2, x3
        umulh   x13, x2, x3
        adds    x0, x0, x11, lsl #33
        lsr     x11, x11, #31
        adc     x1, x1, x11
        adds    x12, x12, x12
        adcs    x13, x13, x13
        adc     x1, x1, xzr
        adds    x16, x16, x12
        adcs    x0, x0, x13
        adc     x1, x1, xzr
        lsl     x12, x15, #32
        lsr     x11, x15, #32
        subs    x14, x12, x15
        sbc     x13, x11, xzr
        subs    x16, x16, x14
        sbcs    x0, x0, x13
        sbcs    x1, x1, x12
        sbc     x15, x15, x11
        lsl     x12, x16, #32
        lsr     x11, x16, #32
        subs    x14, x12, x16
        sbc     x13, x11, xzr
        subs    x0, x0, x14
        sbcs    x1, x1, x13
        sbcs    x15, x15, x12
        sbc     x16, x16, x11
        mul     x6, x2, x4
        mul     x14, x3, x5
        umulh   x8, x2, x4
        subs    x10, x2, x3
        cneg    x10, x10, lo
        csetm   x13, lo
        subs    x12, x5, x4
        cneg    x12, x12, lo
        mul     x11, x10, x12
        umulh   x12, x10, x12
        cinv    x13, x13, lo
        eor     x11, x11, x13
        eor     x12, x12, x13
        adds    x7, x6, x8
        adc     x8, x8, xzr
        umulh   x9, x3, x5
        adds    x7, x7, x14
        adcs    x8, x8, x9
        adc     x9, x9, xzr
        adds    x8, x8, x14
        adc     x9, x9, xzr
        cmn     x13, #1
        adcs    x7, x7, x11
        adcs    x8, x8, x12
        adc     x9, x9, x13
        adds    x6, x6, x6
        adcs    x7, x7, x7
        adcs    x8, x8, x8
        adcs    x9, x9, x9
        adc     x10, xzr, xzr
        adds    x6, x6, x0
        adcs    x7, x7, x1
        adcs    x8, x8, x15
        adcs    x9, x9, x16
        adc     x10, x10, xzr
        lsl     x12, x6, #32
        lsr     x11, x6, #32
        subs    x14, x12, x6
        sbc     x13, x11, xzr
        subs    x7, x7, x14
        sbcs    x8, x8, x13
        sbcs    x9, x9, x12
        sbc     x14, x6, x11
        adds    x10, x10, x14
        adc     x6, xzr, xzr
        lsl     x12, x7, #32
        lsr     x11, x7, #32
        subs    x14, x12, x7
        sbc     x13, x11, xzr
        subs    x8, x8, x14
        sbcs    x9, x9, x13
        sbcs    x10, x10, x12
        sbc     x14, x7, x11
        adds    x6, x6, x14
        adc     x7, xzr, xzr
        mul     x11, x4, x4
        adds    x8, x8, x11
        mul     x12, x5, x5
        umulh   x11, x4, x4
        adcs    x9, x9, x11
        adcs    x10, x10, x12
        umulh   x12, x5, x5
        adcs    x6, x6, x12
        adc     x7, x7, xzr
        mul     x11, x4, x5
        umulh   x12, x4, x5
        adds    x11, x11, x11
        adcs    x12, x12, x12
        adc     x13, xzr, xzr
        adds    x9, x9, x11
        adcs    x10, x10, x12
        adcs    x6, x6, x13
        adcs    x7, x7, xzr
        mov     x11, #-4294967296
        adds    x5, x8, #1
        sbcs    x11, x9, x11
        mov     x13, #-4294967297
        adcs    x12, x10, xzr
        sbcs    x13, x6, x13
        sbcs    xzr, x7, xzr
        csel    x8, x5, x8, hs
        csel    x9, x11, x9, hs
        csel    x10, x12, x10, hs
        csel    x6, x13, x6, hs
        stp     x8, x9, [sp, #0]
        stp     x10, x6, [sp, #16]
        ldp     x3, x4, [sp, #96]
        ldp     x5, x6, [sp, #112]
        ldp     x7, x8, [x19]
        ldp     x9, x10, [x19, #16]
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x3, x4
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        stp     x13, x14, [sp, #128]
        stp     x11, x12, [sp, #144]
        mul     x11, x5, x9
        mul     x13, x6, x10
        umulh   x12, x5, x9
        adds    x16, x11, x13
        umulh   x14, x6, x10
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x5, x6
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x10, x9
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        subs    x3, x5, x3
        sbcs    x4, x6, x4
        ngc     x5, xzr
        cmn     x5, #1
        eor     x3, x3, x5
        adcs    x3, x3, xzr
        eor     x4, x4, x5
        adcs    x4, x4, xzr
        subs    x7, x7, x9
        sbcs    x8, x8, x10
        ngc     x9, xzr
        cmn     x9, #1
        eor     x7, x7, x9
        adcs    x7, x7, xzr
        eor     x8, x8, x9
        adcs    x8, x8, xzr
        eor     x10, x5, x9
        ldp     x15, x1, [sp, #128]
        adds    x15, x11, x15
        adcs    x1, x12, x1
        ldp     x5, x9, [sp, #144]
        adcs    x5, x13, x5
        adcs    x9, x14, x9
        adc     x2, xzr, xzr
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        cneg    x3, x3, lo
        csetm   x4, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x3, x0
        umulh   x0, x3, x0
        cinv    x4, x4, lo
        eor     x16, x16, x4
        eor     x0, x0, x4
        cmn     x4, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x4
        cmn     x10, #1
        eor     x11, x11, x10
        adcs    x11, x11, x15
        eor     x12, x12, x10
        adcs    x12, x12, x1
        eor     x13, x13, x10
        adcs    x13, x13, x5
        eor     x14, x14, x10
        adcs    x14, x14, x9
        adcs    x3, x2, x10
        adcs    x4, x10, xzr
        adc     x10, x10, xzr
        adds    x13, x13, x15
        adcs    x14, x14, x1
        adcs    x3, x3, x5
        adcs    x4, x4, x9
        adc     x10, x10, x2
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        adds    x3, x3, x11
        adcs    x4, x4, x12
        adc     x10, x10, xzr
        add     x2, x10, #1
        lsl     x15, x2, #32
        sub     x16, x15, x2
        adds    x13, x13, x2
        adcs    x14, x14, x16
        adcs    x3, x3, xzr
        adcs    x4, x4, x15
        csetm   x7, lo
        adds    x13, x13, x7
        and     x16, x7, #0xffffffff00000000
        adcs    x14, x14, x16
        adcs    x3, x3, x7
        and     x15, x7, #0xfffffffeffffffff
        adc     x4, x4, x15
        stp     x13, x14, [sp, #128]
        stp     x3, x4, [sp, #144]
        ldp     x3, x4, [sp, #96]
        ldp     x5, x6, [sp, #112]
        ldp     x7, x8, [sp, #64]
        ldp     x9, x10, [sp, #80]
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x3, x4
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        stp     x13, x14, [sp, #64]
        stp     x11, x12, [sp, #80]
        mul     x11, x5, x9
        mul     x13, x6, x10
        umulh   x12, x5, x9
        adds    x16, x11, x13
        umulh   x14, x6, x10
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x5, x6
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x10, x9
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        subs    x3, x5, x3
        sbcs    x4, x6, x4
        ngc     x5, xzr
        cmn     x5, #1
        eor     x3, x3, x5
        adcs    x3, x3, xzr
        eor     x4, x4, x5
        adcs    x4, x4, xzr
        subs    x7, x7, x9
        sbcs    x8, x8, x10
        ngc     x9, xzr
        cmn     x9, #1
        eor     x7, x7, x9
        adcs    x7, x7, xzr
        eor     x8, x8, x9
        adcs    x8, x8, xzr
        eor     x10, x5, x9
        ldp     x15, x1, [sp, #64]
        adds    x15, x11, x15
        adcs    x1, x12, x1
        ldp     x5, x9, [sp, #80]
        adcs    x5, x13, x5
        adcs    x9, x14, x9
        adc     x2, xzr, xzr
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        cneg    x3, x3, lo
        csetm   x4, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x3, x0
        umulh   x0, x3, x0
        cinv    x4, x4, lo
        eor     x16, x16, x4
        eor     x0, x0, x4
        cmn     x4, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x4
        cmn     x10, #1
        eor     x11, x11, x10
        adcs    x11, x11, x15
        eor     x12, x12, x10
        adcs    x12, x12, x1
        eor     x13, x13, x10
        adcs    x13, x13, x5
        eor     x14, x14, x10
        adcs    x14, x14, x9
        adcs    x3, x2, x10
        adcs    x4, x10, xzr
        adc     x10, x10, xzr
        adds    x13, x13, x15
        adcs    x14, x14, x1
        adcs    x3, x3, x5
        adcs    x4, x4, x9
        adc     x10, x10, x2
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        adds    x3, x3, x11
        adcs    x4, x4, x12
        adc     x10, x10, xzr
        add     x2, x10, #1
        lsl     x15, x2, #32
        sub     x16, x15, x2
        adds    x13, x13, x2
        adcs    x14, x14, x16
        adcs    x3, x3, xzr
        adcs    x4, x4, x15
        csetm   x7, lo
        adds    x13, x13, x7
        and     x16, x7, #0xffffffff00000000
        adcs    x14, x14, x16
        adcs    x3, x3, x7
        and     x15, x7, #0xfffffffeffffffff
        adc     x4, x4, x15
        stp     x13, x14, [sp, #64]
        stp     x3, x4, [sp, #80]
        ldp     x5, x6, [sp, #0]
        ldp     x4, x3, [sp, #128]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #16]
        ldp     x4, x3, [sp, #144]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        csetm   x3, cc
        adds    x5, x5, x3
        and     x4, x3, #0xffffffff00000000
        adcs    x6, x6, x4
        adcs    x7, x7, x3
        and     x4, x3, #0xfffffffeffffffff
        adc     x8, x8, x4
        stp     x5, x6, [sp, #0]
        stp     x7, x8, [sp, #16]
        ldp     x5, x6, [sp, #64]
        ldp     x4, x3, [sp, #128]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #80]
        ldp     x4, x3, [sp, #144]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        csetm   x3, cc
        adds    x5, x5, x3
        and     x4, x3, #0xffffffff00000000
        adcs    x6, x6, x4
        adcs    x7, x7, x3
        and     x4, x3, #0xfffffffeffffffff
        adc     x8, x8, x4
        stp     x5, x6, [sp, #96]
        stp     x7, x8, [sp, #112]
        ldp     x3, x4, [sp, #160]
        ldp     x5, x6, [sp, #176]
        ldp     x7, x8, [x19, #64]
        ldp     x9, x10, [x19, #80]
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x3, x4
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        stp     x13, x14, [sp, #160]
        stp     x11, x12, [sp, #176]
        mul     x11, x5, x9
        mul     x13, x6, x10
        umulh   x12, x5, x9
        adds    x16, x11, x13
        umulh   x14, x6, x10
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x5, x6
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x10, x9
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        subs    x3, x5, x3
        sbcs    x4, x6, x4
        ngc     x5, xzr
        cmn     x5, #1
        eor     x3, x3, x5
        adcs    x3, x3, xzr
        eor     x4, x4, x5
        adcs    x4, x4, xzr
        subs    x7, x7, x9
        sbcs    x8, x8, x10
        ngc     x9, xzr
        cmn     x9, #1
        eor     x7, x7, x9
        adcs    x7, x7, xzr
        eor     x8, x8, x9
        adcs    x8, x8, xzr
        eor     x10, x5, x9
        ldp     x15, x1, [sp, #160]
        adds    x15, x11, x15
        adcs    x1, x12, x1
        ldp     x5, x9, [sp, #176]
        adcs    x5, x13, x5
        adcs    x9, x14, x9
        adc     x2, xzr, xzr
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        cneg    x3, x3, lo
        csetm   x4, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x3, x0
        umulh   x0, x3, x0
        cinv    x4, x4, lo
        eor     x16, x16, x4
        eor     x0, x0, x4
        cmn     x4, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x4
        cmn     x10, #1
        eor     x11, x11, x10
        adcs    x11, x11, x15
        eor     x12, x12, x10
        adcs    x12, x12, x1
        eor     x13, x13, x10
        adcs    x13, x13, x5
        eor     x14, x14, x10
        adcs    x14, x14, x9
        adcs    x3, x2, x10
        adcs    x4, x10, xzr
        adc     x10, x10, xzr
        adds    x13, x13, x15
        adcs    x14, x14, x1
        adcs    x3, x3, x5
        adcs    x4, x4, x9
        adc     x10, x10, x2
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        adds    x3, x3, x11
        adcs    x4, x4, x12
        adc     x10, x10, xzr
        add     x2, x10, #1
        lsl     x15, x2, #32
        sub     x16, x15, x2
        adds    x13, x13, x2
        adcs    x14, x14, x16
        adcs    x3, x3, xzr
        adcs    x4, x4, x15
        csetm   x7, lo
        adds    x13, x13, x7
        and     x16, x7, #0xffffffff00000000
        adcs    x14, x14, x16
        adcs    x3, x3, x7
        and     x15, x7, #0xfffffffeffffffff
        adc     x4, x4, x15
        stp     x13, x14, [sp, #160]
        stp     x3, x4, [sp, #176]
        ldp     x5, x6, [sp, #0]
        ldp     x4, x3, [sp, #64]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #16]
        ldp     x4, x3, [sp, #80]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        csetm   x3, cc
        adds    x5, x5, x3
        and     x4, x3, #0xffffffff00000000
        adcs    x6, x6, x4
        adcs    x7, x7, x3
        and     x4, x3, #0xfffffffeffffffff
        adc     x8, x8, x4
        stp     x5, x6, [sp, #0]
        stp     x7, x8, [sp, #16]
        ldp     x5, x6, [sp, #128]
        ldp     x4, x3, [sp, #0]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #144]
        ldp     x4, x3, [sp, #16]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        csetm   x3, cc
        adds    x5, x5, x3
        and     x4, x3, #0xffffffff00000000
        adcs    x6, x6, x4
        adcs    x7, x7, x3
        and     x4, x3, #0xfffffffeffffffff
        adc     x8, x8, x4
        stp     x5, x6, [sp, #128]
        stp     x7, x8, [sp, #144]
        ldp     x3, x4, [sp, #96]
        ldp     x5, x6, [sp, #112]
        ldp     x7, x8, [x19, #32]
        ldp     x9, x10, [x19, #48]
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x3, x4
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        stp     x13, x14, [sp, #96]
        stp     x11, x12, [sp, #112]
        mul     x11, x5, x9
        mul     x13, x6, x10
        umulh   x12, x5, x9
        adds    x16, x11, x13
        umulh   x14, x6, x10
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x5, x6
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x10, x9
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        subs    x3, x5, x3
        sbcs    x4, x6, x4
        ngc     x5, xzr
        cmn     x5, #1
        eor     x3, x3, x5
        adcs    x3, x3, xzr
        eor     x4, x4, x5
        adcs    x4, x4, xzr
        subs    x7, x7, x9
        sbcs    x8, x8, x10
        ngc     x9, xzr
        cmn     x9, #1
        eor     x7, x7, x9
        adcs    x7, x7, xzr
        eor     x8, x8, x9
        adcs    x8, x8, xzr
        eor     x10, x5, x9
        ldp     x15, x1, [sp, #96]
        adds    x15, x11, x15
        adcs    x1, x12, x1
        ldp     x5, x9, [sp, #112]
        adcs    x5, x13, x5
        adcs    x9, x14, x9
        adc     x2, xzr, xzr
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        cneg    x3, x3, lo
        csetm   x4, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x3, x0
        umulh   x0, x3, x0
        cinv    x4, x4, lo
        eor     x16, x16, x4
        eor     x0, x0, x4
        cmn     x4, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x4
        cmn     x10, #1
        eor     x11, x11, x10
        adcs    x11, x11, x15
        eor     x12, x12, x10
        adcs    x12, x12, x1
        eor     x13, x13, x10
        adcs    x13, x13, x5
        eor     x14, x14, x10
        adcs    x14, x14, x9
        adcs    x3, x2, x10
        adcs    x4, x10, xzr
        adc     x10, x10, xzr
        adds    x13, x13, x15
        adcs    x14, x14, x1
        adcs    x3, x3, x5
        adcs    x4, x4, x9
        adc     x10, x10, x2
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        adds    x3, x3, x11
        adcs    x4, x4, x12
        adc     x10, x10, xzr
        add     x2, x10, #1
        lsl     x15, x2, #32
        sub     x16, x15, x2
        adds    x13, x13, x2
        adcs    x14, x14, x16
        adcs    x3, x3, xzr
        adcs    x4, x4, x15
        csetm   x7, lo
        adds    x13, x13, x7
        and     x16, x7, #0xffffffff00000000
        adcs    x14, x14, x16
        adcs    x3, x3, x7
        and     x15, x7, #0xfffffffeffffffff
        adc     x4, x4, x15
        stp     x13, x14, [sp, #96]
        stp     x3, x4, [sp, #112]
        ldp     x3, x4, [sp, #32]
        ldp     x5, x6, [sp, #48]
        ldp     x7, x8, [sp, #128]
        ldp     x9, x10, [sp, #144]
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x3, x4
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        stp     x13, x14, [sp, #128]
        stp     x11, x12, [sp, #144]
        mul     x11, x5, x9
        mul     x13, x6, x10
        umulh   x12, x5, x9
        adds    x16, x11, x13
        umulh   x14, x6, x10
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x15, x5, x6
        cneg    x15, x15, lo
        csetm   x1, lo
        subs    x0, x10, x9
        cneg    x0, x0, lo
        mul     x16, x15, x0
        umulh   x0, x15, x0
        cinv    x1, x1, lo
        eor     x16, x16, x1
        eor     x0, x0, x1
        cmn     x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x1
        subs    x3, x5, x3
        sbcs    x4, x6, x4
        ngc     x5, xzr
        cmn     x5, #1
        eor     x3, x3, x5
        adcs    x3, x3, xzr
        eor     x4, x4, x5
        adcs    x4, x4, xzr
        subs    x7, x7, x9
        sbcs    x8, x8, x10
        ngc     x9, xzr
        cmn     x9, #1
        eor     x7, x7, x9
        adcs    x7, x7, xzr
        eor     x8, x8, x9
        adcs    x8, x8, xzr
        eor     x10, x5, x9
        ldp     x15, x1, [sp, #128]
        adds    x15, x11, x15
        adcs    x1, x12, x1
        ldp     x5, x9, [sp, #144]
        adcs    x5, x13, x5
        adcs    x9, x14, x9
        adc     x2, xzr, xzr
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x0, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x0
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        cneg    x3, x3, lo
        csetm   x4, lo
        subs    x0, x8, x7
        cneg    x0, x0, lo
        mul     x16, x3, x0
        umulh   x0, x3, x0
        cinv    x4, x4, lo
        eor     x16, x16, x4
        eor     x0, x0, x4
        cmn     x4, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x0
        adc     x14, x14, x4
        cmn     x10, #1
        eor     x11, x11, x10
        adcs    x11, x11, x15
        eor     x12, x12, x10
        adcs    x12, x12, x1
        eor     x13, x13, x10
        adcs    x13, x13, x5
        eor     x14, x14, x10
        adcs    x14, x14, x9
        adcs    x3, x2, x10
        adcs    x4, x10, xzr
        adc     x10, x10, xzr
        adds    x13, x13, x15
        adcs    x14, x14, x1
        adcs    x3, x3, x5
        adcs    x4, x4, x9
        adc     x10, x10, x2
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x0, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x0
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x0, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x0
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        adds    x3, x3, x11
        adcs    x4, x4, x12
        adc     x10, x10, xzr
        add     x2, x10, #1
        lsl     x15, x2, #32
        sub     x16, x15, x2
        adds    x13, x13, x2
        adcs    x14, x14, x16
        adcs    x3, x3, xzr
        adcs    x4, x4, x15
        csetm   x7, lo
        adds    x13, x13, x7
        and     x16, x7, #0xffffffff00000000
        adcs    x14, x14, x16
        adcs    x3, x3, x7
        and     x15, x7, #0xfffffffeffffffff
        adc     x4, x4, x15
        stp     x13, x14, [sp, #128]
        stp     x3, x4, [sp, #144]
        ldp     x5, x6, [sp, #128]
        ldp     x4, x3, [sp, #96]
        subs    x5, x5, x4
        sbcs    x6, x6, x3
        ldp     x7, x8, [sp, #144]
        ldp     x4, x3, [sp, #112]
        sbcs    x7, x7, x4
        sbcs    x8, x8, x3
        csetm   x3, cc
        adds    x5, x5, x3
        and     x4, x3, #0xffffffff00000000
        adcs    x6, x6, x4
        adcs    x7, x7, x3
        and     x4, x3, #0xfffffffeffffffff
        adc     x8, x8, x4
        stp     x5, x6, [sp, #128]
        stp     x7, x8, [sp, #144]
        ldp     x0, x1, [x19, #64]
        ldp     x2, x3, [x19, #80]
        orr     x4, x0, x1
        orr     x5, x2, x3
        orr     x4, x4, x5
        cmp     x4, xzr
        ldp     x0, x1, [sp, #0]
        ldp     x12, x13, [x20]
        csel    x0, x0, x12, ne
        csel    x1, x1, x13, ne
        ldp     x2, x3, [sp, #16]
        ldp     x12, x13, [x20, #16]
        csel    x2, x2, x12, ne
        csel    x3, x3, x13, ne
        ldp     x4, x5, [sp, #128]
        ldp     x12, x13, [x20, #32]
        csel    x4, x4, x12, ne
        csel    x5, x5, x13, ne
        ldp     x6, x7, [sp, #144]
        ldp     x12, x13, [x20, #48]
        csel    x6, x6, x12, ne
        csel    x7, x7, x13, ne
        ldp     x8, x9, [sp, #160]
        mov     x12, #0x0000000000000001
        mov     x13, #0x00000000ffffffff
        csel    x8, x8, x12, ne
        csel    x9, x9, x13, ne
        ldp     x10, x11, [sp, #176]
        mov     x13, #0x0000000100000000
        csel    x10, x10, xzr, ne
        csel    x11, x11, x13, ne
        stp     x0, x1, [x17]
        stp     x2, x3, [x17, #16]
        stp     x4, x5, [x17, #32]
        stp     x6, x7, [x17, #48]
        stp     x8, x9, [x17, #64]
        stp     x10, x11, [x17, #80]
        CFI_INC_SP(192)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_sm2_montjmixadd)

// Copy of bignum_montinv_sm2

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montinv_sm2)

Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montinv_sm2:
        CFI_START
        CFI_PUSH2(x19,x20)
        CFI_PUSH2(x21,x22)
        CFI_PUSH2(x23,x24)
        CFI_DEC_SP(160)
        mov     x20, x0
        mov     x10, #0xffffffffffffffff
        mov     x11, #0xffffffff00000000
        mov     x13, #0xfffffffeffffffff
        stp     x10, x11, [sp]
        stp     x10, x13, [sp, #16]
        str     xzr, [sp, #32]
        ldp     x2, x3, [x1]
        subs    x10, x2, #-1
        sbcs    x11, x3, x11
        ldp     x4, x5, [x1, #16]
        adcs    x12, x4, xzr
        sbcs    x13, x5, x13
        csel    x2, x2, x10, cc
        csel    x3, x3, x11, cc
        csel    x4, x4, x12, cc
        csel    x5, x5, x13, cc
        stp     x2, x3, [sp, #48]
        stp     x4, x5, [sp, #64]
        str     xzr, [sp, #80]
        stp     xzr, xzr, [sp, #96]
        stp     xzr, xzr, [sp, #112]
        mov     x10, #0x0000000000100000
        orr     x10, x10, #0x000c000000000000
        mov     x11, #0x000c000000000000
        sub     x11, x11, #0x80000
        stp     x10, x11, [sp, #128]
        mov     x12, #0x0004000000000000
        orr     x12, x12, #0x00000000000c0000
        mov     x13, #0x0018000000000000
        orr     x13, x13, #0x0000000000040000
        stp     x12, x13, [sp, #144]
        mov     x21, #10
        mov     x22, #1
        b       Lsm2_montjscalarmuldouble_VARIABLE_TIME_inv_midloop
Lsm2_montjscalarmuldouble_VARIABLE_TIME_inv_loop:
        cmp     x10, xzr
        csetm   x14, mi
        cneg    x10, x10, mi
        cmp     x11, xzr
        csetm   x15, mi
        cneg    x11, x11, mi
        cmp     x12, xzr
        csetm   x16, mi
        cneg    x12, x12, mi
        cmp     x13, xzr
        csetm   x17, mi
        cneg    x13, x13, mi
        and     x0, x10, x14
        and     x1, x11, x15
        add     x9, x0, x1
        and     x0, x12, x16
        and     x1, x13, x17
        add     x19, x0, x1
        ldr     x7, [sp]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x4, x9, x0
        adc     x2, xzr, x1
        ldr     x8, [sp, #48]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x4, x4, x0
        adc     x2, x2, x1
        eor     x1, x7, x16
        mul     x0, x1, x12
        umulh   x1, x1, x12
        adds    x5, x19, x0
        adc     x3, xzr, x1
        eor     x1, x8, x17
        mul     x0, x1, x13
        umulh   x1, x1, x13
        adds    x5, x5, x0
        adc     x3, x3, x1
        ldr     x7, [sp, #8]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x2, x2, x0
        adc     x6, xzr, x1
        ldr     x8, [sp, #56]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x2, x2, x0
        adc     x6, x6, x1
        extr    x4, x2, x4, #59
        str     x4, [sp]
        eor     x1, x7, x16
        mul     x0, x1, x12
        umulh   x1, x1, x12
        adds    x3, x3, x0
        adc     x4, xzr, x1
        eor     x1, x8, x17
        mul     x0, x1, x13
        umulh   x1, x1, x13
        adds    x3, x3, x0
        adc     x4, x4, x1
        extr    x5, x3, x5, #59
        str     x5, [sp, #48]
        ldr     x7, [sp, #16]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x6, x6, x0
        adc     x5, xzr, x1
        ldr     x8, [sp, #64]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x6, x6, x0
        adc     x5, x5, x1
        extr    x2, x6, x2, #59
        str     x2, [sp, #8]
        eor     x1, x7, x16
        mul     x0, x1, x12
        umulh   x1, x1, x12
        adds    x4, x4, x0
        adc     x2, xzr, x1
        eor     x1, x8, x17
        mul     x0, x1, x13
        umulh   x1, x1, x13
        adds    x4, x4, x0
        adc     x2, x2, x1
        extr    x3, x4, x3, #59
        str     x3, [sp, #56]
        ldr     x7, [sp, #24]
        eor     x1, x7, x14
        ldr     x23, [sp, #32]
        eor     x3, x23, x14
        and     x3, x3, x10
        neg     x3, x3
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x5, x5, x0
        adc     x3, x3, x1
        ldr     x8, [sp, #72]
        eor     x1, x8, x15
        ldr     x24, [sp, #80]
        eor     x0, x24, x15
        and     x0, x0, x11
        sub     x3, x3, x0
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x5, x5, x0
        adc     x3, x3, x1
        extr    x6, x5, x6, #59
        str     x6, [sp, #16]
        extr    x5, x3, x5, #59
        str     x5, [sp, #24]
        asr     x3, x3, #59
        str     x3, [sp, #32]
        eor     x1, x7, x16
        eor     x5, x23, x16
        and     x5, x5, x12
        neg     x5, x5
        mul     x0, x1, x12
        umulh   x1, x1, x12
        adds    x2, x2, x0
        adc     x5, x5, x1
        eor     x1, x8, x17
        eor     x0, x24, x17
        and     x0, x0, x13
        sub     x5, x5, x0
        mul     x0, x1, x13
        umulh   x1, x1, x13
        adds    x2, x2, x0
        adc     x5, x5, x1
        extr    x4, x2, x4, #59
        str     x4, [sp, #64]
        extr    x2, x5, x2, #59
        str     x2, [sp, #72]
        asr     x5, x5, #59
        str     x5, [sp, #80]
        ldr     x7, [sp, #96]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x4, x9, x0
        adc     x2, xzr, x1
        ldr     x8, [sp, #128]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x4, x4, x0
        str     x4, [sp, #96]
        adc     x2, x2, x1
        eor     x1, x7, x16
        mul     x0, x1, x12
        umulh   x1, x1, x12
        adds    x5, x19, x0
        adc     x3, xzr, x1
        eor     x1, x8, x17
        mul     x0, x1, x13
        umulh   x1, x1, x13
        adds    x5, x5, x0
        str     x5, [sp, #128]
        adc     x3, x3, x1
        ldr     x7, [sp, #104]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x2, x2, x0
        adc     x6, xzr, x1
        ldr     x8, [sp, #136]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x2, x2, x0
        str     x2, [sp, #104]
        adc     x6, x6, x1
        eor     x1, x7, x16
        mul     x0, x1, x12
        umulh   x1, x1, x12
        adds    x3, x3, x0
        adc     x4, xzr, x1
        eor     x1, x8, x17
        mul     x0, x1, x13
        umulh   x1, x1, x13
        adds    x3, x3, x0
        str     x3, [sp, #136]
        adc     x4, x4, x1
        ldr     x7, [sp, #112]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x6, x6, x0
        adc     x5, xzr, x1
        ldr     x8, [sp, #144]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x6, x6, x0
        str     x6, [sp, #112]
        adc     x5, x5, x1
        eor     x1, x7, x16
        mul     x0, x1, x12
        umulh   x1, x1, x12
        adds    x4, x4, x0
        adc     x2, xzr, x1
        eor     x1, x8, x17
        mul     x0, x1, x13
        umulh   x1, x1, x13
        adds    x4, x4, x0
        str     x4, [sp, #144]
        adc     x2, x2, x1
        ldr     x7, [sp, #120]
        eor     x1, x7, x14
        and     x3, x14, x10
        neg     x3, x3
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x5, x5, x0
        adc     x3, x3, x1
        ldr     x8, [sp, #152]
        eor     x1, x8, x15
        and     x0, x15, x11
        sub     x3, x3, x0
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x5, x5, x0
        adc     x3, x3, x1
        ldp     x0, x1, [sp, #96]
        ldr     x6, [sp, #112]
        mov     x14, #0xe000000000000000
        adds    x0, x0, x14
        mov     x11, #0x1fffffffffffffff
        adcs    x1, x1, x11
        mov     x10, #0xffffffffe0000000
        adcs    x6, x6, x10
        sbcs    x5, x5, xzr
        and     x14, x11, #0xffffffffdfffffff
        adc     x3, x3, x14
        lsl     x10, x0, #32
        lsr     x24, x0, #32
        subs    x14, x10, x0
        sbc     x11, x24, xzr
        subs    x1, x1, x14
        sbcs    x6, x6, x11
        sbcs    x5, x5, x10
        sbc     x14, x0, x24
        adds    x3, x3, x14
        csetm   x14, cs
        subs    x1, x1, x14
        and     x11, x14, #0xffffffff00000000
        sbcs    x6, x6, x11
        and     x10, x14, #0xfffffffeffffffff
        sbcs    x5, x5, x14
        sbc     x3, x3, x10
        stp     x1, x6, [sp, #96]
        stp     x5, x3, [sp, #112]
        eor     x1, x7, x16
        and     x5, x16, x12
        neg     x5, x5
        mul     x0, x1, x12
        umulh   x1, x1, x12
        adds    x2, x2, x0
        adc     x5, x5, x1
        eor     x1, x8, x17
        and     x0, x17, x13
        sub     x5, x5, x0
        mul     x0, x1, x13
        umulh   x1, x1, x13
        adds    x2, x2, x0
        adc     x5, x5, x1
        ldp     x0, x1, [sp, #128]
        ldr     x3, [sp, #144]
        mov     x14, #0xe000000000000000
        adds    x0, x0, x14
        mov     x11, #0x1fffffffffffffff
        adcs    x1, x1, x11
        mov     x10, #0xffffffffe0000000
        adcs    x3, x3, x10
        sbcs    x2, x2, xzr
        and     x14, x11, #0xffffffffdfffffff
        adc     x5, x5, x14
        lsl     x10, x0, #32
        lsr     x24, x0, #32
        subs    x14, x10, x0
        sbc     x11, x24, xzr
        subs    x1, x1, x14
        sbcs    x3, x3, x11
        sbcs    x2, x2, x10
        sbc     x14, x0, x24
        adds    x5, x5, x14
        csetm   x14, cs
        subs    x1, x1, x14
        and     x11, x14, #0xffffffff00000000
        sbcs    x3, x3, x11
        and     x10, x14, #0xfffffffeffffffff
        sbcs    x2, x2, x14
        sbc     x5, x5, x10
        stp     x1, x3, [sp, #128]
        stp     x2, x5, [sp, #144]
Lsm2_montjscalarmuldouble_VARIABLE_TIME_inv_midloop:
        mov     x1, x22
        ldr     x2, [sp]
        ldr     x3, [sp, #48]
        asr     x1, x1, #1
        mov     x17, #0x80000
        add     x17, x17, x17, lsl #21
        ubfx    x4, x2, #1, #19
        orr     x4, x4, #0xffffff0000000000
        and     x5, x3, #0xfffff
        orr     x5, x5, #0xc000000000000000
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        add     x8, x4, #0x80, lsl #12
        sbfx    x8, x8, #20, #21
        add     x9, x4, x17
        asr     x9, x9, #41
        add     x10, x5, #0x100, lsl #12
        sbfx    x10, x10, #21, #21
        add     x11, x5, x17, lsl #1
        asr     x11, x11, #42
        mul     x6, x8, x2
        mul     x7, x9, x3
        mul     x2, x10, x2
        mul     x3, x11, x3
        add     x4, x6, x7
        add     x5, x2, x3
        asr     x2, x4, #20
        asr     x3, x5, #20
        ubfx    x4, x2, #1, #19
        orr     x4, x4, #0xffffff0000000000
        and     x5, x3, #0xfffff
        orr     x5, x5, #0xc000000000000000
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        add     x12, x4, #0x80, lsl #12
        sbfx    x12, x12, #20, #21
        add     x13, x4, x17
        asr     x13, x13, #41
        add     x14, x5, #0x100, lsl #12
        sbfx    x14, x14, #21, #21
        add     x15, x5, x17, lsl #1
        asr     x15, x15, #42
        mul     x6, x12, x2
        mul     x7, x13, x3
        mul     x2, x14, x2
        mul     x3, x15, x3
        add     x4, x6, x7
        add     x5, x2, x3
        asr     x2, x4, #20
        asr     x3, x5, #20
        ubfx    x4, x2, #1, #19
        orr     x4, x4, #0xffffff0000000000
        and     x5, x3, #0xfffff
        orr     x5, x5, #0xc000000000000000
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        mul     x2, x12, x8
        mul     x3, x12, x9
        mul     x6, x14, x8
        mul     x7, x14, x9
        madd    x8, x13, x10, x2
        madd    x9, x13, x11, x3
        madd    x16, x15, x10, x6
        madd    x17, x15, x11, x7
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        tst     x5, #0x1
        eor     x6, x4, x1, asr #63
        asr     x0, x5, #1
        csel    x6, x6, xzr, ne
        add     x7, x1, #0x1
        ccmp    x1, xzr, #0xa, ne
        sub     x5, x0, x6
        csneg   x1, x7, x1, lt
        csel    x4, x4, x0, lt
        add     x12, x4, #0x80, lsl #12
        sbfx    x12, x12, #21, #21
        mov     x15, #0x80000
        add     x15, x15, x15, lsl #21
        add     x13, x4, x15
        asr     x13, x13, #42
        add     x14, x5, #0x100, lsl #12
        sbfx    x14, x14, #22, #21
        add     x15, x5, x15, lsl #1
        asr     x15, x15, #43
        mneg    x2, x12, x8
        mneg    x3, x12, x9
        mneg    x4, x14, x8
        mneg    x5, x14, x9
        msub    x10, x13, x16, x2
        msub    x11, x13, x17, x3
        msub    x12, x15, x16, x4
        msub    x13, x15, x17, x5
        adc     x1, x1, x1
        mov     x22, x1
        subs    x21, x21, #1
        bne     Lsm2_montjscalarmuldouble_VARIABLE_TIME_inv_loop
        ldr     x0, [sp]
        ldr     x1, [sp, #48]
        mul     x0, x0, x10
        madd    x1, x1, x11, x0
        asr     x0, x1, #63
        cmp     x10, xzr
        csetm   x14, mi
        cneg    x10, x10, mi
        eor     x14, x14, x0
        cmp     x11, xzr
        csetm   x15, mi
        cneg    x11, x11, mi
        eor     x15, x15, x0
        cmp     x12, xzr
        csetm   x16, mi
        cneg    x12, x12, mi
        eor     x16, x16, x0
        cmp     x13, xzr
        csetm   x17, mi
        cneg    x13, x13, mi
        eor     x17, x17, x0
        and     x0, x10, x14
        and     x1, x11, x15
        add     x9, x0, x1
        ldr     x7, [sp, #96]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x4, x9, x0
        adc     x2, xzr, x1
        ldr     x8, [sp, #128]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x4, x4, x0
        str     x4, [sp, #96]
        adc     x2, x2, x1
        ldr     x7, [sp, #104]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x2, x2, x0
        adc     x6, xzr, x1
        ldr     x8, [sp, #136]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x2, x2, x0
        str     x2, [sp, #104]
        adc     x6, x6, x1
        ldr     x7, [sp, #112]
        eor     x1, x7, x14
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x6, x6, x0
        adc     x5, xzr, x1
        ldr     x8, [sp, #144]
        eor     x1, x8, x15
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x6, x6, x0
        str     x6, [sp, #112]
        adc     x5, x5, x1
        ldr     x7, [sp, #120]
        eor     x1, x7, x14
        and     x3, x14, x10
        neg     x3, x3
        mul     x0, x1, x10
        umulh   x1, x1, x10
        adds    x5, x5, x0
        adc     x3, x3, x1
        ldr     x8, [sp, #152]
        eor     x1, x8, x15
        and     x0, x15, x11
        sub     x3, x3, x0
        mul     x0, x1, x11
        umulh   x1, x1, x11
        adds    x5, x5, x0
        adc     x3, x3, x1
        ldp     x0, x1, [sp, #96]
        ldr     x2, [sp, #112]
        mov     x14, #0xe000000000000000
        adds    x0, x0, x14
        mov     x11, #0x1fffffffffffffff
        adcs    x1, x1, x11
        mov     x10, #0xffffffffe0000000
        adcs    x2, x2, x10
        sbcs    x5, x5, xzr
        and     x14, x11, #0xffffffffdfffffff
        adc     x3, x3, x14
        lsl     x10, x0, #32
        lsr     x24, x0, #32
        subs    x14, x10, x0
        sbc     x11, x24, xzr
        subs    x1, x1, x14
        sbcs    x2, x2, x11
        sbcs    x5, x5, x10
        sbc     x14, x0, x24
        adds    x3, x3, x14
        csetm   x14, cs
        subs    x1, x1, x14
        and     x11, x14, #0xffffffff00000000
        sbcs    x2, x2, x11
        and     x10, x14, #0xfffffffeffffffff
        sbcs    x5, x5, x14
        sbc     x3, x3, x10
        mov     x10, #0xffffffffffffffff
        subs    x10, x1, #-1
        mov     x11, #0xffffffff00000000
        sbcs    x11, x2, x11
        mov     x13, #0xfffffffeffffffff
        adcs    x12, x5, xzr
        sbcs    x13, x3, x13
        csel    x10, x1, x10, cc
        csel    x11, x2, x11, cc
        csel    x12, x5, x12, cc
        csel    x13, x3, x13, cc
        stp     x10, x11, [x20]
        stp     x12, x13, [x20, #16]
        CFI_INC_SP(160)
        CFI_POP2(x23,x24)
        CFI_POP2(x21,x22)
        CFI_POP2(x19,x20)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montinv_sm2)

// Copy of bignum_montmul_sm2

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2:
        CFI_START
        ldp     x3, x4, [x1]
        ldp     x5, x6, [x1, #16]
        ldp     x7, x8, [x2]
        ldp     x9, x10, [x2, #16]
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x17, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x17
        adcs    x14, x14, xzr
        subs    x15, x3, x4
        cneg    x15, x15, cc
        csetm   x1, cc
        subs    x17, x8, x7
        cneg    x17, x17, cc
        mul     x16, x15, x17
        umulh   x17, x15, x17
        cinv    x1, x1, cc
        eor     x16, x16, x1
        eor     x17, x17, x1
        adds    xzr, x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x17
        adc     x14, x14, x1
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x17, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x17
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x17, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x17
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        stp     x13, x14, [x0]
        stp     x11, x12, [x0, #16]
        mul     x11, x5, x9
        mul     x13, x6, x10
        umulh   x12, x5, x9
        adds    x16, x11, x13
        umulh   x14, x6, x10
        adcs    x17, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x17
        adcs    x14, x14, xzr
        subs    x15, x5, x6
        cneg    x15, x15, cc
        csetm   x1, cc
        subs    x17, x10, x9
        cneg    x17, x17, cc
        mul     x16, x15, x17
        umulh   x17, x15, x17
        cinv    x1, x1, cc
        eor     x16, x16, x1
        eor     x17, x17, x1
        adds    xzr, x1, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x17
        adc     x14, x14, x1
        subs    x3, x5, x3
        sbcs    x4, x6, x4
        sbc     x5, xzr, xzr
        adds    xzr, x5, #1
        eor     x3, x3, x5
        adcs    x3, x3, xzr
        eor     x4, x4, x5
        adcs    x4, x4, xzr
        subs    x7, x7, x9
        sbcs    x8, x8, x10
        sbc     x9, xzr, xzr
        adds    xzr, x9, #1
        eor     x7, x7, x9
        adcs    x7, x7, xzr
        eor     x8, x8, x9
        adcs    x8, x8, xzr
        eor     x10, x5, x9
        ldp     x15, x1, [x0]
        adds    x15, x11, x15
        adcs    x1, x12, x1
        ldp     x5, x9, [x0, #16]
        adcs    x5, x13, x5
        adcs    x9, x14, x9
        adc     x2, xzr, xzr
        mul     x11, x3, x7
        mul     x13, x4, x8
        umulh   x12, x3, x7
        adds    x16, x11, x13
        umulh   x14, x4, x8
        adcs    x17, x12, x14
        adcs    x14, x14, xzr
        adds    x12, x12, x16
        adcs    x13, x13, x17
        adcs    x14, x14, xzr
        subs    x3, x3, x4
        cneg    x3, x3, cc
        csetm   x4, cc
        subs    x17, x8, x7
        cneg    x17, x17, cc
        mul     x16, x3, x17
        umulh   x17, x3, x17
        cinv    x4, x4, cc
        eor     x16, x16, x4
        eor     x17, x17, x4
        adds    xzr, x4, #1
        adcs    x12, x12, x16
        adcs    x13, x13, x17
        adc     x14, x14, x4
        adds    xzr, x10, #1
        eor     x11, x11, x10
        adcs    x11, x11, x15
        eor     x12, x12, x10
        adcs    x12, x12, x1
        eor     x13, x13, x10
        adcs    x13, x13, x5
        eor     x14, x14, x10
        adcs    x14, x14, x9
        adcs    x3, x2, x10
        adcs    x4, x10, xzr
        adc     x10, x10, xzr
        adds    x13, x13, x15
        adcs    x14, x14, x1
        adcs    x3, x3, x5
        adcs    x4, x4, x9
        adc     x10, x10, x2
        lsl     x16, x11, #32
        lsr     x15, x11, #32
        subs    x1, x16, x11
        sbc     x17, x15, xzr
        subs    x12, x12, x1
        sbcs    x13, x13, x17
        sbcs    x14, x14, x16
        sbc     x11, x11, x15
        lsl     x16, x12, #32
        lsr     x15, x12, #32
        subs    x1, x16, x12
        sbc     x17, x15, xzr
        subs    x13, x13, x1
        sbcs    x14, x14, x17
        sbcs    x11, x11, x16
        sbc     x12, x12, x15
        adds    x3, x3, x11
        adcs    x4, x4, x12
        adc     x10, x10, xzr
        add     x2, x10, #1
        lsl     x15, x2, #32
        sub     x16, x15, x2
        adds    x13, x13, x2
        adcs    x14, x14, x16
        adcs    x3, x3, xzr
        adcs    x4, x4, x15
        csetm   x7, cc
        adds    x13, x13, x7
        and     x16, x7, #0xffffffff00000000
        adcs    x14, x14, x16
        adcs    x3, x3, x7
        and     x15, x7, #0xfffffffeffffffff
        adc     x4, x4, x15
        stp     x13, x14, [x0]
        stp     x3, x4, [x0, #16]
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_bignum_montmul_sm2)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif

// ****************************************************************************
// The precomputed table (read-only): the 64 affine points (2 * i + 1) * G for
// i = 0, ..., 63, each as x then y, both in Montgomery form (4 little-endian
// words each), 4096 bytes in all.
// ****************************************************************************

#if defined(__ELF__)
.section .rodata
.type S2N_BN_SYMBOL(sm2_montjscalarmuldouble_VARIABLE_TIME_table), %object
.size S2N_BN_SYMBOL(sm2_montjscalarmuldouble_VARIABLE_TIME_table), 4096
#elif defined(__APPLE__)
.const_data
#endif

        .balign 64
S2N_BN_SYMBOL(sm2_montjscalarmuldouble_VARIABLE_TIME_table):

// 1 * G

        .quad   0x61328990f418029e, 0x3e7981eddca6c050
        .quad   0xd6a1ed99ac24c3c3, 0x91167a5ee1c13b05
        .quad   0xc1354e593c2d0ddd, 0xc1f5e5788d3295fa
        .quad   0x8d4cfb066e2a48f8, 0x63cd65d481d735bd

// 3 * G

        .quad   0x1cda54fdab589e4a, 0x26765289db4f0a0d
        .quad   0x0a265a308ceb4a0a, 0x3019fd6bfe887c64
        .quad   0x0a10fbe94b2fc190, 0xf40aa52b87cbce60
        .quad   0xcc496bfa6dc13c97, 0x28ad34785bb3fbb4

// 5 * G

        .quad   0x9a5756336a9c8162, 0x15aa58f221dfcc53
        .quad   0x7ad354bf1ef5f4c5, 0x0f443ef363f875b9
        .quad   0x2e81d68fd3450133, 0xb30f4bbde3607d18
        .quad   0xb1826a4c362258ef, 0x7b415276142a6768

// 7 * G

        .quad   0xaa3531c781f06784, 0x0b89419307132520
        .quad   0x84ee5b69acfe18c5, 0xbbf492e0d9fbec28
        .quad   0x313a35c1e5f6186d, 0x0e449a2e757a01b8
        .quad   0x96c9b9922bd99baf, 0x2ba05a8f3b84d777

// 9 * G

        .quad   0x98e795c330fbde86, 0x8e5e0495ab21af8f
        .quad   0x3925bf83b48669b4, 0x77d88740469522c8
        .quad   0x8fbf8b5b987b04ce, 0x63c563a83aff4428
        .quad   0x5dc1116553a6e969, 0x822a6c2432697f4c

// 11 * G

        .quad   0x2b252ad03421e115, 0x7557c8c7c6affc01
        .quad   0xd90c19fd8a509267, 0x483da168e0d871c8
        .quad   0x72d6f9b3c10729bf, 0x5dd8402115b7061e
        .quad   0x9bfea2db9f2c587d, 0x528398a798641ec2

// 13 * G

        .quad   0x34e51c6a8000fe4e, 0x7da2bdfd89c46941
        .quad   0x667ba91de1bc2b2e, 0x3c80c9d010a73e5c
        .quad   0x4fadebbec7f5c64d, 0xaef09eb43ea35052
        .quad   0x167ee11b26ec55f9, 0x45fa508a85189260

// 15 * G

        .quad   0xf3489343dde97d4d, 0x9c14e38abbb2ce1f
        .quad   0x25866911cfddf221, 0x0df89411460efef1
        .quad   0xf713f30e73ae8326, 0xd9be66a8cdd274a1
        .quad   0xdf915ae236885947, 0x2c5c1e9e7878b781

// 17 * G

        .quad   0x3c126193cfbdfeff, 0x4a31dd204996d845
        .quad   0x48a76ba019f2b658, 0xbe3301428890a8bc
        .quad   0x287b34e1308aa041, 0xcbf5da24813adf29
        .quad   0xcdfc5a58cdcdc439, 0xbda3bda2198a6075

// 19 * G

        .quad   0xbefd338086712116, 0x9b9e9707884efe46
        .quad   0x611a1eec8c9e513f, 0xe2d8e3f53b6dbcec
        .quad   0x7cedab1c4f8964e4, 0xee12d062f4e139f8
        .quad   0x8e63c9c09a9af4f3, 0xe3246dbb8b907b23

// 21 * G

        .quad   0x83879486a0551c80, 0x1611dea0658e61be
        .quad   0x1fe95c821b935068, 0x8f01e0195b229223
        .quad   0x23017e057e93c389, 0xce4ac99d9840dd64
        .quad   0xddc9b9001de86399, 0x6abe5cc388015785

// 23 * G

        .quad   0x125cbed22eba7f39, 0xc7c42e766c488d44
        .quad   0xdb8991f9676915c4, 0xdf6ae5949183839f
        .quad   0x4f69c304c79f8bd1, 0x638cb070aa1662fa
        .quad   0xc7f68c72ba6f2599, 0x11bb84d91f6edfa9

// 25 * G

        .quad   0xc5957d29e7492326, 0x3addc3df0663f829
        .quad   0x8faa3169728cfdc1, 0xde53aa7c6b975134
        .quad   0xf481759befddc764, 0xd605474b09edaff3
        .quad   0xc7df1eb9653d48c9, 0xa71e6854c5040212

// 27 * G

        .quad   0x32861816d37c24cc, 0x5bb54ee2e427975a
        .quad   0x6da013d232f943a9, 0x0746a77a9bc202e5
        .quad   0x6db07a84cd1def5b, 0x9421fe7f861d9f9b
        .quad   0x71767292692181fb, 0x0560e7e5c9d2441d

// 29 * G

        .quad   0xdc64c4b054f1f257, 0xecb033c8b01196dc
        .quad   0x54e65f4d8202d5bd, 0x63afcc932b2fd451
        .quad   0x1e929a3930640fb7, 0xdc91387e5b361718
        .quad   0x10aadecbf8f0bbe8, 0x81d8f4660977e2bb

// 31 * G

        .quad   0x7b179a8bb889c78a, 0x069a7ab90aca32c5
        .quad   0xe4e5215e591b9a36, 0x7802fb3e3bd54630
        .quad   0x9a479313233c6eeb, 0x18c612ad4e1cbabc
        .quad   0x28a29273c0e36f3b, 0xf4e2dfb17d3deb26

// 33 * G

        .quad   0xf011b5e53dba2c0e, 0xa6c68448026d4f11
        .quad   0x11596db3c3f206fb, 0xc91c76dc29414a3c
        .quad   0x1839b9d1b94ddc7c, 0xdfb20ce756ae8610
        .quad   0x3e2b1cd9d8734400, 0x59f9329af01ea540

// 35 * G

        .quad   0x60494a8333733cbc, 0x8da622a027ed8157
        .quad   0x0022b1540471ad90, 0x3bd0a4c5d3568003
        .quad   0xdc8e2d03d932df23, 0x859ed9407a1f5159
        .quad   0xad670e632a375b0f, 0x15922fae9520db97

// 37 * G

        .quad   0x2c086d5e7da90fc9, 0x458e5ffd5cc27782
        .quad   0xc3f48611b9268939, 0x39fed873de4b9110
        .quad   0x16ef8f78fda698cc, 0xb028dc21a973bb50
        .quad   0x45eb849ee29b725b, 0xd41b5b6d14c6eae9

// 39 * G

        .quad   0x45191390039d646d, 0x983b7a2eb12ba339
        .quad   0xdfd30d3e5923e7d6, 0xae3590f0ba9d206a
        .quad   0x7d58d334b6d5e62a, 0xb15b05447e402b12
        .quad   0xac57e11362ae8e01, 0x4d83804cf473edee

// 41 * G

        .quad   0x178ca01b8b2c703c, 0x605bba530ab71a51
        .quad   0x2140948e3db948d5, 0xc45b26895fb6b8c1
        .quad   0x421f66def17b47bd, 0x57627a5a2e9b3ee5
        .quad   0xedf3920a66614339, 0x7ea619034b638a46

// 43 * G

        .quad   0x11aaa417e2147129, 0x3ccef5c2f88a0a30
        .quad   0x78d5207a90283f97, 0xba1261e9d25226b6
        .quad   0xbfc79248d1e7a01c, 0x373f1cd5941ab2bd
        .quad   0xf0881e2119a0668b, 0x7b7937891f77bf0a

// 45 * G

        .quad   0xb5c1f5d3bfba043b, 0xaff4f896e975f03b
        .quad   0xea1f39bdae2cbb01, 0x4cc1c4cba62915ff
        .quad   0x5eb4afa389e943b8, 0x8c4d27e5154e565a
        .quad   0x4e2e5a7e7f2bced6, 0x7af408e24487f6a3

// 47 * G

        .quad   0xf663899712118abd, 0x2ba6e754097da3a7
        .quad   0x1df820850fdf9985, 0xbf73502a546c864a
        .quad   0xdfde9323c02d9ce0, 0x580491e2e4dd0e7d
        .quad   0xe71522d2ae43b9b4, 0x876e36276a231a41

// 49 * G

        .quad   0x123d9ca2a294d7ea, 0x8699063b4492569b
        .quad   0x6a50eae9a8dd86c3, 0x3d757d1012c06c38
        .quad   0x5a92c2c03e41e556, 0xa64595eb6330c21a
        .quad   0x70d8141ae184d925, 0x8543f2cea2f10304

// 51 * G

        .quad   0x8e8b28e32040178e, 0xceff8f3e971725fc
        .quad   0x4a97b6fafcee2cc1, 0x775df6a9bac85b56
        .quad   0x32e5cbe6d28a21cc, 0xe8b86adaae2b82db
        .quad   0x44dfbb5086e38e96, 0x45d3fe7d1afc2d4b

// 53 * G

        .quad   0xf3b1701f32866e57, 0xf076847359de0f2e
        .quad   0xe55d7aedab57962d, 0x450049852b60cabb
        .quad   0x8d539d6ed5498888, 0x176ce1a0a5e0ff6a
        .quad   0xcb7c15efdc088c50, 0x90393d7ac9a9ae2f

// 55 * G

        .quad   0x36c84e34520d216d, 0x2b2ef6b5c666171c
        .quad   0x9469b91f2ce29d37, 0x3ecd84e7c15f20aa
        .quad   0xf1090635292edd2c, 0x6d4393627c3447f6
        .quad   0x51b9a0a93eea3fdf, 0x68e0d1f89e57e450

// 57 * G

        .quad   0x305183eb00973d66, 0x1ce6676095baf07c
        .quad   0x74c9d97174822e13, 0x2ccd7fbb76b5e6ef
        .quad   0x51688b49a3e1ca18, 0x1beb5bbba603f2f1
        .quad   0x09a231d1962534b6, 0x70417ce1afa92f75

// 59 * G

        .quad   0x1d92c36c7c1f5d3b, 0x1e60b19be11df757
        .quad   0x20261501e37e36f6, 0xb68a9aaa29bc86e3
        .quad   0xfba81eaaf61d23ca, 0x63440834d5adaa18
        .quad   0xa80d76eda5f93bb8, 0x3264283d5a728480

// 61 * G

        .quad   0x2f302d589c341f84, 0x264911a784f130ba
        .quad   0x30bed4083ee64343, 0xd7d6e92d5dc5868a
        .quad   0x9207456880adb3fb, 0x005ab33ca133123e
        .quad   0x105119fd42e1da50, 0x6987117db7f6b1e8

// 63 * G

        .quad   0xd5f6110a865c665a, 0xddc3afe130c08b4c
        .quad   0x4df3d04aefec26fc, 0xf229bddfb035af5d
        .quad   0x364913cfd191b439, 0xf41b8f6d5a7fa8a4
        .quad   0x677cc51b6f6c1219, 0x593afe4a148b7f64

// 65 * G

        .quad   0x124757d71513f2c6, 0x5e203f2109817668
        .quad   0x3f9f8a37d3e6da9f, 0xb9263196e1d390a7
        .quad   0x4720eca0bed9828e, 0x6c7c7f8720f9d7bd
        .quad   0xfa5bbbd87c894df1, 0xb00bdef86172d75c

// 67 * G

        .quad   0xea42cc2c505212c9, 0x0afcc809662af6ba
        .quad   0x201e4b74060c2250, 0x5b3fae4c96c2f62f
        .quad   0xb5c33e735cd631a0, 0x21aca03f26b1531f
        .quad   0xccb1a18b1c84e42b, 0x2c48bb7e05e3ad4e

// 69 * G

        .quad   0x3701b60f3ad32909, 0x9d610046a0119575
        .quad   0x4cf005aa7e73602a, 0x23ecc9dda8b65112
        .quad   0x76dfba4d17c0a695, 0x8c87aed1b1ec39bf
        .quad   0x6fb7fac5ecebf183, 0x2cf13dd7fb042003

// 71 * G

        .quad   0x6ce57d532a968d88, 0x200a023c676c9829
        .quad   0xc72baf75878a5613, 0x1c1038956339ae70
        .quad   0xe9ec386bc9e646d2, 0xf570dd7cc42cb50b
        .quad   0x69326524067a23c9, 0xb45df1e24eeb3eb9

// 73 * G

        .quad   0x69a69190c60ae981, 0xc2f13646e4f15b59
        .quad   0x738021ec516b36d9, 0x62a6619d31689c80
        .quad   0x2ea2b8b328e7e9a9, 0xb7a7297606648785
        .quad   0x19677822c6de11dc, 0x3a77970f9e1329a4

// 75 * G

        .quad   0xe8ea959d6d72b2c2, 0x9b82aa7e55c07a06
        .quad   0xabb2af52c8243c53, 0xfad2cd12c63ccf99
        .quad   0x7867cacdca62bea4, 0x44074e006182fd52
        .quad   0x008cd006b9166903, 0x8929994327d112b3

// 77 * G

        .quad   0x7545054242941039, 0xf3a407fa19188453
        .quad   0xac66b0223c0cd37d, 0x4b331cf18f157ecf
        .quad   0x2a952f478fdef629, 0xfb9376edf905deec
        .quad   0x6212e626ba626e8c, 0x6ed268bc633ddb9b

// 79 * G

        .quad   0x4e11a51b7c6764c7, 0x797d91be999cd6b1
        .quad   0xcc31ca66612e6b2c, 0x459600af4e5de449
        .quad   0xa7c1ad3ac8bc8eed, 0x6af51921343c57cd
        .quad   0x97e9773d0c5493d8, 0xff414f7818f346d1

// 81 * G

        .quad   0xd4976545681352cd, 0x92e7cf1ff5c9c965
        .quad   0x6d4615c64e35223c, 0x7e620c7c6f39c2eb
        .quad   0x27d2f96f3efe3d49, 0x223e8f61989cb399
        .quad   0x68dc9384f2c29756, 0x127966dbbfd7c19e

// 83 * G

        .quad   0xe8ee9040de18d5e0, 0x1d31088b3f16d135
        .quad   0x18eb39d91ddd96e2, 0x34b9cddf2dc35e42
        .quad   0x6c31d9ae3611a91d, 0xa26b477587abf745
        .quad   0xadaf400d8f41f32d, 0xbacfced034bf48a3

// 85 * G

        .quad   0x83410a8617698da2, 0xde2a7c6075b2a5d6
        .quad   0xe30559e47060c227, 0x8acd4bfd16de96c7
        .quad   0xb698807dba665a37, 0xf8eaa06379f49a84
        .quad   0x5527c3e10073aa7d, 0x5340393de6981b17

// 87 * G

        .quad   0xfb8def142d38e2d8, 0x905fd63cd5847ba0
        .quad   0x2c3eb9bb5f815507, 0x403146bd1f24a2d4
        .quad   0x2565eb8a60b69dcd, 0xbff5ca2a5a984b9f
        .quad   0x71503bc04f12ccc8, 0x652e7f17d567056b

// 89 * G

        .quad   0x4abf18feb0d7d136, 0xfc55252b416e4407
        .quad   0x0c98a52cd1ff41af, 0x28a37f77fcc1f48b
        .quad   0x72c02e9409a7105d, 0xe4929d675b2f4f3c
        .quad   0xc480e2d9d89307e6, 0x62072cc42827b8b9

// 91 * G

        .quad   0x0519aee3dfef03d8, 0xaa15a76fe5025b67
        .quad   0x8fd89ec7abe1a574, 0x3dc94989c708b126
        .quad   0x12c4308daacf8e22, 0xdddd6a34980c828c
        .quad   0x2f5a9e8b0b286a84, 0x398d0e00f968bc7d

// 93 * G

        .quad   0x88dd1236fa134188, 0xe91514b6f3c0e6d2
        .quad   0x7ddb9c4de392219e, 0x029d7e8ca3310dfb
        .quad   0xf89a37860892699e, 0x67291452233e6095
        .quad   0x1e5558c2f71658f7, 0x2be3ef8bf4bd6f80

// 95 * G

        .quad   0xd915300da94acbb5, 0x03d101568656995f
        .quad   0x40c0dbc6023a05fe, 0x2bfdb1cf13f1cc11
        .quad   0x03dbc620c8121169, 0x6b9f2a4b75c248ec
        .quad   0x90c7d9abc7aa96d9, 0x957dc6fd66a76458

// 97 * G

        .quad   0x4fc8d3972b15d1ab, 0x4e2c161d77bf1641
        .quad   0x01bda3efb2c3f54f, 0xe122cbfe4bd44698
        .quad   0xf3d47e12ad23e93e, 0xf0551bf2b4213356
        .quad   0x0d25d187c0a0e7b4, 0x16e89bad5b664173

// 99 * G

        .quad   0x0ffb09941bf63838, 0xb302857c1c99bfb9
        .quad   0x0cd0975d80a07311, 0x2de375db1d42e9c4
        .quad   0xc8c4a634d6aeaa13, 0xfadb2af476f6388b
        .quad   0x999a4659a33ece95, 0x440b00da5b13f082

// 101 * G

        .quad   0xc5b9eb56f5311d91, 0x50782c6626d2a4da
        .quad   0xc7fe1bb11c57ff24, 0x2be110cb0acd02c3
        .quad   0xed4b6995d24e52bf, 0x5e06881c738d0d5b
        .quad   0x12a228c86c4d2fd2, 0x3c1220400a8432d0

// 103 * G

        .quad   0x17607a5d7d08daa7, 0xaea278c73bc15918
        .quad   0xf8f0d41284a79caf, 0xd7660e4d40253f74
        .quad   0x857d08ef1eb76bbb, 0xd6e8bc47efd1a173
        .quad   0x9ffa315f24426d4c, 0x762ec306ca761300

// 105 * G

        .quad   0xfe38f6c5079366da, 0x8bd4009468293961
        .quad   0x5cad100a12e6cd53, 0xc4e407a3776d5640
        .quad   0xb4d6929e9cdee81d, 0xb041d0bc441718a6
        .quad   0xdce45a5bed6853f3, 0xec4b0d6b9dc59d9b

// 107 * G

        .quad   0xb8e9f6a5d90d3327, 0xf45635bfafbebba9
        .quad   0xebb2e2552cf95280, 0xda0c71613494c91a
        .quad   0x605fac13e92e3c79, 0x74dfc442ea49d71d
        .quad   0x2e68c217a2e86017, 0xb8a8a4dac25d81d8

// 109 * G

        .quad   0xfeccd172c466f56b, 0xad2c7552e5dca8e4
        .quad   0xc8a263ff45cde6b7, 0x71c439e469f3d612
        .quad   0x76777f45e802b2c8, 0xbbcb3681f0ac1d38
        .quad   0x28b5ba94d00b561a, 0x7674edb03e808dfe

// 111 * G

        .quad   0x70c191f58bede9d5, 0x27f34850c68f8eb3
        .quad   0xf6b9c6cb2bd19138, 0x5259ba801512b66c
        .quad   0x9d6e3649aa4ebc83, 0x8f86e04754558721
        .quad   0xed6c3b567d0dc375, 0x56cbdb00b408ac72

// 113 * G

        .quad   0x326860a3410ea77d, 0xb87079323cd367ca
        .quad   0x845c22e377c72f04, 0x7f67036678ad3110
        .quad   0xd52fe71ac3d50648, 0x26b482b0e5a1bc67
        .quad   0x583d7ebec0715740, 0x9494d94308a56eef

// 115 * G

        .quad   0xb13e43ff700bec14, 0x4815df58b71936ac
        .quad   0x13ae76f9c1c1edad, 0xe103125746fbab8f
        .quad   0xc8f310c4d571f217, 0xdfacf9a48fe5bf00
        .quad   0x49c94d5f34105ddd, 0x4b9de650a686cf01

// 117 * G

        .quad   0x899c57538ce7053b, 0x52121477bb6e71d2
        .quad   0x7748990df3a7bc89, 0x87762307c0ef7bb5
        .quad   0x284fd8c1d8adf267, 0x3af83f2ed631be96
        .quad   0xc70df26826985a30, 0x605b84e32e883bfe

// 119 * G

        .quad   0x8a845f9c4fe2bbb5, 0x685346b13e760457
        .quad   0x7998bdc9b5f65927, 0xbe31e4e51cce50fa
        .quad   0x4230c98efc46565b, 0xdfee1c6980751263
        .quad   0x665465f469e92a71, 0x917e610caf5d62f6

// 121 * G

        .quad   0x5b58417caf6247d7, 0x8b3a3bc230511ee0
        .quad   0x8db70c0a91969a93, 0x6c499fc0ac7ae792
        .quad   0x01e2cc1ada04cfc6, 0xdb40f731326a6bc2
        .quad   0x374033ddd29dd788, 0x8d9fdabc59370a89

// 123 * G

        .quad   0x15650697b8295137, 0xe4b53f2cafba6cbc
        .quad   0x80abdec3085b8551, 0x6e49bb7d63506411
        .quad   0x0cfcc80cb21dea9f, 0xba5d642b5d65c394
        .quad   0xf31bc6e046fc1112, 0xbd3a20126b6c8cb9

// 125 * G

        .quad   0x4c9181a46a870848, 0x19c5cacaf54bae16
        .quad   0x12c74f21f228051b, 0xd344949e2e3bca76
        .quad   0x4dd9d635e28b29b8, 0xe5fa83bd576534c4
        .quad   0xddc51c8e0beed188, 0x0397104a2ce9f074

// 127 * G

        .quad   0x100644b11a81af13, 0xed35b282cdcba4d0
        .quad   0xc2c57b50d376e8c6, 0xd63d858524ab2e06
        .quad   0xeed00c136d473c5e, 0xd72283ec30ee8d13
        .quad   0x8e3dff40c06e77c0, 0xda4dc61b8844de3e
