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
// Standard x86-64 ABI: RDI = res, RSI = scalar, RDX = point, RCX = bscalar
// Microsoft x64 ABI:   RCX = res, RDX = scalar, R8 = point, R9 = bscalar
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86.h"


        .intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p521_jscalarmuldouble_VARIABLE_TIME_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p521_jscalarmuldouble_VARIABLE_TIME_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p521_jscalarmuldouble_VARIABLE_TIME_alt)
        .text
        .balign 32

// Size of individual field elements and points

#define NUMSIZE 72
#define JACSIZE (3*NUMSIZE)
#define AFFSIZE (2*NUMSIZE)

// Variables kept in callee-saved registers across the local subroutine calls

#define gtab rbx
#define j rbp
#define res r12
#define digq r13
#define digg r14

// Intermediate variables on the stack. The first five are the ones used by
// the local subroutine "addchk" (checked mixed addition). Inside addchk the
// stack pointer is 8 lower because of the pushed return address, so those
// five also have "_C" versions with the offsets adjusted.

#define ACC 0
#define TMP 216
#define TABENT 432
#define ZZ2 576
#define ZZ3 648

#define ACC_C (8+ACC)
#define TMP_C (8+TMP)
#define TABENT_C (8+TABENT)
#define ZZ2_C (8+ZZ2)
#define ZZ3_C (8+ZZ3)

// The Jacobian table of P, 3 * P, ..., 15 * P, the same points in affine form,
// and the temporaries used for the conversion to affine form: the prefix
// products of the z coordinates, the running inverse and the inverse of the
// current z coordinate together with its square and cube.

#define JTAB 720
#define ATAB 2448
#define PRODZ 3600
#define INVP 4104
#define INVZ 4176
#define INVZ2 4248
#define INVZ3 4320

// The scalars reduced modulo n_521 and their wNAF digits (one signed byte
// per digit, 522 digits each)

#define SCALARQ 4392
#define SCALARG 4464
#define DIGQ 4536
#define DIGG 5058

#define NSPACE 5584

S2N_BN_SYMBOL(p521_jscalarmuldouble_VARIABLE_TIME_alt):
        CFI_START
        _CET_ENDBR

// The Windows version literally calls the standard ABI version.
// This simplifies the proofs since subroutine offsets are fixed.

#if WINDOWS_ABI
        CFI_PUSH(rdi)
        CFI_PUSH(rsi)
        mov     rdi, rcx
        mov     rsi, rdx
        mov     rdx, r8
        mov     rcx, r9
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_standard)
        CFI_POP(rsi)
        CFI_POP(rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(p521_jscalarmuldouble_VARIABLE_TIME_alt)
S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_standard)
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_standard:
        CFI_START
#endif

// Real start of the standard ABI code.

        CFI_PUSH(r15)
        CFI_PUSH(r14)
        CFI_PUSH(r13)
        CFI_PUSH(r12)
        CFI_PUSH(rbp)
        CFI_PUSH(rbx)

        CFI_DEC_RSP(NSPACE)

// Preserve the "res" input argument, keep the "point" and "bscalar" ones
// in r13 and r14 for now, and point at the table of G multiples

        mov     res, rdi
        mov     r13, rdx
        mov     r14, rcx
        lea     gtab, [rip+S2N_BN_SYMBOL(p521_jscalarmuldouble_VARIABLE_TIME_alt_table)]

// Reduce the scalars modulo n_521, writing them to "scalarq" and "scalarg"

        lea     rdi, [rsp+SCALARQ]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mod_n521_9)

        lea     rdi, [rsp+SCALARG]
        mov     rsi, r14
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mod_n521_9)

// Test whether the input point is the point at infinity (z = 0). In that
// case replace the point by G and the scalar by 0: this gives the same
// result, and the point used for the table then always has order n_521.
// In the following, ZF is set iff the point is at infinity, and then rax
// is zero.

        mov     rax, [r13+144]
        or      rax, [r13+152]
        or      rax, [r13+160]
        or      rax, [r13+168]
        or      rax, [r13+176]
        or      rax, [r13+184]
        or      rax, [r13+192]
        or      rax, [r13+200]
        or      rax, [r13+208]

// Replace the reduced scalar by 0 in that case

        mov     r8, [rsp+SCALARQ]
        cmovz   r8, rax
        mov     [rsp+SCALARQ], r8
        mov     r8, [rsp+SCALARQ+8]
        cmovz   r8, rax
        mov     [rsp+SCALARQ+8], r8
        mov     r8, [rsp+SCALARQ+16]
        cmovz   r8, rax
        mov     [rsp+SCALARQ+16], r8
        mov     r8, [rsp+SCALARQ+24]
        cmovz   r8, rax
        mov     [rsp+SCALARQ+24], r8
        mov     r8, [rsp+SCALARQ+32]
        cmovz   r8, rax
        mov     [rsp+SCALARQ+32], r8
        mov     r8, [rsp+SCALARQ+40]
        cmovz   r8, rax
        mov     [rsp+SCALARQ+40], r8
        mov     r8, [rsp+SCALARQ+48]
        cmovz   r8, rax
        mov     [rsp+SCALARQ+48], r8
        mov     r8, [rsp+SCALARQ+56]
        cmovz   r8, rax
        mov     [rsp+SCALARQ+56], r8
        mov     r8, [rsp+SCALARQ+64]
        cmovz   r8, rax
        mov     [rsp+SCALARQ+64], r8

// Set the first Jacobian table entry to the point, or to G with z = 1

        mov     r8, [r13]
        cmovz   r8, [gtab]
        mov     [rsp+JTAB], r8
        mov     r8, [r13+8]
        cmovz   r8, [gtab+8]
        mov     [rsp+JTAB+8], r8
        mov     r8, [r13+16]
        cmovz   r8, [gtab+16]
        mov     [rsp+JTAB+16], r8
        mov     r8, [r13+24]
        cmovz   r8, [gtab+24]
        mov     [rsp+JTAB+24], r8
        mov     r8, [r13+32]
        cmovz   r8, [gtab+32]
        mov     [rsp+JTAB+32], r8
        mov     r8, [r13+40]
        cmovz   r8, [gtab+40]
        mov     [rsp+JTAB+40], r8
        mov     r8, [r13+48]
        cmovz   r8, [gtab+48]
        mov     [rsp+JTAB+48], r8
        mov     r8, [r13+56]
        cmovz   r8, [gtab+56]
        mov     [rsp+JTAB+56], r8
        mov     r8, [r13+64]
        cmovz   r8, [gtab+64]
        mov     [rsp+JTAB+64], r8
        mov     r8, [r13+72]
        cmovz   r8, [gtab+72]
        mov     [rsp+JTAB+72], r8
        mov     r8, [r13+80]
        cmovz   r8, [gtab+80]
        mov     [rsp+JTAB+80], r8
        mov     r8, [r13+88]
        cmovz   r8, [gtab+88]
        mov     [rsp+JTAB+88], r8
        mov     r8, [r13+96]
        cmovz   r8, [gtab+96]
        mov     [rsp+JTAB+96], r8
        mov     r8, [r13+104]
        cmovz   r8, [gtab+104]
        mov     [rsp+JTAB+104], r8
        mov     r8, [r13+112]
        cmovz   r8, [gtab+112]
        mov     [rsp+JTAB+112], r8
        mov     r8, [r13+120]
        cmovz   r8, [gtab+120]
        mov     [rsp+JTAB+120], r8
        mov     r8, [r13+128]
        cmovz   r8, [gtab+128]
        mov     [rsp+JTAB+128], r8
        mov     r8, [r13+136]
        cmovz   r8, [gtab+136]
        mov     [rsp+JTAB+136], r8
        mov     r8, [r13+144]
        mov     r9, 0x0000000000000001
        cmovz   r8, r9
        mov     [rsp+JTAB+144], r8
        mov     r8, [r13+152]
        cmovz   r8, rax
        mov     [rsp+JTAB+152], r8
        mov     r8, [r13+160]
        cmovz   r8, rax
        mov     [rsp+JTAB+160], r8
        mov     r8, [r13+168]
        cmovz   r8, rax
        mov     [rsp+JTAB+168], r8
        mov     r8, [r13+176]
        cmovz   r8, rax
        mov     [rsp+JTAB+176], r8
        mov     r8, [r13+184]
        cmovz   r8, rax
        mov     [rsp+JTAB+184], r8
        mov     r8, [r13+192]
        cmovz   r8, rax
        mov     [rsp+JTAB+192], r8
        mov     r8, [r13+200]
        cmovz   r8, rax
        mov     [rsp+JTAB+200], r8
        mov     r8, [r13+208]
        cmovz   r8, rax
        mov     [rsp+JTAB+208], r8

// Recode the scalars in wNAF form, width 5 for scalar and 7 for bscalar

        lea     rdi, [rsp+DIGQ]
        lea     rsi, [rsp+SCALARQ]
        mov     edx, 5
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode)

        lea     rdi, [rsp+DIGG]
        lea     rsi, [rsp+SCALARG]
        mov     edx, 7
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode)

// Compute the odd multiples P, 3 * P, ..., 15 * P in Jacobian form as
// successive sums with 2 * P, which is put in "tmp". Since P has order
// n_521, none of these additions is exceptional.

        lea     rdi, [rsp+TMP]
        lea     rsi, [rsp+JTAB]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jdouble)

        lea     rdi, [rsp+JTAB+JACSIZE*1]
        lea     rsi, [rsp+JTAB]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jadd)

        lea     rdi, [rsp+JTAB+JACSIZE*2]
        lea     rsi, [rsp+JTAB+JACSIZE*1]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jadd)

        lea     rdi, [rsp+JTAB+JACSIZE*3]
        lea     rsi, [rsp+JTAB+JACSIZE*2]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jadd)

        lea     rdi, [rsp+JTAB+JACSIZE*4]
        lea     rsi, [rsp+JTAB+JACSIZE*3]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jadd)

        lea     rdi, [rsp+JTAB+JACSIZE*5]
        lea     rsi, [rsp+JTAB+JACSIZE*4]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jadd)

        lea     rdi, [rsp+JTAB+JACSIZE*6]
        lea     rsi, [rsp+JTAB+JACSIZE*5]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jadd)

        lea     rdi, [rsp+JTAB+JACSIZE*7]
        lea     rsi, [rsp+JTAB+JACSIZE*6]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jadd)

// Convert the table entries to affine form in "atab" with a single modular
// inversion (Montgomery's simultaneous inversion trick). All of them are
// finite, so all their z coordinates are nonzero. First compute the prefix
// products z_0 * ... * z_k for k = 1, ..., 7 (modular multiplications).

        lea     rdi, [rsp+PRODZ]
        lea     rsi, [rsp+JTAB+2*NUMSIZE]
        lea     rdx, [rsp+JTAB+JACSIZE*1+2*NUMSIZE]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+PRODZ+NUMSIZE*1]
        lea     rsi, [rsp+PRODZ]
        lea     rdx, [rsp+JTAB+JACSIZE*2+2*NUMSIZE]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+PRODZ+NUMSIZE*2]
        lea     rsi, [rsp+PRODZ+NUMSIZE*1]
        lea     rdx, [rsp+JTAB+JACSIZE*3+2*NUMSIZE]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+PRODZ+NUMSIZE*3]
        lea     rsi, [rsp+PRODZ+NUMSIZE*2]
        lea     rdx, [rsp+JTAB+JACSIZE*4+2*NUMSIZE]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+PRODZ+NUMSIZE*4]
        lea     rsi, [rsp+PRODZ+NUMSIZE*3]
        lea     rdx, [rsp+JTAB+JACSIZE*5+2*NUMSIZE]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+PRODZ+NUMSIZE*5]
        lea     rsi, [rsp+PRODZ+NUMSIZE*4]
        lea     rdx, [rsp+JTAB+JACSIZE*6+2*NUMSIZE]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+PRODZ+NUMSIZE*6]
        lea     rsi, [rsp+PRODZ+NUMSIZE*5]
        lea     rdx, [rsp+JTAB+JACSIZE*7+2*NUMSIZE]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

// Invert the full product

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+PRODZ+NUMSIZE*6]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_inv_p521)

// Now for k = 7, ..., 1 get the inverse of z_k as invp * (z_0 * ... * z_{k-1})
// and update invp := invp * z_k, the inverse of z_0 * ... * z_{k-1}. Use the
// inverse of z_k to convert entry k, x := x / z_k^2 and y := y / z_k^3,
// and finally convert entry 0 the same way using invp = 1 / z_0.

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*5]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*7+2*NUMSIZE]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

// Convert entry 7

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+ATAB+AFFSIZE*7]
        lea     rsi, [rsp+JTAB+JACSIZE*7]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+ATAB+AFFSIZE*7+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*7+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*4]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*6+2*NUMSIZE]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

// Convert entry 6

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+ATAB+AFFSIZE*6]
        lea     rsi, [rsp+JTAB+JACSIZE*6]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+ATAB+AFFSIZE*6+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*6+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*3]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*5+2*NUMSIZE]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

// Convert entry 5

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+ATAB+AFFSIZE*5]
        lea     rsi, [rsp+JTAB+JACSIZE*5]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+ATAB+AFFSIZE*5+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*5+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*2]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*4+2*NUMSIZE]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

// Convert entry 4

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+ATAB+AFFSIZE*4]
        lea     rsi, [rsp+JTAB+JACSIZE*4]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+ATAB+AFFSIZE*4+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*4+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*1]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*3+2*NUMSIZE]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

// Convert entry 3

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+ATAB+AFFSIZE*3]
        lea     rsi, [rsp+JTAB+JACSIZE*3]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+ATAB+AFFSIZE*3+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*3+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*2+2*NUMSIZE]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

// Convert entry 2

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+ATAB+AFFSIZE*2]
        lea     rsi, [rsp+JTAB+JACSIZE*2]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+ATAB+AFFSIZE*2+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*2+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+2*NUMSIZE]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*1+2*NUMSIZE]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

// Convert entry 1

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+ATAB+AFFSIZE*1]
        lea     rsi, [rsp+JTAB+JACSIZE*1]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+ATAB+AFFSIZE*1+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*1+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

// Convert entry 0

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+INVP]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVP]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+ATAB]
        lea     rsi, [rsp+JTAB]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+ATAB+NUMSIZE]
        lea     rsi, [rsp+JTAB+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

// Initialize the accumulator to the point at infinity (all zeros)

        xor     eax, eax
        mov     [rsp+ACC], rax
        mov     [rsp+ACC+8], rax
        mov     [rsp+ACC+16], rax
        mov     [rsp+ACC+24], rax
        mov     [rsp+ACC+32], rax
        mov     [rsp+ACC+40], rax
        mov     [rsp+ACC+48], rax
        mov     [rsp+ACC+56], rax
        mov     [rsp+ACC+64], rax
        mov     [rsp+ACC+72], rax
        mov     [rsp+ACC+80], rax
        mov     [rsp+ACC+88], rax
        mov     [rsp+ACC+96], rax
        mov     [rsp+ACC+104], rax
        mov     [rsp+ACC+112], rax
        mov     [rsp+ACC+120], rax
        mov     [rsp+ACC+128], rax
        mov     [rsp+ACC+136], rax
        mov     [rsp+ACC+144], rax
        mov     [rsp+ACC+152], rax
        mov     [rsp+ACC+160], rax
        mov     [rsp+ACC+168], rax
        mov     [rsp+ACC+176], rax
        mov     [rsp+ACC+184], rax
        mov     [rsp+ACC+192], rax
        mov     [rsp+ACC+200], rax
        mov     [rsp+ACC+208], rax

// Main loop over the digit positions from the top, j = 521, ..., 0: double
// the accumulator, then add the signed table entries for the two digits
// at position j (if they are nonzero) with checked mixed additions. The
// digit bytes are loaded zero-extended and then sign-extended arithmetically.

        lea     digq, [rsp+DIGQ]
        lea     digg, [rsp+DIGG]
        mov     ebp, 521

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mainloop:
        lea     rdi, [rsp+ACC]
        lea     rsi, [rsp+ACC]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jdouble)

        movzx   esi, BYTE PTR [digq+j]
        test    esi, esi
        jz      Lp521_jscalarmuldouble_VARIABLE_TIME_alt_skipq
        xor     esi, 0x80
        sub     rsi, 0x80
        lea     rdi, [rsp+ATAB]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_addchk)
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_skipq:

        movzx   esi, BYTE PTR [digg+j]
        test    esi, esi
        jz      Lp521_jscalarmuldouble_VARIABLE_TIME_alt_skipg
        xor     esi, 0x80
        sub     rsi, 0x80
        mov     rdi, gtab
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_addchk)
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_skipg:

        sub     j, 1
        jnc     Lp521_jscalarmuldouble_VARIABLE_TIME_alt_mainloop

// Copy the result to the output

        mov     rax, [rsp+ACC]
        mov     [res], rax
        mov     rax, [rsp+ACC+8]
        mov     [res+8], rax
        mov     rax, [rsp+ACC+16]
        mov     [res+16], rax
        mov     rax, [rsp+ACC+24]
        mov     [res+24], rax
        mov     rax, [rsp+ACC+32]
        mov     [res+32], rax
        mov     rax, [rsp+ACC+40]
        mov     [res+40], rax
        mov     rax, [rsp+ACC+48]
        mov     [res+48], rax
        mov     rax, [rsp+ACC+56]
        mov     [res+56], rax
        mov     rax, [rsp+ACC+64]
        mov     [res+64], rax
        mov     rax, [rsp+ACC+72]
        mov     [res+72], rax
        mov     rax, [rsp+ACC+80]
        mov     [res+80], rax
        mov     rax, [rsp+ACC+88]
        mov     [res+88], rax
        mov     rax, [rsp+ACC+96]
        mov     [res+96], rax
        mov     rax, [rsp+ACC+104]
        mov     [res+104], rax
        mov     rax, [rsp+ACC+112]
        mov     [res+112], rax
        mov     rax, [rsp+ACC+120]
        mov     [res+120], rax
        mov     rax, [rsp+ACC+128]
        mov     [res+128], rax
        mov     rax, [rsp+ACC+136]
        mov     [res+136], rax
        mov     rax, [rsp+ACC+144]
        mov     [res+144], rax
        mov     rax, [rsp+ACC+152]
        mov     [res+152], rax
        mov     rax, [rsp+ACC+160]
        mov     [res+160], rax
        mov     rax, [rsp+ACC+168]
        mov     [res+168], rax
        mov     rax, [rsp+ACC+176]
        mov     [res+176], rax
        mov     rax, [rsp+ACC+184]
        mov     [res+184], rax
        mov     rax, [rsp+ACC+192]
        mov     [res+192], rax
        mov     rax, [rsp+ACC+200]
        mov     [res+200], rax
        mov     rax, [rsp+ACC+208]
        mov     [res+208], rax

// Restore stack and registers and return

        CFI_INC_RSP(NSPACE)
        CFI_POP(rbx)
        CFI_POP(rbp)
        CFI_POP(r12)
        CFI_POP(r13)
        CFI_POP(r14)
        CFI_POP(r15)
        CFI_RET

#if WINDOWS_ABI
S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_standard)
#else
S2N_BN_SIZE_DIRECTIVE(p521_jscalarmuldouble_VARIABLE_TIME_alt)
#endif

// ----------------------------------------------------------------------------
// Local subroutine: wNAF recoding of a scalar k < 2^521. RDI points at the
// output, 522 signed bytes d_0, ..., d_521; RSI at k as 9 words; RDX is
// the width w (2 <= w <= 8). The digits are each zero or odd with
// |d_i| < 2^(w-1), and k = sum_i d_i * 2^i. A window "win" of bits of the
// remaining number (between 0 and 2^w) is kept: if it is odd the digit is
// its signed residue mod 2^w and the window becomes 0 or 2^w, otherwise the
// digit is 0; then it is halved and the next bit of k added at the top.
// Registers: r8 = w, r9 = 0, r10 = 2^(w-1), r11 = i, rax = win.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode)

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode:
        CFI_START
        mov     r8, rdx
        mov     ecx, edx
        mov     r9d, 1
        shl     r9, cl
        dec     ecx
        mov     r10d, 1
        shl     r10, cl
        dec     r9
        mov     rax, [rsi]
        and     rax, r9
        xor     r9d, r9d
        xor     r11d, r11d
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode_loop:
        mov     rcx, rax
        and     rcx, r10
        lea     rdx, [rcx+rcx]
        neg     rdx
        add     rdx, rax
        shr     rax, 1
        cmovc   rax, rcx
        cmovnc  rdx, r9
        mov     [rdi+r11], dl
        lea     rcx, [r11+r8]
        mov     rdx, rcx
        shr     rdx, 6
        mov     rdx, [rsi+8*rdx]
        shr     rdx, cl
        and     edx, 1
        neg     rdx
        and     rdx, r10
        add     rax, rdx
        inc     r11
        cmp     r11, 522
        jnz     Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode_loop
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_recode)

// ----------------------------------------------------------------------------
// Local subroutine: checked mixed addition acc := acc + T or acc - T, where
// RDI points at an affine table whose entry i (at RDI + 144 * i) is
// (2 * i + 1) times some point, RSI is a nonzero odd digit d, and T is the
// entry (|d| - 1) / 2, subtracted if d < 0. All cases are handled (in
// variable time): the mixed addition gives z = 0 exactly when acc = T or
// acc = -T, and those two cases are distinguished by comparing the y
// coordinates. Only rax, rcx, rdx, rsi and rdi are modified here; the local
// subroutines called preserve rbx, rbp and r12-r15.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_addchk)

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_addchk:
        CFI_START

// Point at the table entry, RDI + 144 * (|d| >> 1)

        mov     rax, rsi
        neg     rax
        cmovs   rax, rsi
        shr     rax, 1
        lea     rax, [rax+8*rax]
        shl     rax, 4
        add     rdi, rax

// Copy it to "tabent", with y replaced by p_521 - y if d < 0. Since y is
// at most p_521 = 2^521 - 1, p_521 - y is y with its 521 bits complemented,
// i.e. NOT applied to the low 8 words and XOR 0x1FF to the top one. The
// top word is done first since the XOR changes the flags.

        mov     rax, [rdi]
        mov     [rsp+TABENT_C], rax
        mov     rax, [rdi+8]
        mov     [rsp+TABENT_C+8], rax
        mov     rax, [rdi+16]
        mov     [rsp+TABENT_C+16], rax
        mov     rax, [rdi+24]
        mov     [rsp+TABENT_C+24], rax
        mov     rax, [rdi+32]
        mov     [rsp+TABENT_C+32], rax
        mov     rax, [rdi+40]
        mov     [rsp+TABENT_C+40], rax
        mov     rax, [rdi+48]
        mov     [rsp+TABENT_C+48], rax
        mov     rax, [rdi+56]
        mov     [rsp+TABENT_C+56], rax
        mov     rax, [rdi+64]
        mov     [rsp+TABENT_C+64], rax
        mov     rax, [rdi+136]
        mov     rcx, rax
        xor     rcx, 0x1ff
        test    rsi, rsi
        cmovs   rax, rcx
        mov     [rsp+TABENT_C+136], rax
        mov     rax, [rdi+72]
        mov     rcx, rax
        not     rcx
        cmovs   rax, rcx
        mov     [rsp+TABENT_C+72], rax
        mov     rax, [rdi+80]
        mov     rcx, rax
        not     rcx
        cmovs   rax, rcx
        mov     [rsp+TABENT_C+80], rax
        mov     rax, [rdi+88]
        mov     rcx, rax
        not     rcx
        cmovs   rax, rcx
        mov     [rsp+TABENT_C+88], rax
        mov     rax, [rdi+96]
        mov     rcx, rax
        not     rcx
        cmovs   rax, rcx
        mov     [rsp+TABENT_C+96], rax
        mov     rax, [rdi+104]
        mov     rcx, rax
        not     rcx
        cmovs   rax, rcx
        mov     [rsp+TABENT_C+104], rax
        mov     rax, [rdi+112]
        mov     rcx, rax
        not     rcx
        cmovs   rax, rcx
        mov     [rsp+TABENT_C+112], rax
        mov     rax, [rdi+120]
        mov     rcx, rax
        not     rcx
        cmovs   rax, rcx
        mov     [rsp+TABENT_C+120], rax
        mov     rax, [rdi+128]
        mov     rcx, rax
        not     rcx
        cmovs   rax, rcx
        mov     [rsp+TABENT_C+128], rax

// Mixed addition tmp := acc + tabent

        lea     rdi, [rsp+TMP_C]
        lea     rsi, [rsp+ACC_C]
        lea     rdx, [rsp+TABENT_C]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jmixadd)

// If its z coordinate is nonzero, it is the sum: copy it to acc

        mov     rax, [rsp+TMP_C+144]
        or      rax, [rsp+TMP_C+152]
        or      rax, [rsp+TMP_C+160]
        or      rax, [rsp+TMP_C+168]
        or      rax, [rsp+TMP_C+176]
        or      rax, [rsp+TMP_C+184]
        or      rax, [rsp+TMP_C+192]
        or      rax, [rsp+TMP_C+200]
        or      rax, [rsp+TMP_C+208]
        jnz     Lp521_jscalarmuldouble_VARIABLE_TIME_alt_addchk_copy

// Otherwise acc = T or acc = -T. If y(acc) = y(T) * z(acc)^3 then acc = T
// and the sum is 2 * acc, computed in place. Otherwise acc = -T and the sum
// is the point at infinity, which "tmp" already represents (z = 0).

        lea     rdi, [rsp+ZZ2_C]
        lea     rsi, [rsp+ACC_C+144]
        lea     rdx, [rsp+ACC_C+144]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+ZZ3_C]
        lea     rsi, [rsp+ZZ2_C]
        lea     rdx, [rsp+ACC_C+144]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        lea     rdi, [rsp+ZZ2_C]
        lea     rsi, [rsp+TABENT_C+72]
        lea     rdx, [rsp+ZZ3_C]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

        mov     rax, [rsp+ZZ2_C]
        xor     rax, [rsp+ACC_C+72]
        mov     rcx, [rsp+ZZ2_C+8]
        xor     rcx, [rsp+ACC_C+80]
        or      rax, rcx
        mov     rcx, [rsp+ZZ2_C+16]
        xor     rcx, [rsp+ACC_C+88]
        or      rax, rcx
        mov     rcx, [rsp+ZZ2_C+24]
        xor     rcx, [rsp+ACC_C+96]
        or      rax, rcx
        mov     rcx, [rsp+ZZ2_C+32]
        xor     rcx, [rsp+ACC_C+104]
        or      rax, rcx
        mov     rcx, [rsp+ZZ2_C+40]
        xor     rcx, [rsp+ACC_C+112]
        or      rax, rcx
        mov     rcx, [rsp+ZZ2_C+48]
        xor     rcx, [rsp+ACC_C+120]
        or      rax, rcx
        mov     rcx, [rsp+ZZ2_C+56]
        xor     rcx, [rsp+ACC_C+128]
        or      rax, rcx
        mov     rcx, [rsp+ZZ2_C+64]
        xor     rcx, [rsp+ACC_C+136]
        or      rax, rcx
        jnz     Lp521_jscalarmuldouble_VARIABLE_TIME_alt_addchk_copy

        lea     rdi, [rsp+ACC_C]
        lea     rsi, [rsp+ACC_C]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jdouble)
        jmp     Lp521_jscalarmuldouble_VARIABLE_TIME_alt_addchk_end

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_addchk_copy:
        mov     rax, [rsp+TMP_C]
        mov     [rsp+ACC_C], rax
        mov     rax, [rsp+TMP_C+8]
        mov     [rsp+ACC_C+8], rax
        mov     rax, [rsp+TMP_C+16]
        mov     [rsp+ACC_C+16], rax
        mov     rax, [rsp+TMP_C+24]
        mov     [rsp+ACC_C+24], rax
        mov     rax, [rsp+TMP_C+32]
        mov     [rsp+ACC_C+32], rax
        mov     rax, [rsp+TMP_C+40]
        mov     [rsp+ACC_C+40], rax
        mov     rax, [rsp+TMP_C+48]
        mov     [rsp+ACC_C+48], rax
        mov     rax, [rsp+TMP_C+56]
        mov     [rsp+ACC_C+56], rax
        mov     rax, [rsp+TMP_C+64]
        mov     [rsp+ACC_C+64], rax
        mov     rax, [rsp+TMP_C+72]
        mov     [rsp+ACC_C+72], rax
        mov     rax, [rsp+TMP_C+80]
        mov     [rsp+ACC_C+80], rax
        mov     rax, [rsp+TMP_C+88]
        mov     [rsp+ACC_C+88], rax
        mov     rax, [rsp+TMP_C+96]
        mov     [rsp+ACC_C+96], rax
        mov     rax, [rsp+TMP_C+104]
        mov     [rsp+ACC_C+104], rax
        mov     rax, [rsp+TMP_C+112]
        mov     [rsp+ACC_C+112], rax
        mov     rax, [rsp+TMP_C+120]
        mov     [rsp+ACC_C+120], rax
        mov     rax, [rsp+TMP_C+128]
        mov     [rsp+ACC_C+128], rax
        mov     rax, [rsp+TMP_C+136]
        mov     [rsp+ACC_C+136], rax
        mov     rax, [rsp+TMP_C+144]
        mov     [rsp+ACC_C+144], rax
        mov     rax, [rsp+TMP_C+152]
        mov     [rsp+ACC_C+152], rax
        mov     rax, [rsp+TMP_C+160]
        mov     [rsp+ACC_C+160], rax
        mov     rax, [rsp+TMP_C+168]
        mov     [rsp+ACC_C+168], rax
        mov     rax, [rsp+TMP_C+176]
        mov     [rsp+ACC_C+176], rax
        mov     rax, [rsp+TMP_C+184]
        mov     [rsp+ACC_C+184], rax
        mov     rax, [rsp+TMP_C+192]
        mov     [rsp+ACC_C+192], rax
        mov     rax, [rsp+TMP_C+200]
        mov     [rsp+ACC_C+200], rax
        mov     rax, [rsp+TMP_C+208]
        mov     [rsp+ACC_C+208], rax

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_addchk_end:
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_addchk)

// Local copies of subroutines. The point additions p521_jadd_alt and
// p521_jmixadd_alt are the library code with each field multiplication and
// squaring (also the weak one in p521_jadd_alt, which here is fully reduced)
// done by a call of the local copy of bignum_mul_p521_alt or
// bignum_sqr_p521_alt, followed by a reload of the pointers that the call
// overwrites, which are kept in the area otherwise used as temporary
// storage by those operations; the other subroutines, including the more
// frequent p521_jdouble_alt, are complete clones.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jadd)

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jadd:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(672)
        mov     rcx, rdx
        mov     [rsp+0x1f8], rdi
        mov     [rsp+0x200], rsi
        mov     [rsp+0x208], rcx
        lea     rdi, [rsp]
        lea     rsi, [rsi+0x90]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p521)
        mov     rdi, [rsp+0x1f8]
        mov     rsi, [rsp+0x200]
        mov     rcx, [rsp+0x208]
        mov     rax, [rsi+0x90]
        mov     rdx, [rsi+0x98]
        or      rax, [rsi+0xa0]
        or      rdx, [rsi+0xa8]
        or      rax, [rsi+0xb0]
        or      rdx, [rsi+0xb8]
        or      rax, [rsi+0xc0]
        or      rdx, [rsi+0xc8]
        or      rax, [rsi+0xd0]
        or      rax, rdx
        neg     rax
        sbb     rax, rax
        mov     [rsp+0x288], rax
        mov     rax, [rcx+0x90]
        mov     rdx, [rcx+0x98]
        or      rax, [rcx+0xa0]
        or      rdx, [rcx+0xa8]
        or      rax, [rcx+0xb0]
        or      rdx, [rcx+0xb8]
        or      rax, [rcx+0xc0]
        or      rdx, [rcx+0xc8]
        or      rax, [rcx+0xd0]
        or      rax, rdx
        neg     rax
        sbb     rax, rax
        mov     [rsp+0x290], rax
        lea     rdi, [rsp+0x48]
        lea     rsi, [rcx+0x90]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p521)
        mov     rdi, [rsp+0x1f8]
        mov     rsi, [rsp+0x200]
        mov     rcx, [rsp+0x208]
        stc
        mov     rax, [rsi+0x90]
        adc     rax, [rcx+0x90]
        mov     rbx, [rsi+0x98]
        adc     rbx, [rcx+0x98]
        mov     r8, [rsi+0xa0]
        adc     r8, [rcx+0xa0]
        mov     r9, [rsi+0xa8]
        adc     r9, [rcx+0xa8]
        mov     r10, [rsi+0xb0]
        adc     r10, [rcx+0xb0]
        mov     r11, [rsi+0xb8]
        adc     r11, [rcx+0xb8]
        mov     r12, [rsi+0xc0]
        adc     r12, [rcx+0xc0]
        mov     r13, [rsi+0xc8]
        adc     r13, [rcx+0xc8]
        mov     r14, [rsi+0xd0]
        adc     r14, [rcx+0xd0]
        mov     rdx, 0x200
        and     rdx, r14
        cmp     rdx, 0x200
        sbb     rax, 0x0
        mov     [rsp+0x90], rax
        sbb     rbx, 0x0
        mov     [rsp+0x98], rbx
        sbb     r8, 0x0
        mov     [rsp+0xa0], r8
        sbb     r9, 0x0
        mov     [rsp+0xa8], r9
        sbb     r10, 0x0
        mov     [rsp+0xb0], r10
        sbb     r11, 0x0
        mov     [rsp+0xb8], r11
        sbb     r12, 0x0
        mov     [rsp+0xc0], r12
        sbb     r13, 0x0
        mov     [rsp+0xc8], r13
        sbb     r14, rdx
        mov     [rsp+0xd0], r14
        lea     rdx, [rsi+0x48]
        lea     rdi, [rsp+0xd8]
        lea     rsi, [rcx+0x90]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        mov     rdi, [rsp+0x1f8]
        mov     rsi, [rsp+0x200]
        mov     rcx, [rsp+0x208]
        lea     rdx, [rcx+0x48]
        lea     rdi, [rsp+0x120]
        lea     rsi, [rsi+0x90]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        mov     rdi, [rsp+0x1f8]
        mov     rsi, [rsp+0x200]
        mov     rcx, [rsp+0x208]
        lea     rdi, [rsp+0x90]
        lea     rsi, [rsp+0x90]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p521)
        mov     rdi, [rsp+0x1f8]
        mov     rsi, [rsp+0x200]
        mov     rcx, [rsp+0x208]
        lea     rdx, [rcx]
        lea     rdi, [rsp+0x168]
        lea     rsi, [rsp]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        mov     rdi, [rsp+0x1f8]
        mov     rsi, [rsp+0x200]
        mov     rcx, [rsp+0x208]
        lea     rdx, [rsi]
        lea     rdi, [rsp+0x1b0]
        lea     rsi, [rsp+0x48]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        mov     rdi, [rsp+0x1f8]
        mov     rsi, [rsp+0x200]
        mov     rcx, [rsp+0x208]
        mov     r8, [rsp+0x90]
        mov     rax, [rsp]
        not     rax
        add     r8, rax
        mov     r9, [rsp+0x98]
        mov     rax, [rsp+0x8]
        not     rax
        adc     r9, rax
        mov     r10, [rsp+0xa0]
        mov     rax, [rsp+0x10]
        not     rax
        adc     r10, rax
        mov     r11, [rsp+0xa8]
        mov     rax, [rsp+0x18]
        not     rax
        adc     r11, rax
        mov     r12, [rsp+0xb0]
        mov     rax, [rsp+0x20]
        not     rax
        adc     r12, rax
        mov     r13, [rsp+0xb8]
        mov     rax, [rsp+0x28]
        not     rax
        adc     r13, rax
        mov     r14, [rsp+0xc0]
        mov     rax, [rsp+0x30]
        not     rax
        adc     r14, rax
        mov     r15, [rsp+0xc8]
        mov     rax, [rsp+0x38]
        not     rax
        adc     r15, rax
        mov     rbx, [rsp+0xd0]
        mov     rax, [rsp+0x40]
        not     rax
        adc     rbx, rax
        mov     rax, [rsp+0x48]
        not     rax
        add     r8, rax
        mov     rax, [rsp+0x50]
        not     rax
        adc     r9, rax
        mov     rax, [rsp+0x58]
        not     rax
        adc     r10, rax
        mov     rax, [rsp+0x60]
        not     rax
        adc     r11, rax
        mov     rax, [rsp+0x68]
        not     rax
        adc     r12, rax
        mov     rax, [rsp+0x70]
        not     rax
        adc     r13, rax
        mov     rax, [rsp+0x78]
        not     rax
        adc     r14, rax
        mov     rax, [rsp+0x80]
        not     rax
        adc     r15, rax
        mov     rax, [rsp+0x88]
        not     rax
        adc     rbx, rax
        lea     rbx, [rbx+0x400]
        mov     rax, r9
        and     rax, r10
        and     rax, r11
        and     rax, r12
        and     rax, r13
        and     rax, r14
        and     rax, r15
        mov     rdx, rbx
        shr     rdx, 9
        or      rbx, ~0x1FF
        lea     rbp, [rdx+0x1]
        add     rbp, r8
        mov     ebp, 0
        adc     rax, rbp
        mov     rax, rbx
        adc     rax, rbp
        adc     r8, rdx
        adc     r9, rbp
        adc     r10, rbp
        adc     r11, rbp
        adc     r12, rbp
        adc     r13, rbp
        adc     r14, rbp
        adc     r15, rbp
        adc     rbx, rbp
        and     rbx, 0x1FF
        mov     eax, 1
        and     rax, r8
        shl     rax, 8
        shrd    r8, r9, 1
        mov     [rsp+0x90], r8
        shrd    r9, r10, 1
        mov     [rsp+0x98], r9
        shrd    r10, r11, 1
        mov     [rsp+0xa0], r10
        shrd    r11, r12, 1
        mov     [rsp+0xa8], r11
        shrd    r12, r13, 1
        mov     [rsp+0xb0], r12
        shrd    r13, r14, 1
        mov     [rsp+0xb8], r13
        shrd    r14, r15, 1
        mov     [rsp+0xc0], r14
        shrd    r15, rbx, 1
        mov     [rsp+0xc8], r15
        shr     rbx, 1
        or      rbx, rax
        mov     [rsp+0xd0], rbx
        lea     rdx, [rsp+0x120]
        lea     rdi, [rsp]
        lea     rsi, [rsp]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        mov     rdi, [rsp+0x1f8]
        mov     rsi, [rsp+0x200]
        mov     rcx, [rsp+0x208]
        lea     rdx, [rsp+0xd8]
        lea     rdi, [rsp+0x48]
        lea     rsi, [rsp+0x48]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        mov     rdi, [rsp+0x1f8]
        mov     rsi, [rsp+0x200]
        mov     rcx, [rsp+0x208]
        mov     rax, [rsp+0x168]
        sub     rax, [rsp+0x1b0]
        mov     rdx, [rsp+0x170]
        sbb     rdx, [rsp+0x1b8]
        mov     r8, [rsp+0x178]
        sbb     r8, [rsp+0x1c0]
        mov     r9, [rsp+0x180]
        sbb     r9, [rsp+0x1c8]
        mov     r10, [rsp+0x188]
        sbb     r10, [rsp+0x1d0]
        mov     r11, [rsp+0x190]
        sbb     r11, [rsp+0x1d8]
        mov     r12, [rsp+0x198]
        sbb     r12, [rsp+0x1e0]
        mov     r13, [rsp+0x1a0]
        sbb     r13, [rsp+0x1e8]
        mov     r14, [rsp+0x1a8]
        sbb     r14, [rsp+0x1f0]
        sbb     rax, 0x0
        mov     [rsp+0xd8], rax
        sbb     rdx, 0x0
        mov     [rsp+0xe0], rdx
        sbb     r8, 0x0
        mov     [rsp+0xe8], r8
        sbb     r9, 0x0
        mov     [rsp+0xf0], r9
        sbb     r10, 0x0
        mov     [rsp+0xf8], r10
        sbb     r11, 0x0
        mov     [rsp+0x100], r11
        sbb     r12, 0x0
        mov     [rsp+0x108], r12
        sbb     r13, 0x0
        mov     [rsp+0x110], r13
        sbb     r14, 0x0
        and     r14, 0x1ff
        mov     [rsp+0x118], r14
        mov     rax, [rsp]
        sub     rax, [rsp+0x48]
        mov     rdx, [rsp+0x8]
        sbb     rdx, [rsp+0x50]
        mov     r8, [rsp+0x10]
        sbb     r8, [rsp+0x58]
        mov     r9, [rsp+0x18]
        sbb     r9, [rsp+0x60]
        mov     r10, [rsp+0x20]
        sbb     r10, [rsp+0x68]
        mov     r11, [rsp+0x28]
        sbb     r11, [rsp+0x70]
        mov     r12, [rsp+0x30]
        sbb     r12, [rsp+0x78]
        mov     r13, [rsp+0x38]
        sbb     r13, [rsp+0x80]
        mov     r14, [rsp+0x40]
        sbb     r14, [rsp+0x88]
        sbb     rax, 0x0
        mov     [rsp], rax
        sbb     rdx, 0x0
        mov     [rsp+0x8], rdx
        sbb     r8, 0x0
        mov     [rsp+0x10], r8
        sbb     r9, 0x0
        mov     [rsp+0x18], r9
        sbb     r10, 0x0
        mov     [rsp+0x20], r10
        sbb     r11, 0x0
        mov     [rsp+0x28], r11
        sbb     r12, 0x0
        mov     [rsp+0x30], r12
        sbb     r13, 0x0
        mov     [rsp+0x38], r13
        sbb     r14, 0x0
        and     r14, 0x1ff
        mov     [rsp+0x40], r14
        lea     rdi, [rsp+0x120]
        lea     rsi, [rsp+0xd8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p521)
        mov     rdi, [rsp+0x1f8]
        mov     rsi, [rsp+0x200]
        mov     rcx, [rsp+0x208]
        lea     rdi, [rsp+0x240]
        lea     rsi, [rsp]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p521)
        mov     rdi, [rsp+0x1f8]
        mov     rsi, [rsp+0x200]
        mov     rcx, [rsp+0x208]
        lea     rdx, [rsp+0x1b0]
        lea     rdi, [rsp+0x1b0]
        lea     rsi, [rsp+0x120]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        mov     rdi, [rsp+0x1f8]
        mov     rsi, [rsp+0x200]
        mov     rcx, [rsp+0x208]
        lea     rdx, [rsp+0x168]
        lea     rdi, [rsp+0x120]
        lea     rsi, [rsp+0x120]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        mov     rdi, [rsp+0x1f8]
        mov     rsi, [rsp+0x200]
        mov     rcx, [rsp+0x208]
        mov     rax, [rsp+0x240]
        sub     rax, [rsp+0x1b0]
        mov     rdx, [rsp+0x248]
        sbb     rdx, [rsp+0x1b8]
        mov     r8, [rsp+0x250]
        sbb     r8, [rsp+0x1c0]
        mov     r9, [rsp+0x258]
        sbb     r9, [rsp+0x1c8]
        mov     r10, [rsp+0x260]
        sbb     r10, [rsp+0x1d0]
        mov     r11, [rsp+0x268]
        sbb     r11, [rsp+0x1d8]
        mov     r12, [rsp+0x270]
        sbb     r12, [rsp+0x1e0]
        mov     r13, [rsp+0x278]
        sbb     r13, [rsp+0x1e8]
        mov     r14, [rsp+0x280]
        sbb     r14, [rsp+0x1f0]
        sbb     rax, 0x0
        mov     [rsp+0x168], rax
        sbb     rdx, 0x0
        mov     [rsp+0x170], rdx
        sbb     r8, 0x0
        mov     [rsp+0x178], r8
        sbb     r9, 0x0
        mov     [rsp+0x180], r9
        sbb     r10, 0x0
        mov     [rsp+0x188], r10
        sbb     r11, 0x0
        mov     [rsp+0x190], r11
        sbb     r12, 0x0
        mov     [rsp+0x198], r12
        sbb     r13, 0x0
        mov     [rsp+0x1a0], r13
        sbb     r14, 0x0
        and     r14, 0x1ff
        mov     [rsp+0x1a8], r14
        mov     rax, [rsp+0x120]
        sub     rax, [rsp+0x1b0]
        mov     rdx, [rsp+0x128]
        sbb     rdx, [rsp+0x1b8]
        mov     r8, [rsp+0x130]
        sbb     r8, [rsp+0x1c0]
        mov     r9, [rsp+0x138]
        sbb     r9, [rsp+0x1c8]
        mov     r10, [rsp+0x140]
        sbb     r10, [rsp+0x1d0]
        mov     r11, [rsp+0x148]
        sbb     r11, [rsp+0x1d8]
        mov     r12, [rsp+0x150]
        sbb     r12, [rsp+0x1e0]
        mov     r13, [rsp+0x158]
        sbb     r13, [rsp+0x1e8]
        mov     r14, [rsp+0x160]
        sbb     r14, [rsp+0x1f0]
        sbb     rax, 0x0
        mov     [rsp+0x240], rax
        sbb     rdx, 0x0
        mov     [rsp+0x248], rdx
        sbb     r8, 0x0
        mov     [rsp+0x250], r8
        sbb     r9, 0x0
        mov     [rsp+0x258], r9
        sbb     r10, 0x0
        mov     [rsp+0x260], r10
        sbb     r11, 0x0
        mov     [rsp+0x268], r11
        sbb     r12, 0x0
        mov     [rsp+0x270], r12
        sbb     r13, 0x0
        mov     [rsp+0x278], r13
        sbb     r14, 0x0
        and     r14, 0x1ff
        mov     [rsp+0x280], r14
        lea     rdx, [rsp+0x90]
        lea     rdi, [rsp+0x90]
        lea     rsi, [rsp+0xd8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        mov     rdi, [rsp+0x1f8]
        mov     rsi, [rsp+0x200]
        mov     rcx, [rsp+0x208]
        mov     rax, [rsp+0x168]
        sub     rax, [rsp+0x120]
        mov     rdx, [rsp+0x170]
        sbb     rdx, [rsp+0x128]
        mov     r8, [rsp+0x178]
        sbb     r8, [rsp+0x130]
        mov     r9, [rsp+0x180]
        sbb     r9, [rsp+0x138]
        mov     r10, [rsp+0x188]
        sbb     r10, [rsp+0x140]
        mov     r11, [rsp+0x190]
        sbb     r11, [rsp+0x148]
        mov     r12, [rsp+0x198]
        sbb     r12, [rsp+0x150]
        mov     r13, [rsp+0x1a0]
        sbb     r13, [rsp+0x158]
        mov     r14, [rsp+0x1a8]
        sbb     r14, [rsp+0x160]
        sbb     rax, 0x0
        mov     [rsp+0xd8], rax
        sbb     rdx, 0x0
        mov     [rsp+0xe0], rdx
        sbb     r8, 0x0
        mov     [rsp+0xe8], r8
        sbb     r9, 0x0
        mov     [rsp+0xf0], r9
        sbb     r10, 0x0
        mov     [rsp+0xf8], r10
        sbb     r11, 0x0
        mov     [rsp+0x100], r11
        sbb     r12, 0x0
        mov     [rsp+0x108], r12
        sbb     r13, 0x0
        mov     [rsp+0x110], r13
        sbb     r14, 0x0
        and     r14, 0x1ff
        mov     [rsp+0x118], r14
        mov     rax, [rsp+0x1b0]
        sub     rax, [rsp+0xd8]
        mov     rdx, [rsp+0x1b8]
        sbb     rdx, [rsp+0xe0]
        mov     r8, [rsp+0x1c0]
        sbb     r8, [rsp+0xe8]
        mov     r9, [rsp+0x1c8]
        sbb     r9, [rsp+0xf0]
        mov     r10, [rsp+0x1d0]
        sbb     r10, [rsp+0xf8]
        mov     r11, [rsp+0x1d8]
        sbb     r11, [rsp+0x100]
        mov     r12, [rsp+0x1e0]
        sbb     r12, [rsp+0x108]
        mov     r13, [rsp+0x1e8]
        sbb     r13, [rsp+0x110]
        mov     r14, [rsp+0x1f0]
        sbb     r14, [rsp+0x118]
        sbb     rax, 0x0
        mov     [rsp+0x120], rax
        sbb     rdx, 0x0
        mov     [rsp+0x128], rdx
        sbb     r8, 0x0
        mov     [rsp+0x130], r8
        sbb     r9, 0x0
        mov     [rsp+0x138], r9
        sbb     r10, 0x0
        mov     [rsp+0x140], r10
        sbb     r11, 0x0
        mov     [rsp+0x148], r11
        sbb     r12, 0x0
        mov     [rsp+0x150], r12
        sbb     r13, 0x0
        mov     [rsp+0x158], r13
        sbb     r14, 0x0
        and     r14, 0x1ff
        mov     [rsp+0x160], r14
        lea     rdx, [rsp+0x48]
        lea     rdi, [rsp+0x48]
        lea     rsi, [rsp+0x240]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        mov     rdi, [rsp+0x1f8]
        mov     rsi, [rsp+0x200]
        mov     rcx, [rsp+0x208]
        lea     rdx, [rsp+0x120]
        lea     rdi, [rsp]
        lea     rsi, [rsp]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        mov     rdi, [rsp+0x1f8]
        mov     rsi, [rsp+0x200]
        mov     rcx, [rsp+0x208]
        mov     rax, [rsp]
        sub     rax, [rsp+0x48]
        mov     rdx, [rsp+0x8]
        sbb     rdx, [rsp+0x50]
        mov     r8, [rsp+0x10]
        sbb     r8, [rsp+0x58]
        mov     r9, [rsp+0x18]
        sbb     r9, [rsp+0x60]
        mov     r10, [rsp+0x20]
        sbb     r10, [rsp+0x68]
        mov     r11, [rsp+0x28]
        sbb     r11, [rsp+0x70]
        mov     r12, [rsp+0x30]
        sbb     r12, [rsp+0x78]
        mov     r13, [rsp+0x38]
        sbb     r13, [rsp+0x80]
        mov     r14, [rsp+0x40]
        sbb     r14, [rsp+0x88]
        sbb     rax, 0x0
        mov     [rsp], rax
        sbb     rdx, 0x0
        mov     [rsp+0x8], rdx
        sbb     r8, 0x0
        mov     [rsp+0x10], r8
        sbb     r9, 0x0
        mov     [rsp+0x18], r9
        sbb     r10, 0x0
        mov     [rsp+0x20], r10
        sbb     r11, 0x0
        mov     [rsp+0x28], r11
        sbb     r12, 0x0
        mov     [rsp+0x30], r12
        sbb     r13, 0x0
        mov     [rsp+0x38], r13
        sbb     r14, 0x0
        and     r14, 0x1ff
        mov     [rsp+0x40], r14
        mov     rax, [rsp+0x288]
        mov     r8, [rsp]
        mov     r9, [rsp+0x8]
        mov     r10, [rsp+0x10]
        mov     r11, [rsp+0x18]
        mov     r12, [rsp+0x20]
        mov     r13, [rsp+0x28]
        mov     r14, [rsp+0x30]
        mov     r15, [rsp+0x38]
        mov     rbp, [rsp+0x40]
        cmp     [rsp+0x290], rax
        cmovc   r8, [rsi+0x48]
        cmovc   r9, [rsi+0x50]
        cmovc   r10, [rsi+0x58]
        cmovc   r11, [rsi+0x60]
        cmovc   r12, [rsi+0x68]
        cmovc   r13, [rsi+0x70]
        cmovc   r14, [rsi+0x78]
        cmovc   r15, [rsi+0x80]
        cmovc   rbp, [rsi+0x88]
        cmp     rax, [rsp+0x290]
        cmovc   r8, [rcx+0x48]
        cmovc   r9, [rcx+0x50]
        cmovc   r10, [rcx+0x58]
        cmovc   r11, [rcx+0x60]
        cmovc   r12, [rcx+0x68]
        cmovc   r13, [rcx+0x70]
        cmovc   r14, [rcx+0x78]
        cmovc   r15, [rcx+0x80]
        cmovc   rbp, [rcx+0x88]
        mov     [rsp], r8
        mov     [rsp+0x8], r9
        mov     [rsp+0x10], r10
        mov     [rsp+0x18], r11
        mov     [rsp+0x20], r12
        mov     [rsp+0x28], r13
        mov     [rsp+0x30], r14
        mov     [rsp+0x38], r15
        mov     [rsp+0x40], rbp
        mov     rax, [rsp+0x288]
        mov     r8, [rsp+0x90]
        mov     r9, [rsp+0x98]
        mov     r10, [rsp+0xa0]
        mov     r11, [rsp+0xa8]
        mov     r12, [rsp+0xb0]
        mov     r13, [rsp+0xb8]
        mov     r14, [rsp+0xc0]
        mov     r15, [rsp+0xc8]
        mov     rbp, [rsp+0xd0]
        cmp     [rsp+0x290], rax
        cmovc   r8, [rsi+0x90]
        cmovc   r9, [rsi+0x98]
        cmovc   r10, [rsi+0xa0]
        cmovc   r11, [rsi+0xa8]
        cmovc   r12, [rsi+0xb0]
        cmovc   r13, [rsi+0xb8]
        cmovc   r14, [rsi+0xc0]
        cmovc   r15, [rsi+0xc8]
        cmovc   rbp, [rsi+0xd0]
        cmp     rax, [rsp+0x290]
        cmovc   r8, [rcx+0x90]
        cmovc   r9, [rcx+0x98]
        cmovc   r10, [rcx+0xa0]
        cmovc   r11, [rcx+0xa8]
        cmovc   r12, [rcx+0xb0]
        cmovc   r13, [rcx+0xb8]
        cmovc   r14, [rcx+0xc0]
        cmovc   r15, [rcx+0xc8]
        cmovc   rbp, [rcx+0xd0]
        mov     [rsp+0x90], r8
        mov     [rsp+0x98], r9
        mov     [rsp+0xa0], r10
        mov     [rsp+0xa8], r11
        mov     [rsp+0xb0], r12
        mov     [rsp+0xb8], r13
        mov     [rsp+0xc0], r14
        mov     [rsp+0xc8], r15
        mov     [rsp+0xd0], rbp
        mov     rax, [rsp+0x288]
        mov     r8, [rsp+0xd8]
        mov     r9, [rsp+0xe0]
        mov     r10, [rsp+0xe8]
        mov     r11, [rsp+0xf0]
        mov     r12, [rsp+0xf8]
        mov     r13, [rsp+0x100]
        mov     r14, [rsp+0x108]
        mov     r15, [rsp+0x110]
        mov     rbp, [rsp+0x118]
        cmp     [rsp+0x290], rax
        cmovc   r8, [rsi]
        cmovc   r9, [rsi+0x8]
        cmovc   r10, [rsi+0x10]
        cmovc   r11, [rsi+0x18]
        cmovc   r12, [rsi+0x20]
        cmovc   r13, [rsi+0x28]
        cmovc   r14, [rsi+0x30]
        cmovc   r15, [rsi+0x38]
        cmovc   rbp, [rsi+0x40]
        cmp     rax, [rsp+0x290]
        cmovc   r8, [rcx]
        cmovc   r9, [rcx+0x8]
        cmovc   r10, [rcx+0x10]
        cmovc   r11, [rcx+0x18]
        cmovc   r12, [rcx+0x20]
        cmovc   r13, [rcx+0x28]
        cmovc   r14, [rcx+0x30]
        cmovc   r15, [rcx+0x38]
        cmovc   rbp, [rcx+0x40]
        mov     [rdi], r8
        mov     [rdi+0x8], r9
        mov     [rdi+0x10], r10
        mov     [rdi+0x18], r11
        mov     [rdi+0x20], r12
        mov     [rdi+0x28], r13
        mov     [rdi+0x30], r14
        mov     [rdi+0x38], r15
        mov     [rdi+0x40], rbp
        mov     rax, [rsp]
        mov     [rdi+0x48], rax
        mov     rax, [rsp+0x8]
        mov     [rdi+0x50], rax
        mov     rax, [rsp+0x10]
        mov     [rdi+0x58], rax
        mov     rax, [rsp+0x18]
        mov     [rdi+0x60], rax
        mov     rax, [rsp+0x20]
        mov     [rdi+0x68], rax
        mov     rax, [rsp+0x28]
        mov     [rdi+0x70], rax
        mov     rax, [rsp+0x30]
        mov     [rdi+0x78], rax
        mov     rax, [rsp+0x38]
        mov     [rdi+0x80], rax
        mov     rax, [rsp+0x40]
        mov     [rdi+0x88], rax
        mov     rax, [rsp+0x90]
        mov     [rdi+0x90], rax
        mov     rax, [rsp+0x98]
        mov     [rdi+0x98], rax
        mov     rax, [rsp+0xa0]
        mov     [rdi+0xa0], rax
        mov     rax, [rsp+0xa8]
        mov     [rdi+0xa8], rax
        mov     rax, [rsp+0xb0]
        mov     [rdi+0xb0], rax
        mov     rax, [rsp+0xb8]
        mov     [rdi+0xb8], rax
        mov     rax, [rsp+0xc0]
        mov     [rdi+0xc0], rax
        mov     rax, [rsp+0xc8]
        mov     [rdi+0xc8], rax
        mov     rax, [rsp+0xd0]
        mov     [rdi+0xd0], rax
        CFI_INC_RSP(672)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jdouble)

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jdouble:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(576)
        mov     rax, [rsi+0x90]
        mul     rax
        mov     [rsp+0x1f8], rax
        mov     r9, rdx
        xor     r10, r10
        xor     r11, r11
        mov     rax, [rsi+0x90]
        mul     QWORD PTR [rsi+0x98]
        add     rax, rax
        adc     rdx, rdx
        adc     r11, 0x0
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     [rsp+0x200], r9
        xor     r12, r12
        mov     rax, [rsi+0x98]
        mul     rax
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsi+0x90]
        mul     QWORD PTR [rsi+0xa0]
        add     rax, rax
        adc     rdx, rdx
        adc     r12, 0x0
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     [rsp+0x208], r10
        mov     rax, [rsi+0x90]
        mul     QWORD PTR [rsi+0xa8]
        xor     r13, r13
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsi+0x98]
        mul     QWORD PTR [rsi+0xa0]
        add     rbx, rax
        adc     rcx, rdx
        adc     r13, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r13, r13
        add     r11, rbx
        adc     r12, rcx
        adc     r13, 0x0
        mov     [rsp+0x210], r11
        mov     rax, [rsi+0x90]
        mul     QWORD PTR [rsi+0xb0]
        xor     r14, r14
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsi+0x98]
        mul     QWORD PTR [rsi+0xa8]
        add     rbx, rax
        adc     rcx, rdx
        adc     r14, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r14, r14
        add     r12, rbx
        adc     r13, rcx
        adc     r14, 0x0
        mov     rax, [rsi+0xa0]
        mul     rax
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     [rsp+0x218], r12
        mov     rax, [rsi+0x90]
        mul     QWORD PTR [rsi+0xb8]
        xor     r15, r15
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsi+0x98]
        mul     QWORD PTR [rsi+0xb0]
        add     rbx, rax
        adc     rcx, rdx
        adc     r15, 0x0
        mov     rax, [rsi+0xa0]
        mul     QWORD PTR [rsi+0xa8]
        add     rbx, rax
        adc     rcx, rdx
        adc     r15, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r15, r15
        add     r13, rbx
        adc     r14, rcx
        adc     r15, 0x0
        mov     [rsp+0x220], r13
        mov     rax, [rsi+0x90]
        mul     QWORD PTR [rsi+0xc0]
        xor     r8, r8
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsi+0x98]
        mul     QWORD PTR [rsi+0xb8]
        add     rbx, rax
        adc     rcx, rdx
        adc     r8, 0x0
        mov     rax, [rsi+0xa0]
        mul     QWORD PTR [rsi+0xb0]
        add     rbx, rax
        adc     rcx, rdx
        adc     r8, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r8, r8
        add     r14, rbx
        adc     r15, rcx
        adc     r8, 0x0
        mov     rax, [rsi+0xa8]
        mul     rax
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     [rsp+0x228], r14
        mov     rax, [rsi+0x90]
        mul     QWORD PTR [rsi+0xc8]
        xor     r9, r9
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsi+0x98]
        mul     QWORD PTR [rsi+0xc0]
        add     rbx, rax
        adc     rcx, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0xa0]
        mul     QWORD PTR [rsi+0xb8]
        add     rbx, rax
        adc     rcx, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0xa8]
        mul     QWORD PTR [rsi+0xb0]
        add     rbx, rax
        adc     rcx, rdx
        adc     r9, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r9, r9
        add     r15, rbx
        adc     r8, rcx
        adc     r9, 0x0
        mov     [rsp+0x230], r15
        mov     rax, [rsi+0x90]
        mul     QWORD PTR [rsi+0xd0]
        xor     r10, r10
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsi+0x98]
        mul     QWORD PTR [rsi+0xc8]
        add     rbx, rax
        adc     rcx, rdx
        adc     r10, 0x0
        mov     rax, [rsi+0xa0]
        mul     QWORD PTR [rsi+0xc0]
        add     rbx, rax
        adc     rcx, rdx
        adc     r10, 0x0
        mov     rax, [rsi+0xa8]
        mul     QWORD PTR [rsi+0xb8]
        add     rbx, rax
        adc     rcx, rdx
        adc     r10, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r10, r10
        add     r8, rbx
        adc     r9, rcx
        adc     r10, 0x0
        mov     rax, [rsi+0xb0]
        mul     rax
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     [rsp+0x238], r8
        mov     rax, [rsi+0x98]
        mul     QWORD PTR [rsi+0xd0]
        xor     r11, r11
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsi+0xa0]
        mul     QWORD PTR [rsi+0xc8]
        add     rbx, rax
        adc     rcx, rdx
        adc     r11, 0x0
        mov     rax, [rsi+0xa8]
        mul     QWORD PTR [rsi+0xc0]
        add     rbx, rax
        adc     rcx, rdx
        adc     r11, 0x0
        mov     rax, [rsi+0xb0]
        mul     QWORD PTR [rsi+0xb8]
        add     rbx, rax
        adc     rcx, rdx
        adc     r11, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r11, r11
        add     r9, rbx
        adc     r10, rcx
        adc     r11, 0x0
        mov     rax, [rsi+0xa0]
        mul     QWORD PTR [rsi+0xd0]
        xor     r12, r12
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsi+0xa8]
        mul     QWORD PTR [rsi+0xc8]
        add     rbx, rax
        adc     rcx, rdx
        adc     r12, 0x0
        mov     rax, [rsi+0xb0]
        mul     QWORD PTR [rsi+0xc0]
        add     rbx, rax
        adc     rcx, rdx
        adc     r12, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r12, r12
        add     r10, rbx
        adc     r11, rcx
        adc     r12, 0x0
        mov     rax, [rsi+0xb8]
        mul     rax
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsi+0xa8]
        mul     QWORD PTR [rsi+0xd0]
        xor     r13, r13
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsi+0xb0]
        mul     QWORD PTR [rsi+0xc8]
        add     rbx, rax
        adc     rcx, rdx
        adc     r13, 0x0
        mov     rax, [rsi+0xb8]
        mul     QWORD PTR [rsi+0xc0]
        add     rbx, rax
        adc     rcx, rdx
        adc     r13, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r13, r13
        add     r11, rbx
        adc     r12, rcx
        adc     r13, 0x0
        mov     rax, [rsi+0xb0]
        mul     QWORD PTR [rsi+0xd0]
        xor     r14, r14
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsi+0xb8]
        mul     QWORD PTR [rsi+0xc8]
        add     rbx, rax
        adc     rcx, rdx
        adc     r14, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r14, r14
        add     r12, rbx
        adc     r13, rcx
        adc     r14, 0x0
        mov     rax, [rsi+0xc0]
        mul     rax
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     rax, [rsi+0xb8]
        mul     QWORD PTR [rsi+0xd0]
        xor     r15, r15
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsi+0xc0]
        mul     QWORD PTR [rsi+0xc8]
        add     rbx, rax
        adc     rcx, rdx
        adc     r15, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r15, r15
        add     r13, rbx
        adc     r14, rcx
        adc     r15, 0x0
        xor     r8, r8
        mov     rax, [rsi+0xc8]
        mul     rax
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsi+0xc0]
        mul     QWORD PTR [rsi+0xd0]
        add     rax, rax
        adc     rdx, rdx
        adc     r8, 0x0
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsi+0xc8]
        mul     QWORD PTR [rsi+0xd0]
        add     rax, rax
        adc     rdx, rdx
        add     r15, rax
        adc     r8, rdx
        mov     rax, [rsi+0xd0]
        imul    rax, rax
        add     rax, r8
        mov     r8, [rsp+0x238]
        mov     rdx, r8
        and     rdx, 0x1ff
        shrd    r8, r9, 0x9
        shrd    r9, r10, 0x9
        shrd    r10, r11, 0x9
        shrd    r11, r12, 0x9
        shrd    r12, r13, 0x9
        shrd    r13, r14, 0x9
        shrd    r14, r15, 0x9
        shrd    r15, rax, 0x9
        shr     rax, 0x9
        add     rdx, rax
        stc
        adc     r8, [rsp+0x1f8]
        adc     r9, [rsp+0x200]
        adc     r10, [rsp+0x208]
        adc     r11, [rsp+0x210]
        adc     r12, [rsp+0x218]
        adc     r13, [rsp+0x220]
        adc     r14, [rsp+0x228]
        adc     r15, [rsp+0x230]
        adc     rdx, 0xfffffffffffffe00
        cmc
        sbb     r8, 0x0
        mov     [rsp], r8
        sbb     r9, 0x0
        mov     [rsp+0x8], r9
        sbb     r10, 0x0
        mov     [rsp+0x10], r10
        sbb     r11, 0x0
        mov     [rsp+0x18], r11
        sbb     r12, 0x0
        mov     [rsp+0x20], r12
        sbb     r13, 0x0
        mov     [rsp+0x28], r13
        sbb     r14, 0x0
        mov     [rsp+0x30], r14
        sbb     r15, 0x0
        mov     [rsp+0x38], r15
        sbb     rdx, 0x0
        and     rdx, 0x1ff
        mov     [rsp+0x40], rdx
        stc
        mov     rax, [rsi+0x48]
        adc     rax, [rsi+0x90]
        mov     rbx, [rsi+0x50]
        adc     rbx, [rsi+0x98]
        mov     r8, [rsi+0x58]
        adc     r8, [rsi+0xa0]
        mov     r9, [rsi+0x60]
        adc     r9, [rsi+0xa8]
        mov     r10, [rsi+0x68]
        adc     r10, [rsi+0xb0]
        mov     r11, [rsi+0x70]
        adc     r11, [rsi+0xb8]
        mov     r12, [rsi+0x78]
        adc     r12, [rsi+0xc0]
        mov     r13, [rsi+0x80]
        adc     r13, [rsi+0xc8]
        mov     r14, [rsi+0x88]
        adc     r14, [rsi+0xd0]
        mov     rdx, 0x200
        and     rdx, r14
        cmp     rdx, 0x200
        sbb     rax, 0x0
        mov     [rsp+0x48], rax
        sbb     rbx, 0x0
        mov     [rsp+0x50], rbx
        sbb     r8, 0x0
        mov     [rsp+0x58], r8
        sbb     r9, 0x0
        mov     [rsp+0x60], r9
        sbb     r10, 0x0
        mov     [rsp+0x68], r10
        sbb     r11, 0x0
        mov     [rsp+0x70], r11
        sbb     r12, 0x0
        mov     [rsp+0x78], r12
        sbb     r13, 0x0
        mov     [rsp+0x80], r13
        sbb     r14, rdx
        mov     [rsp+0x88], r14
        stc
        mov     rax, [rsi]
        adc     rax, [rsp]
        mov     rbx, [rsi+0x8]
        adc     rbx, [rsp+0x8]
        mov     r8, [rsi+0x10]
        adc     r8, [rsp+0x10]
        mov     r9, [rsi+0x18]
        adc     r9, [rsp+0x18]
        mov     r10, [rsi+0x20]
        adc     r10, [rsp+0x20]
        mov     r11, [rsi+0x28]
        adc     r11, [rsp+0x28]
        mov     r12, [rsi+0x30]
        adc     r12, [rsp+0x30]
        mov     r13, [rsi+0x38]
        adc     r13, [rsp+0x38]
        mov     r14, [rsi+0x40]
        adc     r14, [rsp+0x40]
        mov     rdx, 0x200
        and     rdx, r14
        cmp     rdx, 0x200
        sbb     rax, 0x0
        mov     [rsp+0x90], rax
        sbb     rbx, 0x0
        mov     [rsp+0x98], rbx
        sbb     r8, 0x0
        mov     [rsp+0xa0], r8
        sbb     r9, 0x0
        mov     [rsp+0xa8], r9
        sbb     r10, 0x0
        mov     [rsp+0xb0], r10
        sbb     r11, 0x0
        mov     [rsp+0xb8], r11
        sbb     r12, 0x0
        mov     [rsp+0xc0], r12
        sbb     r13, 0x0
        mov     [rsp+0xc8], r13
        sbb     r14, rdx
        mov     [rsp+0xd0], r14
        mov     rax, [rsi]
        sub     rax, [rsp]
        mov     rdx, [rsi+0x8]
        sbb     rdx, [rsp+0x8]
        mov     r8, [rsi+0x10]
        sbb     r8, [rsp+0x10]
        mov     r9, [rsi+0x18]
        sbb     r9, [rsp+0x18]
        mov     r10, [rsi+0x20]
        sbb     r10, [rsp+0x20]
        mov     r11, [rsi+0x28]
        sbb     r11, [rsp+0x28]
        mov     r12, [rsi+0x30]
        sbb     r12, [rsp+0x30]
        mov     r13, [rsi+0x38]
        sbb     r13, [rsp+0x38]
        mov     r14, [rsi+0x40]
        sbb     r14, [rsp+0x40]
        sbb     rax, 0x0
        mov     [rsp+0xd8], rax
        sbb     rdx, 0x0
        mov     [rsp+0xe0], rdx
        sbb     r8, 0x0
        mov     [rsp+0xe8], r8
        sbb     r9, 0x0
        mov     [rsp+0xf0], r9
        sbb     r10, 0x0
        mov     [rsp+0xf8], r10
        sbb     r11, 0x0
        mov     [rsp+0x100], r11
        sbb     r12, 0x0
        mov     [rsp+0x108], r12
        sbb     r13, 0x0
        mov     [rsp+0x110], r13
        sbb     r14, 0x0
        and     r14, 0x1ff
        mov     [rsp+0x118], r14
        mov     rax, [rsi+0x48]
        mul     rax
        mov     [rsp+0x1f8], rax
        mov     r9, rdx
        xor     r10, r10
        xor     r11, r11
        mov     rax, [rsi+0x48]
        mul     QWORD PTR [rsi+0x50]
        add     rax, rax
        adc     rdx, rdx
        adc     r11, 0x0
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     [rsp+0x200], r9
        xor     r12, r12
        mov     rax, [rsi+0x50]
        mul     rax
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsi+0x48]
        mul     QWORD PTR [rsi+0x58]
        add     rax, rax
        adc     rdx, rdx
        adc     r12, 0x0
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     [rsp+0x208], r10
        mov     rax, [rsi+0x48]
        mul     QWORD PTR [rsi+0x60]
        xor     r13, r13
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsi+0x50]
        mul     QWORD PTR [rsi+0x58]
        add     rbx, rax
        adc     rcx, rdx
        adc     r13, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r13, r13
        add     r11, rbx
        adc     r12, rcx
        adc     r13, 0x0
        mov     [rsp+0x210], r11
        mov     rax, [rsi+0x48]
        mul     QWORD PTR [rsi+0x68]
        xor     r14, r14
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsi+0x50]
        mul     QWORD PTR [rsi+0x60]
        add     rbx, rax
        adc     rcx, rdx
        adc     r14, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r14, r14
        add     r12, rbx
        adc     r13, rcx
        adc     r14, 0x0
        mov     rax, [rsi+0x58]
        mul     rax
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     [rsp+0x218], r12
        mov     rax, [rsi+0x48]
        mul     QWORD PTR [rsi+0x70]
        xor     r15, r15
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsi+0x50]
        mul     QWORD PTR [rsi+0x68]
        add     rbx, rax
        adc     rcx, rdx
        adc     r15, 0x0
        mov     rax, [rsi+0x58]
        mul     QWORD PTR [rsi+0x60]
        add     rbx, rax
        adc     rcx, rdx
        adc     r15, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r15, r15
        add     r13, rbx
        adc     r14, rcx
        adc     r15, 0x0
        mov     [rsp+0x220], r13
        mov     rax, [rsi+0x48]
        mul     QWORD PTR [rsi+0x78]
        xor     r8, r8
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsi+0x50]
        mul     QWORD PTR [rsi+0x70]
        add     rbx, rax
        adc     rcx, rdx
        adc     r8, 0x0
        mov     rax, [rsi+0x58]
        mul     QWORD PTR [rsi+0x68]
        add     rbx, rax
        adc     rcx, rdx
        adc     r8, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r8, r8
        add     r14, rbx
        adc     r15, rcx
        adc     r8, 0x0
        mov     rax, [rsi+0x60]
        mul     rax
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     [rsp+0x228], r14
        mov     rax, [rsi+0x48]
        mul     QWORD PTR [rsi+0x80]
        xor     r9, r9
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsi+0x50]
        mul     QWORD PTR [rsi+0x78]
        add     rbx, rax
        adc     rcx, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0x58]
        mul     QWORD PTR [rsi+0x70]
        add     rbx, rax
        adc     rcx, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0x60]
        mul     QWORD PTR [rsi+0x68]
        add     rbx, rax
        adc     rcx, rdx
        adc     r9, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r9, r9
        add     r15, rbx
        adc     r8, rcx
        adc     r9, 0x0
        mov     [rsp+0x230], r15
        mov     rax, [rsi+0x48]
        mul     QWORD PTR [rsi+0x88]
        xor     r10, r10
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsi+0x50]
        mul     QWORD PTR [rsi+0x80]
        add     rbx, rax
        adc     rcx, rdx
        adc     r10, 0x0
        mov     rax, [rsi+0x58]
        mul     QWORD PTR [rsi+0x78]
        add     rbx, rax
        adc     rcx, rdx
        adc     r10, 0x0
        mov     rax, [rsi+0x60]
        mul     QWORD PTR [rsi+0x70]
        add     rbx, rax
        adc     rcx, rdx
        adc     r10, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r10, r10
        add     r8, rbx
        adc     r9, rcx
        adc     r10, 0x0
        mov     rax, [rsi+0x68]
        mul     rax
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     [rsp+0x238], r8
        mov     rax, [rsi+0x50]
        mul     QWORD PTR [rsi+0x88]
        xor     r11, r11
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsi+0x58]
        mul     QWORD PTR [rsi+0x80]
        add     rbx, rax
        adc     rcx, rdx
        adc     r11, 0x0
        mov     rax, [rsi+0x60]
        mul     QWORD PTR [rsi+0x78]
        add     rbx, rax
        adc     rcx, rdx
        adc     r11, 0x0
        mov     rax, [rsi+0x68]
        mul     QWORD PTR [rsi+0x70]
        add     rbx, rax
        adc     rcx, rdx
        adc     r11, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r11, r11
        add     r9, rbx
        adc     r10, rcx
        adc     r11, 0x0
        mov     rax, [rsi+0x58]
        mul     QWORD PTR [rsi+0x88]
        xor     r12, r12
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsi+0x60]
        mul     QWORD PTR [rsi+0x80]
        add     rbx, rax
        adc     rcx, rdx
        adc     r12, 0x0
        mov     rax, [rsi+0x68]
        mul     QWORD PTR [rsi+0x78]
        add     rbx, rax
        adc     rcx, rdx
        adc     r12, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r12, r12
        add     r10, rbx
        adc     r11, rcx
        adc     r12, 0x0
        mov     rax, [rsi+0x70]
        mul     rax
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsi+0x60]
        mul     QWORD PTR [rsi+0x88]
        xor     r13, r13
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsi+0x68]
        mul     QWORD PTR [rsi+0x80]
        add     rbx, rax
        adc     rcx, rdx
        adc     r13, 0x0
        mov     rax, [rsi+0x70]
        mul     QWORD PTR [rsi+0x78]
        add     rbx, rax
        adc     rcx, rdx
        adc     r13, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r13, r13
        add     r11, rbx
        adc     r12, rcx
        adc     r13, 0x0
        mov     rax, [rsi+0x68]
        mul     QWORD PTR [rsi+0x88]
        xor     r14, r14
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsi+0x70]
        mul     QWORD PTR [rsi+0x80]
        add     rbx, rax
        adc     rcx, rdx
        adc     r14, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r14, r14
        add     r12, rbx
        adc     r13, rcx
        adc     r14, 0x0
        mov     rax, [rsi+0x78]
        mul     rax
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     rax, [rsi+0x70]
        mul     QWORD PTR [rsi+0x88]
        xor     r15, r15
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsi+0x78]
        mul     QWORD PTR [rsi+0x80]
        add     rbx, rax
        adc     rcx, rdx
        adc     r15, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r15, r15
        add     r13, rbx
        adc     r14, rcx
        adc     r15, 0x0
        xor     r8, r8
        mov     rax, [rsi+0x80]
        mul     rax
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsi+0x78]
        mul     QWORD PTR [rsi+0x88]
        add     rax, rax
        adc     rdx, rdx
        adc     r8, 0x0
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsi+0x80]
        mul     QWORD PTR [rsi+0x88]
        add     rax, rax
        adc     rdx, rdx
        add     r15, rax
        adc     r8, rdx
        mov     rax, [rsi+0x88]
        imul    rax, rax
        add     rax, r8
        mov     r8, [rsp+0x238]
        mov     rdx, r8
        and     rdx, 0x1ff
        shrd    r8, r9, 0x9
        shrd    r9, r10, 0x9
        shrd    r10, r11, 0x9
        shrd    r11, r12, 0x9
        shrd    r12, r13, 0x9
        shrd    r13, r14, 0x9
        shrd    r14, r15, 0x9
        shrd    r15, rax, 0x9
        shr     rax, 0x9
        add     rdx, rax
        stc
        adc     r8, [rsp+0x1f8]
        adc     r9, [rsp+0x200]
        adc     r10, [rsp+0x208]
        adc     r11, [rsp+0x210]
        adc     r12, [rsp+0x218]
        adc     r13, [rsp+0x220]
        adc     r14, [rsp+0x228]
        adc     r15, [rsp+0x230]
        adc     rdx, 0xfffffffffffffe00
        cmc
        sbb     r8, 0x0
        mov     [rsp+0x120], r8
        sbb     r9, 0x0
        mov     [rsp+0x128], r9
        sbb     r10, 0x0
        mov     [rsp+0x130], r10
        sbb     r11, 0x0
        mov     [rsp+0x138], r11
        sbb     r12, 0x0
        mov     [rsp+0x140], r12
        sbb     r13, 0x0
        mov     [rsp+0x148], r13
        sbb     r14, 0x0
        mov     [rsp+0x150], r14
        sbb     r15, 0x0
        mov     [rsp+0x158], r15
        sbb     rdx, 0x0
        and     rdx, 0x1ff
        mov     [rsp+0x160], rdx
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0xd8]
        mov     [rsp+0x1f8], rax
        mov     r9, rdx
        xor     r10, r10
        xor     r11, r11
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0xe0]
        add     r9, rax
        adc     r10, rdx
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0xd8]
        add     r9, rax
        adc     r10, rdx
        adc     r11, r11
        mov     [rsp+0x200], r9
        xor     r12, r12
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0xe8]
        add     r10, rax
        adc     r11, rdx
        adc     r12, r12
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0xe0]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0xd8]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     [rsp+0x208], r10
        xor     r13, r13
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0xf0]
        add     r11, rax
        adc     r12, rdx
        adc     r13, r13
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0xe8]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0xe0]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0xd8]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     [rsp+0x210], r11
        xor     r14, r14
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0xf8]
        add     r12, rax
        adc     r13, rdx
        adc     r14, r14
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0xf0]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0xe8]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0xe0]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsp+0xd8]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     [rsp+0x218], r12
        xor     r15, r15
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0x100]
        add     r13, rax
        adc     r14, rdx
        adc     r15, r15
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0xf8]
        add     r13, rax
        adc     r14, rdx
        adc     r15, 0x0
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0xf0]
        add     r13, rax
        adc     r14, rdx
        adc     r15, 0x0
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0xe8]
        add     r13, rax
        adc     r14, rdx
        adc     r15, 0x0
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsp+0xe0]
        add     r13, rax
        adc     r14, rdx
        adc     r15, 0x0
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsp+0xd8]
        add     r13, rax
        adc     r14, rdx
        adc     r15, 0x0
        mov     [rsp+0x220], r13
        xor     r8, r8
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0x108]
        add     r14, rax
        adc     r15, rdx
        adc     r8, r8
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0x100]
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0xf8]
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0xf0]
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsp+0xe8]
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsp+0xe0]
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0xc0]
        mul     QWORD PTR [rsp+0xd8]
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     [rsp+0x228], r14
        xor     r9, r9
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0x110]
        add     r15, rax
        adc     r8, rdx
        adc     r9, r9
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0x108]
        add     r15, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0x100]
        add     r15, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0xf8]
        add     r15, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsp+0xf0]
        add     r15, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsp+0xe8]
        add     r15, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0xc0]
        mul     QWORD PTR [rsp+0xe0]
        add     r15, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0xc8]
        mul     QWORD PTR [rsp+0xd8]
        add     r15, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     [rsp+0x230], r15
        xor     r10, r10
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0x118]
        add     r8, rax
        adc     r9, rdx
        adc     r10, r10
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0x110]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0x108]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0x100]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsp+0xf8]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsp+0xf0]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0xc0]
        mul     QWORD PTR [rsp+0xe8]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0xc8]
        mul     QWORD PTR [rsp+0xe0]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0xd0]
        mul     QWORD PTR [rsp+0xd8]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     [rsp+0x238], r8
        xor     r11, r11
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0x118]
        add     r9, rax
        adc     r10, rdx
        adc     r11, r11
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0x110]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0x108]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsp+0x100]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsp+0xf8]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0xc0]
        mul     QWORD PTR [rsp+0xf0]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0xc8]
        mul     QWORD PTR [rsp+0xe8]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0xd0]
        mul     QWORD PTR [rsp+0xe0]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        xor     r12, r12
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0x118]
        add     r10, rax
        adc     r11, rdx
        adc     r12, r12
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0x110]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsp+0x108]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsp+0x100]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0xc0]
        mul     QWORD PTR [rsp+0xf8]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0xc8]
        mul     QWORD PTR [rsp+0xf0]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0xd0]
        mul     QWORD PTR [rsp+0xe8]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13, r13
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0x118]
        add     r11, rax
        adc     r12, rdx
        adc     r13, r13
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsp+0x110]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsp+0x108]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0xc0]
        mul     QWORD PTR [rsp+0x100]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0xc8]
        mul     QWORD PTR [rsp+0xf8]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0xd0]
        mul     QWORD PTR [rsp+0xf0]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        xor     r14, r14
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsp+0x118]
        add     r12, rax
        adc     r13, rdx
        adc     r14, r14
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsp+0x110]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     rax, [rsp+0xc0]
        mul     QWORD PTR [rsp+0x108]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     rax, [rsp+0xc8]
        mul     QWORD PTR [rsp+0x100]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     rax, [rsp+0xd0]
        mul     QWORD PTR [rsp+0xf8]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        xor     r15, r15
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsp+0x118]
        add     r13, rax
        adc     r14, rdx
        adc     r15, r15
        mov     rax, [rsp+0xc0]
        mul     QWORD PTR [rsp+0x110]
        add     r13, rax
        adc     r14, rdx
        adc     r15, 0x0
        mov     rax, [rsp+0xc8]
        mul     QWORD PTR [rsp+0x108]
        add     r13, rax
        adc     r14, rdx
        adc     r15, 0x0
        mov     rax, [rsp+0xd0]
        mul     QWORD PTR [rsp+0x100]
        add     r13, rax
        adc     r14, rdx
        adc     r15, 0x0
        xor     r8, r8
        mov     rax, [rsp+0xc0]
        mul     QWORD PTR [rsp+0x118]
        add     r14, rax
        adc     r15, rdx
        adc     r8, r8
        mov     rax, [rsp+0xc8]
        mul     QWORD PTR [rsp+0x110]
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0xd0]
        mul     QWORD PTR [rsp+0x108]
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0xc8]
        mul     QWORD PTR [rsp+0x118]
        add     r15, rax
        adc     r8, rdx
        mov     rax, [rsp+0xd0]
        mul     QWORD PTR [rsp+0x110]
        add     r15, rax
        adc     r8, rdx
        mov     rax, [rsp+0xd0]
        imul    rax, [rsp+0x118]
        add     rax, r8
        mov     r8, [rsp+0x238]
        mov     rdx, r8
        and     rdx, 0x1ff
        shrd    r8, r9, 0x9
        shrd    r9, r10, 0x9
        shrd    r10, r11, 0x9
        shrd    r11, r12, 0x9
        shrd    r12, r13, 0x9
        shrd    r13, r14, 0x9
        shrd    r14, r15, 0x9
        shrd    r15, rax, 0x9
        shr     rax, 0x9
        add     rdx, rax
        stc
        adc     r8, [rsp+0x1f8]
        adc     r9, [rsp+0x200]
        adc     r10, [rsp+0x208]
        adc     r11, [rsp+0x210]
        adc     r12, [rsp+0x218]
        adc     r13, [rsp+0x220]
        adc     r14, [rsp+0x228]
        adc     r15, [rsp+0x230]
        adc     rdx, 0xfffffffffffffe00
        cmc
        sbb     r8, 0x0
        mov     [rsp+0x90], r8
        sbb     r9, 0x0
        mov     [rsp+0x98], r9
        sbb     r10, 0x0
        mov     [rsp+0xa0], r10
        sbb     r11, 0x0
        mov     [rsp+0xa8], r11
        sbb     r12, 0x0
        mov     [rsp+0xb0], r12
        sbb     r13, 0x0
        mov     [rsp+0xb8], r13
        sbb     r14, 0x0
        mov     [rsp+0xc0], r14
        sbb     r15, 0x0
        mov     [rsp+0xc8], r15
        sbb     rdx, 0x0
        and     rdx, 0x1ff
        mov     [rsp+0xd0], rdx
        mov     rax, [rsi]
        mul     QWORD PTR [rsp+0x120]
        mov     [rsp+0x1f8], rax
        mov     r9, rdx
        xor     r10, r10
        xor     r11, r11
        mov     rax, [rsi]
        mul     QWORD PTR [rsp+0x128]
        add     r9, rax
        adc     r10, rdx
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rsp+0x120]
        add     r9, rax
        adc     r10, rdx
        adc     r11, r11
        mov     [rsp+0x200], r9
        xor     r12, r12
        mov     rax, [rsi]
        mul     QWORD PTR [rsp+0x130]
        add     r10, rax
        adc     r11, rdx
        adc     r12, r12
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rsp+0x128]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rsp+0x120]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     [rsp+0x208], r10
        xor     r13, r13
        mov     rax, [rsi]
        mul     QWORD PTR [rsp+0x138]
        add     r11, rax
        adc     r12, rdx
        adc     r13, r13
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rsp+0x130]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rsp+0x128]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rsp+0x120]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     [rsp+0x210], r11
        xor     r14, r14
        mov     rax, [rsi]
        mul     QWORD PTR [rsp+0x140]
        add     r12, rax
        adc     r13, rdx
        adc     r14, r14
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rsp+0x138]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rsp+0x130]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rsp+0x128]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     rax, [rsi+0x20]
        mul     QWORD PTR [rsp+0x120]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     [rsp+0x218], r12
        xor     r15, r15
        mov     rax, [rsi]
        mul     QWORD PTR [rsp+0x148]
        add     r13, rax
        adc     r14, rdx
        adc     r15, r15
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rsp+0x140]
        add     r13, rax
        adc     r14, rdx
        adc     r15, 0x0
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rsp+0x138]
        add     r13, rax
        adc     r14, rdx
        adc     r15, 0x0
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rsp+0x130]
        add     r13, rax
        adc     r14, rdx
        adc     r15, 0x0
        mov     rax, [rsi+0x20]
        mul     QWORD PTR [rsp+0x128]
        add     r13, rax
        adc     r14, rdx
        adc     r15, 0x0
        mov     rax, [rsi+0x28]
        mul     QWORD PTR [rsp+0x120]
        add     r13, rax
        adc     r14, rdx
        adc     r15, 0x0
        mov     [rsp+0x220], r13
        xor     r8, r8
        mov     rax, [rsi]
        mul     QWORD PTR [rsp+0x150]
        add     r14, rax
        adc     r15, rdx
        adc     r8, r8
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rsp+0x148]
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rsp+0x140]
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rsp+0x138]
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsi+0x20]
        mul     QWORD PTR [rsp+0x130]
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsi+0x28]
        mul     QWORD PTR [rsp+0x128]
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsi+0x30]
        mul     QWORD PTR [rsp+0x120]
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     [rsp+0x228], r14
        xor     r9, r9
        mov     rax, [rsi]
        mul     QWORD PTR [rsp+0x158]
        add     r15, rax
        adc     r8, rdx
        adc     r9, r9
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rsp+0x150]
        add     r15, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rsp+0x148]
        add     r15, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rsp+0x140]
        add     r15, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0x20]
        mul     QWORD PTR [rsp+0x138]
        add     r15, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0x28]
        mul     QWORD PTR [rsp+0x130]
        add     r15, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0x30]
        mul     QWORD PTR [rsp+0x128]
        add     r15, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0x38]
        mul     QWORD PTR [rsp+0x120]
        add     r15, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     [rsp+0x230], r15
        xor     r10, r10
        mov     rax, [rsi]
        mul     QWORD PTR [rsp+0x160]
        add     r8, rax
        adc     r9, rdx
        adc     r10, r10
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rsp+0x158]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rsp+0x150]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rsp+0x148]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsi+0x20]
        mul     QWORD PTR [rsp+0x140]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsi+0x28]
        mul     QWORD PTR [rsp+0x138]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsi+0x30]
        mul     QWORD PTR [rsp+0x130]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsi+0x38]
        mul     QWORD PTR [rsp+0x128]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsi+0x40]
        mul     QWORD PTR [rsp+0x120]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     [rsp+0x238], r8
        xor     r11, r11
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rsp+0x160]
        add     r9, rax
        adc     r10, rdx
        adc     r11, r11
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rsp+0x158]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rsp+0x150]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsi+0x20]
        mul     QWORD PTR [rsp+0x148]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsi+0x28]
        mul     QWORD PTR [rsp+0x140]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsi+0x30]
        mul     QWORD PTR [rsp+0x138]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsi+0x38]
        mul     QWORD PTR [rsp+0x130]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsi+0x40]
        mul     QWORD PTR [rsp+0x128]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        xor     r12, r12
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rsp+0x160]
        add     r10, rax
        adc     r11, rdx
        adc     r12, r12
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rsp+0x158]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsi+0x20]
        mul     QWORD PTR [rsp+0x150]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsi+0x28]
        mul     QWORD PTR [rsp+0x148]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsi+0x30]
        mul     QWORD PTR [rsp+0x140]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsi+0x38]
        mul     QWORD PTR [rsp+0x138]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsi+0x40]
        mul     QWORD PTR [rsp+0x130]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13, r13
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rsp+0x160]
        add     r11, rax
        adc     r12, rdx
        adc     r13, r13
        mov     rax, [rsi+0x20]
        mul     QWORD PTR [rsp+0x158]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsi+0x28]
        mul     QWORD PTR [rsp+0x150]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsi+0x30]
        mul     QWORD PTR [rsp+0x148]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsi+0x38]
        mul     QWORD PTR [rsp+0x140]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsi+0x40]
        mul     QWORD PTR [rsp+0x138]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        xor     r14, r14
        mov     rax, [rsi+0x20]
        mul     QWORD PTR [rsp+0x160]
        add     r12, rax
        adc     r13, rdx
        adc     r14, r14
        mov     rax, [rsi+0x28]
        mul     QWORD PTR [rsp+0x158]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     rax, [rsi+0x30]
        mul     QWORD PTR [rsp+0x150]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     rax, [rsi+0x38]
        mul     QWORD PTR [rsp+0x148]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     rax, [rsi+0x40]
        mul     QWORD PTR [rsp+0x140]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        xor     r15, r15
        mov     rax, [rsi+0x28]
        mul     QWORD PTR [rsp+0x160]
        add     r13, rax
        adc     r14, rdx
        adc     r15, r15
        mov     rax, [rsi+0x30]
        mul     QWORD PTR [rsp+0x158]
        add     r13, rax
        adc     r14, rdx
        adc     r15, 0x0
        mov     rax, [rsi+0x38]
        mul     QWORD PTR [rsp+0x150]
        add     r13, rax
        adc     r14, rdx
        adc     r15, 0x0
        mov     rax, [rsi+0x40]
        mul     QWORD PTR [rsp+0x148]
        add     r13, rax
        adc     r14, rdx
        adc     r15, 0x0
        xor     r8, r8
        mov     rax, [rsi+0x30]
        mul     QWORD PTR [rsp+0x160]
        add     r14, rax
        adc     r15, rdx
        adc     r8, r8
        mov     rax, [rsi+0x38]
        mul     QWORD PTR [rsp+0x158]
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsi+0x40]
        mul     QWORD PTR [rsp+0x150]
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsi+0x38]
        mul     QWORD PTR [rsp+0x160]
        add     r15, rax
        adc     r8, rdx
        mov     rax, [rsi+0x40]
        mul     QWORD PTR [rsp+0x158]
        add     r15, rax
        adc     r8, rdx
        mov     rax, [rsi+0x40]
        imul    rax, [rsp+0x160]
        add     rax, r8
        mov     r8, [rsp+0x238]
        mov     rdx, r8
        and     rdx, 0x1ff
        shrd    r8, r9, 0x9
        shrd    r9, r10, 0x9
        shrd    r10, r11, 0x9
        shrd    r11, r12, 0x9
        shrd    r12, r13, 0x9
        shrd    r13, r14, 0x9
        shrd    r14, r15, 0x9
        shrd    r15, rax, 0x9
        shr     rax, 0x9
        add     rdx, rax
        add     r8, [rsp+0x1f8]
        adc     r9, [rsp+0x200]
        adc     r10, [rsp+0x208]
        adc     r11, [rsp+0x210]
        adc     r12, [rsp+0x218]
        adc     r13, [rsp+0x220]
        adc     r14, [rsp+0x228]
        adc     r15, [rsp+0x230]
        adc     rdx, 0x0
        mov     [rsp+0xd8], r8
        mov     [rsp+0xe0], r9
        mov     [rsp+0xe8], r10
        mov     [rsp+0xf0], r11
        mov     [rsp+0xf8], r12
        mov     [rsp+0x100], r13
        mov     [rsp+0x108], r14
        mov     [rsp+0x110], r15
        mov     [rsp+0x118], rdx
        mov     rax, [rsp+0x90]
        mul     rax
        mov     [rsp+0x1f8], rax
        mov     r9, rdx
        xor     r10, r10
        xor     r11, r11
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0x98]
        add     rax, rax
        adc     rdx, rdx
        adc     r11, 0x0
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     [rsp+0x200], r9
        xor     r12, r12
        mov     rax, [rsp+0x98]
        mul     rax
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0xa0]
        add     rax, rax
        adc     rdx, rdx
        adc     r12, 0x0
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     [rsp+0x208], r10
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0xa8]
        xor     r13, r13
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0xa0]
        add     rbx, rax
        adc     rcx, rdx
        adc     r13, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r13, r13
        add     r11, rbx
        adc     r12, rcx
        adc     r13, 0x0
        mov     [rsp+0x210], r11
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0xb0]
        xor     r14, r14
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0xa8]
        add     rbx, rax
        adc     rcx, rdx
        adc     r14, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r14, r14
        add     r12, rbx
        adc     r13, rcx
        adc     r14, 0x0
        mov     rax, [rsp+0xa0]
        mul     rax
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     [rsp+0x218], r12
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0xb8]
        xor     r15, r15
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0xb0]
        add     rbx, rax
        adc     rcx, rdx
        adc     r15, 0x0
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0xa8]
        add     rbx, rax
        adc     rcx, rdx
        adc     r15, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r15, r15
        add     r13, rbx
        adc     r14, rcx
        adc     r15, 0x0
        mov     [rsp+0x220], r13
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0xc0]
        xor     r8, r8
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0xb8]
        add     rbx, rax
        adc     rcx, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0xb0]
        add     rbx, rax
        adc     rcx, rdx
        adc     r8, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r8, r8
        add     r14, rbx
        adc     r15, rcx
        adc     r8, 0x0
        mov     rax, [rsp+0xa8]
        mul     rax
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     [rsp+0x228], r14
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0xc8]
        xor     r9, r9
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0xc0]
        add     rbx, rax
        adc     rcx, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0xb8]
        add     rbx, rax
        adc     rcx, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0xb0]
        add     rbx, rax
        adc     rcx, rdx
        adc     r9, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r9, r9
        add     r15, rbx
        adc     r8, rcx
        adc     r9, 0x0
        mov     [rsp+0x230], r15
        mov     rax, [rsp+0x90]
        mul     QWORD PTR [rsp+0xd0]
        xor     r10, r10
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0xc8]
        add     rbx, rax
        adc     rcx, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0xc0]
        add     rbx, rax
        adc     rcx, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0xb8]
        add     rbx, rax
        adc     rcx, rdx
        adc     r10, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r10, r10
        add     r8, rbx
        adc     r9, rcx
        adc     r10, 0x0
        mov     rax, [rsp+0xb0]
        mul     rax
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     [rsp+0x238], r8
        mov     rax, [rsp+0x98]
        mul     QWORD PTR [rsp+0xd0]
        xor     r11, r11
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0xc8]
        add     rbx, rax
        adc     rcx, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0xc0]
        add     rbx, rax
        adc     rcx, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsp+0xb8]
        add     rbx, rax
        adc     rcx, rdx
        adc     r11, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r11, r11
        add     r9, rbx
        adc     r10, rcx
        adc     r11, 0x0
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0xd0]
        xor     r12, r12
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0xc8]
        add     rbx, rax
        adc     rcx, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsp+0xc0]
        add     rbx, rax
        adc     rcx, rdx
        adc     r12, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r12, r12
        add     r10, rbx
        adc     r11, rcx
        adc     r12, 0x0
        mov     rax, [rsp+0xb8]
        mul     rax
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0xd0]
        xor     r13, r13
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsp+0xc8]
        add     rbx, rax
        adc     rcx, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsp+0xc0]
        add     rbx, rax
        adc     rcx, rdx
        adc     r13, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r13, r13
        add     r11, rbx
        adc     r12, rcx
        adc     r13, 0x0
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsp+0xd0]
        xor     r14, r14
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsp+0xc8]
        add     rbx, rax
        adc     rcx, rdx
        adc     r14, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r14, r14
        add     r12, rbx
        adc     r13, rcx
        adc     r14, 0x0
        mov     rax, [rsp+0xc0]
        mul     rax
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsp+0xd0]
        xor     r15, r15
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsp+0xc0]
        mul     QWORD PTR [rsp+0xc8]
        add     rbx, rax
        adc     rcx, rdx
        adc     r15, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r15, r15
        add     r13, rbx
        adc     r14, rcx
        adc     r15, 0x0
        xor     r8, r8
        mov     rax, [rsp+0xc8]
        mul     rax
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0xc0]
        mul     QWORD PTR [rsp+0xd0]
        add     rax, rax
        adc     rdx, rdx
        adc     r8, 0x0
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0xc8]
        mul     QWORD PTR [rsp+0xd0]
        add     rax, rax
        adc     rdx, rdx
        add     r15, rax
        adc     r8, rdx
        mov     rax, [rsp+0xd0]
        imul    rax, rax
        add     rax, r8
        mov     r8, [rsp+0x238]
        mov     rdx, r8
        and     rdx, 0x1ff
        shrd    r8, r9, 0x9
        shrd    r9, r10, 0x9
        shrd    r10, r11, 0x9
        shrd    r11, r12, 0x9
        shrd    r12, r13, 0x9
        shrd    r13, r14, 0x9
        shrd    r14, r15, 0x9
        shrd    r15, rax, 0x9
        shr     rax, 0x9
        add     rdx, rax
        stc
        adc     r8, [rsp+0x1f8]
        adc     r9, [rsp+0x200]
        adc     r10, [rsp+0x208]
        adc     r11, [rsp+0x210]
        adc     r12, [rsp+0x218]
        adc     r13, [rsp+0x220]
        adc     r14, [rsp+0x228]
        adc     r15, [rsp+0x230]
        adc     rdx, 0xfffffffffffffe00
        cmc
        sbb     r8, 0x0
        mov     [rsp+0x168], r8
        sbb     r9, 0x0
        mov     [rsp+0x170], r9
        sbb     r10, 0x0
        mov     [rsp+0x178], r10
        sbb     r11, 0x0
        mov     [rsp+0x180], r11
        sbb     r12, 0x0
        mov     [rsp+0x188], r12
        sbb     r13, 0x0
        mov     [rsp+0x190], r13
        sbb     r14, 0x0
        mov     [rsp+0x198], r14
        sbb     r15, 0x0
        mov     [rsp+0x1a0], r15
        sbb     rdx, 0x0
        and     rdx, 0x1ff
        mov     [rsp+0x1a8], rdx
        mov     rax, [rsp+0x48]
        mul     rax
        mov     [rsp+0x1f8], rax
        mov     r9, rdx
        xor     r10, r10
        xor     r11, r11
        mov     rax, [rsp+0x48]
        mul     QWORD PTR [rsp+0x50]
        add     rax, rax
        adc     rdx, rdx
        adc     r11, 0x0
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     [rsp+0x200], r9
        xor     r12, r12
        mov     rax, [rsp+0x50]
        mul     rax
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0x48]
        mul     QWORD PTR [rsp+0x58]
        add     rax, rax
        adc     rdx, rdx
        adc     r12, 0x0
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     [rsp+0x208], r10
        mov     rax, [rsp+0x48]
        mul     QWORD PTR [rsp+0x60]
        xor     r13, r13
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsp+0x50]
        mul     QWORD PTR [rsp+0x58]
        add     rbx, rax
        adc     rcx, rdx
        adc     r13, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r13, r13
        add     r11, rbx
        adc     r12, rcx
        adc     r13, 0x0
        mov     [rsp+0x210], r11
        mov     rax, [rsp+0x48]
        mul     QWORD PTR [rsp+0x68]
        xor     r14, r14
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsp+0x50]
        mul     QWORD PTR [rsp+0x60]
        add     rbx, rax
        adc     rcx, rdx
        adc     r14, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r14, r14
        add     r12, rbx
        adc     r13, rcx
        adc     r14, 0x0
        mov     rax, [rsp+0x58]
        mul     rax
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     [rsp+0x218], r12
        mov     rax, [rsp+0x48]
        mul     QWORD PTR [rsp+0x70]
        xor     r15, r15
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsp+0x50]
        mul     QWORD PTR [rsp+0x68]
        add     rbx, rax
        adc     rcx, rdx
        adc     r15, 0x0
        mov     rax, [rsp+0x58]
        mul     QWORD PTR [rsp+0x60]
        add     rbx, rax
        adc     rcx, rdx
        adc     r15, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r15, r15
        add     r13, rbx
        adc     r14, rcx
        adc     r15, 0x0
        mov     [rsp+0x220], r13
        mov     rax, [rsp+0x48]
        mul     QWORD PTR [rsp+0x78]
        xor     r8, r8
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsp+0x50]
        mul     QWORD PTR [rsp+0x70]
        add     rbx, rax
        adc     rcx, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x58]
        mul     QWORD PTR [rsp+0x68]
        add     rbx, rax
        adc     rcx, rdx
        adc     r8, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r8, r8
        add     r14, rbx
        adc     r15, rcx
        adc     r8, 0x0
        mov     rax, [rsp+0x60]
        mul     rax
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     [rsp+0x228], r14
        mov     rax, [rsp+0x48]
        mul     QWORD PTR [rsp+0x80]
        xor     r9, r9
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsp+0x50]
        mul     QWORD PTR [rsp+0x78]
        add     rbx, rax
        adc     rcx, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x58]
        mul     QWORD PTR [rsp+0x70]
        add     rbx, rax
        adc     rcx, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x60]
        mul     QWORD PTR [rsp+0x68]
        add     rbx, rax
        adc     rcx, rdx
        adc     r9, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r9, r9
        add     r15, rbx
        adc     r8, rcx
        adc     r9, 0x0
        mov     [rsp+0x230], r15
        mov     rax, [rsp+0x48]
        mul     QWORD PTR [rsp+0x88]
        xor     r10, r10
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsp+0x50]
        mul     QWORD PTR [rsp+0x80]
        add     rbx, rax
        adc     rcx, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x58]
        mul     QWORD PTR [rsp+0x78]
        add     rbx, rax
        adc     rcx, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x60]
        mul     QWORD PTR [rsp+0x70]
        add     rbx, rax
        adc     rcx, rdx
        adc     r10, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r10, r10
        add     r8, rbx
        adc     r9, rcx
        adc     r10, 0x0
        mov     rax, [rsp+0x68]
        mul     rax
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     [rsp+0x238], r8
        mov     rax, [rsp+0x50]
        mul     QWORD PTR [rsp+0x88]
        xor     r11, r11
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsp+0x58]
        mul     QWORD PTR [rsp+0x80]
        add     rbx, rax
        adc     rcx, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x60]
        mul     QWORD PTR [rsp+0x78]
        add     rbx, rax
        adc     rcx, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x68]
        mul     QWORD PTR [rsp+0x70]
        add     rbx, rax
        adc     rcx, rdx
        adc     r11, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r11, r11
        add     r9, rbx
        adc     r10, rcx
        adc     r11, 0x0
        mov     rax, [rsp+0x58]
        mul     QWORD PTR [rsp+0x88]
        xor     r12, r12
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsp+0x60]
        mul     QWORD PTR [rsp+0x80]
        add     rbx, rax
        adc     rcx, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0x68]
        mul     QWORD PTR [rsp+0x78]
        add     rbx, rax
        adc     rcx, rdx
        adc     r12, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r12, r12
        add     r10, rbx
        adc     r11, rcx
        adc     r12, 0x0
        mov     rax, [rsp+0x70]
        mul     rax
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0x60]
        mul     QWORD PTR [rsp+0x88]
        xor     r13, r13
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsp+0x68]
        mul     QWORD PTR [rsp+0x80]
        add     rbx, rax
        adc     rcx, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0x70]
        mul     QWORD PTR [rsp+0x78]
        add     rbx, rax
        adc     rcx, rdx
        adc     r13, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r13, r13
        add     r11, rbx
        adc     r12, rcx
        adc     r13, 0x0
        mov     rax, [rsp+0x68]
        mul     QWORD PTR [rsp+0x88]
        xor     r14, r14
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsp+0x70]
        mul     QWORD PTR [rsp+0x80]
        add     rbx, rax
        adc     rcx, rdx
        adc     r14, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r14, r14
        add     r12, rbx
        adc     r13, rcx
        adc     r14, 0x0
        mov     rax, [rsp+0x78]
        mul     rax
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     rax, [rsp+0x70]
        mul     QWORD PTR [rsp+0x88]
        xor     r15, r15
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsp+0x78]
        mul     QWORD PTR [rsp+0x80]
        add     rbx, rax
        adc     rcx, rdx
        adc     r15, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r15, r15
        add     r13, rbx
        adc     r14, rcx
        adc     r15, 0x0
        xor     r8, r8
        mov     rax, [rsp+0x80]
        mul     rax
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x78]
        mul     QWORD PTR [rsp+0x88]
        add     rax, rax
        adc     rdx, rdx
        adc     r8, 0x0
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x80]
        mul     QWORD PTR [rsp+0x88]
        add     rax, rax
        adc     rdx, rdx
        add     r15, rax
        adc     r8, rdx
        mov     rax, [rsp+0x88]
        imul    rax, rax
        add     rax, r8
        mov     r8, [rsp+0x238]
        mov     rdx, r8
        and     rdx, 0x1ff
        shrd    r8, r9, 0x9
        shrd    r9, r10, 0x9
        shrd    r10, r11, 0x9
        shrd    r11, r12, 0x9
        shrd    r12, r13, 0x9
        shrd    r13, r14, 0x9
        shrd    r14, r15, 0x9
        shrd    r15, rax, 0x9
        shr     rax, 0x9
        add     rdx, rax
        stc
        adc     r8, [rsp+0x1f8]
        adc     r9, [rsp+0x200]
        adc     r10, [rsp+0x208]
        adc     r11, [rsp+0x210]
        adc     r12, [rsp+0x218]
        adc     r13, [rsp+0x220]
        adc     r14, [rsp+0x228]
        adc     r15, [rsp+0x230]
        adc     rdx, 0xfffffffffffffe00
        cmc
        sbb     r8, 0x0
        mov     [rsp+0x48], r8
        sbb     r9, 0x0
        mov     [rsp+0x50], r9
        sbb     r10, 0x0
        mov     [rsp+0x58], r10
        sbb     r11, 0x0
        mov     [rsp+0x60], r11
        sbb     r12, 0x0
        mov     [rsp+0x68], r12
        sbb     r13, 0x0
        mov     [rsp+0x70], r13
        sbb     r14, 0x0
        mov     [rsp+0x78], r14
        sbb     r15, 0x0
        mov     [rsp+0x80], r15
        sbb     rdx, 0x0
        and     rdx, 0x1ff
        mov     [rsp+0x88], rdx
        mov     rcx, 0x9
        mov     rax, [rsp+0x168]
        not     rax
        mul     rcx
        mov     r8, rax
        mov     r9, rdx
        mov     rax, [rsp+0x170]
        not     rax
        mul     rcx
        xor     r10d, r10d
        add     r9, rax
        adc     r10, rdx
        mov     rax, [rsp+0x178]
        not     rax
        mul     rcx
        xor     r11d, r11d
        add     r10, rax
        adc     r11, rdx
        mov     rax, [rsp+0x180]
        not     rax
        mul     rcx
        xor     r12d, r12d
        add     r11, rax
        adc     r12, rdx
        mov     rax, [rsp+0x188]
        not     rax
        mul     rcx
        xor     r13d, r13d
        add     r12, rax
        adc     r13, rdx
        mov     rax, [rsp+0x190]
        not     rax
        mul     rcx
        xor     r14d, r14d
        add     r13, rax
        adc     r14, rdx
        mov     rax, [rsp+0x198]
        not     rax
        mul     rcx
        xor     r15d, r15d
        add     r14, rax
        adc     r15, rdx
        mov     rax, [rsp+0x1a0]
        not     rax
        mul     rcx
        xor     ebx, ebx
        add     r15, rax
        adc     rbx, rdx
        mov     rax, [rsp+0x1a8]
        xor     rax, 0x1ff
        imul    rax, rcx
        add     rbx, rax
        xor     eax, eax
        mov     ecx, 0xc
        mov     rax, [rsp+0xd8]
        mul     rcx
        add     r8, rax
        adc     r9, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0xe0]
        mul     rcx
        sub     rdx, rbp
        add     r9, rax
        adc     r10, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0xe8]
        mul     rcx
        sub     rdx, rbp
        add     r10, rax
        adc     r11, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0xf0]
        mul     rcx
        sub     rdx, rbp
        add     r11, rax
        adc     r12, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0xf8]
        mul     rcx
        sub     rdx, rbp
        add     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x100]
        mul     rcx
        sub     rdx, rbp
        add     r13, rax
        adc     r14, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x108]
        mul     rcx
        sub     rdx, rbp
        add     r14, rax
        adc     r15, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x110]
        mul     rcx
        sub     rdx, rbp
        add     r15, rax
        adc     rbx, rdx
        mov     rax, [rsp+0x118]
        imul    rax, rcx
        add     rbx, rax
        mov     rax, r9
        and     rax, r10
        and     rax, r11
        and     rax, r12
        and     rax, r13
        and     rax, r14
        and     rax, r15
        mov     rdx, rbx
        shr     rdx, 0x9
        or      rbx, 0xfffffffffffffe00
        lea     rcx, [rdx+0x1]
        add     rcx, r8
        mov     ecx, 0x0
        adc     rax, rcx
        mov     rax, rbx
        adc     rax, rcx
        adc     r8, rdx
        mov     [rsp+0x168], r8
        adc     r9, rcx
        mov     [rsp+0x170], r9
        adc     r10, rcx
        mov     [rsp+0x178], r10
        adc     r11, rcx
        mov     [rsp+0x180], r11
        adc     r12, rcx
        mov     [rsp+0x188], r12
        adc     r13, rcx
        mov     [rsp+0x190], r13
        adc     r14, rcx
        mov     [rsp+0x198], r14
        adc     r15, rcx
        mov     [rsp+0x1a0], r15
        adc     rbx, rcx
        and     rbx, 0x1ff
        mov     [rsp+0x1a8], rbx
        mov     rax, [rsp+0x48]
        sub     rax, [rsp]
        mov     rdx, [rsp+0x50]
        sbb     rdx, [rsp+0x8]
        mov     r8, [rsp+0x58]
        sbb     r8, [rsp+0x10]
        mov     r9, [rsp+0x60]
        sbb     r9, [rsp+0x18]
        mov     r10, [rsp+0x68]
        sbb     r10, [rsp+0x20]
        mov     r11, [rsp+0x70]
        sbb     r11, [rsp+0x28]
        mov     r12, [rsp+0x78]
        sbb     r12, [rsp+0x30]
        mov     r13, [rsp+0x80]
        sbb     r13, [rsp+0x38]
        mov     r14, [rsp+0x88]
        sbb     r14, [rsp+0x40]
        sbb     rax, 0x0
        mov     [rsp], rax
        sbb     rdx, 0x0
        mov     [rsp+0x8], rdx
        sbb     r8, 0x0
        mov     [rsp+0x10], r8
        sbb     r9, 0x0
        mov     [rsp+0x18], r9
        sbb     r10, 0x0
        mov     [rsp+0x20], r10
        sbb     r11, 0x0
        mov     [rsp+0x28], r11
        sbb     r12, 0x0
        mov     [rsp+0x30], r12
        sbb     r13, 0x0
        mov     [rsp+0x38], r13
        sbb     r14, 0x0
        and     r14, 0x1ff
        mov     [rsp+0x40], r14
        mov     rax, [rsp+0x120]
        mul     rax
        mov     [rsp+0x1f8], rax
        mov     r9, rdx
        xor     r10, r10
        xor     r11, r11
        mov     rax, [rsp+0x120]
        mul     QWORD PTR [rsp+0x128]
        add     rax, rax
        adc     rdx, rdx
        adc     r11, 0x0
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     [rsp+0x200], r9
        xor     r12, r12
        mov     rax, [rsp+0x128]
        mul     rax
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0x120]
        mul     QWORD PTR [rsp+0x130]
        add     rax, rax
        adc     rdx, rdx
        adc     r12, 0x0
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     [rsp+0x208], r10
        mov     rax, [rsp+0x120]
        mul     QWORD PTR [rsp+0x138]
        xor     r13, r13
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsp+0x128]
        mul     QWORD PTR [rsp+0x130]
        add     rbx, rax
        adc     rcx, rdx
        adc     r13, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r13, r13
        add     r11, rbx
        adc     r12, rcx
        adc     r13, 0x0
        mov     [rsp+0x210], r11
        mov     rax, [rsp+0x120]
        mul     QWORD PTR [rsp+0x140]
        xor     r14, r14
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsp+0x128]
        mul     QWORD PTR [rsp+0x138]
        add     rbx, rax
        adc     rcx, rdx
        adc     r14, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r14, r14
        add     r12, rbx
        adc     r13, rcx
        adc     r14, 0x0
        mov     rax, [rsp+0x130]
        mul     rax
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     [rsp+0x218], r12
        mov     rax, [rsp+0x120]
        mul     QWORD PTR [rsp+0x148]
        xor     r15, r15
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsp+0x128]
        mul     QWORD PTR [rsp+0x140]
        add     rbx, rax
        adc     rcx, rdx
        adc     r15, 0x0
        mov     rax, [rsp+0x130]
        mul     QWORD PTR [rsp+0x138]
        add     rbx, rax
        adc     rcx, rdx
        adc     r15, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r15, r15
        add     r13, rbx
        adc     r14, rcx
        adc     r15, 0x0
        mov     [rsp+0x220], r13
        mov     rax, [rsp+0x120]
        mul     QWORD PTR [rsp+0x150]
        xor     r8, r8
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsp+0x128]
        mul     QWORD PTR [rsp+0x148]
        add     rbx, rax
        adc     rcx, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x130]
        mul     QWORD PTR [rsp+0x140]
        add     rbx, rax
        adc     rcx, rdx
        adc     r8, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r8, r8
        add     r14, rbx
        adc     r15, rcx
        adc     r8, 0x0
        mov     rax, [rsp+0x138]
        mul     rax
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     [rsp+0x228], r14
        mov     rax, [rsp+0x120]
        mul     QWORD PTR [rsp+0x158]
        xor     r9, r9
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsp+0x128]
        mul     QWORD PTR [rsp+0x150]
        add     rbx, rax
        adc     rcx, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x130]
        mul     QWORD PTR [rsp+0x148]
        add     rbx, rax
        adc     rcx, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x138]
        mul     QWORD PTR [rsp+0x140]
        add     rbx, rax
        adc     rcx, rdx
        adc     r9, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r9, r9
        add     r15, rbx
        adc     r8, rcx
        adc     r9, 0x0
        mov     [rsp+0x230], r15
        mov     rax, [rsp+0x120]
        mul     QWORD PTR [rsp+0x160]
        xor     r10, r10
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsp+0x128]
        mul     QWORD PTR [rsp+0x158]
        add     rbx, rax
        adc     rcx, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x130]
        mul     QWORD PTR [rsp+0x150]
        add     rbx, rax
        adc     rcx, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x138]
        mul     QWORD PTR [rsp+0x148]
        add     rbx, rax
        adc     rcx, rdx
        adc     r10, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r10, r10
        add     r8, rbx
        adc     r9, rcx
        adc     r10, 0x0
        mov     rax, [rsp+0x140]
        mul     rax
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     [rsp+0x238], r8
        mov     rax, [rsp+0x128]
        mul     QWORD PTR [rsp+0x160]
        xor     r11, r11
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsp+0x130]
        mul     QWORD PTR [rsp+0x158]
        add     rbx, rax
        adc     rcx, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x138]
        mul     QWORD PTR [rsp+0x150]
        add     rbx, rax
        adc     rcx, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x140]
        mul     QWORD PTR [rsp+0x148]
        add     rbx, rax
        adc     rcx, rdx
        adc     r11, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r11, r11
        add     r9, rbx
        adc     r10, rcx
        adc     r11, 0x0
        mov     rax, [rsp+0x130]
        mul     QWORD PTR [rsp+0x160]
        xor     r12, r12
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsp+0x138]
        mul     QWORD PTR [rsp+0x158]
        add     rbx, rax
        adc     rcx, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0x140]
        mul     QWORD PTR [rsp+0x150]
        add     rbx, rax
        adc     rcx, rdx
        adc     r12, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r12, r12
        add     r10, rbx
        adc     r11, rcx
        adc     r12, 0x0
        mov     rax, [rsp+0x148]
        mul     rax
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0x138]
        mul     QWORD PTR [rsp+0x160]
        xor     r13, r13
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsp+0x140]
        mul     QWORD PTR [rsp+0x158]
        add     rbx, rax
        adc     rcx, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0x148]
        mul     QWORD PTR [rsp+0x150]
        add     rbx, rax
        adc     rcx, rdx
        adc     r13, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r13, r13
        add     r11, rbx
        adc     r12, rcx
        adc     r13, 0x0
        mov     rax, [rsp+0x140]
        mul     QWORD PTR [rsp+0x160]
        xor     r14, r14
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsp+0x148]
        mul     QWORD PTR [rsp+0x158]
        add     rbx, rax
        adc     rcx, rdx
        adc     r14, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r14, r14
        add     r12, rbx
        adc     r13, rcx
        adc     r14, 0x0
        mov     rax, [rsp+0x150]
        mul     rax
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     rax, [rsp+0x148]
        mul     QWORD PTR [rsp+0x160]
        xor     r15, r15
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsp+0x150]
        mul     QWORD PTR [rsp+0x158]
        add     rbx, rax
        adc     rcx, rdx
        adc     r15, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r15, r15
        add     r13, rbx
        adc     r14, rcx
        adc     r15, 0x0
        xor     r8, r8
        mov     rax, [rsp+0x158]
        mul     rax
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x150]
        mul     QWORD PTR [rsp+0x160]
        add     rax, rax
        adc     rdx, rdx
        adc     r8, 0x0
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x158]
        mul     QWORD PTR [rsp+0x160]
        add     rax, rax
        adc     rdx, rdx
        add     r15, rax
        adc     r8, rdx
        mov     rax, [rsp+0x160]
        imul    rax, rax
        add     rax, r8
        mov     r8, [rsp+0x238]
        mov     rdx, r8
        and     rdx, 0x1ff
        shrd    r8, r9, 0x9
        shrd    r9, r10, 0x9
        shrd    r10, r11, 0x9
        shrd    r11, r12, 0x9
        shrd    r12, r13, 0x9
        shrd    r13, r14, 0x9
        shrd    r14, r15, 0x9
        shrd    r15, rax, 0x9
        shr     rax, 0x9
        add     rdx, rax
        stc
        adc     r8, [rsp+0x1f8]
        adc     r9, [rsp+0x200]
        adc     r10, [rsp+0x208]
        adc     r11, [rsp+0x210]
        adc     r12, [rsp+0x218]
        adc     r13, [rsp+0x220]
        adc     r14, [rsp+0x228]
        adc     r15, [rsp+0x230]
        adc     rdx, 0xfffffffffffffe00
        cmc
        sbb     r8, 0x0
        mov     [rsp+0x48], r8
        sbb     r9, 0x0
        mov     [rsp+0x50], r9
        sbb     r10, 0x0
        mov     [rsp+0x58], r10
        sbb     r11, 0x0
        mov     [rsp+0x60], r11
        sbb     r12, 0x0
        mov     [rsp+0x68], r12
        sbb     r13, 0x0
        mov     [rsp+0x70], r13
        sbb     r14, 0x0
        mov     [rsp+0x78], r14
        sbb     r15, 0x0
        mov     [rsp+0x80], r15
        sbb     rdx, 0x0
        and     rdx, 0x1ff
        mov     [rsp+0x88], rdx
        mov     rax, [rsp+0x168]
        mul     QWORD PTR [rsp+0x90]
        mov     [rsp+0x1f8], rax
        mov     r9, rdx
        xor     r10, r10
        xor     r11, r11
        mov     rax, [rsp+0x168]
        mul     QWORD PTR [rsp+0x98]
        add     r9, rax
        adc     r10, rdx
        mov     rax, [rsp+0x170]
        mul     QWORD PTR [rsp+0x90]
        add     r9, rax
        adc     r10, rdx
        adc     r11, r11
        mov     [rsp+0x200], r9
        xor     r12, r12
        mov     rax, [rsp+0x168]
        mul     QWORD PTR [rsp+0xa0]
        add     r10, rax
        adc     r11, rdx
        adc     r12, r12
        mov     rax, [rsp+0x170]
        mul     QWORD PTR [rsp+0x98]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0x178]
        mul     QWORD PTR [rsp+0x90]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     [rsp+0x208], r10
        xor     r13, r13
        mov     rax, [rsp+0x168]
        mul     QWORD PTR [rsp+0xa8]
        add     r11, rax
        adc     r12, rdx
        adc     r13, r13
        mov     rax, [rsp+0x170]
        mul     QWORD PTR [rsp+0xa0]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0x178]
        mul     QWORD PTR [rsp+0x98]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0x180]
        mul     QWORD PTR [rsp+0x90]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     [rsp+0x210], r11
        xor     r14, r14
        mov     rax, [rsp+0x168]
        mul     QWORD PTR [rsp+0xb0]
        add     r12, rax
        adc     r13, rdx
        adc     r14, r14
        mov     rax, [rsp+0x170]
        mul     QWORD PTR [rsp+0xa8]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     rax, [rsp+0x178]
        mul     QWORD PTR [rsp+0xa0]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     rax, [rsp+0x180]
        mul     QWORD PTR [rsp+0x98]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     rax, [rsp+0x188]
        mul     QWORD PTR [rsp+0x90]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     [rsp+0x218], r12
        xor     r15, r15
        mov     rax, [rsp+0x168]
        mul     QWORD PTR [rsp+0xb8]
        add     r13, rax
        adc     r14, rdx
        adc     r15, r15
        mov     rax, [rsp+0x170]
        mul     QWORD PTR [rsp+0xb0]
        add     r13, rax
        adc     r14, rdx
        adc     r15, 0x0
        mov     rax, [rsp+0x178]
        mul     QWORD PTR [rsp+0xa8]
        add     r13, rax
        adc     r14, rdx
        adc     r15, 0x0
        mov     rax, [rsp+0x180]
        mul     QWORD PTR [rsp+0xa0]
        add     r13, rax
        adc     r14, rdx
        adc     r15, 0x0
        mov     rax, [rsp+0x188]
        mul     QWORD PTR [rsp+0x98]
        add     r13, rax
        adc     r14, rdx
        adc     r15, 0x0
        mov     rax, [rsp+0x190]
        mul     QWORD PTR [rsp+0x90]
        add     r13, rax
        adc     r14, rdx
        adc     r15, 0x0
        mov     [rsp+0x220], r13
        xor     r8, r8
        mov     rax, [rsp+0x168]
        mul     QWORD PTR [rsp+0xc0]
        add     r14, rax
        adc     r15, rdx
        adc     r8, r8
        mov     rax, [rsp+0x170]
        mul     QWORD PTR [rsp+0xb8]
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x178]
        mul     QWORD PTR [rsp+0xb0]
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x180]
        mul     QWORD PTR [rsp+0xa8]
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x188]
        mul     QWORD PTR [rsp+0xa0]
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x190]
        mul     QWORD PTR [rsp+0x98]
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x198]
        mul     QWORD PTR [rsp+0x90]
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     [rsp+0x228], r14
        xor     r9, r9
        mov     rax, [rsp+0x168]
        mul     QWORD PTR [rsp+0xc8]
        add     r15, rax
        adc     r8, rdx
        adc     r9, r9
        mov     rax, [rsp+0x170]
        mul     QWORD PTR [rsp+0xc0]
        add     r15, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x178]
        mul     QWORD PTR [rsp+0xb8]
        add     r15, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x180]
        mul     QWORD PTR [rsp+0xb0]
        add     r15, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x188]
        mul     QWORD PTR [rsp+0xa8]
        add     r15, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x190]
        mul     QWORD PTR [rsp+0xa0]
        add     r15, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x198]
        mul     QWORD PTR [rsp+0x98]
        add     r15, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsp+0x1a0]
        mul     QWORD PTR [rsp+0x90]
        add     r15, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     [rsp+0x230], r15
        xor     r10, r10
        mov     rax, [rsp+0x168]
        mul     QWORD PTR [rsp+0xd0]
        add     r8, rax
        adc     r9, rdx
        adc     r10, r10
        mov     rax, [rsp+0x170]
        mul     QWORD PTR [rsp+0xc8]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x178]
        mul     QWORD PTR [rsp+0xc0]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x180]
        mul     QWORD PTR [rsp+0xb8]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x188]
        mul     QWORD PTR [rsp+0xb0]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x190]
        mul     QWORD PTR [rsp+0xa8]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x198]
        mul     QWORD PTR [rsp+0xa0]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x1a0]
        mul     QWORD PTR [rsp+0x98]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsp+0x1a8]
        mul     QWORD PTR [rsp+0x90]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     [rsp+0x238], r8
        xor     r11, r11
        mov     rax, [rsp+0x170]
        mul     QWORD PTR [rsp+0xd0]
        add     r9, rax
        adc     r10, rdx
        adc     r11, r11
        mov     rax, [rsp+0x178]
        mul     QWORD PTR [rsp+0xc8]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x180]
        mul     QWORD PTR [rsp+0xc0]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x188]
        mul     QWORD PTR [rsp+0xb8]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x190]
        mul     QWORD PTR [rsp+0xb0]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x198]
        mul     QWORD PTR [rsp+0xa8]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x1a0]
        mul     QWORD PTR [rsp+0xa0]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsp+0x1a8]
        mul     QWORD PTR [rsp+0x98]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        xor     r12, r12
        mov     rax, [rsp+0x178]
        mul     QWORD PTR [rsp+0xd0]
        add     r10, rax
        adc     r11, rdx
        adc     r12, r12
        mov     rax, [rsp+0x180]
        mul     QWORD PTR [rsp+0xc8]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0x188]
        mul     QWORD PTR [rsp+0xc0]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0x190]
        mul     QWORD PTR [rsp+0xb8]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0x198]
        mul     QWORD PTR [rsp+0xb0]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0x1a0]
        mul     QWORD PTR [rsp+0xa8]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0x1a8]
        mul     QWORD PTR [rsp+0xa0]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13, r13
        mov     rax, [rsp+0x180]
        mul     QWORD PTR [rsp+0xd0]
        add     r11, rax
        adc     r12, rdx
        adc     r13, r13
        mov     rax, [rsp+0x188]
        mul     QWORD PTR [rsp+0xc8]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0x190]
        mul     QWORD PTR [rsp+0xc0]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0x198]
        mul     QWORD PTR [rsp+0xb8]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0x1a0]
        mul     QWORD PTR [rsp+0xb0]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0x1a8]
        mul     QWORD PTR [rsp+0xa8]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        xor     r14, r14
        mov     rax, [rsp+0x188]
        mul     QWORD PTR [rsp+0xd0]
        add     r12, rax
        adc     r13, rdx
        adc     r14, r14
        mov     rax, [rsp+0x190]
        mul     QWORD PTR [rsp+0xc8]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     rax, [rsp+0x198]
        mul     QWORD PTR [rsp+0xc0]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     rax, [rsp+0x1a0]
        mul     QWORD PTR [rsp+0xb8]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     rax, [rsp+0x1a8]
        mul     QWORD PTR [rsp+0xb0]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        xor     r15, r15
        mov     rax, [rsp+0x190]
        mul     QWORD PTR [rsp+0xd0]
        add     r13, rax
        adc     r14, rdx
        adc     r15, r15
        mov     rax, [rsp+0x198]
        mul     QWORD PTR [rsp+0xc8]
        add     r13, rax
        adc     r14, rdx
        adc     r15, 0x0
        mov     rax, [rsp+0x1a0]
        mul     QWORD PTR [rsp+0xc0]
        add     r13, rax
        adc     r14, rdx
        adc     r15, 0x0
        mov     rax, [rsp+0x1a8]
        mul     QWORD PTR [rsp+0xb8]
        add     r13, rax
        adc     r14, rdx
        adc     r15, 0x0
        xor     r8, r8
        mov     rax, [rsp+0x198]
        mul     QWORD PTR [rsp+0xd0]
        add     r14, rax
        adc     r15, rdx
        adc     r8, r8
        mov     rax, [rsp+0x1a0]
        mul     QWORD PTR [rsp+0xc8]
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x1a8]
        mul     QWORD PTR [rsp+0xc0]
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsp+0x1a0]
        mul     QWORD PTR [rsp+0xd0]
        add     r15, rax
        adc     r8, rdx
        mov     rax, [rsp+0x1a8]
        mul     QWORD PTR [rsp+0xc8]
        add     r15, rax
        adc     r8, rdx
        mov     rax, [rsp+0x1a8]
        imul    rax, [rsp+0xd0]
        add     rax, r8
        mov     r8, [rsp+0x238]
        mov     rdx, r8
        and     rdx, 0x1ff
        shrd    r8, r9, 0x9
        shrd    r9, r10, 0x9
        shrd    r10, r11, 0x9
        shrd    r11, r12, 0x9
        shrd    r12, r13, 0x9
        shrd    r13, r14, 0x9
        shrd    r14, r15, 0x9
        shrd    r15, rax, 0x9
        shr     rax, 0x9
        add     rdx, rax
        add     r8, [rsp+0x1f8]
        adc     r9, [rsp+0x200]
        adc     r10, [rsp+0x208]
        adc     r11, [rsp+0x210]
        adc     r12, [rsp+0x218]
        adc     r13, [rsp+0x220]
        adc     r14, [rsp+0x228]
        adc     r15, [rsp+0x230]
        adc     rdx, 0x0
        mov     [rsp+0x90], r8
        mov     [rsp+0x98], r9
        mov     [rsp+0xa0], r10
        mov     [rsp+0xa8], r11
        mov     [rsp+0xb0], r12
        mov     [rsp+0xb8], r13
        mov     [rsp+0xc0], r14
        mov     [rsp+0xc8], r15
        mov     [rsp+0xd0], rdx
        mov     rax, [rsp]
        sub     rax, [rsp+0x120]
        mov     rdx, [rsp+0x8]
        sbb     rdx, [rsp+0x128]
        mov     r8, [rsp+0x10]
        sbb     r8, [rsp+0x130]
        mov     r9, [rsp+0x18]
        sbb     r9, [rsp+0x138]
        mov     r10, [rsp+0x20]
        sbb     r10, [rsp+0x140]
        mov     r11, [rsp+0x28]
        sbb     r11, [rsp+0x148]
        mov     r12, [rsp+0x30]
        sbb     r12, [rsp+0x150]
        mov     r13, [rsp+0x38]
        sbb     r13, [rsp+0x158]
        mov     r14, [rsp+0x40]
        sbb     r14, [rsp+0x160]
        sbb     rax, 0x0
        mov     [rdi+0x90], rax
        sbb     rdx, 0x0
        mov     [rdi+0x98], rdx
        sbb     r8, 0x0
        mov     [rdi+0xa0], r8
        sbb     r9, 0x0
        mov     [rdi+0xa8], r9
        sbb     r10, 0x0
        mov     [rdi+0xb0], r10
        sbb     r11, 0x0
        mov     [rdi+0xb8], r11
        sbb     r12, 0x0
        mov     [rdi+0xc0], r12
        sbb     r13, 0x0
        mov     [rdi+0xc8], r13
        sbb     r14, 0x0
        and     r14, 0x1ff
        mov     [rdi+0xd0], r14
        mov     rbx, [rsp+0x88]
        xor     rbx, 0x1ff
        mov     r15, [rsp+0x80]
        not     r15
        shld    rbx, r15, 0x3
        mov     r14, [rsp+0x78]
        not     r14
        shld    r15, r14, 0x3
        mov     r13, [rsp+0x70]
        not     r13
        shld    r14, r13, 0x3
        mov     r12, [rsp+0x68]
        not     r12
        shld    r13, r12, 0x3
        mov     r11, [rsp+0x60]
        not     r11
        shld    r12, r11, 0x3
        mov     r10, [rsp+0x58]
        not     r10
        shld    r11, r10, 0x3
        mov     r9, [rsp+0x50]
        not     r9
        shld    r10, r9, 0x3
        mov     r8, [rsp+0x48]
        not     r8
        shld    r9, r8, 0x3
        shl     r8, 0x3
        mov     ecx, 0x3
        mov     rax, [rsp+0x90]
        mul     rcx
        add     r8, rax
        adc     r9, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0x98]
        mul     rcx
        sub     rdx, rbp
        add     r9, rax
        adc     r10, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0xa0]
        mul     rcx
        sub     rdx, rbp
        add     r10, rax
        adc     r11, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0xa8]
        mul     rcx
        sub     rdx, rbp
        add     r11, rax
        adc     r12, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0xb0]
        mul     rcx
        sub     rdx, rbp
        add     r12, rax
        adc     r13, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0xb8]
        mul     rcx
        sub     rdx, rbp
        add     r13, rax
        adc     r14, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0xc0]
        mul     rcx
        sub     rdx, rbp
        add     r14, rax
        adc     r15, rdx
        sbb     rbp, rbp
        mov     rax, [rsp+0xc8]
        mul     rcx
        sub     rdx, rbp
        add     r15, rax
        adc     rbx, rdx
        mov     rax, [rsp+0xd0]
        imul    rax, rcx
        add     rbx, rax
        mov     rax, r9
        and     rax, r10
        and     rax, r11
        and     rax, r12
        and     rax, r13
        and     rax, r14
        and     rax, r15
        mov     rdx, rbx
        shr     rdx, 0x9
        or      rbx, 0xfffffffffffffe00
        lea     rcx, [rdx+0x1]
        add     rcx, r8
        mov     ecx, 0x0
        adc     rax, rcx
        mov     rax, rbx
        adc     rax, rcx
        adc     r8, rdx
        mov     [rdi+0x48], r8
        adc     r9, rcx
        mov     [rdi+0x50], r9
        adc     r10, rcx
        mov     [rdi+0x58], r10
        adc     r11, rcx
        mov     [rdi+0x60], r11
        adc     r12, rcx
        mov     [rdi+0x68], r12
        adc     r13, rcx
        mov     [rdi+0x70], r13
        adc     r14, rcx
        mov     [rdi+0x78], r14
        adc     r15, rcx
        mov     [rdi+0x80], r15
        adc     rbx, rcx
        and     rbx, 0x1ff
        mov     [rdi+0x88], rbx
        mov     rbx, [rsp+0x118]
        mov     r15, [rsp+0x110]
        shld    rbx, r15, 0x2
        mov     r14, [rsp+0x108]
        shld    r15, r14, 0x2
        mov     r13, [rsp+0x100]
        shld    r14, r13, 0x2
        mov     r12, [rsp+0xf8]
        shld    r13, r12, 0x2
        mov     r11, [rsp+0xf0]
        shld    r12, r11, 0x2
        mov     r10, [rsp+0xe8]
        shld    r11, r10, 0x2
        mov     r9, [rsp+0xe0]
        shld    r10, r9, 0x2
        mov     r8, [rsp+0xd8]
        shld    r9, r8, 0x2
        shl     r8, 0x2
        mov     rcx, [rsp+0x1a8]
        xor     rcx, 0x1ff
        mov     rax, [rsp+0x168]
        not     rax
        add     r8, rax
        mov     rax, [rsp+0x170]
        not     rax
        adc     r9, rax
        mov     rax, [rsp+0x178]
        not     rax
        adc     r10, rax
        mov     rax, [rsp+0x180]
        not     rax
        adc     r11, rax
        mov     rax, [rsp+0x188]
        not     rax
        adc     r12, rax
        mov     rax, [rsp+0x190]
        not     rax
        adc     r13, rax
        mov     rax, [rsp+0x198]
        not     rax
        adc     r14, rax
        mov     rax, [rsp+0x1a0]
        not     rax
        adc     r15, rax
        adc     rbx, rcx
        mov     rax, r9
        and     rax, r10
        and     rax, r11
        and     rax, r12
        and     rax, r13
        and     rax, r14
        and     rax, r15
        mov     rdx, rbx
        shr     rdx, 0x9
        or      rbx, 0xfffffffffffffe00
        lea     rcx, [rdx+0x1]
        add     rcx, r8
        mov     ecx, 0x0
        adc     rax, rcx
        mov     rax, rbx
        adc     rax, rcx
        adc     r8, rdx
        mov     [rdi], r8
        adc     r9, rcx
        mov     [rdi+0x8], r9
        adc     r10, rcx
        mov     [rdi+0x10], r10
        adc     r11, rcx
        mov     [rdi+0x18], r11
        adc     r12, rcx
        mov     [rdi+0x20], r12
        adc     r13, rcx
        mov     [rdi+0x28], r13
        adc     r14, rcx
        mov     [rdi+0x30], r14
        adc     r15, rcx
        mov     [rdi+0x38], r15
        adc     rbx, rcx
        and     rbx, 0x1ff
        mov     [rdi+0x40], rbx
        CFI_INC_RSP(576)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jdouble)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jmixadd)

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jmixadd:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(504)
        mov     rcx, rdx
        mov     [rsp+0x1b0], rdi
        mov     [rsp+0x1b8], rsi
        mov     [rsp+0x1c0], rcx
        lea     rdi, [rsp]
        lea     rsi, [rsi+0x90]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p521)
        mov     rdi, [rsp+0x1b0]
        mov     rsi, [rsp+0x1b8]
        mov     rcx, [rsp+0x1c0]
        lea     rdx, [rcx+0x48]
        lea     rdi, [rsp+0x48]
        lea     rsi, [rsi+0x90]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        mov     rdi, [rsp+0x1b0]
        mov     rsi, [rsp+0x1b8]
        mov     rcx, [rsp+0x1c0]
        lea     rdx, [rcx]
        lea     rdi, [rsp+0x90]
        lea     rsi, [rsp]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        mov     rdi, [rsp+0x1b0]
        mov     rsi, [rsp+0x1b8]
        mov     rcx, [rsp+0x1c0]
        lea     rdx, [rsp+0x48]
        lea     rdi, [rsp+0x48]
        lea     rsi, [rsp]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        mov     rdi, [rsp+0x1b0]
        mov     rsi, [rsp+0x1b8]
        mov     rcx, [rsp+0x1c0]
        mov     rax, [rsp+0x90]
        sub     rax, [rsi]
        mov     rdx, [rsp+0x98]
        sbb     rdx, [rsi+0x8]
        mov     r8, [rsp+0xa0]
        sbb     r8, [rsi+0x10]
        mov     r9, [rsp+0xa8]
        sbb     r9, [rsi+0x18]
        mov     r10, [rsp+0xb0]
        sbb     r10, [rsi+0x20]
        mov     r11, [rsp+0xb8]
        sbb     r11, [rsi+0x28]
        mov     r12, [rsp+0xc0]
        sbb     r12, [rsi+0x30]
        mov     r13, [rsp+0xc8]
        sbb     r13, [rsi+0x38]
        mov     r14, [rsp+0xd0]
        sbb     r14, [rsi+0x40]
        sbb     rax, 0x0
        mov     [rsp+0x168], rax
        sbb     rdx, 0x0
        mov     [rsp+0x170], rdx
        sbb     r8, 0x0
        mov     [rsp+0x178], r8
        sbb     r9, 0x0
        mov     [rsp+0x180], r9
        sbb     r10, 0x0
        mov     [rsp+0x188], r10
        sbb     r11, 0x0
        mov     [rsp+0x190], r11
        sbb     r12, 0x0
        mov     [rsp+0x198], r12
        sbb     r13, 0x0
        mov     [rsp+0x1a0], r13
        sbb     r14, 0x0
        and     r14, 0x1ff
        mov     [rsp+0x1a8], r14
        mov     rax, [rsp+0x48]
        sub     rax, [rsi+0x48]
        mov     rdx, [rsp+0x50]
        sbb     rdx, [rsi+0x50]
        mov     r8, [rsp+0x58]
        sbb     r8, [rsi+0x58]
        mov     r9, [rsp+0x60]
        sbb     r9, [rsi+0x60]
        mov     r10, [rsp+0x68]
        sbb     r10, [rsi+0x68]
        mov     r11, [rsp+0x70]
        sbb     r11, [rsi+0x70]
        mov     r12, [rsp+0x78]
        sbb     r12, [rsi+0x78]
        mov     r13, [rsp+0x80]
        sbb     r13, [rsi+0x80]
        mov     r14, [rsp+0x88]
        sbb     r14, [rsi+0x88]
        sbb     rax, 0x0
        mov     [rsp+0x48], rax
        sbb     rdx, 0x0
        mov     [rsp+0x50], rdx
        sbb     r8, 0x0
        mov     [rsp+0x58], r8
        sbb     r9, 0x0
        mov     [rsp+0x60], r9
        sbb     r10, 0x0
        mov     [rsp+0x68], r10
        sbb     r11, 0x0
        mov     [rsp+0x70], r11
        sbb     r12, 0x0
        mov     [rsp+0x78], r12
        sbb     r13, 0x0
        mov     [rsp+0x80], r13
        sbb     r14, 0x0
        and     r14, 0x1ff
        mov     [rsp+0x88], r14
        lea     rdi, [rsp+0xd8]
        lea     rsi, [rsp+0x168]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p521)
        mov     rdi, [rsp+0x1b0]
        mov     rsi, [rsp+0x1b8]
        mov     rcx, [rsp+0x1c0]
        lea     rdi, [rsp]
        lea     rsi, [rsp+0x48]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p521)
        mov     rdi, [rsp+0x1b0]
        mov     rsi, [rsp+0x1b8]
        mov     rcx, [rsp+0x1c0]
        lea     rdx, [rsi]
        lea     rdi, [rsp+0x120]
        lea     rsi, [rsp+0xd8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        mov     rdi, [rsp+0x1b0]
        mov     rsi, [rsp+0x1b8]
        mov     rcx, [rsp+0x1c0]
        lea     rdx, [rsp+0x90]
        lea     rdi, [rsp+0x90]
        lea     rsi, [rsp+0xd8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        mov     rdi, [rsp+0x1b0]
        mov     rsi, [rsp+0x1b8]
        mov     rcx, [rsp+0x1c0]
        mov     rax, [rsp]
        sub     rax, [rsp+0x120]
        mov     rdx, [rsp+0x8]
        sbb     rdx, [rsp+0x128]
        mov     r8, [rsp+0x10]
        sbb     r8, [rsp+0x130]
        mov     r9, [rsp+0x18]
        sbb     r9, [rsp+0x138]
        mov     r10, [rsp+0x20]
        sbb     r10, [rsp+0x140]
        mov     r11, [rsp+0x28]
        sbb     r11, [rsp+0x148]
        mov     r12, [rsp+0x30]
        sbb     r12, [rsp+0x150]
        mov     r13, [rsp+0x38]
        sbb     r13, [rsp+0x158]
        mov     r14, [rsp+0x40]
        sbb     r14, [rsp+0x160]
        sbb     rax, 0x0
        mov     [rsp], rax
        sbb     rdx, 0x0
        mov     [rsp+0x8], rdx
        sbb     r8, 0x0
        mov     [rsp+0x10], r8
        sbb     r9, 0x0
        mov     [rsp+0x18], r9
        sbb     r10, 0x0
        mov     [rsp+0x20], r10
        sbb     r11, 0x0
        mov     [rsp+0x28], r11
        sbb     r12, 0x0
        mov     [rsp+0x30], r12
        sbb     r13, 0x0
        mov     [rsp+0x38], r13
        sbb     r14, 0x0
        and     r14, 0x1ff
        mov     [rsp+0x40], r14
        mov     rax, [rsp+0x90]
        sub     rax, [rsp+0x120]
        mov     rdx, [rsp+0x98]
        sbb     rdx, [rsp+0x128]
        mov     r8, [rsp+0xa0]
        sbb     r8, [rsp+0x130]
        mov     r9, [rsp+0xa8]
        sbb     r9, [rsp+0x138]
        mov     r10, [rsp+0xb0]
        sbb     r10, [rsp+0x140]
        mov     r11, [rsp+0xb8]
        sbb     r11, [rsp+0x148]
        mov     r12, [rsp+0xc0]
        sbb     r12, [rsp+0x150]
        mov     r13, [rsp+0xc8]
        sbb     r13, [rsp+0x158]
        mov     r14, [rsp+0xd0]
        sbb     r14, [rsp+0x160]
        sbb     rax, 0x0
        mov     [rsp+0xd8], rax
        sbb     rdx, 0x0
        mov     [rsp+0xe0], rdx
        sbb     r8, 0x0
        mov     [rsp+0xe8], r8
        sbb     r9, 0x0
        mov     [rsp+0xf0], r9
        sbb     r10, 0x0
        mov     [rsp+0xf8], r10
        sbb     r11, 0x0
        mov     [rsp+0x100], r11
        sbb     r12, 0x0
        mov     [rsp+0x108], r12
        sbb     r13, 0x0
        mov     [rsp+0x110], r13
        sbb     r14, 0x0
        and     r14, 0x1ff
        mov     [rsp+0x118], r14
        lea     rdx, [rsi+0x90]
        lea     rdi, [rsp+0x168]
        lea     rsi, [rsp+0x168]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        mov     rdi, [rsp+0x1b0]
        mov     rsi, [rsp+0x1b8]
        mov     rcx, [rsp+0x1c0]
        mov     rax, [rsp]
        sub     rax, [rsp+0x90]
        mov     rdx, [rsp+0x8]
        sbb     rdx, [rsp+0x98]
        mov     r8, [rsp+0x10]
        sbb     r8, [rsp+0xa0]
        mov     r9, [rsp+0x18]
        sbb     r9, [rsp+0xa8]
        mov     r10, [rsp+0x20]
        sbb     r10, [rsp+0xb0]
        mov     r11, [rsp+0x28]
        sbb     r11, [rsp+0xb8]
        mov     r12, [rsp+0x30]
        sbb     r12, [rsp+0xc0]
        mov     r13, [rsp+0x38]
        sbb     r13, [rsp+0xc8]
        mov     r14, [rsp+0x40]
        sbb     r14, [rsp+0xd0]
        sbb     rax, 0x0
        mov     [rsp], rax
        sbb     rdx, 0x0
        mov     [rsp+0x8], rdx
        sbb     r8, 0x0
        mov     [rsp+0x10], r8
        sbb     r9, 0x0
        mov     [rsp+0x18], r9
        sbb     r10, 0x0
        mov     [rsp+0x20], r10
        sbb     r11, 0x0
        mov     [rsp+0x28], r11
        sbb     r12, 0x0
        mov     [rsp+0x30], r12
        sbb     r13, 0x0
        mov     [rsp+0x38], r13
        sbb     r14, 0x0
        and     r14, 0x1ff
        mov     [rsp+0x40], r14
        mov     rax, [rsp+0x120]
        sub     rax, [rsp]
        mov     rdx, [rsp+0x128]
        sbb     rdx, [rsp+0x8]
        mov     r8, [rsp+0x130]
        sbb     r8, [rsp+0x10]
        mov     r9, [rsp+0x138]
        sbb     r9, [rsp+0x18]
        mov     r10, [rsp+0x140]
        sbb     r10, [rsp+0x20]
        mov     r11, [rsp+0x148]
        sbb     r11, [rsp+0x28]
        mov     r12, [rsp+0x150]
        sbb     r12, [rsp+0x30]
        mov     r13, [rsp+0x158]
        sbb     r13, [rsp+0x38]
        mov     r14, [rsp+0x160]
        sbb     r14, [rsp+0x40]
        sbb     rax, 0x0
        mov     [rsp+0x120], rax
        sbb     rdx, 0x0
        mov     [rsp+0x128], rdx
        sbb     r8, 0x0
        mov     [rsp+0x130], r8
        sbb     r9, 0x0
        mov     [rsp+0x138], r9
        sbb     r10, 0x0
        mov     [rsp+0x140], r10
        sbb     r11, 0x0
        mov     [rsp+0x148], r11
        sbb     r12, 0x0
        mov     [rsp+0x150], r12
        sbb     r13, 0x0
        mov     [rsp+0x158], r13
        sbb     r14, 0x0
        and     r14, 0x1ff
        mov     [rsp+0x160], r14
        lea     rdx, [rsi+0x48]
        lea     rdi, [rsp+0xd8]
        lea     rsi, [rsp+0xd8]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        mov     rdi, [rsp+0x1b0]
        mov     rsi, [rsp+0x1b8]
        mov     rcx, [rsp+0x1c0]
        lea     rdx, [rsp+0x120]
        lea     rdi, [rsp+0x120]
        lea     rsi, [rsp+0x48]
        CFI_CALL(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)
        mov     rdi, [rsp+0x1b0]
        mov     rsi, [rsp+0x1b8]
        mov     rcx, [rsp+0x1c0]
        mov     rax, [rsp+0x120]
        sub     rax, [rsp+0xd8]
        mov     rdx, [rsp+0x128]
        sbb     rdx, [rsp+0xe0]
        mov     r8, [rsp+0x130]
        sbb     r8, [rsp+0xe8]
        mov     r9, [rsp+0x138]
        sbb     r9, [rsp+0xf0]
        mov     r10, [rsp+0x140]
        sbb     r10, [rsp+0xf8]
        mov     r11, [rsp+0x148]
        sbb     r11, [rsp+0x100]
        mov     r12, [rsp+0x150]
        sbb     r12, [rsp+0x108]
        mov     r13, [rsp+0x158]
        sbb     r13, [rsp+0x110]
        mov     r14, [rsp+0x160]
        sbb     r14, [rsp+0x118]
        sbb     rax, 0x0
        mov     [rsp+0x120], rax
        sbb     rdx, 0x0
        mov     [rsp+0x128], rdx
        sbb     r8, 0x0
        mov     [rsp+0x130], r8
        sbb     r9, 0x0
        mov     [rsp+0x138], r9
        sbb     r10, 0x0
        mov     [rsp+0x140], r10
        sbb     r11, 0x0
        mov     [rsp+0x148], r11
        sbb     r12, 0x0
        mov     [rsp+0x150], r12
        sbb     r13, 0x0
        mov     [rsp+0x158], r13
        sbb     r14, 0x0
        and     r14, 0x1ff
        mov     [rsp+0x160], r14
        mov     rax, [rsi+0x90]
        mov     rbx, [rsi+0x98]
        mov     rdx, [rsi+0xa0]
        mov     rbp, [rsi+0xa8]
        or      rax, [rsi+0xb0]
        or      rbx, [rsi+0xb8]
        or      rdx, [rsi+0xc0]
        or      rbp, [rsi+0xc8]
        or      rax, rbx
        or      rdx, rbp
        or      rax, [rsi+0xd0]
        or      rax, rdx
        mov     rax, [rsp]
        mov     rbx, [rcx]
        cmovz   rax, rbx
        mov     [rsp], rax
        mov     rax, [rsp+0x8]
        mov     rbx, [rcx+0x8]
        cmovz   rax, rbx
        mov     [rsp+0x8], rax
        mov     rax, [rsp+0x10]
        mov     rbx, [rcx+0x10]
        cmovz   rax, rbx
        mov     [rsp+0x10], rax
        mov     rax, [rsp+0x18]
        mov     rbx, [rcx+0x18]
        cmovz   rax, rbx
        mov     [rsp+0x18], rax
        mov     rax, [rsp+0x20]
        mov     rbx, [rcx+0x20]
        cmovz   rax, rbx
        mov     [rsp+0x20], rax
        mov     rax, [rsp+0x28]
        mov     rbx, [rcx+0x28]
        cmovz   rax, rbx
        mov     [rsp+0x28], rax
        mov     rax, [rsp+0x30]
        mov     rbx, [rcx+0x30]
        cmovz   rax, rbx
        mov     [rsp+0x30], rax
        mov     rax, [rsp+0x38]
        mov     rbx, [rcx+0x38]
        cmovz   rax, rbx
        mov     [rsp+0x38], rax
        mov     rax, [rsp+0x40]
        mov     rbx, [rcx+0x40]
        cmovz   rax, rbx
        mov     [rsp+0x40], rax
        mov     rax, [rsp+0x120]
        mov     rbx, [rcx+0x48]
        cmovz   rax, rbx
        mov     [rsp+0x120], rax
        mov     rax, [rsp+0x128]
        mov     rbx, [rcx+0x50]
        cmovz   rax, rbx
        mov     [rsp+0x128], rax
        mov     rax, [rsp+0x130]
        mov     rbx, [rcx+0x58]
        cmovz   rax, rbx
        mov     [rsp+0x130], rax
        mov     rax, [rsp+0x138]
        mov     rbx, [rcx+0x60]
        cmovz   rax, rbx
        mov     [rsp+0x138], rax
        mov     rax, [rsp+0x140]
        mov     rbx, [rcx+0x68]
        cmovz   rax, rbx
        mov     [rsp+0x140], rax
        mov     rax, [rsp+0x148]
        mov     rbx, [rcx+0x70]
        cmovz   rax, rbx
        mov     [rsp+0x148], rax
        mov     rax, [rsp+0x150]
        mov     rbx, [rcx+0x78]
        cmovz   rax, rbx
        mov     [rsp+0x150], rax
        mov     rax, [rsp+0x158]
        mov     rbx, [rcx+0x80]
        cmovz   rax, rbx
        mov     [rsp+0x158], rax
        mov     rax, [rsp+0x160]
        mov     rbx, [rcx+0x88]
        cmovz   rax, rbx
        mov     [rsp+0x160], rax
        mov     rax, [rsp]
        mov     [rdi], rax
        mov     rax, [rsp+0x8]
        mov     [rdi+0x8], rax
        mov     rax, [rsp+0x10]
        mov     [rdi+0x10], rax
        mov     rax, [rsp+0x18]
        mov     [rdi+0x18], rax
        mov     rax, [rsp+0x20]
        mov     [rdi+0x20], rax
        mov     rax, [rsp+0x28]
        mov     [rdi+0x28], rax
        mov     rax, [rsp+0x30]
        mov     [rdi+0x30], rax
        mov     rax, [rsp+0x38]
        mov     [rdi+0x38], rax
        mov     rax, [rsp+0x40]
        mov     [rdi+0x40], rax
        mov     rax, [rsp+0x120]
        mov     [rdi+0x48], rax
        mov     rax, [rsp+0x128]
        mov     [rdi+0x50], rax
        mov     rax, [rsp+0x130]
        mov     [rdi+0x58], rax
        mov     rax, [rsp+0x138]
        mov     [rdi+0x60], rax
        mov     rax, [rsp+0x140]
        mov     [rdi+0x68], rax
        mov     rax, [rsp+0x148]
        mov     [rdi+0x70], rax
        mov     rax, [rsp+0x150]
        mov     [rdi+0x78], rax
        mov     rax, [rsp+0x158]
        mov     [rdi+0x80], rax
        mov     rax, [rsp+0x160]
        mov     [rdi+0x88], rax
        mov     rax, [rsp+0x168]
        mov     ebx, 1
        cmovz   rax, rbx
        mov     [rdi+0x90], rax
        mov     rax, [rsp+0x170]
        mov     ebx, 0
        cmovz   rax, rbx
        mov     [rdi+0x98], rax
        mov     rax, [rsp+0x178]
        cmovz   rax, rbx
        mov     [rdi+0xa0], rax
        mov     rax, [rsp+0x180]
        cmovz   rax, rbx
        mov     [rdi+0xa8], rax
        mov     rax, [rsp+0x188]
        cmovz   rax, rbx
        mov     [rdi+0xb0], rax
        mov     rax, [rsp+0x190]
        cmovz   rax, rbx
        mov     [rdi+0xb8], rax
        mov     rax, [rsp+0x198]
        cmovz   rax, rbx
        mov     [rdi+0xc0], rax
        mov     rax, [rsp+0x1a0]
        cmovz   rax, rbx
        mov     [rdi+0xc8], rax
        mov     rax, [rsp+0x1a8]
        cmovz   rax, rbx
        mov     [rdi+0xd0], rax
        CFI_INC_RSP(504)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_p521_jmixadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_inv_p521)

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_inv_p521:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(360)
        mov     [rsp+0x160], rdi
        xor     eax, eax
        not     rax
        mov     [rsp], rax
        mov     [rsp+0x8], rax
        mov     [rsp+0x10], rax
        mov     [rsp+0x18], rax
        mov     [rsp+0x20], rax
        mov     [rsp+0x28], rax
        mov     [rsp+0x30], rax
        mov     [rsp+0x38], rax
        mov     eax, 0x1ff
        mov     [rsp+0x40], rax
        mov     r8, [rsi+0x40]
        mov     ebx, 0x1ff
        and     rbx, r8
        shr     r8, 0x9
        stc
        adc     r8, [rsi]
        mov     r9, [rsi+0x8]
        adc     r9, 0x0
        mov     r10, [rsi+0x10]
        adc     r10, 0x0
        mov     r11, [rsi+0x18]
        adc     r11, 0x0
        mov     r12, [rsi+0x20]
        adc     r12, 0x0
        mov     r13, [rsi+0x28]
        adc     r13, 0x0
        mov     r14, [rsi+0x30]
        adc     r14, 0x0
        mov     r15, [rsi+0x38]
        adc     r15, 0x0
        adc     rbx, 0x0
        cmp     rbx, 0x200
        sbb     r8, 0x0
        mov     [rsp+0x48], r8
        sbb     r9, 0x0
        mov     [rsp+0x50], r9
        sbb     r10, 0x0
        mov     [rsp+0x58], r10
        sbb     r11, 0x0
        mov     [rsp+0x60], r11
        sbb     r12, 0x0
        mov     [rsp+0x68], r12
        sbb     r13, 0x0
        mov     [rsp+0x70], r13
        sbb     r14, 0x0
        mov     [rsp+0x78], r14
        sbb     r15, 0x0
        mov     [rsp+0x80], r15
        sbb     rbx, 0x0
        and     rbx, 0x1ff
        mov     [rsp+0x88], rbx
        xor     eax, eax
        mov     [rsp+0x90], rax
        mov     [rsp+0x98], rax
        mov     [rsp+0xa0], rax
        mov     [rsp+0xa8], rax
        mov     [rsp+0xb0], rax
        mov     [rsp+0xb8], rax
        mov     [rsp+0xc0], rax
        mov     [rsp+0xc8], rax
        mov     [rsp+0xd0], rax
        mov     ebx, 0x10
        mov     [rsp+0xd8], rax
        mov     [rsp+0xe0], rax
        mov     [rsp+0xe8], rax
        mov     [rsp+0xf0], rax
        mov     [rsp+0xf8], rax
        mov     [rsp+0x100], rbx
        mov     [rsp+0x108], rax
        mov     [rsp+0x110], rax
        mov     [rsp+0x118], rax
        mov     QWORD PTR [rsp+0x130], 0x15
        mov     QWORD PTR [rsp+0x138], 0x1
        jmp     Lp521_jscalarmuldouble_VARIABLE_TIME_alt_inv_midloop
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_inv_loop:
        mov     r9, r8
        sar     r9, 0x3f
        xor     r8, r9
        sub     r8, r9
        mov     r11, r10
        sar     r11, 0x3f
        xor     r10, r11
        sub     r10, r11
        mov     r13, r12
        sar     r13, 0x3f
        xor     r12, r13
        sub     r12, r13
        mov     r15, r14
        sar     r15, 0x3f
        xor     r14, r15
        sub     r14, r15
        mov     rax, r8
        and     rax, r9
        mov     rdi, r10
        and     rdi, r11
        add     rdi, rax
        mov     [rsp+0x120], rdi
        mov     rax, r12
        and     rax, r13
        mov     rsi, r14
        and     rsi, r15
        add     rsi, rax
        mov     [rsp+0x128], rsi
        xor     ebx, ebx
        mov     rax, [rsp]
        xor     rax, r9
        mul     r8
        add     rdi, rax
        adc     rbx, rdx
        mov     rax, [rsp+0x48]
        xor     rax, r11
        mul     r10
        add     rdi, rax
        adc     rbx, rdx
        xor     ebp, ebp
        mov     rax, [rsp]
        xor     rax, r13
        mul     r12
        add     rsi, rax
        adc     rbp, rdx
        mov     rax, [rsp+0x48]
        xor     rax, r15
        mul     r14
        add     rsi, rax
        adc     rbp, rdx
        xor     ecx, ecx
        mov     rax, [rsp+0x8]
        xor     rax, r9
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0x50]
        xor     rax, r11
        mul     r10
        add     rbx, rax
        adc     rcx, rdx
        shrd    rdi, rbx, 0x3b
        mov     [rsp], rdi
        xor     edi, edi
        mov     rax, [rsp+0x8]
        xor     rax, r13
        mul     r12
        add     rbp, rax
        adc     rdi, rdx
        mov     rax, [rsp+0x50]
        xor     rax, r15
        mul     r14
        add     rbp, rax
        adc     rdi, rdx
        shrd    rsi, rbp, 0x3b
        mov     [rsp+0x48], rsi
        xor     esi, esi
        mov     rax, [rsp+0x10]
        xor     rax, r9
        mul     r8
        add     rcx, rax
        adc     rsi, rdx
        mov     rax, [rsp+0x58]
        xor     rax, r11
        mul     r10
        add     rcx, rax
        adc     rsi, rdx
        shrd    rbx, rcx, 0x3b
        mov     [rsp+0x8], rbx
        xor     ebx, ebx
        mov     rax, [rsp+0x10]
        xor     rax, r13
        mul     r12
        add     rdi, rax
        adc     rbx, rdx
        mov     rax, [rsp+0x58]
        xor     rax, r15
        mul     r14
        add     rdi, rax
        adc     rbx, rdx
        shrd    rbp, rdi, 0x3b
        mov     [rsp+0x50], rbp
        xor     ebp, ebp
        mov     rax, [rsp+0x18]
        xor     rax, r9
        mul     r8
        add     rsi, rax
        adc     rbp, rdx
        mov     rax, [rsp+0x60]
        xor     rax, r11
        mul     r10
        add     rsi, rax
        adc     rbp, rdx
        shrd    rcx, rsi, 0x3b
        mov     [rsp+0x10], rcx
        xor     ecx, ecx
        mov     rax, [rsp+0x18]
        xor     rax, r13
        mul     r12
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0x60]
        xor     rax, r15
        mul     r14
        add     rbx, rax
        adc     rcx, rdx
        shrd    rdi, rbx, 0x3b
        mov     [rsp+0x58], rdi
        xor     edi, edi
        mov     rax, [rsp+0x20]
        xor     rax, r9
        mul     r8
        add     rbp, rax
        adc     rdi, rdx
        mov     rax, [rsp+0x68]
        xor     rax, r11
        mul     r10
        add     rbp, rax
        adc     rdi, rdx
        shrd    rsi, rbp, 0x3b
        mov     [rsp+0x18], rsi
        xor     esi, esi
        mov     rax, [rsp+0x20]
        xor     rax, r13
        mul     r12
        add     rcx, rax
        adc     rsi, rdx
        mov     rax, [rsp+0x68]
        xor     rax, r15
        mul     r14
        add     rcx, rax
        adc     rsi, rdx
        shrd    rbx, rcx, 0x3b
        mov     [rsp+0x60], rbx
        xor     ebx, ebx
        mov     rax, [rsp+0x28]
        xor     rax, r9
        mul     r8
        add     rdi, rax
        adc     rbx, rdx
        mov     rax, [rsp+0x70]
        xor     rax, r11
        mul     r10
        add     rdi, rax
        adc     rbx, rdx
        shrd    rbp, rdi, 0x3b
        mov     [rsp+0x20], rbp
        xor     ebp, ebp
        mov     rax, [rsp+0x28]
        xor     rax, r13
        mul     r12
        add     rsi, rax
        adc     rbp, rdx
        mov     rax, [rsp+0x70]
        xor     rax, r15
        mul     r14
        add     rsi, rax
        adc     rbp, rdx
        shrd    rcx, rsi, 0x3b
        mov     [rsp+0x68], rcx
        xor     ecx, ecx
        mov     rax, [rsp+0x30]
        xor     rax, r9
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0x78]
        xor     rax, r11
        mul     r10
        add     rbx, rax
        adc     rcx, rdx
        shrd    rdi, rbx, 0x3b
        mov     [rsp+0x28], rdi
        xor     edi, edi
        mov     rax, [rsp+0x30]
        xor     rax, r13
        mul     r12
        add     rbp, rax
        adc     rdi, rdx
        mov     rax, [rsp+0x78]
        xor     rax, r15
        mul     r14
        add     rbp, rax
        adc     rdi, rdx
        shrd    rsi, rbp, 0x3b
        mov     [rsp+0x70], rsi
        xor     esi, esi
        mov     rax, [rsp+0x38]
        xor     rax, r9
        mul     r8
        add     rcx, rax
        adc     rsi, rdx
        mov     rax, [rsp+0x80]
        xor     rax, r11
        mul     r10
        add     rcx, rax
        adc     rsi, rdx
        shrd    rbx, rcx, 0x3b
        mov     [rsp+0x30], rbx
        xor     ebx, ebx
        mov     rax, [rsp+0x38]
        xor     rax, r13
        mul     r12
        add     rdi, rax
        adc     rbx, rdx
        mov     rax, [rsp+0x80]
        xor     rax, r15
        mul     r14
        add     rdi, rax
        adc     rbx, rdx
        shrd    rbp, rdi, 0x3b
        mov     [rsp+0x78], rbp
        mov     rax, [rsp+0x40]
        xor     rax, r9
        mov     rbp, rax
        sar     rbp, 0x3f
        and     rbp, r8
        neg     rbp
        mul     r8
        add     rsi, rax
        adc     rbp, rdx
        mov     rax, [rsp+0x88]
        xor     rax, r11
        mov     rdx, rax
        sar     rdx, 0x3f
        and     rdx, r10
        sub     rbp, rdx
        mul     r10
        add     rsi, rax
        adc     rbp, rdx
        shrd    rcx, rsi, 0x3b
        mov     [rsp+0x38], rcx
        shrd    rsi, rbp, 0x3b
        mov     rax, [rsp+0x40]
        mov     [rsp+0x40], rsi
        xor     rax, r13
        mov     rsi, rax
        sar     rsi, 0x3f
        and     rsi, r12
        neg     rsi
        mul     r12
        add     rbx, rax
        adc     rsi, rdx
        mov     rax, [rsp+0x88]
        xor     rax, r15
        mov     rdx, rax
        sar     rdx, 0x3f
        and     rdx, r14
        sub     rsi, rdx
        mul     r14
        add     rbx, rax
        adc     rsi, rdx
        shrd    rdi, rbx, 0x3b
        mov     [rsp+0x80], rdi
        shrd    rbx, rsi, 0x3b
        mov     [rsp+0x88], rbx
        mov     rbx, [rsp+0x120]
        mov     rbp, [rsp+0x128]
        xor     ecx, ecx
        mov     rax, [rsp+0x90]
        xor     rax, r9
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0xd8]
        xor     rax, r11
        mul     r10
        add     rbx, rax
        adc     rcx, rdx
        xor     esi, esi
        mov     rax, [rsp+0x90]
        xor     rax, r13
        mul     r12
        mov     [rsp+0x90], rbx
        add     rbp, rax
        adc     rsi, rdx
        mov     rax, [rsp+0xd8]
        xor     rax, r15
        mul     r14
        add     rbp, rax
        adc     rsi, rdx
        mov     [rsp+0xd8], rbp
        xor     ebx, ebx
        mov     rax, [rsp+0x98]
        xor     rax, r9
        mul     r8
        add     rcx, rax
        adc     rbx, rdx
        mov     rax, [rsp+0xe0]
        xor     rax, r11
        mul     r10
        add     rcx, rax
        adc     rbx, rdx
        xor     ebp, ebp
        mov     rax, [rsp+0x98]
        xor     rax, r13
        mul     r12
        mov     [rsp+0x98], rcx
        add     rsi, rax
        adc     rbp, rdx
        mov     rax, [rsp+0xe0]
        xor     rax, r15
        mul     r14
        add     rsi, rax
        adc     rbp, rdx
        mov     [rsp+0xe0], rsi
        xor     ecx, ecx
        mov     rax, [rsp+0xa0]
        xor     rax, r9
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0xe8]
        xor     rax, r11
        mul     r10
        add     rbx, rax
        adc     rcx, rdx
        xor     esi, esi
        mov     rax, [rsp+0xa0]
        xor     rax, r13
        mul     r12
        mov     [rsp+0xa0], rbx
        add     rbp, rax
        adc     rsi, rdx
        mov     rax, [rsp+0xe8]
        xor     rax, r15
        mul     r14
        add     rbp, rax
        adc     rsi, rdx
        mov     [rsp+0xe8], rbp
        xor     ebx, ebx
        mov     rax, [rsp+0xa8]
        xor     rax, r9
        mul     r8
        add     rcx, rax
        adc     rbx, rdx
        mov     rax, [rsp+0xf0]
        xor     rax, r11
        mul     r10
        add     rcx, rax
        adc     rbx, rdx
        xor     ebp, ebp
        mov     rax, [rsp+0xa8]
        xor     rax, r13
        mul     r12
        mov     [rsp+0xa8], rcx
        add     rsi, rax
        adc     rbp, rdx
        mov     rax, [rsp+0xf0]
        xor     rax, r15
        mul     r14
        add     rsi, rax
        adc     rbp, rdx
        mov     [rsp+0xf0], rsi
        xor     ecx, ecx
        mov     rax, [rsp+0xb0]
        xor     rax, r9
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0xf8]
        xor     rax, r11
        mul     r10
        add     rbx, rax
        adc     rcx, rdx
        xor     esi, esi
        mov     rax, [rsp+0xb0]
        xor     rax, r13
        mul     r12
        mov     [rsp+0xb0], rbx
        add     rbp, rax
        adc     rsi, rdx
        mov     rax, [rsp+0xf8]
        xor     rax, r15
        mul     r14
        add     rbp, rax
        adc     rsi, rdx
        mov     [rsp+0xf8], rbp
        xor     ebx, ebx
        mov     rax, [rsp+0xb8]
        xor     rax, r9
        mul     r8
        add     rcx, rax
        adc     rbx, rdx
        mov     rax, [rsp+0x100]
        xor     rax, r11
        mul     r10
        add     rcx, rax
        adc     rbx, rdx
        xor     ebp, ebp
        mov     rax, [rsp+0xb8]
        xor     rax, r13
        mul     r12
        mov     [rsp+0xb8], rcx
        add     rsi, rax
        adc     rbp, rdx
        mov     rax, [rsp+0x100]
        xor     rax, r15
        mul     r14
        add     rsi, rax
        adc     rbp, rdx
        mov     [rsp+0x100], rsi
        xor     ecx, ecx
        mov     rax, [rsp+0xc0]
        xor     rax, r9
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0x108]
        xor     rax, r11
        mul     r10
        add     rbx, rax
        adc     rcx, rdx
        xor     esi, esi
        mov     rax, [rsp+0xc0]
        xor     rax, r13
        mul     r12
        mov     [rsp+0xc0], rbx
        add     rbp, rax
        adc     rsi, rdx
        mov     rax, [rsp+0x108]
        xor     rax, r15
        mul     r14
        add     rbp, rax
        adc     rsi, rdx
        mov     [rsp+0x108], rbp
        xor     ebx, ebx
        mov     rax, [rsp+0xc8]
        xor     rax, r9
        mul     r8
        add     rcx, rax
        adc     rbx, rdx
        mov     rax, [rsp+0x110]
        xor     rax, r11
        mul     r10
        add     rcx, rax
        adc     rbx, rdx
        xor     ebp, ebp
        mov     rax, [rsp+0xc8]
        xor     rax, r13
        mul     r12
        mov     [rsp+0xc8], rcx
        add     rsi, rax
        adc     rbp, rdx
        mov     rax, [rsp+0x110]
        xor     rax, r15
        mul     r14
        add     rsi, rax
        adc     rbp, rdx
        mov     [rsp+0x110], rsi
        mov     rax, [rsp+0xd0]
        xor     rax, r9
        mov     rcx, r9
        and     rcx, r8
        neg     rcx
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0x118]
        xor     rax, r11
        mov     rdx, r11
        and     rdx, r10
        sub     rcx, rdx
        mul     r10
        add     rbx, rax
        adc     rdx, rcx
        mov     rax, rdx
        shld    rdx, rbx, 0x37
        sar     rax, 0x3f
        add     rdx, rax
        mov     rax, rdx
        shl     rdx, 0x9
        sub     rbx, rdx
        mov     rdx, rax
        sar     rax, 0x3f
        mov     rcx, [rsp+0x90]
        add     rcx, rdx
        mov     [rsp+0x90], rcx
        mov     rcx, [rsp+0x98]
        adc     rcx, rax
        mov     [rsp+0x98], rcx
        mov     rcx, [rsp+0xa0]
        adc     rcx, rax
        mov     [rsp+0xa0], rcx
        mov     rcx, [rsp+0xa8]
        adc     rcx, rax
        mov     [rsp+0xa8], rcx
        mov     rcx, [rsp+0xb0]
        adc     rcx, rax
        mov     [rsp+0xb0], rcx
        mov     rcx, [rsp+0xb8]
        adc     rcx, rax
        mov     [rsp+0xb8], rcx
        mov     rcx, [rsp+0xc0]
        adc     rcx, rax
        mov     [rsp+0xc0], rcx
        mov     rcx, [rsp+0xc8]
        adc     rcx, rax
        mov     [rsp+0xc8], rcx
        adc     rbx, rax
        mov     rax, [rsp+0xd0]
        mov     [rsp+0xd0], rbx
        xor     rax, r13
        mov     rbx, r13
        and     rbx, r12
        neg     rbx
        mul     r12
        add     rbp, rax
        adc     rbx, rdx
        mov     rax, [rsp+0x118]
        xor     rax, r15
        mov     rdx, r15
        and     rdx, r14
        sub     rbx, rdx
        mul     r14
        add     rbp, rax
        adc     rdx, rbx
        mov     rax, rdx
        shld    rdx, rbp, 0x37
        sar     rax, 0x3f
        add     rdx, rax
        mov     rax, rdx
        shl     rdx, 0x9
        sub     rbp, rdx
        mov     rdx, rax
        sar     rax, 0x3f
        mov     rcx, [rsp+0xd8]
        add     rcx, rdx
        mov     [rsp+0xd8], rcx
        mov     rcx, [rsp+0xe0]
        adc     rcx, rax
        mov     [rsp+0xe0], rcx
        mov     rcx, [rsp+0xe8]
        adc     rcx, rax
        mov     [rsp+0xe8], rcx
        mov     rcx, [rsp+0xf0]
        adc     rcx, rax
        mov     [rsp+0xf0], rcx
        mov     rcx, [rsp+0xf8]
        adc     rcx, rax
        mov     [rsp+0xf8], rcx
        mov     rcx, [rsp+0x100]
        adc     rcx, rax
        mov     [rsp+0x100], rcx
        mov     rcx, [rsp+0x108]
        adc     rcx, rax
        mov     [rsp+0x108], rcx
        mov     rcx, [rsp+0x110]
        adc     rcx, rax
        mov     [rsp+0x110], rcx
        adc     rbp, rax
        mov     [rsp+0x118], rbp
Lp521_jscalarmuldouble_VARIABLE_TIME_alt_inv_midloop:
        mov     rsi, [rsp+0x138]
        mov     rdx, [rsp]
        mov     rcx, [rsp+0x48]
        mov     rbx, rdx
        and     rbx, 0xfffff
        movabs  rax, 0xfffffe0000000000
        or      rbx, rax
        and     rcx, 0xfffff
        movabs  rax, 0xc000000000000000
        or      rcx, rax
        mov     rax, 0xfffffffffffffffe
        xor     ebp, ebp
        mov     edx, 0x2
        mov     rdi, rbx
        mov     r8, rax
        test    rsi, rsi
        cmovs   r8, rbp
        test    rcx, 0x1
        cmove   r8, rbp
        cmove   rdi, rbp
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        sar     rcx, 1
        mov     eax, 0x100000
        lea     rdx, [rbx+rax]
        lea     rdi, [rcx+rax]
        shl     rdx, 0x16
        shl     rdi, 0x16
        sar     rdx, 0x2b
        sar     rdi, 0x2b
        movabs  rax, 0x20000100000
        lea     rbx, [rbx+rax]
        lea     rcx, [rcx+rax]
        sar     rbx, 0x2a
        sar     rcx, 0x2a
        mov     [rsp+0x140], rdx
        mov     [rsp+0x148], rbx
        mov     [rsp+0x150], rdi
        mov     [rsp+0x158], rcx
        mov     r12, [rsp]
        imul    rdi, r12
        imul    r12, rdx
        mov     r13, [rsp+0x48]
        imul    rbx, r13
        imul    r13, rcx
        add     r12, rbx
        add     r13, rdi
        sar     r12, 0x14
        sar     r13, 0x14
        mov     rbx, r12
        and     rbx, 0xfffff
        movabs  rax, 0xfffffe0000000000
        or      rbx, rax
        mov     rcx, r13
        and     rcx, 0xfffff
        movabs  rax, 0xc000000000000000
        or      rcx, rax
        mov     rax, 0xfffffffffffffffe
        mov     edx, 0x2
        mov     rdi, rbx
        mov     r8, rax
        test    rsi, rsi
        cmovs   r8, rbp
        test    rcx, 0x1
        cmove   r8, rbp
        cmove   rdi, rbp
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        sar     rcx, 1
        mov     eax, 0x100000
        lea     r8, [rbx+rax]
        lea     r10, [rcx+rax]
        shl     r8, 0x16
        shl     r10, 0x16
        sar     r8, 0x2b
        sar     r10, 0x2b
        movabs  rax, 0x20000100000
        lea     r15, [rbx+rax]
        lea     r11, [rcx+rax]
        sar     r15, 0x2a
        sar     r11, 0x2a
        mov     rbx, r13
        mov     rcx, r12
        imul    r12, r8
        imul    rbx, r15
        add     r12, rbx
        imul    r13, r11
        imul    rcx, r10
        add     r13, rcx
        sar     r12, 0x14
        sar     r13, 0x14
        mov     rbx, r12
        and     rbx, 0xfffff
        movabs  rax, 0xfffffe0000000000
        or      rbx, rax
        mov     rcx, r13
        and     rcx, 0xfffff
        movabs  rax, 0xc000000000000000
        or      rcx, rax
        mov     rax, [rsp+0x140]
        imul    rax, r8
        mov     rdx, [rsp+0x150]
        imul    rdx, r15
        imul    r8, [rsp+0x148]
        imul    r15, [rsp+0x158]
        add     r15, r8
        lea     r9, [rax+rdx]
        mov     rax, [rsp+0x140]
        imul    rax, r10
        mov     rdx, [rsp+0x150]
        imul    rdx, r11
        imul    r10, [rsp+0x148]
        imul    r11, [rsp+0x158]
        add     r11, r10
        lea     r13, [rax+rdx]
        mov     rax, 0xfffffffffffffffe
        mov     edx, 0x2
        mov     rdi, rbx
        mov     r8, rax
        test    rsi, rsi
        cmovs   r8, rbp
        test    rcx, 0x1
        cmove   r8, rbp
        cmove   rdi, rbp
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        cmovs   r8, rbp
        mov     rdi, rbx
        test    rcx, rdx
        cmove   r8, rbp
        cmove   rdi, rbp
        sar     rcx, 1
        xor     rdi, r8
        xor     rsi, r8
        bt      r8, 0x3f
        cmovb   rbx, rcx
        mov     r8, rax
        sub     rsi, rax
        lea     rcx, [rcx+rdi]
        sar     rcx, 1
        mov     eax, 0x100000
        lea     r8, [rbx+rax]
        lea     r12, [rcx+rax]
        shl     r8, 0x15
        shl     r12, 0x15
        sar     r8, 0x2b
        sar     r12, 0x2b
        movabs  rax, 0x20000100000
        lea     r10, [rbx+rax]
        lea     r14, [rcx+rax]
        sar     r10, 0x2b
        sar     r14, 0x2b
        mov     rax, r9
        imul    rax, r8
        mov     rdx, r13
        imul    rdx, r10
        imul    r8, r15
        imul    r10, r11
        add     r10, r8
        lea     r8, [rax+rdx]
        mov     rax, r9
        imul    rax, r12
        mov     rdx, r13
        imul    rdx, r14
        imul    r12, r15
        imul    r14, r11
        add     r14, r12
        lea     r12, [rax+rdx]
        mov     [rsp+0x138], rsi
        dec     QWORD PTR [rsp+0x130]
        jne     Lp521_jscalarmuldouble_VARIABLE_TIME_alt_inv_loop
        mov     rax, [rsp]
        mov     rcx, [rsp+0x48]
        imul    rax, r8
        imul    rcx, r10
        add     rax, rcx
        sar     rax, 0x3f
        mov     r9, r8
        sar     r9, 0x3f
        xor     r8, r9
        sub     r8, r9
        xor     r9, rax
        mov     r11, r10
        sar     r11, 0x3f
        xor     r10, r11
        sub     r10, r11
        xor     r11, rax
        mov     r13, r12
        sar     r13, 0x3f
        xor     r12, r13
        sub     r12, r13
        xor     r13, rax
        mov     r15, r14
        sar     r15, 0x3f
        xor     r14, r15
        sub     r14, r15
        xor     r15, rax
        mov     rax, r8
        and     rax, r9
        mov     rbx, r10
        and     rbx, r11
        add     rbx, rax
        xor     ecx, ecx
        mov     rax, [rsp+0x90]
        xor     rax, r9
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0xd8]
        xor     rax, r11
        mul     r10
        add     rbx, rax
        mov     [rsp+0x90], rbx
        adc     rcx, rdx
        xor     ebx, ebx
        mov     rax, [rsp+0x98]
        xor     rax, r9
        mul     r8
        add     rcx, rax
        adc     rbx, rdx
        mov     rax, [rsp+0xe0]
        xor     rax, r11
        mul     r10
        add     rcx, rax
        mov     [rsp+0x98], rcx
        adc     rbx, rdx
        xor     ecx, ecx
        mov     rax, [rsp+0xa0]
        xor     rax, r9
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0xe8]
        xor     rax, r11
        mul     r10
        add     rbx, rax
        mov     [rsp+0xa0], rbx
        adc     rcx, rdx
        xor     ebx, ebx
        mov     rax, [rsp+0xa8]
        xor     rax, r9
        mul     r8
        add     rcx, rax
        adc     rbx, rdx
        mov     rax, [rsp+0xf0]
        xor     rax, r11
        mul     r10
        add     rcx, rax
        mov     [rsp+0xa8], rcx
        adc     rbx, rdx
        xor     ecx, ecx
        mov     rax, [rsp+0xb0]
        xor     rax, r9
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0xf8]
        xor     rax, r11
        mul     r10
        add     rbx, rax
        mov     [rsp+0xb0], rbx
        adc     rcx, rdx
        xor     ebx, ebx
        mov     rax, [rsp+0xb8]
        xor     rax, r9
        mul     r8
        add     rcx, rax
        adc     rbx, rdx
        mov     rax, [rsp+0x100]
        xor     rax, r11
        mul     r10
        add     rcx, rax
        mov     [rsp+0xb8], rcx
        adc     rbx, rdx
        xor     ecx, ecx
        mov     rax, [rsp+0xc0]
        xor     rax, r9
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0x108]
        xor     rax, r11
        mul     r10
        add     rbx, rax
        mov     [rsp+0xc0], rbx
        adc     rcx, rdx
        xor     ebx, ebx
        mov     rax, [rsp+0xc8]
        xor     rax, r9
        mul     r8
        add     rcx, rax
        adc     rbx, rdx
        mov     rax, [rsp+0x110]
        xor     rax, r11
        mul     r10
        add     rcx, rax
        mov     [rsp+0xc8], rcx
        adc     rbx, rdx
        mov     rax, [rsp+0xd0]
        xor     rax, r9
        mov     rcx, r9
        and     rcx, r8
        neg     rcx
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0x118]
        xor     rax, r11
        mov     rdx, r11
        and     rdx, r10
        sub     rcx, rdx
        mul     r10
        add     rbx, rax
        adc     rdx, rcx
        mov     rax, rdx
        shld    rdx, rbx, 0x37
        sar     rax, 0x3f
        add     rdx, rax
        mov     rax, rdx
        shl     rdx, 0x9
        sub     rbx, rdx
        mov     rdx, rax
        sar     rax, 0x3f
        mov     rcx, [rsp+0x90]
        add     rcx, rdx
        mov     [rsp+0x90], rcx
        mov     rcx, [rsp+0x98]
        adc     rcx, rax
        mov     [rsp+0x98], rcx
        mov     rcx, [rsp+0xa0]
        adc     rcx, rax
        mov     [rsp+0xa0], rcx
        mov     rcx, [rsp+0xa8]
        adc     rcx, rax
        mov     [rsp+0xa8], rcx
        mov     rcx, [rsp+0xb0]
        adc     rcx, rax
        mov     [rsp+0xb0], rcx
        mov     rcx, [rsp+0xb8]
        adc     rcx, rax
        mov     [rsp+0xb8], rcx
        mov     rcx, [rsp+0xc0]
        adc     rcx, rax
        mov     [rsp+0xc0], rcx
        mov     rcx, [rsp+0xc8]
        adc     rcx, rax
        mov     [rsp+0xc8], rcx
        adc     rbx, rax
        mov     [rsp+0xd0], rbx
        xor     eax, eax
        not     rax
        mov     r8, [rsp+0x90]
        sub     r8, rax
        mov     r9, [rsp+0x98]
        sbb     r9, rax
        mov     r10, [rsp+0xa0]
        sbb     r10, rax
        mov     r11, [rsp+0xa8]
        sbb     r11, rax
        mov     r12, [rsp+0xb0]
        sbb     r12, rax
        mov     r13, [rsp+0xb8]
        sbb     r13, rax
        mov     r14, [rsp+0xc0]
        sbb     r14, rax
        mov     r15, [rsp+0xc8]
        sbb     r15, rax
        mov     eax, 0x1ff
        mov     rbp, [rsp+0xd0]
        sbb     rbp, rax
        cmovb   r8, [rsp+0x90]
        cmovb   r9, [rsp+0x98]
        cmovb   r10, [rsp+0xa0]
        cmovb   r11, [rsp+0xa8]
        cmovb   r12, [rsp+0xb0]
        cmovb   r13, [rsp+0xb8]
        cmovb   r14, [rsp+0xc0]
        cmovb   r15, [rsp+0xc8]
        cmovb   rbp, [rsp+0xd0]
        mov     rdi, [rsp+0x160]
        mov     [rdi], r8
        mov     [rdi+0x8], r9
        mov     [rdi+0x10], r10
        mov     [rdi+0x18], r11
        mov     [rdi+0x20], r12
        mov     [rdi+0x28], r13
        mov     [rdi+0x30], r14
        mov     [rdi+0x38], r15
        mov     [rdi+0x40], rbp
        CFI_INC_RSP(360)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_inv_p521)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mod_n521_9)

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mod_n521_9:
        CFI_START
        mov     rcx, [rsi+0x40]
        mov     rax, 0xfffffffffffffe00
        or      rax, rcx
        mov     [rdi+0x40], rax
        shr     rcx, 0x9
        add     rcx, 0x1
        movabs  rax, 0x449048e16ec79bf7
        mul     rcx
        mov     r8, rax
        mov     r9, rdx
        movabs  rax, 0xc44a36477663b851
        mul     rcx
        xor     r10, r10
        add     r9, rax
        adc     r10, rdx
        movabs  rax, 0x8033feb708f65a2f
        mul     rcx
        xor     r11, r11
        add     r10, rax
        adc     r11, rdx
        movabs  rax, 0xae79787c40d06994
        mul     rcx
        imul    rcx, rcx, 0x5
        add     r11, rax
        adc     rcx, rdx
        sbb     rdx, rdx
        neg     rdx
        xor     eax, eax
        add     r8, [rsi]
        mov     [rdi], r8
        adc     r9, [rsi+0x8]
        mov     [rdi+0x8], r9
        adc     r10, [rsi+0x10]
        mov     [rdi+0x10], r10
        adc     r11, [rsi+0x18]
        mov     [rdi+0x18], r11
        adc     rcx, [rsi+0x20]
        mov     [rdi+0x20], rcx
        adc     rdx, [rsi+0x28]
        mov     [rdi+0x28], rdx
        mov     rdx, [rsi+0x30]
        adc     rdx, rax
        mov     [rdi+0x30], rdx
        mov     rdx, [rsi+0x38]
        adc     rdx, rax
        mov     [rdi+0x38], rdx
        mov     rcx, [rdi+0x40]
        adc     rcx, rax
        cmc
        sbb     rdx, rdx
        movabs  r8, 0x449048e16ec79bf7
        and     r8, rdx
        movabs  r9, 0xc44a36477663b851
        and     r9, rdx
        movabs  r10, 0x8033feb708f65a2f
        and     r10, rdx
        movabs  r11, 0xae79787c40d06994
        and     r11, rdx
        and     rdx, 0x5
        sub     [rdi], r8
        sbb     [rdi+0x8], r9
        sbb     [rdi+0x10], r10
        sbb     [rdi+0x18], r11
        sbb     [rdi+0x20], rdx
        sbb     [rdi+0x28], rax
        sbb     [rdi+0x30], rax
        sbb     [rdi+0x38], rax
        sbb     ecx, eax
        and     ecx, 0x1ff
        mov     [rdi+0x40], rcx
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mod_n521_9)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521:
        CFI_START
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(72)
        mov     rcx, rdx
        mov     rax, [rsi]
        mul     QWORD PTR [rcx]
        mov     [rsp], rax
        mov     r9, rdx
        xor     r10, r10
        xor     r11, r11
        mov     rax, [rsi]
        mul     QWORD PTR [rcx+0x8]
        add     r9, rax
        adc     r10, rdx
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rcx]
        add     r9, rax
        adc     r10, rdx
        adc     r11, r11
        mov     [rsp+0x8], r9
        xor     r12, r12
        mov     rax, [rsi]
        mul     QWORD PTR [rcx+0x10]
        add     r10, rax
        adc     r11, rdx
        adc     r12, r12
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rcx+0x8]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rcx]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     [rsp+0x10], r10
        xor     r13, r13
        mov     rax, [rsi]
        mul     QWORD PTR [rcx+0x18]
        add     r11, rax
        adc     r12, rdx
        adc     r13, r13
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rcx+0x10]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rcx+0x8]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rcx]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     [rsp+0x18], r11
        xor     r14, r14
        mov     rax, [rsi]
        mul     QWORD PTR [rcx+0x20]
        add     r12, rax
        adc     r13, rdx
        adc     r14, r14
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rcx+0x18]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rcx+0x10]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rcx+0x8]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     rax, [rsi+0x20]
        mul     QWORD PTR [rcx]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     [rsp+0x20], r12
        xor     r15, r15
        mov     rax, [rsi]
        mul     QWORD PTR [rcx+0x28]
        add     r13, rax
        adc     r14, rdx
        adc     r15, r15
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rcx+0x20]
        add     r13, rax
        adc     r14, rdx
        adc     r15, 0x0
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rcx+0x18]
        add     r13, rax
        adc     r14, rdx
        adc     r15, 0x0
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rcx+0x10]
        add     r13, rax
        adc     r14, rdx
        adc     r15, 0x0
        mov     rax, [rsi+0x20]
        mul     QWORD PTR [rcx+0x8]
        add     r13, rax
        adc     r14, rdx
        adc     r15, 0x0
        mov     rax, [rsi+0x28]
        mul     QWORD PTR [rcx]
        add     r13, rax
        adc     r14, rdx
        adc     r15, 0x0
        mov     [rsp+0x28], r13
        xor     r8, r8
        mov     rax, [rsi]
        mul     QWORD PTR [rcx+0x30]
        add     r14, rax
        adc     r15, rdx
        adc     r8, r8
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rcx+0x28]
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rcx+0x20]
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rcx+0x18]
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsi+0x20]
        mul     QWORD PTR [rcx+0x10]
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsi+0x28]
        mul     QWORD PTR [rcx+0x8]
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsi+0x30]
        mul     QWORD PTR [rcx]
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     [rsp+0x30], r14
        xor     r9, r9
        mov     rax, [rsi]
        mul     QWORD PTR [rcx+0x38]
        add     r15, rax
        adc     r8, rdx
        adc     r9, r9
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rcx+0x30]
        add     r15, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rcx+0x28]
        add     r15, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rcx+0x20]
        add     r15, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0x20]
        mul     QWORD PTR [rcx+0x18]
        add     r15, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0x28]
        mul     QWORD PTR [rcx+0x10]
        add     r15, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0x30]
        mul     QWORD PTR [rcx+0x8]
        add     r15, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0x38]
        mul     QWORD PTR [rcx]
        add     r15, rax
        adc     r8, rdx
        adc     r9, 0x0
        mov     [rsp+0x38], r15
        xor     r10, r10
        mov     rax, [rsi]
        mul     QWORD PTR [rcx+0x40]
        add     r8, rax
        adc     r9, rdx
        adc     r10, r10
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rcx+0x38]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rcx+0x30]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rcx+0x28]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsi+0x20]
        mul     QWORD PTR [rcx+0x20]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsi+0x28]
        mul     QWORD PTR [rcx+0x18]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsi+0x30]
        mul     QWORD PTR [rcx+0x10]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsi+0x38]
        mul     QWORD PTR [rcx+0x8]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     rax, [rsi+0x40]
        mul     QWORD PTR [rcx]
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     [rsp+0x40], r8
        xor     r11, r11
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rcx+0x40]
        add     r9, rax
        adc     r10, rdx
        adc     r11, r11
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rcx+0x38]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rcx+0x30]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsi+0x20]
        mul     QWORD PTR [rcx+0x28]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsi+0x28]
        mul     QWORD PTR [rcx+0x20]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsi+0x30]
        mul     QWORD PTR [rcx+0x18]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsi+0x38]
        mul     QWORD PTR [rcx+0x10]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     rax, [rsi+0x40]
        mul     QWORD PTR [rcx+0x8]
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        xor     r12, r12
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rcx+0x40]
        add     r10, rax
        adc     r11, rdx
        adc     r12, r12
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rcx+0x38]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsi+0x20]
        mul     QWORD PTR [rcx+0x30]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsi+0x28]
        mul     QWORD PTR [rcx+0x28]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsi+0x30]
        mul     QWORD PTR [rcx+0x20]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsi+0x38]
        mul     QWORD PTR [rcx+0x18]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsi+0x40]
        mul     QWORD PTR [rcx+0x10]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13, r13
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rcx+0x40]
        add     r11, rax
        adc     r12, rdx
        adc     r13, r13
        mov     rax, [rsi+0x20]
        mul     QWORD PTR [rcx+0x38]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsi+0x28]
        mul     QWORD PTR [rcx+0x30]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsi+0x30]
        mul     QWORD PTR [rcx+0x28]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsi+0x38]
        mul     QWORD PTR [rcx+0x20]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsi+0x40]
        mul     QWORD PTR [rcx+0x18]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        xor     r14, r14
        mov     rax, [rsi+0x20]
        mul     QWORD PTR [rcx+0x40]
        add     r12, rax
        adc     r13, rdx
        adc     r14, r14
        mov     rax, [rsi+0x28]
        mul     QWORD PTR [rcx+0x38]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     rax, [rsi+0x30]
        mul     QWORD PTR [rcx+0x30]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     rax, [rsi+0x38]
        mul     QWORD PTR [rcx+0x28]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     rax, [rsi+0x40]
        mul     QWORD PTR [rcx+0x20]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        xor     r15, r15
        mov     rax, [rsi+0x28]
        mul     QWORD PTR [rcx+0x40]
        add     r13, rax
        adc     r14, rdx
        adc     r15, r15
        mov     rax, [rsi+0x30]
        mul     QWORD PTR [rcx+0x38]
        add     r13, rax
        adc     r14, rdx
        adc     r15, 0x0
        mov     rax, [rsi+0x38]
        mul     QWORD PTR [rcx+0x30]
        add     r13, rax
        adc     r14, rdx
        adc     r15, 0x0
        mov     rax, [rsi+0x40]
        mul     QWORD PTR [rcx+0x28]
        add     r13, rax
        adc     r14, rdx
        adc     r15, 0x0
        xor     r8, r8
        mov     rax, [rsi+0x30]
        mul     QWORD PTR [rcx+0x40]
        add     r14, rax
        adc     r15, rdx
        adc     r8, r8
        mov     rax, [rsi+0x38]
        mul     QWORD PTR [rcx+0x38]
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsi+0x40]
        mul     QWORD PTR [rcx+0x30]
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsi+0x38]
        mul     QWORD PTR [rcx+0x40]
        add     r15, rax
        adc     r8, rdx
        mov     rax, [rsi+0x40]
        mul     QWORD PTR [rcx+0x38]
        add     r15, rax
        adc     r8, rdx
        mov     rax, [rsi+0x40]
        imul    rax, [rcx+0x40]
        add     rax, r8
        mov     r8, [rsp+0x40]
        mov     rdx, r8
        and     rdx, 0x1ff
        shrd    r8, r9, 0x9
        shrd    r9, r10, 0x9
        shrd    r10, r11, 0x9
        shrd    r11, r12, 0x9
        shrd    r12, r13, 0x9
        shrd    r13, r14, 0x9
        shrd    r14, r15, 0x9
        shrd    r15, rax, 0x9
        shr     rax, 0x9
        add     rdx, rax
        stc
        adc     r8, [rsp]
        adc     r9, [rsp+0x8]
        adc     r10, [rsp+0x10]
        adc     r11, [rsp+0x18]
        adc     r12, [rsp+0x20]
        adc     r13, [rsp+0x28]
        adc     r14, [rsp+0x30]
        adc     r15, [rsp+0x38]
        adc     rdx, 0xfffffffffffffe00
        cmc
        sbb     r8, 0x0
        mov     [rdi], r8
        sbb     r9, 0x0
        mov     [rdi+0x8], r9
        sbb     r10, 0x0
        mov     [rdi+0x10], r10
        sbb     r11, 0x0
        mov     [rdi+0x18], r11
        sbb     r12, 0x0
        mov     [rdi+0x20], r12
        sbb     r13, 0x0
        mov     [rdi+0x28], r13
        sbb     r14, 0x0
        mov     [rdi+0x30], r14
        sbb     r15, 0x0
        mov     [rdi+0x38], r15
        sbb     rdx, 0x0
        and     rdx, 0x1ff
        mov     [rdi+0x40], rdx
        CFI_INC_RSP(72)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_mul_p521)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p521)

Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p521:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(72)
        mov     rax, [rsi]
        mul     rax
        mov     [rsp], rax
        mov     r9, rdx
        xor     r10, r10
        xor     r11, r11
        mov     rax, [rsi]
        mul     QWORD PTR [rsi+0x8]
        add     rax, rax
        adc     rdx, rdx
        adc     r11, 0x0
        add     r9, rax
        adc     r10, rdx
        adc     r11, 0x0
        mov     [rsp+0x8], r9
        xor     r12, r12
        mov     rax, [rsi+0x8]
        mul     rax
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsi]
        mul     QWORD PTR [rsi+0x10]
        add     rax, rax
        adc     rdx, rdx
        adc     r12, 0x0
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     [rsp+0x10], r10
        mov     rax, [rsi]
        mul     QWORD PTR [rsi+0x18]
        xor     r13, r13
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rsi+0x10]
        add     rbx, rax
        adc     rcx, rdx
        adc     r13, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r13, r13
        add     r11, rbx
        adc     r12, rcx
        adc     r13, 0x0
        mov     [rsp+0x18], r11
        mov     rax, [rsi]
        mul     QWORD PTR [rsi+0x20]
        xor     r14, r14
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rsi+0x18]
        add     rbx, rax
        adc     rcx, rdx
        adc     r14, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r14, r14
        add     r12, rbx
        adc     r13, rcx
        adc     r14, 0x0
        mov     rax, [rsi+0x10]
        mul     rax
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     [rsp+0x20], r12
        mov     rax, [rsi]
        mul     QWORD PTR [rsi+0x28]
        xor     r15, r15
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rsi+0x20]
        add     rbx, rax
        adc     rcx, rdx
        adc     r15, 0x0
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rsi+0x18]
        add     rbx, rax
        adc     rcx, rdx
        adc     r15, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r15, r15
        add     r13, rbx
        adc     r14, rcx
        adc     r15, 0x0
        mov     [rsp+0x28], r13
        mov     rax, [rsi]
        mul     QWORD PTR [rsi+0x30]
        xor     r8, r8
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rsi+0x28]
        add     rbx, rax
        adc     rcx, rdx
        adc     r8, 0x0
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rsi+0x20]
        add     rbx, rax
        adc     rcx, rdx
        adc     r8, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r8, r8
        add     r14, rbx
        adc     r15, rcx
        adc     r8, 0x0
        mov     rax, [rsi+0x18]
        mul     rax
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     [rsp+0x30], r14
        mov     rax, [rsi]
        mul     QWORD PTR [rsi+0x38]
        xor     r9, r9
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rsi+0x30]
        add     rbx, rax
        adc     rcx, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rsi+0x28]
        add     rbx, rax
        adc     rcx, rdx
        adc     r9, 0x0
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rsi+0x20]
        add     rbx, rax
        adc     rcx, rdx
        adc     r9, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r9, r9
        add     r15, rbx
        adc     r8, rcx
        adc     r9, 0x0
        mov     [rsp+0x38], r15
        mov     rax, [rsi]
        mul     QWORD PTR [rsi+0x40]
        xor     r10, r10
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rsi+0x38]
        add     rbx, rax
        adc     rcx, rdx
        adc     r10, 0x0
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rsi+0x30]
        add     rbx, rax
        adc     rcx, rdx
        adc     r10, 0x0
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rsi+0x28]
        add     rbx, rax
        adc     rcx, rdx
        adc     r10, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r10, r10
        add     r8, rbx
        adc     r9, rcx
        adc     r10, 0x0
        mov     rax, [rsi+0x20]
        mul     rax
        add     r8, rax
        adc     r9, rdx
        adc     r10, 0x0
        mov     [rsp+0x40], r8
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rsi+0x40]
        xor     r11, r11
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rsi+0x38]
        add     rbx, rax
        adc     rcx, rdx
        adc     r11, 0x0
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rsi+0x30]
        add     rbx, rax
        adc     rcx, rdx
        adc     r11, 0x0
        mov     rax, [rsi+0x20]
        mul     QWORD PTR [rsi+0x28]
        add     rbx, rax
        adc     rcx, rdx
        adc     r11, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r11, r11
        add     r9, rbx
        adc     r10, rcx
        adc     r11, 0x0
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rsi+0x40]
        xor     r12, r12
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rsi+0x38]
        add     rbx, rax
        adc     rcx, rdx
        adc     r12, 0x0
        mov     rax, [rsi+0x20]
        mul     QWORD PTR [rsi+0x30]
        add     rbx, rax
        adc     rcx, rdx
        adc     r12, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r12, r12
        add     r10, rbx
        adc     r11, rcx
        adc     r12, 0x0
        mov     rax, [rsi+0x28]
        mul     rax
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rsi+0x40]
        xor     r13, r13
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsi+0x20]
        mul     QWORD PTR [rsi+0x38]
        add     rbx, rax
        adc     rcx, rdx
        adc     r13, 0x0
        mov     rax, [rsi+0x28]
        mul     QWORD PTR [rsi+0x30]
        add     rbx, rax
        adc     rcx, rdx
        adc     r13, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r13, r13
        add     r11, rbx
        adc     r12, rcx
        adc     r13, 0x0
        mov     rax, [rsi+0x20]
        mul     QWORD PTR [rsi+0x40]
        xor     r14, r14
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsi+0x28]
        mul     QWORD PTR [rsi+0x38]
        add     rbx, rax
        adc     rcx, rdx
        adc     r14, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r14, r14
        add     r12, rbx
        adc     r13, rcx
        adc     r14, 0x0
        mov     rax, [rsi+0x30]
        mul     rax
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     rax, [rsi+0x28]
        mul     QWORD PTR [rsi+0x40]
        xor     r15, r15
        mov     rbx, rax
        mov     rcx, rdx
        mov     rax, [rsi+0x30]
        mul     QWORD PTR [rsi+0x38]
        add     rbx, rax
        adc     rcx, rdx
        adc     r15, 0x0
        add     rbx, rbx
        adc     rcx, rcx
        adc     r15, r15
        add     r13, rbx
        adc     r14, rcx
        adc     r15, 0x0
        xor     r8, r8
        mov     rax, [rsi+0x38]
        mul     rax
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsi+0x30]
        mul     QWORD PTR [rsi+0x40]
        add     rax, rax
        adc     rdx, rdx
        adc     r8, 0x0
        add     r14, rax
        adc     r15, rdx
        adc     r8, 0x0
        mov     rax, [rsi+0x38]
        mul     QWORD PTR [rsi+0x40]
        add     rax, rax
        adc     rdx, rdx
        add     r15, rax
        adc     r8, rdx
        mov     rax, [rsi+0x40]
        imul    rax, rax
        add     rax, r8
        mov     r8, [rsp+0x40]
        mov     rdx, r8
        and     rdx, 0x1ff
        shrd    r8, r9, 0x9
        shrd    r9, r10, 0x9
        shrd    r10, r11, 0x9
        shrd    r11, r12, 0x9
        shrd    r12, r13, 0x9
        shrd    r13, r14, 0x9
        shrd    r14, r15, 0x9
        shrd    r15, rax, 0x9
        shr     rax, 0x9
        add     rdx, rax
        stc
        adc     r8, [rsp]
        adc     r9, [rsp+0x8]
        adc     r10, [rsp+0x10]
        adc     r11, [rsp+0x18]
        adc     r12, [rsp+0x20]
        adc     r13, [rsp+0x28]
        adc     r14, [rsp+0x30]
        adc     r15, [rsp+0x38]
        adc     rdx, 0xfffffffffffffe00
        cmc
        sbb     r8, 0x0
        mov     [rdi], r8
        sbb     r9, 0x0
        mov     [rdi+0x8], r9
        sbb     r10, 0x0
        mov     [rdi+0x10], r10
        sbb     r11, 0x0
        mov     [rdi+0x18], r11
        sbb     r12, 0x0
        mov     [rdi+0x20], r12
        sbb     r13, 0x0
        mov     [rdi+0x28], r13
        sbb     r14, 0x0
        mov     [rdi+0x30], r14
        sbb     r15, 0x0
        mov     [rdi+0x38], r15
        sbb     rdx, 0x0
        and     rdx, 0x1ff
        mov     [rdi+0x40], rdx
        CFI_INC_RSP(72)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp521_jscalarmuldouble_VARIABLE_TIME_alt_bignum_sqr_p521)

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
