// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Double scalar multiplication for GM/T 0003-2012 curve SM2, variable time,
// scalar * point + bscalar * G for the standard generator G
// Inputs scalar[4], point[12], bscalar[4]; output res[12]
//
// extern void sm2_montjscalarmuldouble_VARIABLE_TIME_alt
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
// Given scalar = n, point = P and bscalar = m, with P assumed to be on the
// elliptic curve SM2, returns a representation of n * P + m * G, where G is
// the standard generator. The scalars can be any 256-bit numbers (they are
// not reduced modulo n_sm2). If the result is the point at infinity, the
// output is guaranteed to represent it, i.e. to have its z coordinate zero.
//
// This function is NOT constant-time: its run time and its memory access
// pattern depend on all the inputs. It is intended for public data only,
// as in SM2 signature verification.
//
// Standard x86-64 ABI: RDI = res, RSI = scalar, RDX = point, RCX = bscalar
// Microsoft x64 ABI:   RCX = res, RDX = scalar, R8 = point, R9 = bscalar
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86_att.h"



        S2N_BN_SYM_VISIBILITY_DIRECTIVE(sm2_montjscalarmuldouble_VARIABLE_TIME_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(sm2_montjscalarmuldouble_VARIABLE_TIME_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(sm2_montjscalarmuldouble_VARIABLE_TIME_alt)
        .text
        .balign 32

// Size of individual field elements and points

#define NUMSIZE 32
#define JACSIZE (3*NUMSIZE)
#define AFFSIZE (2*NUMSIZE)

// Variables kept in callee-saved registers across the local subroutine calls

#define gtab %rbx
#define j %rbp
#define res %r12
#define digq %r13
#define digg %r14

// Intermediate variables on the stack. The first five are the ones used by
// the local subroutine "addchk" (checked mixed addition). Inside addchk the
// stack pointer is 8 lower because of the pushed return address, so those
// five also have "_C" versions with the offsets adjusted.

#define ACC 0
#define TMP 96
#define TABENT 192
#define ZZ2 256
#define ZZ3 288

#define ACC_C (8+ACC)
#define TMP_C (8+TMP)
#define TABENT_C (8+TABENT)
#define ZZ2_C (8+ZZ2)
#define ZZ3_C (8+ZZ3)

// The Jacobian table of P, 3 * P, ..., 15 * P, the same points in affine form,
// and the temporaries used for the conversion to affine form: the prefix
// products of the z coordinates, the running inverse and the inverse of the
// current z coordinate together with its square and cube.

#define JTAB 320
#define ATAB 1088
#define PRODZ 1600
#define INVP 1824
#define INVZ 1856
#define INVZ2 1888
#define INVZ3 1920

// Copies of the scalars, zero-extended to 5 words, and their wNAF digits
// (one signed byte per digit, 257 digits each)

#define SCALARQ 1952
#define SCALARG 1992
#define DIGQ 2032
#define DIGG 2289

#define NSPACE 2560

S2N_BN_SYMBOL(sm2_montjscalarmuldouble_VARIABLE_TIME_alt):
        CFI_START
        _CET_ENDBR

// The Windows version literally calls the standard ABI version.
// This simplifies the proofs since subroutine offsets are fixed.

#if WINDOWS_ABI
        CFI_PUSH(%rdi)
        CFI_PUSH(%rsi)
        movq    %rcx, %rdi
        movq    %rdx, %rsi
        movq    %r8, %rdx
        movq    %r9, %rcx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_standard)
        CFI_POP(%rsi)
        CFI_POP(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(sm2_montjscalarmuldouble_VARIABLE_TIME_alt)
S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_standard)
Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_standard:
        CFI_START
#endif

// Real start of the standard ABI code.

        CFI_PUSH(%r15)
        CFI_PUSH(%r14)
        CFI_PUSH(%r13)
        CFI_PUSH(%r12)
        CFI_PUSH(%rbp)
        CFI_PUSH(%rbx)

        CFI_DEC_RSP(NSPACE)

// Preserve the "res" input argument and point at the table of G multiples

        movq    %rdi, res
        leaq    S2N_BN_SYMBOL(sm2_montjscalarmuldouble_VARIABLE_TIME_alt_table)(%rip), gtab

// Copy bscalar to "scalarg", zero-extended to 5 words, and zero the top
// word of "scalarq"

        movq    (%rcx), %rax
        movq    %rax, SCALARG(%rsp)
        movq    8(%rcx), %rax
        movq    %rax, SCALARG+8(%rsp)
        movq    16(%rcx), %rax
        movq    %rax, SCALARG+16(%rsp)
        movq    24(%rcx), %rax
        movq    %rax, SCALARG+24(%rsp)
        xorl    %eax, %eax
        movq    %rax, SCALARG+32(%rsp)
        movq    %rax, SCALARQ+32(%rsp)

// Test whether the input point is the point at infinity (z = 0). In that
// case replace the point by G and the scalar by 0: this gives the same
// result, and the point used for the table then always has order n_sm2.
// In the following, ZF is set iff the point is at infinity, and then %rax
// is zero.

        movq    64(%rdx), %rax
        orq     72(%rdx), %rax
        orq     80(%rdx), %rax
        orq     88(%rdx), %rax

// Copy the scalar, or 0, to the low 4 words of "scalarq"

        movq    (%rsi), %r8
        cmovzq  %rax, %r8
        movq    %r8, SCALARQ(%rsp)
        movq    8(%rsi), %r8
        cmovzq  %rax, %r8
        movq    %r8, SCALARQ+8(%rsp)
        movq    16(%rsi), %r8
        cmovzq  %rax, %r8
        movq    %r8, SCALARQ+16(%rsp)
        movq    24(%rsi), %r8
        cmovzq  %rax, %r8
        movq    %r8, SCALARQ+24(%rsp)

// Set the first Jacobian table entry to the point, or to G with z = 1 in
// Montgomery form (2^256 mod p_sm2)

        movq    (%rdx), %r8
        cmovzq  (gtab), %r8
        movq    %r8, JTAB(%rsp)
        movq    8(%rdx), %r8
        cmovzq  8(gtab), %r8
        movq    %r8, JTAB+8(%rsp)
        movq    16(%rdx), %r8
        cmovzq  16(gtab), %r8
        movq    %r8, JTAB+16(%rsp)
        movq    24(%rdx), %r8
        cmovzq  24(gtab), %r8
        movq    %r8, JTAB+24(%rsp)
        movq    32(%rdx), %r8
        cmovzq  32(gtab), %r8
        movq    %r8, JTAB+32(%rsp)
        movq    40(%rdx), %r8
        cmovzq  40(gtab), %r8
        movq    %r8, JTAB+40(%rsp)
        movq    48(%rdx), %r8
        cmovzq  48(gtab), %r8
        movq    %r8, JTAB+48(%rsp)
        movq    56(%rdx), %r8
        cmovzq  56(gtab), %r8
        movq    %r8, JTAB+56(%rsp)
        movq    64(%rdx), %r8
        movq    $0x0000000000000001, %r9
        cmovzq  %r9, %r8
        movq    %r8, JTAB+64(%rsp)
        movq    72(%rdx), %r8
        movq    $0x00000000ffffffff, %r9
        cmovzq  %r9, %r8
        movq    %r8, JTAB+72(%rsp)
        movq    80(%rdx), %r8
        movq    $0x0000000000000000, %r9
        cmovzq  %r9, %r8
        movq    %r8, JTAB+80(%rsp)
        movq    88(%rdx), %r8
        movq    $0x0000000100000000, %r9
        cmovzq  %r9, %r8
        movq    %r8, JTAB+88(%rsp)

// Recode the scalars in wNAF form, width 5 for scalar and 8 for bscalar

        leaq    DIGQ(%rsp), %rdi
        leaq    SCALARQ(%rsp), %rsi
        movl    $5, %edx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_recode)

        leaq    DIGG(%rsp), %rdi
        leaq    SCALARG(%rsp), %rsi
        movl    $8, %edx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_recode)

// Compute the odd multiples P, 3 * P, ..., 15 * P in Jacobian form as
// successive sums with 2 * P, which is put in "tmp". Since P has order
// n_sm2, none of these additions is exceptional.

        leaq    TMP(%rsp), %rdi
        leaq    JTAB(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjdouble)

        leaq    JTAB+JACSIZE*1(%rsp), %rdi
        leaq    JTAB(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjadd)

        leaq    JTAB+JACSIZE*2(%rsp), %rdi
        leaq    JTAB+JACSIZE*1(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjadd)

        leaq    JTAB+JACSIZE*3(%rsp), %rdi
        leaq    JTAB+JACSIZE*2(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjadd)

        leaq    JTAB+JACSIZE*4(%rsp), %rdi
        leaq    JTAB+JACSIZE*3(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjadd)

        leaq    JTAB+JACSIZE*5(%rsp), %rdi
        leaq    JTAB+JACSIZE*4(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjadd)

        leaq    JTAB+JACSIZE*6(%rsp), %rdi
        leaq    JTAB+JACSIZE*5(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjadd)

        leaq    JTAB+JACSIZE*7(%rsp), %rdi
        leaq    JTAB+JACSIZE*6(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjadd)

// Convert the table entries to affine form in "atab" with a single modular
// inversion (Montgomery's simultaneous inversion trick). All of them are
// finite, so all their z coordinates are nonzero. First compute the prefix
// products z_0 * ... * z_k for k = 1, ..., 7 (Montgomery multiplications).

        leaq    PRODZ(%rsp), %rdi
        leaq    JTAB+2*NUMSIZE(%rsp), %rsi
        leaq    JTAB+JACSIZE*1+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    PRODZ+NUMSIZE*1(%rsp), %rdi
        leaq    PRODZ(%rsp), %rsi
        leaq    JTAB+JACSIZE*2+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    PRODZ+NUMSIZE*2(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*1(%rsp), %rsi
        leaq    JTAB+JACSIZE*3+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    PRODZ+NUMSIZE*3(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*2(%rsp), %rsi
        leaq    JTAB+JACSIZE*4+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    PRODZ+NUMSIZE*4(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*3(%rsp), %rsi
        leaq    JTAB+JACSIZE*5+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    PRODZ+NUMSIZE*5(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*4(%rsp), %rsi
        leaq    JTAB+JACSIZE*6+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    PRODZ+NUMSIZE*6(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*5(%rsp), %rsi
        leaq    JTAB+JACSIZE*7+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

// Invert the full product

        leaq    INVP(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*6(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montinv_sm2)

// Now for k = 7, ..., 1 get the inverse of z_k as invp * (z_0 * ... * z_{k-1})
// and update invp := invp * z_k, the inverse of z_0 * ... * z_{k-1}. Use the
// inverse of z_k to convert entry k, x := x / z_k^2 and y := y / z_k^3,
// and finally convert entry 0 the same way using invp = 1 / z_0.

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*5(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*7+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

// Convert entry 7

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    ATAB+AFFSIZE*7(%rsp), %rdi
        leaq    JTAB+JACSIZE*7(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    ATAB+AFFSIZE*7+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*7+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*4(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*6+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

// Convert entry 6

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    ATAB+AFFSIZE*6(%rsp), %rdi
        leaq    JTAB+JACSIZE*6(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    ATAB+AFFSIZE*6+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*6+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*3(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*5+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

// Convert entry 5

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    ATAB+AFFSIZE*5(%rsp), %rdi
        leaq    JTAB+JACSIZE*5(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    ATAB+AFFSIZE*5+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*5+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*2(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*4+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

// Convert entry 4

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    ATAB+AFFSIZE*4(%rsp), %rdi
        leaq    JTAB+JACSIZE*4(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    ATAB+AFFSIZE*4+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*4+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*1(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*3+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

// Convert entry 3

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    ATAB+AFFSIZE*3(%rsp), %rdi
        leaq    JTAB+JACSIZE*3(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    ATAB+AFFSIZE*3+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*3+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*2+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

// Convert entry 2

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    ATAB+AFFSIZE*2(%rsp), %rdi
        leaq    JTAB+JACSIZE*2(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    ATAB+AFFSIZE*2+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*2+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*1+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

// Convert entry 1

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    ATAB+AFFSIZE*1(%rsp), %rdi
        leaq    JTAB+JACSIZE*1(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    ATAB+AFFSIZE*1+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*1+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

// Convert entry 0

        leaq    INVZ2(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    INVP(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVP(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    ATAB(%rsp), %rdi
        leaq    JTAB(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    ATAB+NUMSIZE(%rsp), %rdi
        leaq    JTAB+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

// Initialize the accumulator to the point at infinity (all zeros)

        xorl    %eax, %eax
        movq    %rax, ACC(%rsp)
        movq    %rax, ACC+8(%rsp)
        movq    %rax, ACC+16(%rsp)
        movq    %rax, ACC+24(%rsp)
        movq    %rax, ACC+32(%rsp)
        movq    %rax, ACC+40(%rsp)
        movq    %rax, ACC+48(%rsp)
        movq    %rax, ACC+56(%rsp)
        movq    %rax, ACC+64(%rsp)
        movq    %rax, ACC+72(%rsp)
        movq    %rax, ACC+80(%rsp)
        movq    %rax, ACC+88(%rsp)

// Main loop over the digit positions from the top, j = 256, ..., 0: double
// the accumulator, then add the signed table entries for the two digits
// at position j (if they are nonzero) with checked mixed additions. The
// digit bytes are loaded zero-extended and then sign-extended arithmetically.

        leaq    DIGQ(%rsp), digq
        leaq    DIGG(%rsp), digg
        movl    $256, %ebp

Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_mainloop:
        leaq    ACC(%rsp), %rdi
        leaq    ACC(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjdouble)

        movzbl (digq,j), %esi
        testl   %esi, %esi
        jz      Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_skipq
        xorl    $0x80, %esi
        subq    $0x80, %rsi
        leaq    ATAB(%rsp), %rdi
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_addchk)
Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_skipq:

        movzbl (digg,j), %esi
        testl   %esi, %esi
        jz      Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_skipg
        xorl    $0x80, %esi
        subq    $0x80, %rsi
        movq    gtab, %rdi
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_addchk)
Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_skipg:

        subq    $1, j
        jnc     Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_mainloop

// Copy the result to the output

        movq    ACC(%rsp), %rax
        movq    %rax, (res)
        movq    ACC+8(%rsp), %rax
        movq    %rax, 8(res)
        movq    ACC+16(%rsp), %rax
        movq    %rax, 16(res)
        movq    ACC+24(%rsp), %rax
        movq    %rax, 24(res)
        movq    ACC+32(%rsp), %rax
        movq    %rax, 32(res)
        movq    ACC+40(%rsp), %rax
        movq    %rax, 40(res)
        movq    ACC+48(%rsp), %rax
        movq    %rax, 48(res)
        movq    ACC+56(%rsp), %rax
        movq    %rax, 56(res)
        movq    ACC+64(%rsp), %rax
        movq    %rax, 64(res)
        movq    ACC+72(%rsp), %rax
        movq    %rax, 72(res)
        movq    ACC+80(%rsp), %rax
        movq    %rax, 80(res)
        movq    ACC+88(%rsp), %rax
        movq    %rax, 88(res)

// Restore stack and registers and return

        CFI_INC_RSP(NSPACE)
        CFI_POP(%rbx)
        CFI_POP(%rbp)
        CFI_POP(%r12)
        CFI_POP(%r13)
        CFI_POP(%r14)
        CFI_POP(%r15)
        CFI_RET

#if WINDOWS_ABI
S2N_BN_SIZE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_standard)
#else
S2N_BN_SIZE_DIRECTIVE(sm2_montjscalarmuldouble_VARIABLE_TIME_alt)
#endif

// ----------------------------------------------------------------------------
// Local subroutine: wNAF recoding of a scalar k < 2^256. RDI points at the
// output, 257 signed bytes d_0, ..., d_256; RSI at k as 5 words, the top one
// zero; RDX is the width w (2 <= w <= 8). The digits are each zero or odd
// with |d_i| < 2^(w-1), and k = sum_i d_i * 2^i. A window "win" of bits of
// the remaining number (between 0 and 2^w) is kept: if it is odd the digit
// is its signed residue mod 2^w and the window becomes 0 or 2^w, otherwise
// the digit is 0; then it is halved and the next bit of k added at the top.
// Registers: %r8 = w, %r9 = 0, %r10 = 2^(w-1), %r11 = i, %rax = win.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_recode)

Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_recode:
        CFI_START
        movq    %rdx, %r8
        movl    %edx, %ecx
        movl    $1, %r9d
        shlq    %cl, %r9
        decl    %ecx
        movl    $1, %r10d
        shlq    %cl, %r10
        decq    %r9
        movq    (%rsi), %rax
        andq    %r9, %rax
        xorl    %r9d, %r9d
        xorl    %r11d, %r11d
Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_recode_loop:
        movq    %rax, %rcx
        andq    %r10, %rcx
        leaq    (%rcx,%rcx), %rdx
        negq    %rdx
        addq    %rax, %rdx
        shrq    $1, %rax
        cmovcq  %rcx, %rax
        cmovncq %r9, %rdx
        movb     %dl, (%rdi,%r11)
        leaq    (%r11,%r8), %rcx
        movq    %rcx, %rdx
        shrq    $6, %rdx
        movq    (%rsi,%rdx,8), %rdx
        shrq    %cl, %rdx
        andl    $1, %edx
        negq    %rdx
        andq    %r10, %rdx
        addq    %rdx, %rax
        incq    %r11
        cmpq    $257, %r11
        jnz     Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_recode_loop
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_recode)

// ----------------------------------------------------------------------------
// Local subroutine: checked mixed addition acc := acc + T or acc - T, where
// RDI points at an affine table whose entry i (at RDI + 64 * i) is (2 * i + 1)
// times some point, RSI is a nonzero odd digit d, and T is the entry
// (|d| - 1) / 2, subtracted if d < 0. All cases are handled (in variable
// time): the mixed addition gives z = 0 exactly when acc = T or acc = -T,
// and those two cases are distinguished by comparing the y coordinates.
// Only %rax, %rcx, %rdx, %rsi, %rdi and %r8 are modified here; the local
// subroutines called preserve %rbx, %rbp and %r12-r15.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_addchk)

Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_addchk:
        CFI_START

// Point at the table entry, RDI + 64 * (|d| >> 1)

        movq    %rsi, %rax
        negq    %rax
        cmovs   %rsi, %rax
        shrq    $1, %rax
        shlq    $6, %rax
        addq    %rax, %rdi

// Copy it to "tabent", with y replaced by p_sm2 - y if d < 0

        movq    (%rdi), %rax
        movq    %rax, TABENT_C(%rsp)
        movq    8(%rdi), %rax
        movq    %rax, TABENT_C+8(%rsp)
        movq    16(%rdi), %rax
        movq    %rax, TABENT_C+16(%rsp)
        movq    24(%rdi), %rax
        movq    %rax, TABENT_C+24(%rsp)
        movq    $0xffffffffffffffff, %rax
        subq    32(%rdi), %rax
        movq    $0xffffffff00000000, %rcx
        sbbq    40(%rdi), %rcx
        movq    $0xffffffffffffffff, %rdx
        sbbq    48(%rdi), %rdx
        movq    $0xfffffffeffffffff, %r8
        sbbq    56(%rdi), %r8
        testq   %rsi, %rsi
        cmovns  32(%rdi), %rax
        cmovns  40(%rdi), %rcx
        cmovns  48(%rdi), %rdx
        cmovns  56(%rdi), %r8
        movq    %rax, TABENT_C+32(%rsp)
        movq    %rcx, TABENT_C+40(%rsp)
        movq    %rdx, TABENT_C+48(%rsp)
        movq    %r8, TABENT_C+56(%rsp)

// Mixed addition tmp := acc + tabent

        leaq    TMP_C(%rsp), %rdi
        leaq    ACC_C(%rsp), %rsi
        leaq    TABENT_C(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjmixadd)

// If its z coordinate is nonzero, it is the sum: copy it to acc

        movq    TMP_C+64(%rsp), %rax
        orq     TMP_C+72(%rsp), %rax
        orq     TMP_C+80(%rsp), %rax
        orq     TMP_C+88(%rsp), %rax
        jnz     Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_addchk_copy

// Otherwise acc = T or acc = -T. If y(acc) = y(T) * z(acc)^3 then acc = T
// and the sum is 2 * acc, computed in place. Otherwise acc = -T and the sum
// is the point at infinity, which "tmp" already represents (z = 0).

        leaq    ZZ2_C(%rsp), %rdi
        leaq    ACC_C+64(%rsp), %rsi
        leaq    ACC_C+64(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    ZZ3_C(%rsp), %rdi
        leaq    ZZ2_C(%rsp), %rsi
        leaq    ACC_C+64(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        leaq    ZZ2_C(%rsp), %rdi
        leaq    TABENT_C+32(%rsp), %rsi
        leaq    ZZ3_C(%rsp), %rdx
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        movq    ZZ2_C(%rsp), %rax
        xorq    ACC_C+32(%rsp), %rax
        movq    ZZ2_C+8(%rsp), %rcx
        xorq    ACC_C+40(%rsp), %rcx
        movq    ZZ2_C+16(%rsp), %rdx
        xorq    ACC_C+48(%rsp), %rdx
        movq    ZZ2_C+24(%rsp), %r8
        xorq    ACC_C+56(%rsp), %r8
        orq     %rcx, %rax
        orq     %r8, %rdx
        orq     %rdx, %rax
        jnz     Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_addchk_copy

        leaq    ACC_C(%rsp), %rdi
        leaq    ACC_C(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjdouble)
        jmp     Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_addchk_end

Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_addchk_copy:
        movq    TMP_C(%rsp), %rax
        movq    %rax, ACC_C(%rsp)
        movq    TMP_C+8(%rsp), %rax
        movq    %rax, ACC_C+8(%rsp)
        movq    TMP_C+16(%rsp), %rax
        movq    %rax, ACC_C+16(%rsp)
        movq    TMP_C+24(%rsp), %rax
        movq    %rax, ACC_C+24(%rsp)
        movq    TMP_C+32(%rsp), %rax
        movq    %rax, ACC_C+32(%rsp)
        movq    TMP_C+40(%rsp), %rax
        movq    %rax, ACC_C+40(%rsp)
        movq    TMP_C+48(%rsp), %rax
        movq    %rax, ACC_C+48(%rsp)
        movq    TMP_C+56(%rsp), %rax
        movq    %rax, ACC_C+56(%rsp)
        movq    TMP_C+64(%rsp), %rax
        movq    %rax, ACC_C+64(%rsp)
        movq    TMP_C+72(%rsp), %rax
        movq    %rax, ACC_C+72(%rsp)
        movq    TMP_C+80(%rsp), %rax
        movq    %rax, ACC_C+80(%rsp)
        movq    TMP_C+88(%rsp), %rax
        movq    %rax, ACC_C+88(%rsp)

Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_addchk_end:
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_addchk)

// Local copies of subroutines. The point operations sm2_montjadd_alt and
// sm2_montjmixadd_alt are the library code with each field multiplication and
// squaring done by a call of the local copy of bignum_montmul_sm2_alt or
// bignum_montsqr_sm2_alt, followed by a reload of the pointers that the call
// overwrites; sm2_montjdouble_alt and the other subroutines are complete
// clones.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjadd)

Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjadd:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(240)
        movq    %rdi, 0xe0(%rsp)
        movq    %rsi, 0xe8(%rsp)
        movq    %rdx, %rbp
        leaq    (%rsp), %rdi
        leaq    0x40(%rsi), %rsi
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_sm2)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        leaq    0xa0(%rsp), %rdi
        leaq    0x40(%rbp), %rsi
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_sm2)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        leaq    0x20(%rsi), %rdx
        leaq    0xc0(%rsp), %rdi
        leaq    0x40(%rbp), %rsi
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        leaq    0x20(%rbp), %rdx
        leaq    0x20(%rsp), %rdi
        leaq    0x40(%rsi), %rsi
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        leaq    (%rbp), %rdx
        leaq    0x40(%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        leaq    (%rsi), %rdx
        leaq    0x80(%rsp), %rdi
        leaq    0xa0(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        leaq    0x20(%rsp), %rdx
        leaq    0x20(%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        leaq    0xc0(%rsp), %rdx
        leaq    0xc0(%rsp), %rdi
        leaq    0xa0(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        movq    0x40(%rsp), %rax
        subq    0x80(%rsp), %rax
        movq    0x48(%rsp), %rcx
        sbbq    0x88(%rsp), %rcx
        movq    0x50(%rsp), %r8
        sbbq    0x90(%rsp), %r8
        movq    0x58(%rsp), %r9
        sbbq    0x98(%rsp), %r9
        movq    $0xffffffff00000000, %r10
        sbbq    %r11, %r11
        andq    %r11, %r10
        movq    %r11, %rdx
        btr     $0x20, %rdx
        addq    %r11, %rax
        movq    %rax, 0xa0(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0xa8(%rsp)
        adcq    %r11, %r8
        movq    %r8, 0xb0(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0xb8(%rsp)
        movq    0x20(%rsp), %rax
        subq    0xc0(%rsp), %rax
        movq    0x28(%rsp), %rcx
        sbbq    0xc8(%rsp), %rcx
        movq    0x30(%rsp), %r8
        sbbq    0xd0(%rsp), %r8
        movq    0x38(%rsp), %r9
        sbbq    0xd8(%rsp), %r9
        movq    $0xffffffff00000000, %r10
        sbbq    %r11, %r11
        andq    %r11, %r10
        movq    %r11, %rdx
        btr     $0x20, %rdx
        addq    %r11, %rax
        movq    %rax, 0x20(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x28(%rsp)
        adcq    %r11, %r8
        movq    %r8, 0x30(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x38(%rsp)
        leaq    0x60(%rsp), %rdi
        leaq    0xa0(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_sm2)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        leaq    (%rsp), %rdi
        leaq    0x20(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_sm2)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        leaq    0x80(%rsp), %rdx
        leaq    0x80(%rsp), %rdi
        leaq    0x60(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        leaq    0x40(%rsp), %rdx
        leaq    0x40(%rsp), %rdi
        leaq    0x60(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        movq    (%rsp), %rax
        subq    0x80(%rsp), %rax
        movq    0x8(%rsp), %rcx
        sbbq    0x88(%rsp), %rcx
        movq    0x10(%rsp), %r8
        sbbq    0x90(%rsp), %r8
        movq    0x18(%rsp), %r9
        sbbq    0x98(%rsp), %r9
        movq    $0xffffffff00000000, %r10
        sbbq    %r11, %r11
        andq    %r11, %r10
        movq    %r11, %rdx
        btr     $0x20, %rdx
        addq    %r11, %rax
        movq    %rax, (%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x8(%rsp)
        adcq    %r11, %r8
        movq    %r8, 0x10(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x18(%rsp)
        movq    0x40(%rsp), %rax
        subq    0x80(%rsp), %rax
        movq    0x48(%rsp), %rcx
        sbbq    0x88(%rsp), %rcx
        movq    0x50(%rsp), %r8
        sbbq    0x90(%rsp), %r8
        movq    0x58(%rsp), %r9
        sbbq    0x98(%rsp), %r9
        movq    $0xffffffff00000000, %r10
        sbbq    %r11, %r11
        andq    %r11, %r10
        movq    %r11, %rdx
        btr     $0x20, %rdx
        addq    %r11, %rax
        movq    %rax, 0x60(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x68(%rsp)
        adcq    %r11, %r8
        movq    %r8, 0x70(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x78(%rsp)
        leaq    0x40(%rsi), %rdx
        leaq    0xa0(%rsp), %rdi
        leaq    0xa0(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        movq    (%rsp), %rax
        subq    0x40(%rsp), %rax
        movq    0x8(%rsp), %rcx
        sbbq    0x48(%rsp), %rcx
        movq    0x10(%rsp), %r8
        sbbq    0x50(%rsp), %r8
        movq    0x18(%rsp), %r9
        sbbq    0x58(%rsp), %r9
        movq    $0xffffffff00000000, %r10
        sbbq    %r11, %r11
        andq    %r11, %r10
        movq    %r11, %rdx
        btr     $0x20, %rdx
        addq    %r11, %rax
        movq    %rax, (%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x8(%rsp)
        adcq    %r11, %r8
        movq    %r8, 0x10(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x18(%rsp)
        movq    0x80(%rsp), %rax
        subq    (%rsp), %rax
        movq    0x88(%rsp), %rcx
        sbbq    0x8(%rsp), %rcx
        movq    0x90(%rsp), %r8
        sbbq    0x10(%rsp), %r8
        movq    0x98(%rsp), %r9
        sbbq    0x18(%rsp), %r9
        movq    $0xffffffff00000000, %r10
        sbbq    %r11, %r11
        andq    %r11, %r10
        movq    %r11, %rdx
        btr     $0x20, %rdx
        addq    %r11, %rax
        movq    %rax, 0x80(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x88(%rsp)
        adcq    %r11, %r8
        movq    %r8, 0x90(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x98(%rsp)
        leaq    0xc0(%rsp), %rdx
        leaq    0x60(%rsp), %rdi
        leaq    0x60(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        leaq    0x40(%rbp), %rdx
        leaq    0xa0(%rsp), %rdi
        leaq    0xa0(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        leaq    0x80(%rsp), %rdx
        leaq    0x80(%rsp), %rdi
        leaq    0x20(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        movq    0x80(%rsp), %rax
        subq    0x60(%rsp), %rax
        movq    0x88(%rsp), %rcx
        sbbq    0x68(%rsp), %rcx
        movq    0x90(%rsp), %r8
        sbbq    0x70(%rsp), %r8
        movq    0x98(%rsp), %r9
        sbbq    0x78(%rsp), %r9
        movq    $0xffffffff00000000, %r10
        sbbq    %r11, %r11
        andq    %r11, %r10
        movq    %r11, %rdx
        btr     $0x20, %rdx
        addq    %r11, %rax
        movq    %rax, 0x80(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x88(%rsp)
        adcq    %r11, %r8
        movq    %r8, 0x90(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x98(%rsp)
        movq    0x40(%rsi), %r8
        movq    0x48(%rsi), %r9
        movq    0x50(%rsi), %r10
        movq    0x58(%rsi), %r11
        movq    %r8, %rax
        movq    %r9, %rdx
        orq     %r10, %rax
        orq     %r11, %rdx
        orq     %rdx, %rax
        negq    %rax
        sbbq    %rax, %rax
        movq    0x40(%rbp), %r12
        movq    0x48(%rbp), %r13
        movq    0x50(%rbp), %r14
        movq    0x58(%rbp), %r15
        movq    %r12, %rbx
        movq    %r13, %rdx
        orq     %r14, %rbx
        orq     %r15, %rdx
        orq     %rdx, %rbx
        negq    %rbx
        sbbq    %rbx, %rbx
        cmpq    %rax, %rbx
        cmovbq  %r8, %r12
        cmovbq  %r9, %r13
        cmovbq  %r10, %r14
        cmovbq  %r11, %r15
        cmovzq  0xa0(%rsp), %r12
        cmovzq  0xa8(%rsp), %r13
        cmovzq  0xb0(%rsp), %r14
        cmovzq  0xb8(%rsp), %r15
        movq    (%rsp), %rax
        cmovbq  (%rsi), %rax
        cmovnbe (%rbp), %rax
        movq    0x8(%rsp), %rbx
        cmovbq  0x8(%rsi), %rbx
        cmovnbe 0x8(%rbp), %rbx
        movq    0x10(%rsp), %rcx
        cmovbq  0x10(%rsi), %rcx
        cmovnbe 0x10(%rbp), %rcx
        movq    0x18(%rsp), %rdx
        cmovbq  0x18(%rsi), %rdx
        cmovnbe 0x18(%rbp), %rdx
        movq    0x80(%rsp), %r8
        cmovbq  0x20(%rsi), %r8
        cmovnbe 0x20(%rbp), %r8
        movq    0x88(%rsp), %r9
        cmovbq  0x28(%rsi), %r9
        cmovnbe 0x28(%rbp), %r9
        movq    0x90(%rsp), %r10
        cmovbq  0x30(%rsi), %r10
        cmovnbe 0x30(%rbp), %r10
        movq    0x98(%rsp), %r11
        cmovbq  0x38(%rsi), %r11
        cmovnbe 0x38(%rbp), %r11
        movq    %rax, (%rdi)
        movq    %rbx, 0x8(%rdi)
        movq    %rcx, 0x10(%rdi)
        movq    %rdx, 0x18(%rdi)
        movq    %r8, 0x20(%rdi)
        movq    %r9, 0x28(%rdi)
        movq    %r10, 0x30(%rdi)
        movq    %r11, 0x38(%rdi)
        movq    %r12, 0x40(%rdi)
        movq    %r13, 0x48(%rdi)
        movq    %r14, 0x50(%rdi)
        movq    %r15, 0x58(%rdi)
        CFI_INC_RSP(240)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjdouble)

Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjdouble:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(192)
        movq    0x40(%rsi), %rax
        movq    %rax, %rbx
        mulq    %rax
        movq    %rax, %r8
        movq    %rdx, %r15
        movq    0x48(%rsi), %rax
        mulq    %rbx
        movq    %rax, %r9
        movq    %rdx, %r10
        movq    0x58(%rsi), %rax
        movq    %rax, %r13
        mulq    %rbx
        movq    %rax, %r11
        movq    %rdx, %r12
        movq    0x50(%rsi), %rax
        movq    %rax, %rbx
        mulq    %r13
        movq    %rax, %r13
        movq    %rdx, %r14
        movq    0x40(%rsi), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rcx, %rcx
        movq    0x48(%rsi), %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rcx, %rcx
        movq    0x58(%rsi), %rbx
        movq    0x48(%rsi), %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        xorl    %ecx, %ecx
        addq    %r9, %r9
        adcq    %r10, %r10
        adcq    %r11, %r11
        adcq    %r12, %r12
        adcq    %r13, %r13
        adcq    %r14, %r14
        adcq    %rcx, %rcx
        movq    0x48(%rsi), %rax
        mulq    %rax
        addq    %r15, %r9
        adcq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r15, %r15
        movq    0x50(%rsi), %rax
        mulq    %rax
        negq    %r15
        adcq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r15, %r15
        movq    0x58(%rsi), %rax
        mulq    %rax
        negq    %r15
        adcq    %rax, %r14
        adcq    %rcx, %rdx
        movq    %rdx, %r15
        movq    %r8, %rax
        shlq    $0x20, %rax
        movq    %r8, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r8, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r9
        sbbq    %rcx, %r10
        sbbq    %rdx, %r11
        sbbq    %rbx, %r8
        movq    %r9, %rax
        shlq    $0x20, %rax
        movq    %r9, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r9, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r10
        sbbq    %rcx, %r11
        sbbq    %rdx, %r8
        sbbq    %rbx, %r9
        movq    %r10, %rax
        shlq    $0x20, %rax
        movq    %r10, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r10, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r11
        sbbq    %rcx, %r8
        sbbq    %rdx, %r9
        sbbq    %rbx, %r10
        movq    %r11, %rax
        shlq    $0x20, %rax
        movq    %r11, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r11, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r8
        sbbq    %rcx, %r9
        sbbq    %rdx, %r10
        sbbq    %rbx, %r11
        xorl    %eax, %eax
        addq    %r8, %r12
        adcq    %r9, %r13
        adcq    %r10, %r14
        adcq    %r11, %r15
        adcq    %rax, %rax
        movl    $0x1, %ecx
        movl    $0xffffffff, %edx
        xorl    %ebx, %ebx
        addq    %r12, %rcx
        leaq    0x1(%rdx), %r11
        adcq    %r13, %rdx
        leaq    -0x1(%rbx), %r8
        adcq    %r14, %rbx
        adcq    %r15, %r11
        adcq    %rax, %r8
        cmovbq  %rcx, %r12
        cmovbq  %rdx, %r13
        cmovbq  %rbx, %r14
        cmovbq  %r11, %r15
        movq    %r12, (%rsp)
        movq    %r13, 0x8(%rsp)
        movq    %r14, 0x10(%rsp)
        movq    %r15, 0x18(%rsp)
        movq    0x20(%rsi), %rax
        movq    %rax, %rbx
        mulq    %rax
        movq    %rax, %r8
        movq    %rdx, %r15
        movq    0x28(%rsi), %rax
        mulq    %rbx
        movq    %rax, %r9
        movq    %rdx, %r10
        movq    0x38(%rsi), %rax
        movq    %rax, %r13
        mulq    %rbx
        movq    %rax, %r11
        movq    %rdx, %r12
        movq    0x30(%rsi), %rax
        movq    %rax, %rbx
        mulq    %r13
        movq    %rax, %r13
        movq    %rdx, %r14
        movq    0x20(%rsi), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rcx, %rcx
        movq    0x28(%rsi), %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rcx, %rcx
        movq    0x38(%rsi), %rbx
        movq    0x28(%rsi), %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        xorl    %ecx, %ecx
        addq    %r9, %r9
        adcq    %r10, %r10
        adcq    %r11, %r11
        adcq    %r12, %r12
        adcq    %r13, %r13
        adcq    %r14, %r14
        adcq    %rcx, %rcx
        movq    0x28(%rsi), %rax
        mulq    %rax
        addq    %r15, %r9
        adcq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r15, %r15
        movq    0x30(%rsi), %rax
        mulq    %rax
        negq    %r15
        adcq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r15, %r15
        movq    0x38(%rsi), %rax
        mulq    %rax
        negq    %r15
        adcq    %rax, %r14
        adcq    %rcx, %rdx
        movq    %rdx, %r15
        movq    %r8, %rax
        shlq    $0x20, %rax
        movq    %r8, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r8, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r9
        sbbq    %rcx, %r10
        sbbq    %rdx, %r11
        sbbq    %rbx, %r8
        movq    %r9, %rax
        shlq    $0x20, %rax
        movq    %r9, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r9, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r10
        sbbq    %rcx, %r11
        sbbq    %rdx, %r8
        sbbq    %rbx, %r9
        movq    %r10, %rax
        shlq    $0x20, %rax
        movq    %r10, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r10, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r11
        sbbq    %rcx, %r8
        sbbq    %rdx, %r9
        sbbq    %rbx, %r10
        movq    %r11, %rax
        shlq    $0x20, %rax
        movq    %r11, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r11, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r8
        sbbq    %rcx, %r9
        sbbq    %rdx, %r10
        sbbq    %rbx, %r11
        xorl    %eax, %eax
        addq    %r8, %r12
        adcq    %r9, %r13
        adcq    %r10, %r14
        adcq    %r11, %r15
        adcq    %rax, %rax
        movl    $0x1, %ecx
        movl    $0xffffffff, %edx
        xorl    %ebx, %ebx
        addq    %r12, %rcx
        leaq    0x1(%rdx), %r11
        adcq    %r13, %rdx
        leaq    -0x1(%rbx), %r8
        adcq    %r14, %rbx
        adcq    %r15, %r11
        adcq    %rax, %r8
        cmovbq  %rcx, %r12
        cmovbq  %rdx, %r13
        cmovbq  %rbx, %r14
        cmovbq  %r11, %r15
        movq    %r12, 0x20(%rsp)
        movq    %r13, 0x28(%rsp)
        movq    %r14, 0x30(%rsp)
        movq    %r15, 0x38(%rsp)
        movq    (%rsi), %rax
        subq    (%rsp), %rax
        movq    0x8(%rsi), %rcx
        sbbq    0x8(%rsp), %rcx
        movq    0x10(%rsi), %r8
        sbbq    0x10(%rsp), %r8
        movq    0x18(%rsi), %r9
        sbbq    0x18(%rsp), %r9
        movabsq $0xffffffff00000000, %r10
        sbbq    %r11, %r11
        andq    %r11, %r10
        movq    %r11, %rdx
        btr     $0x20, %rdx
        addq    %r11, %rax
        movq    %rax, 0x60(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x68(%rsp)
        adcq    %r11, %r8
        movq    %r8, 0x70(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x78(%rsp)
        movq    (%rsi), %rax
        addq    (%rsp), %rax
        movq    0x8(%rsi), %rcx
        adcq    0x8(%rsp), %rcx
        movq    0x10(%rsi), %r8
        adcq    0x10(%rsp), %r8
        movq    0x18(%rsi), %r9
        adcq    0x18(%rsp), %r9
        movabsq $0xffffffff00000000, %r10
        sbbq    %r11, %r11
        andq    %r11, %r10
        movq    %r11, %rdx
        btr     $0x20, %rdx
        subq    %r11, %rax
        movq    %rax, 0x40(%rsp)
        sbbq    %r10, %rcx
        movq    %rcx, 0x48(%rsp)
        sbbq    %r11, %r8
        movq    %r8, 0x50(%rsp)
        sbbq    %rdx, %r9
        movq    %r9, 0x58(%rsp)
        movq    0x40(%rsp), %rax
        mulq     0x60(%rsp)
        movq    %rax, %r8
        movq    %rdx, %r9
        xorq    %r10, %r10
        xorq    %r11, %r11
        movq    0x40(%rsp), %rax
        mulq     0x68(%rsp)
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    0x48(%rsp), %rax
        mulq     0x60(%rsp)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    %r11, %r11
        xorq    %r12, %r12
        movq    0x40(%rsp), %rax
        mulq     0x70(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    %r12, %r12
        movq    0x48(%rsp), %rax
        mulq     0x68(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0x50(%rsp), %rax
        mulq     0x60(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        xorq    %r13, %r13
        movq    0x40(%rsp), %rax
        mulq     0x78(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    %r13, %r13
        movq    0x48(%rsp), %rax
        mulq     0x70(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        movq    0x50(%rsp), %rax
        mulq     0x68(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        movq    0x58(%rsp), %rax
        mulq     0x60(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        xorq    %r14, %r14
        movq    0x48(%rsp), %rax
        mulq     0x78(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    %r14, %r14
        movq    0x50(%rsp), %rax
        mulq     0x70(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    0x58(%rsp), %rax
        mulq     0x68(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        xorq    %r15, %r15
        movq    0x50(%rsp), %rax
        mulq     0x78(%rsp)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    %r15, %r15
        movq    0x58(%rsp), %rax
        mulq     0x70(%rsp)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0x0, %r15
        movq    0x58(%rsp), %rax
        mulq     0x78(%rsp)
        addq    %rax, %r14
        adcq    %rdx, %r15
        movq    %r8, %rax
        shlq    $0x20, %rax
        movq    %r8, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r8, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r9
        sbbq    %rcx, %r10
        sbbq    %rdx, %r11
        sbbq    %rbx, %r8
        movq    %r9, %rax
        shlq    $0x20, %rax
        movq    %r9, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r9, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r10
        sbbq    %rcx, %r11
        sbbq    %rdx, %r8
        sbbq    %rbx, %r9
        movq    %r10, %rax
        shlq    $0x20, %rax
        movq    %r10, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r10, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r11
        sbbq    %rcx, %r8
        sbbq    %rdx, %r9
        sbbq    %rbx, %r10
        movq    %r11, %rax
        shlq    $0x20, %rax
        movq    %r11, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r11, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r8
        sbbq    %rcx, %r9
        sbbq    %rdx, %r10
        sbbq    %rbx, %r11
        xorl    %eax, %eax
        addq    %r8, %r12
        adcq    %r9, %r13
        adcq    %r10, %r14
        adcq    %r11, %r15
        adcq    %rax, %rax
        movl    $0x1, %ecx
        movl    $0xffffffff, %edx
        xorl    %ebx, %ebx
        addq    %r12, %rcx
        leaq    0x1(%rdx), %r11
        adcq    %r13, %rdx
        leaq    -0x1(%rbx), %r8
        adcq    %r14, %rbx
        adcq    %r15, %r11
        adcq    %rax, %r8
        cmovbq  %rcx, %r12
        cmovbq  %rdx, %r13
        cmovbq  %rbx, %r14
        cmovbq  %r11, %r15
        movq    %r12, 0x60(%rsp)
        movq    %r13, 0x68(%rsp)
        movq    %r14, 0x70(%rsp)
        movq    %r15, 0x78(%rsp)
        xorq    %r11, %r11
        movq    0x20(%rsi), %rax
        addq    0x40(%rsi), %rax
        movq    0x28(%rsi), %rcx
        adcq    0x48(%rsi), %rcx
        movq    0x30(%rsi), %r8
        adcq    0x50(%rsi), %r8
        movq    0x38(%rsi), %r9
        adcq    0x58(%rsi), %r9
        adcq    %r11, %r11
        subq    $0xffffffffffffffff, %rax
        movabsq $0xffffffff00000000, %r10
        sbbq    %r10, %rcx
        sbbq    $0xffffffffffffffff, %r8
        movabsq $0xfffffffeffffffff, %rdx
        sbbq    %rdx, %r9
        sbbq    $0x0, %r11
        andq    %r11, %r10
        andq    %r11, %rdx
        addq    %r11, %rax
        movq    %rax, 0x40(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x48(%rsp)
        adcq    %r11, %r8
        movq    %r8, 0x50(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x58(%rsp)
        movq    (%rsi), %rax
        mulq     0x20(%rsp)
        movq    %rax, %r8
        movq    %rdx, %r9
        xorq    %r10, %r10
        xorq    %r11, %r11
        movq    (%rsi), %rax
        mulq     0x28(%rsp)
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    0x8(%rsi), %rax
        mulq     0x20(%rsp)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    %r11, %r11
        xorq    %r12, %r12
        movq    (%rsi), %rax
        mulq     0x30(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    %r12, %r12
        movq    0x8(%rsi), %rax
        mulq     0x28(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0x10(%rsi), %rax
        mulq     0x20(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        xorq    %r13, %r13
        movq    (%rsi), %rax
        mulq     0x38(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    %r13, %r13
        movq    0x8(%rsi), %rax
        mulq     0x30(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        movq    0x10(%rsi), %rax
        mulq     0x28(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        movq    0x18(%rsi), %rax
        mulq     0x20(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        xorq    %r14, %r14
        movq    0x8(%rsi), %rax
        mulq     0x38(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    %r14, %r14
        movq    0x10(%rsi), %rax
        mulq     0x30(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    0x18(%rsi), %rax
        mulq     0x28(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        xorq    %r15, %r15
        movq    0x10(%rsi), %rax
        mulq     0x38(%rsp)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    %r15, %r15
        movq    0x18(%rsi), %rax
        mulq     0x30(%rsp)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0x0, %r15
        movq    0x18(%rsi), %rax
        mulq     0x38(%rsp)
        addq    %rax, %r14
        adcq    %rdx, %r15
        movq    %r8, %rax
        shlq    $0x20, %rax
        movq    %r8, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r8, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r9
        sbbq    %rcx, %r10
        sbbq    %rdx, %r11
        sbbq    %rbx, %r8
        movq    %r9, %rax
        shlq    $0x20, %rax
        movq    %r9, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r9, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r10
        sbbq    %rcx, %r11
        sbbq    %rdx, %r8
        sbbq    %rbx, %r9
        movq    %r10, %rax
        shlq    $0x20, %rax
        movq    %r10, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r10, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r11
        sbbq    %rcx, %r8
        sbbq    %rdx, %r9
        sbbq    %rbx, %r10
        movq    %r11, %rax
        shlq    $0x20, %rax
        movq    %r11, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r11, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r8
        sbbq    %rcx, %r9
        sbbq    %rdx, %r10
        sbbq    %rbx, %r11
        xorl    %eax, %eax
        addq    %r8, %r12
        adcq    %r9, %r13
        adcq    %r10, %r14
        adcq    %r11, %r15
        adcq    %rax, %rax
        movl    $0x1, %ecx
        movl    $0xffffffff, %edx
        xorl    %ebx, %ebx
        addq    %r12, %rcx
        leaq    0x1(%rdx), %r11
        adcq    %r13, %rdx
        leaq    -0x1(%rbx), %r8
        adcq    %r14, %rbx
        adcq    %r15, %r11
        adcq    %rax, %r8
        cmovbq  %rcx, %r12
        cmovbq  %rdx, %r13
        cmovbq  %rbx, %r14
        cmovbq  %r11, %r15
        movq    %r12, 0x80(%rsp)
        movq    %r13, 0x88(%rsp)
        movq    %r14, 0x90(%rsp)
        movq    %r15, 0x98(%rsp)
        movq    0x60(%rsp), %rax
        movq    %rax, %rbx
        mulq    %rax
        movq    %rax, %r8
        movq    %rdx, %r15
        movq    0x68(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r9
        movq    %rdx, %r10
        movq    0x78(%rsp), %rax
        movq    %rax, %r13
        mulq    %rbx
        movq    %rax, %r11
        movq    %rdx, %r12
        movq    0x70(%rsp), %rax
        movq    %rax, %rbx
        mulq    %r13
        movq    %rax, %r13
        movq    %rdx, %r14
        movq    0x60(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rcx, %rcx
        movq    0x68(%rsp), %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rcx, %rcx
        movq    0x78(%rsp), %rbx
        movq    0x68(%rsp), %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        xorl    %ecx, %ecx
        addq    %r9, %r9
        adcq    %r10, %r10
        adcq    %r11, %r11
        adcq    %r12, %r12
        adcq    %r13, %r13
        adcq    %r14, %r14
        adcq    %rcx, %rcx
        movq    0x68(%rsp), %rax
        mulq    %rax
        addq    %r15, %r9
        adcq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r15, %r15
        movq    0x70(%rsp), %rax
        mulq    %rax
        negq    %r15
        adcq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r15, %r15
        movq    0x78(%rsp), %rax
        mulq    %rax
        negq    %r15
        adcq    %rax, %r14
        adcq    %rcx, %rdx
        movq    %rdx, %r15
        movq    %r8, %rax
        shlq    $0x20, %rax
        movq    %r8, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r8, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r9
        sbbq    %rcx, %r10
        sbbq    %rdx, %r11
        sbbq    %rbx, %r8
        movq    %r9, %rax
        shlq    $0x20, %rax
        movq    %r9, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r9, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r10
        sbbq    %rcx, %r11
        sbbq    %rdx, %r8
        sbbq    %rbx, %r9
        movq    %r10, %rax
        shlq    $0x20, %rax
        movq    %r10, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r10, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r11
        sbbq    %rcx, %r8
        sbbq    %rdx, %r9
        sbbq    %rbx, %r10
        movq    %r11, %rax
        shlq    $0x20, %rax
        movq    %r11, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r11, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r8
        sbbq    %rcx, %r9
        sbbq    %rdx, %r10
        sbbq    %rbx, %r11
        xorl    %eax, %eax
        addq    %r8, %r12
        adcq    %r9, %r13
        adcq    %r10, %r14
        adcq    %r11, %r15
        adcq    %rax, %rax
        movl    $0x1, %ecx
        movl    $0xffffffff, %edx
        xorl    %ebx, %ebx
        addq    %r12, %rcx
        leaq    0x1(%rdx), %r11
        adcq    %r13, %rdx
        leaq    -0x1(%rbx), %r8
        adcq    %r14, %rbx
        adcq    %r15, %r11
        adcq    %rax, %r8
        cmovbq  %rcx, %r12
        cmovbq  %rdx, %r13
        cmovbq  %rbx, %r14
        cmovbq  %r11, %r15
        movq    %r12, 0xa0(%rsp)
        movq    %r13, 0xa8(%rsp)
        movq    %r14, 0xb0(%rsp)
        movq    %r15, 0xb8(%rsp)
        movq    0x40(%rsp), %rax
        movq    %rax, %rbx
        mulq    %rax
        movq    %rax, %r8
        movq    %rdx, %r15
        movq    0x48(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r9
        movq    %rdx, %r10
        movq    0x58(%rsp), %rax
        movq    %rax, %r13
        mulq    %rbx
        movq    %rax, %r11
        movq    %rdx, %r12
        movq    0x50(%rsp), %rax
        movq    %rax, %rbx
        mulq    %r13
        movq    %rax, %r13
        movq    %rdx, %r14
        movq    0x40(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rcx, %rcx
        movq    0x48(%rsp), %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rcx, %rcx
        movq    0x58(%rsp), %rbx
        movq    0x48(%rsp), %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        xorl    %ecx, %ecx
        addq    %r9, %r9
        adcq    %r10, %r10
        adcq    %r11, %r11
        adcq    %r12, %r12
        adcq    %r13, %r13
        adcq    %r14, %r14
        adcq    %rcx, %rcx
        movq    0x48(%rsp), %rax
        mulq    %rax
        addq    %r15, %r9
        adcq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r15, %r15
        movq    0x50(%rsp), %rax
        mulq    %rax
        negq    %r15
        adcq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r15, %r15
        movq    0x58(%rsp), %rax
        mulq    %rax
        negq    %r15
        adcq    %rax, %r14
        adcq    %rcx, %rdx
        movq    %rdx, %r15
        movq    %r8, %rax
        shlq    $0x20, %rax
        movq    %r8, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r8, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r9
        sbbq    %rcx, %r10
        sbbq    %rdx, %r11
        sbbq    %rbx, %r8
        movq    %r9, %rax
        shlq    $0x20, %rax
        movq    %r9, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r9, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r10
        sbbq    %rcx, %r11
        sbbq    %rdx, %r8
        sbbq    %rbx, %r9
        movq    %r10, %rax
        shlq    $0x20, %rax
        movq    %r10, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r10, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r11
        sbbq    %rcx, %r8
        sbbq    %rdx, %r9
        sbbq    %rbx, %r10
        movq    %r11, %rax
        shlq    $0x20, %rax
        movq    %r11, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r11, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r8
        sbbq    %rcx, %r9
        sbbq    %rdx, %r10
        sbbq    %rbx, %r11
        xorl    %eax, %eax
        addq    %r8, %r12
        adcq    %r9, %r13
        adcq    %r10, %r14
        adcq    %r11, %r15
        adcq    %rax, %rax
        movl    $0x1, %ecx
        movl    $0xffffffff, %edx
        xorl    %ebx, %ebx
        addq    %r12, %rcx
        leaq    0x1(%rdx), %r11
        adcq    %r13, %rdx
        leaq    -0x1(%rbx), %r8
        adcq    %r14, %rbx
        adcq    %r15, %r11
        adcq    %rax, %r8
        cmovbq  %rcx, %r12
        cmovbq  %rdx, %r13
        cmovbq  %rbx, %r14
        cmovbq  %r11, %r15
        movq    %r12, 0x40(%rsp)
        movq    %r13, 0x48(%rsp)
        movq    %r14, 0x50(%rsp)
        movq    %r15, 0x58(%rsp)
        movq    $0xffffffffffffffff, %r9
        movq    %r9, %r11
        subq    0xa0(%rsp), %r9
        movabsq $0xffffffff00000000, %r10
        sbbq    0xa8(%rsp), %r10
        sbbq    0xb0(%rsp), %r11
        movabsq $0xfffffffeffffffff, %r12
        sbbq    0xb8(%rsp), %r12
        movq    $0x9, %rcx
        movq    %r9, %rax
        mulq    %rcx
        movq    %rax, %r8
        movq    %rdx, %r9
        movq    %r10, %rax
        xorl    %r10d, %r10d
        mulq    %rcx
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    %r11, %rax
        xorl    %r11d, %r11d
        mulq    %rcx
        addq    %rax, %r10
        adcq    %rdx, %r11
        movq    %r12, %rax
        xorl    %r12d, %r12d
        mulq    %rcx
        addq    %rax, %r11
        adcq    %rdx, %r12
        movl    $0xc, %ecx
        movq    0x80(%rsp), %rax
        mulq    %rcx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %rbx, %rbx
        movq    0x88(%rsp), %rax
        mulq    %rcx
        subq    %rbx, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %rbx, %rbx
        movq    0x90(%rsp), %rax
        mulq    %rcx
        subq    %rbx, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rbx, %rbx
        movq    0x98(%rsp), %rax
        mulq    %rcx
        subq    %rbx, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        leaq    0x1(%r12), %rdx
        movq    %rdx, %rax
        shlq    $0x20, %rax
        movq    %rax, %rcx
        subq    %rdx, %rax
        addq    %rdx, %r8
        adcq    %rax, %r9
        adcq    $0x0, %r10
        adcq    %rcx, %r11
        sbbq    %rdx, %rdx
        notq    %rdx
        movabsq $0xffffffff00000000, %rax
        andq    %rdx, %rax
        movq    %rdx, %rcx
        btr     $0x20, %rcx
        addq    %rdx, %r8
        movq    %r8, 0xa0(%rsp)
        adcq    %rax, %r9
        movq    %r9, 0xa8(%rsp)
        adcq    %rdx, %r10
        movq    %r10, 0xb0(%rsp)
        adcq    %rcx, %r11
        movq    %r11, 0xb8(%rsp)
        movq    0x40(%rsp), %rax
        subq    (%rsp), %rax
        movq    0x48(%rsp), %rcx
        sbbq    0x8(%rsp), %rcx
        movq    0x50(%rsp), %r8
        sbbq    0x10(%rsp), %r8
        movq    0x58(%rsp), %r9
        sbbq    0x18(%rsp), %r9
        movabsq $0xffffffff00000000, %r10
        sbbq    %r11, %r11
        andq    %r11, %r10
        movq    %r11, %rdx
        btr     $0x20, %rdx
        addq    %r11, %rax
        movq    %rax, 0x40(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x48(%rsp)
        adcq    %r11, %r8
        movq    %r8, 0x50(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x58(%rsp)
        movq    0x20(%rsp), %rax
        movq    %rax, %rbx
        mulq    %rax
        movq    %rax, %r8
        movq    %rdx, %r15
        movq    0x28(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r9
        movq    %rdx, %r10
        movq    0x38(%rsp), %rax
        movq    %rax, %r13
        mulq    %rbx
        movq    %rax, %r11
        movq    %rdx, %r12
        movq    0x30(%rsp), %rax
        movq    %rax, %rbx
        mulq    %r13
        movq    %rax, %r13
        movq    %rdx, %r14
        movq    0x20(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rcx, %rcx
        movq    0x28(%rsp), %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rcx, %rcx
        movq    0x38(%rsp), %rbx
        movq    0x28(%rsp), %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        xorl    %ecx, %ecx
        addq    %r9, %r9
        adcq    %r10, %r10
        adcq    %r11, %r11
        adcq    %r12, %r12
        adcq    %r13, %r13
        adcq    %r14, %r14
        adcq    %rcx, %rcx
        movq    0x28(%rsp), %rax
        mulq    %rax
        addq    %r15, %r9
        adcq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r15, %r15
        movq    0x30(%rsp), %rax
        mulq    %rax
        negq    %r15
        adcq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r15, %r15
        movq    0x38(%rsp), %rax
        mulq    %rax
        negq    %r15
        adcq    %rax, %r14
        adcq    %rcx, %rdx
        movq    %rdx, %r15
        movq    %r8, %rax
        shlq    $0x20, %rax
        movq    %r8, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r8, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r9
        sbbq    %rcx, %r10
        sbbq    %rdx, %r11
        sbbq    %rbx, %r8
        movq    %r9, %rax
        shlq    $0x20, %rax
        movq    %r9, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r9, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r10
        sbbq    %rcx, %r11
        sbbq    %rdx, %r8
        sbbq    %rbx, %r9
        movq    %r10, %rax
        shlq    $0x20, %rax
        movq    %r10, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r10, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r11
        sbbq    %rcx, %r8
        sbbq    %rdx, %r9
        sbbq    %rbx, %r10
        movq    %r11, %rax
        shlq    $0x20, %rax
        movq    %r11, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r11, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r8
        sbbq    %rcx, %r9
        sbbq    %rdx, %r10
        sbbq    %rbx, %r11
        xorl    %eax, %eax
        addq    %r8, %r12
        adcq    %r9, %r13
        adcq    %r10, %r14
        adcq    %r11, %r15
        adcq    %rax, %rax
        movl    $0x1, %ecx
        movl    $0xffffffff, %edx
        xorl    %ebx, %ebx
        addq    %r12, %rcx
        leaq    0x1(%rdx), %r11
        adcq    %r13, %rdx
        leaq    -0x1(%rbx), %r8
        adcq    %r14, %rbx
        adcq    %r15, %r11
        adcq    %rax, %r8
        cmovbq  %rcx, %r12
        cmovbq  %rdx, %r13
        cmovbq  %rbx, %r14
        cmovbq  %r11, %r15
        movq    %r12, (%rsp)
        movq    %r13, 0x8(%rsp)
        movq    %r14, 0x10(%rsp)
        movq    %r15, 0x18(%rsp)
        movq    0xa0(%rsp), %rax
        mulq     0x60(%rsp)
        movq    %rax, %r8
        movq    %rdx, %r9
        xorq    %r10, %r10
        xorq    %r11, %r11
        movq    0xa0(%rsp), %rax
        mulq     0x68(%rsp)
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    0xa8(%rsp), %rax
        mulq     0x60(%rsp)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    %r11, %r11
        xorq    %r12, %r12
        movq    0xa0(%rsp), %rax
        mulq     0x70(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    %r12, %r12
        movq    0xa8(%rsp), %rax
        mulq     0x68(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0xb0(%rsp), %rax
        mulq     0x60(%rsp)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        xorq    %r13, %r13
        movq    0xa0(%rsp), %rax
        mulq     0x78(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    %r13, %r13
        movq    0xa8(%rsp), %rax
        mulq     0x70(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        movq    0xb0(%rsp), %rax
        mulq     0x68(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        movq    0xb8(%rsp), %rax
        mulq     0x60(%rsp)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        xorq    %r14, %r14
        movq    0xa8(%rsp), %rax
        mulq     0x78(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    %r14, %r14
        movq    0xb0(%rsp), %rax
        mulq     0x70(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    0xb8(%rsp), %rax
        mulq     0x68(%rsp)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        xorq    %r15, %r15
        movq    0xb0(%rsp), %rax
        mulq     0x78(%rsp)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    %r15, %r15
        movq    0xb8(%rsp), %rax
        mulq     0x70(%rsp)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0x0, %r15
        movq    0xb8(%rsp), %rax
        mulq     0x78(%rsp)
        addq    %rax, %r14
        adcq    %rdx, %r15
        movq    %r8, %rax
        shlq    $0x20, %rax
        movq    %r8, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r8, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r9
        sbbq    %rcx, %r10
        sbbq    %rdx, %r11
        sbbq    %rbx, %r8
        movq    %r9, %rax
        shlq    $0x20, %rax
        movq    %r9, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r9, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r10
        sbbq    %rcx, %r11
        sbbq    %rdx, %r8
        sbbq    %rbx, %r9
        movq    %r10, %rax
        shlq    $0x20, %rax
        movq    %r10, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r10, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r11
        sbbq    %rcx, %r8
        sbbq    %rdx, %r9
        sbbq    %rbx, %r10
        movq    %r11, %rax
        shlq    $0x20, %rax
        movq    %r11, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r11, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r8
        sbbq    %rcx, %r9
        sbbq    %rdx, %r10
        sbbq    %rbx, %r11
        xorl    %eax, %eax
        addq    %r8, %r12
        adcq    %r9, %r13
        adcq    %r10, %r14
        adcq    %r11, %r15
        adcq    %rax, %rax
        movl    $0x1, %ecx
        movl    $0xffffffff, %edx
        xorl    %ebx, %ebx
        addq    %r12, %rcx
        leaq    0x1(%rdx), %r11
        adcq    %r13, %rdx
        leaq    -0x1(%rbx), %r8
        adcq    %r14, %rbx
        adcq    %r15, %r11
        adcq    %rax, %r8
        cmovbq  %rcx, %r12
        cmovbq  %rdx, %r13
        cmovbq  %rbx, %r14
        cmovbq  %r11, %r15
        movq    %r12, 0x60(%rsp)
        movq    %r13, 0x68(%rsp)
        movq    %r14, 0x70(%rsp)
        movq    %r15, 0x78(%rsp)
        movq    0x40(%rsp), %rax
        subq    0x20(%rsp), %rax
        movq    0x48(%rsp), %rcx
        sbbq    0x28(%rsp), %rcx
        movq    0x50(%rsp), %r8
        sbbq    0x30(%rsp), %r8
        movq    0x58(%rsp), %r9
        sbbq    0x38(%rsp), %r9
        movabsq $0xffffffff00000000, %r10
        sbbq    %r11, %r11
        andq    %r11, %r10
        movq    %r11, %rdx
        btr     $0x20, %rdx
        addq    %r11, %rax
        movq    %rax, 0x40(%rdi)
        adcq    %r10, %rcx
        movq    %rcx, 0x48(%rdi)
        adcq    %r11, %r8
        movq    %r8, 0x50(%rdi)
        adcq    %rdx, %r9
        movq    %r9, 0x58(%rdi)
        movq    0x98(%rsp), %r11
        movq    %r11, %rdx
        movq    0x90(%rsp), %r10
        shldq   $0x2, %r10, %r11
        movq    0x88(%rsp), %r9
        shldq   $0x2, %r9, %r10
        movq    0x80(%rsp), %r8
        shldq   $0x2, %r8, %r9
        shlq    $0x2, %r8
        shrq    $0x3e, %rdx
        addq    $0x1, %rdx
        subq    0xa0(%rsp), %r8
        sbbq    0xa8(%rsp), %r9
        sbbq    0xb0(%rsp), %r10
        sbbq    0xb8(%rsp), %r11
        sbbq    $0x0, %rdx
        movq    %rdx, %rax
        shlq    $0x20, %rax
        movq    %rax, %rcx
        subq    %rdx, %rax
        addq    %rdx, %r8
        adcq    %rax, %r9
        adcq    $0x0, %r10
        adcq    %rcx, %r11
        sbbq    %rdx, %rdx
        notq    %rdx
        movabsq $0xffffffff00000000, %rax
        andq    %rdx, %rax
        movq    %rdx, %rcx
        btr     $0x20, %rcx
        addq    %rdx, %r8
        movq    %r8, (%rdi)
        adcq    %rax, %r9
        movq    %r9, 0x8(%rdi)
        adcq    %rdx, %r10
        movq    %r10, 0x10(%rdi)
        adcq    %rcx, %r11
        movq    %r11, 0x18(%rdi)
        movq    $0xffffffffffffffff, %r8
        movq    %r8, %r10
        subq    (%rsp), %r8
        movabsq $0xffffffff00000000, %r9
        sbbq    0x8(%rsp), %r9
        sbbq    0x10(%rsp), %r10
        movabsq $0xfffffffeffffffff, %r11
        sbbq    0x18(%rsp), %r11
        movq    %r11, %r12
        shldq   $0x3, %r10, %r11
        shldq   $0x3, %r9, %r10
        shldq   $0x3, %r8, %r9
        shlq    $0x3, %r8
        shrq    $0x3d, %r12
        movl    $0x3, %ecx
        movq    0x60(%rsp), %rax
        mulq    %rcx
        addq    %rax, %r8
        adcq    %rdx, %r9
        sbbq    %rbx, %rbx
        movq    0x68(%rsp), %rax
        mulq    %rcx
        subq    %rbx, %rdx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %rbx, %rbx
        movq    0x70(%rsp), %rax
        mulq    %rcx
        subq    %rbx, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rbx, %rbx
        movq    0x78(%rsp), %rax
        mulq    %rcx
        subq    %rbx, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        leaq    0x1(%r12), %rdx
        movq    %rdx, %rax
        shlq    $0x20, %rax
        movq    %rax, %rcx
        subq    %rdx, %rax
        addq    %rdx, %r8
        adcq    %rax, %r9
        adcq    $0x0, %r10
        adcq    %rcx, %r11
        sbbq    %rdx, %rdx
        notq    %rdx
        movabsq $0xffffffff00000000, %rax
        andq    %rdx, %rax
        movq    %rdx, %rcx
        btr     $0x20, %rcx
        addq    %rdx, %r8
        movq    %r8, 0x20(%rdi)
        adcq    %rax, %r9
        movq    %r9, 0x28(%rdi)
        adcq    %rdx, %r10
        movq    %r10, 0x30(%rdi)
        adcq    %rcx, %r11
        movq    %r11, 0x38(%rdi)
        CFI_INC_RSP(192)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjdouble)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjmixadd)

Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjmixadd:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(208)
        movq    %rdi, 0xc0(%rsp)
        movq    %rsi, 0xc8(%rsp)
        movq    %rdx, %rbp
        leaq    (%rsp), %rdi
        leaq    0x40(%rsi), %rsi
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_sm2)
        movq    0xc0(%rsp), %rdi
        movq    0xc8(%rsp), %rsi
        leaq    0x20(%rbp), %rdx
        leaq    0x20(%rsp), %rdi
        leaq    0x40(%rsi), %rsi
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        movq    0xc0(%rsp), %rdi
        movq    0xc8(%rsp), %rsi
        leaq    (%rbp), %rdx
        leaq    0x40(%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        movq    0xc0(%rsp), %rdi
        movq    0xc8(%rsp), %rsi
        leaq    0x20(%rsp), %rdx
        leaq    0x20(%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        movq    0xc0(%rsp), %rdi
        movq    0xc8(%rsp), %rsi
        movq    0x40(%rsp), %rax
        subq    (%rsi), %rax
        movq    0x48(%rsp), %rcx
        sbbq    0x8(%rsi), %rcx
        movq    0x50(%rsp), %r8
        sbbq    0x10(%rsi), %r8
        movq    0x58(%rsp), %r9
        sbbq    0x18(%rsi), %r9
        movq    $0xffffffff00000000, %r10
        sbbq    %r11, %r11
        andq    %r11, %r10
        movq    %r11, %rdx
        btr     $0x20, %rdx
        addq    %r11, %rax
        movq    %rax, 0xa0(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0xa8(%rsp)
        adcq    %r11, %r8
        movq    %r8, 0xb0(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0xb8(%rsp)
        movq    0x20(%rsp), %rax
        subq    0x20(%rsi), %rax
        movq    0x28(%rsp), %rcx
        sbbq    0x28(%rsi), %rcx
        movq    0x30(%rsp), %r8
        sbbq    0x30(%rsi), %r8
        movq    0x38(%rsp), %r9
        sbbq    0x38(%rsi), %r9
        movq    $0xffffffff00000000, %r10
        sbbq    %r11, %r11
        andq    %r11, %r10
        movq    %r11, %rdx
        btr     $0x20, %rdx
        addq    %r11, %rax
        movq    %rax, 0x20(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x28(%rsp)
        adcq    %r11, %r8
        movq    %r8, 0x30(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x38(%rsp)
        leaq    0x60(%rsp), %rdi
        leaq    0xa0(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_sm2)
        movq    0xc0(%rsp), %rdi
        movq    0xc8(%rsp), %rsi
        leaq    (%rsp), %rdi
        leaq    0x20(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_sm2)
        movq    0xc0(%rsp), %rdi
        movq    0xc8(%rsp), %rsi
        leaq    (%rsi), %rdx
        leaq    0x80(%rsp), %rdi
        leaq    0x60(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        movq    0xc0(%rsp), %rdi
        movq    0xc8(%rsp), %rsi
        leaq    0x40(%rsp), %rdx
        leaq    0x40(%rsp), %rdi
        leaq    0x60(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        movq    0xc0(%rsp), %rdi
        movq    0xc8(%rsp), %rsi
        movq    (%rsp), %rax
        subq    0x80(%rsp), %rax
        movq    0x8(%rsp), %rcx
        sbbq    0x88(%rsp), %rcx
        movq    0x10(%rsp), %r8
        sbbq    0x90(%rsp), %r8
        movq    0x18(%rsp), %r9
        sbbq    0x98(%rsp), %r9
        movq    $0xffffffff00000000, %r10
        sbbq    %r11, %r11
        andq    %r11, %r10
        movq    %r11, %rdx
        btr     $0x20, %rdx
        addq    %r11, %rax
        movq    %rax, (%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x8(%rsp)
        adcq    %r11, %r8
        movq    %r8, 0x10(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x18(%rsp)
        movq    0x40(%rsp), %rax
        subq    0x80(%rsp), %rax
        movq    0x48(%rsp), %rcx
        sbbq    0x88(%rsp), %rcx
        movq    0x50(%rsp), %r8
        sbbq    0x90(%rsp), %r8
        movq    0x58(%rsp), %r9
        sbbq    0x98(%rsp), %r9
        movq    $0xffffffff00000000, %r10
        sbbq    %r11, %r11
        andq    %r11, %r10
        movq    %r11, %rdx
        btr     $0x20, %rdx
        addq    %r11, %rax
        movq    %rax, 0x60(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x68(%rsp)
        adcq    %r11, %r8
        movq    %r8, 0x70(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x78(%rsp)
        leaq    0x40(%rsi), %rdx
        leaq    0xa0(%rsp), %rdi
        leaq    0xa0(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        movq    0xc0(%rsp), %rdi
        movq    0xc8(%rsp), %rsi
        movq    (%rsp), %rax
        subq    0x40(%rsp), %rax
        movq    0x8(%rsp), %rcx
        sbbq    0x48(%rsp), %rcx
        movq    0x10(%rsp), %r8
        sbbq    0x50(%rsp), %r8
        movq    0x18(%rsp), %r9
        sbbq    0x58(%rsp), %r9
        movq    $0xffffffff00000000, %r10
        sbbq    %r11, %r11
        andq    %r11, %r10
        movq    %r11, %rdx
        btr     $0x20, %rdx
        addq    %r11, %rax
        movq    %rax, (%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x8(%rsp)
        adcq    %r11, %r8
        movq    %r8, 0x10(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x18(%rsp)
        movq    0x80(%rsp), %rax
        subq    (%rsp), %rax
        movq    0x88(%rsp), %rcx
        sbbq    0x8(%rsp), %rcx
        movq    0x90(%rsp), %r8
        sbbq    0x10(%rsp), %r8
        movq    0x98(%rsp), %r9
        sbbq    0x18(%rsp), %r9
        movq    $0xffffffff00000000, %r10
        sbbq    %r11, %r11
        andq    %r11, %r10
        movq    %r11, %rdx
        btr     $0x20, %rdx
        addq    %r11, %rax
        movq    %rax, 0x80(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x88(%rsp)
        adcq    %r11, %r8
        movq    %r8, 0x90(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x98(%rsp)
        leaq    0x20(%rsi), %rdx
        leaq    0x60(%rsp), %rdi
        leaq    0x60(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        movq    0xc0(%rsp), %rdi
        movq    0xc8(%rsp), %rsi
        leaq    0x80(%rsp), %rdx
        leaq    0x80(%rsp), %rdi
        leaq    0x20(%rsp), %rsi
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        movq    0xc0(%rsp), %rdi
        movq    0xc8(%rsp), %rsi
        movq    0x80(%rsp), %rax
        subq    0x60(%rsp), %rax
        movq    0x88(%rsp), %rcx
        sbbq    0x68(%rsp), %rcx
        movq    0x90(%rsp), %r8
        sbbq    0x70(%rsp), %r8
        movq    0x98(%rsp), %r9
        sbbq    0x78(%rsp), %r9
        movq    $0xffffffff00000000, %r10
        sbbq    %r11, %r11
        andq    %r11, %r10
        movq    %r11, %rdx
        btr     $0x20, %rdx
        addq    %r11, %rax
        movq    %rax, 0x80(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x88(%rsp)
        adcq    %r11, %r8
        movq    %r8, 0x90(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x98(%rsp)
        movq    0x40(%rsi), %rax
        movq    0x48(%rsi), %rdx
        orq     0x50(%rsi), %rax
        orq     0x58(%rsi), %rdx
        orq     %rdx, %rax
        movq    (%rsp), %r8
        movq    (%rbp), %rax
        cmovzq  %rax, %r8
        movq    0x8(%rsp), %r9
        movq    0x8(%rbp), %rax
        cmovzq  %rax, %r9
        movq    0x10(%rsp), %r10
        movq    0x10(%rbp), %rax
        cmovzq  %rax, %r10
        movq    0x18(%rsp), %r11
        movq    0x18(%rbp), %rax
        cmovzq  %rax, %r11
        movq    0x80(%rsp), %r12
        movq    0x20(%rbp), %rax
        cmovzq  %rax, %r12
        movq    0x88(%rsp), %r13
        movq    0x28(%rbp), %rax
        cmovzq  %rax, %r13
        movq    0x90(%rsp), %r14
        movq    0x30(%rbp), %rax
        cmovzq  %rax, %r14
        movq    0x98(%rsp), %r15
        movq    0x38(%rbp), %rax
        cmovzq  %rax, %r15
        movq    %r8, (%rdi)
        movq    %r9, 0x8(%rdi)
        movq    %r10, 0x10(%rdi)
        movq    %r11, 0x18(%rdi)
        movq    %r12, 0x20(%rdi)
        movq    %r13, 0x28(%rdi)
        movq    %r14, 0x30(%rdi)
        movq    %r15, 0x38(%rdi)
        movq    0xa0(%rsp), %r8
        movq    0xa8(%rsp), %r9
        movq    0xb0(%rsp), %r10
        movq    0xb8(%rsp), %r11
        movl    $1, %eax
        cmovzq  %rax, %r8
        movl    $0x00000000ffffffff, %eax
        cmovzq  %rax, %r9
        movl    $0, %eax
        cmovzq  %rax, %r10
        movq    $0x0000000100000000, %rax
        cmovzq  %rax, %r11
        movq    %r8, 0x40(%rdi)
        movq    %r9, 0x48(%rdi)
        movq    %r10, 0x50(%rdi)
        movq    %r11, 0x58(%rdi)
        CFI_INC_RSP(208)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjmixadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montinv_sm2)

Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montinv_sm2:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(240)
        movq    %rdi, 0xe0(%rsp)
        xorl    %ebp, %ebp
        leaq    -0x1(%rbp), %rax
        movl    $0xffffffff, %ebx
        notq    %rbx
        movq    %rax, %rcx
        movq    %rax, %rdx
        btr     $0x20, %rdx
        movq    %rax, (%rsp)
        movq    %rbx, 0x8(%rsp)
        movq    %rcx, 0x10(%rsp)
        movq    %rdx, 0x18(%rsp)
        movq    %rbp, 0x20(%rsp)
        movq    (%rsi), %r8
        movq    0x8(%rsi), %r9
        movq    0x10(%rsi), %r10
        movq    0x18(%rsi), %r11
        movl    $0x1, %eax
        notq    %rbx
        xorl    %ecx, %ecx
        notq    %rdx
        addq    %r8, %rax
        adcq    %r9, %rbx
        adcq    %r10, %rcx
        adcq    %r11, %rdx
        cmovaeq %r8, %rax
        cmovaeq %r9, %rbx
        cmovaeq %r10, %rcx
        cmovaeq %r11, %rdx
        movq    %rax, 0x28(%rsp)
        movq    %rbx, 0x30(%rsp)
        movq    %rcx, 0x38(%rsp)
        movq    %rdx, 0x40(%rsp)
        xorl    %eax, %eax
        movq    %rax, 0x48(%rsp)
        xorl    %eax, %eax
        movq    %rax, 0x50(%rsp)
        movq    %rax, 0x58(%rsp)
        movq    %rax, 0x60(%rsp)
        movq    %rax, 0x68(%rsp)
        movabsq $0xc000000100000, %rax
        movq    %rax, 0x78(%rsp)
        movabsq $0xbfffffff80000, %rax
        movq    %rax, 0x80(%rsp)
        movabsq $0x40000000c0000, %rax
        movq    %rax, 0x88(%rsp)
        movabsq $0x18000000040000, %rax
        movq    %rax, 0x90(%rsp)
        movq    $0xa,  0xb0(%rsp)
        movq    $0x1,  0xb8(%rsp)
        jmp     Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_inv_midloop
Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_inv_loop:
        movq    %r8, %r9
        sarq    $0x3f, %r9
        xorq    %r9, %r8
        subq    %r9, %r8
        movq    %r10, %r11
        sarq    $0x3f, %r11
        xorq    %r11, %r10
        subq    %r11, %r10
        movq    %r12, %r13
        sarq    $0x3f, %r13
        xorq    %r13, %r12
        subq    %r13, %r12
        movq    %r14, %r15
        sarq    $0x3f, %r15
        xorq    %r15, %r14
        subq    %r15, %r14
        movq    %r8, %rax
        andq    %r9, %rax
        movq    %r10, %rdi
        andq    %r11, %rdi
        addq    %rax, %rdi
        movq    %rdi, 0xa0(%rsp)
        movq    %r12, %rax
        andq    %r13, %rax
        movq    %r14, %rsi
        andq    %r15, %rsi
        addq    %rax, %rsi
        movq    %rsi, 0xa8(%rsp)
        xorl    %ebx, %ebx
        movq    (%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        movq    0x28(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        xorl    %ebp, %ebp
        movq    (%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    0x28(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        xorl    %ecx, %ecx
        movq    0x8(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0x30(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        shrdq   $0x3b, %rbx, %rdi
        movq    %rdi, (%rsp)
        xorl    %edi, %edi
        movq    0x8(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        addq    %rax, %rbp
        adcq    %rdx, %rdi
        movq    0x30(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rdx, %rdi
        shrdq   $0x3b, %rbp, %rsi
        movq    %rsi, 0x28(%rsp)
        xorl    %esi, %esi
        movq    0x10(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rsi
        movq    0x38(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rcx
        adcq    %rdx, %rsi
        shrdq   $0x3b, %rcx, %rbx
        movq    %rbx, 0x8(%rsp)
        xorl    %ebx, %ebx
        movq    0x10(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        movq    0x38(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        shrdq   $0x3b, %rdi, %rbp
        movq    %rbp, 0x30(%rsp)
        movq    0x18(%rsp), %rax
        xorq    %r9, %rax
        movq    0x20(%rsp), %rbp
        xorq    %r9, %rbp
        andq    %r8, %rbp
        negq    %rbp
        mulq    %r8
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    0x40(%rsp), %rax
        xorq    %r11, %rax
        movq    0x48(%rsp), %rdx
        xorq    %r11, %rdx
        andq    %r10, %rdx
        subq    %rdx, %rbp
        mulq    %r10
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        shrdq   $0x3b, %rsi, %rcx
        movq    %rcx, 0x10(%rsp)
        shrdq   $0x3b, %rbp, %rsi
        sarq    $0x3b, %rbp
        movq    0x18(%rsp), %rax
        movq    %rsi, 0x18(%rsp)
        movq    0x20(%rsp), %rsi
        movq    %rbp, 0x20(%rsp)
        xorq    %r13, %rax
        xorq    %r13, %rsi
        andq    %r12, %rsi
        negq    %rsi
        mulq    %r12
        addq    %rax, %rbx
        adcq    %rdx, %rsi
        movq    0x40(%rsp), %rax
        xorq    %r15, %rax
        movq    0x48(%rsp), %rdx
        xorq    %r15, %rdx
        andq    %r14, %rdx
        subq    %rdx, %rsi
        mulq    %r14
        addq    %rax, %rbx
        adcq    %rdx, %rsi
        shrdq   $0x3b, %rbx, %rdi
        movq    %rdi, 0x38(%rsp)
        shrdq   $0x3b, %rsi, %rbx
        movq    %rbx, 0x40(%rsp)
        sarq    $0x3b, %rsi
        movq    %rsi, 0x48(%rsp)
        movq    0xa0(%rsp), %rbx
        movq    0xa8(%rsp), %rbp
        xorl    %ecx, %ecx
        movq    0x50(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0x78(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        xorl    %esi, %esi
        movq    0x50(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rbx, 0x50(%rsp)
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    0x78(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    %rbp, 0x78(%rsp)
        xorl    %ebx, %ebx
        movq    0x58(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        movq    0x80(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        xorl    %ebp, %ebp
        movq    0x58(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rcx, 0x58(%rsp)
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    0x80(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    %rsi, 0x80(%rsp)
        xorl    %ecx, %ecx
        movq    0x60(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0x88(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        xorl    %esi, %esi
        movq    0x60(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rbx, 0x60(%rsp)
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    0x88(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    %rbp, 0x88(%rsp)
        movq    0x68(%rsp), %rax
        xorq    %r9, %rax
        movq    %r9, %rbx
        andq    %r8, %rbx
        negq    %rbx
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        movq    0x90(%rsp), %rax
        xorq    %r11, %rax
        movq    %r11, %rdx
        andq    %r10, %rdx
        subq    %rdx, %rbx
        mulq    %r10
        addq    %rax, %rcx
        adcq    %rbx, %rdx
        movq    0x68(%rsp), %rax
        movq    %rcx, 0x68(%rsp)
        movq    %rdx, 0x70(%rsp)
        xorq    %r13, %rax
        movq    %r13, %rcx
        andq    %r12, %rcx
        negq    %rcx
        mulq    %r12
        addq    %rax, %rsi
        adcq    %rdx, %rcx
        movq    0x90(%rsp), %rax
        xorq    %r15, %rax
        movq    %r15, %rdx
        andq    %r14, %rdx
        subq    %rdx, %rcx
        mulq    %r14
        addq    %rax, %rsi
        adcq    %rcx, %rdx
        movq    %rsi, 0x90(%rsp)
        movq    %rdx, 0x98(%rsp)
        movabsq $0xe000000000000000, %r8
        addq    0x50(%rsp), %r8
        movabsq $0x1fffffffffffffff, %r9
        adcq    0x58(%rsp), %r9
        movq    $0xffffffffe0000000, %r10
        adcq    0x60(%rsp), %r10
        movq    $0xffffffffffffffff, %r11
        adcq    0x68(%rsp), %r11
        movabsq $0x1fffffffdfffffff, %r12
        adcq    0x70(%rsp), %r12
        movq    %r8, %rbx
        movq    %r8, %rcx
        shrq    $0x20, %rcx
        shlq    $0x20, %rbx
        movl    $0xffffffff, %eax
        mulq    %r8
        subq    %rax, %r9
        sbbq    %rdx, %r10
        sbbq    %rbx, %r11
        sbbq    %rcx, %r8
        addq    %r8, %r12
        sbbq    %rax, %rax
        movl    $0xffffffff, %ebx
        notq    %rbx
        andq    %rax, %rbx
        movq    %rax, %rdx
        btr     $0x20, %rdx
        subq    %rax, %r9
        movq    %r9, 0x50(%rsp)
        sbbq    %rbx, %r10
        movq    %r10, 0x58(%rsp)
        sbbq    %rax, %r11
        movq    %r11, 0x60(%rsp)
        sbbq    %rdx, %r12
        movq    %r12, 0x68(%rsp)
        movabsq $0xe000000000000000, %r8
        addq    0x78(%rsp), %r8
        movabsq $0x1fffffffffffffff, %r9
        adcq    0x80(%rsp), %r9
        movq    $0xffffffffe0000000, %r10
        adcq    0x88(%rsp), %r10
        movq    $0xffffffffffffffff, %r11
        adcq    0x90(%rsp), %r11
        movabsq $0x1fffffffdfffffff, %r12
        adcq    0x98(%rsp), %r12
        movq    %r8, %rbx
        movq    %r8, %rcx
        shrq    $0x20, %rcx
        shlq    $0x20, %rbx
        movl    $0xffffffff, %eax
        mulq    %r8
        subq    %rax, %r9
        sbbq    %rdx, %r10
        sbbq    %rbx, %r11
        sbbq    %rcx, %r8
        addq    %r8, %r12
        sbbq    %rax, %rax
        movl    $0xffffffff, %ebx
        notq    %rbx
        andq    %rax, %rbx
        movq    %rax, %rdx
        btr     $0x20, %rdx
        subq    %rax, %r9
        movq    %r9, 0x78(%rsp)
        sbbq    %rbx, %r10
        movq    %r10, 0x80(%rsp)
        sbbq    %rax, %r11
        movq    %r11, 0x88(%rsp)
        sbbq    %rdx, %r12
        movq    %r12, 0x90(%rsp)
Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_inv_midloop:
        movq    0xb8(%rsp), %rsi
        movq    (%rsp), %rdx
        movq    0x28(%rsp), %rcx
        movq    %rdx, %rbx
        andq    $0xfffff, %rbx
        movabsq $0xfffffe0000000000, %rax
        orq     %rax, %rbx
        andq    $0xfffff, %rcx
        movabsq $0xc000000000000000, %rax
        orq     %rax, %rcx
        movq    $0xfffffffffffffffe, %rax
        xorl    %ebp, %ebp
        movl    $0x2, %edx
        movq    %rbx, %rdi
        movq    %rax, %r8
        testq   %rsi, %rsi
        cmovs   %rbp, %r8
        testq   $0x1, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        sarq    $1, %rcx
        movl    $0x100000, %eax
        leaq    (%rbx,%rax), %rdx
        leaq    (%rcx,%rax), %rdi
        shlq    $0x16, %rdx
        shlq    $0x16, %rdi
        sarq    $0x2b, %rdx
        sarq    $0x2b, %rdi
        movabsq $0x20000100000, %rax
        leaq    (%rbx,%rax), %rbx
        leaq    (%rcx,%rax), %rcx
        sarq    $0x2a, %rbx
        sarq    $0x2a, %rcx
        movq    %rdx, 0xc0(%rsp)
        movq    %rbx, 0xc8(%rsp)
        movq    %rdi, 0xd0(%rsp)
        movq    %rcx, 0xd8(%rsp)
        movq    (%rsp), %r12
        imulq   %r12, %rdi
        imulq   %rdx, %r12
        movq    0x28(%rsp), %r13
        imulq   %r13, %rbx
        imulq   %rcx, %r13
        addq    %rbx, %r12
        addq    %rdi, %r13
        sarq    $0x14, %r12
        sarq    $0x14, %r13
        movq    %r12, %rbx
        andq    $0xfffff, %rbx
        movabsq $0xfffffe0000000000, %rax
        orq     %rax, %rbx
        movq    %r13, %rcx
        andq    $0xfffff, %rcx
        movabsq $0xc000000000000000, %rax
        orq     %rax, %rcx
        movq    $0xfffffffffffffffe, %rax
        movl    $0x2, %edx
        movq    %rbx, %rdi
        movq    %rax, %r8
        testq   %rsi, %rsi
        cmovs   %rbp, %r8
        testq   $0x1, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        sarq    $1, %rcx
        movl    $0x100000, %eax
        leaq    (%rbx,%rax), %r8
        leaq    (%rcx,%rax), %r10
        shlq    $0x16, %r8
        shlq    $0x16, %r10
        sarq    $0x2b, %r8
        sarq    $0x2b, %r10
        movabsq $0x20000100000, %rax
        leaq    (%rbx,%rax), %r15
        leaq    (%rcx,%rax), %r11
        sarq    $0x2a, %r15
        sarq    $0x2a, %r11
        movq    %r13, %rbx
        movq    %r12, %rcx
        imulq   %r8, %r12
        imulq   %r15, %rbx
        addq    %rbx, %r12
        imulq   %r11, %r13
        imulq   %r10, %rcx
        addq    %rcx, %r13
        sarq    $0x14, %r12
        sarq    $0x14, %r13
        movq    %r12, %rbx
        andq    $0xfffff, %rbx
        movabsq $0xfffffe0000000000, %rax
        orq     %rax, %rbx
        movq    %r13, %rcx
        andq    $0xfffff, %rcx
        movabsq $0xc000000000000000, %rax
        orq     %rax, %rcx
        movq    0xc0(%rsp), %rax
        imulq   %r8, %rax
        movq    0xd0(%rsp), %rdx
        imulq   %r15, %rdx
        imulq   0xc8(%rsp), %r8
        imulq   0xd8(%rsp), %r15
        addq    %r8, %r15
        leaq    (%rax,%rdx), %r9
        movq    0xc0(%rsp), %rax
        imulq   %r10, %rax
        movq    0xd0(%rsp), %rdx
        imulq   %r11, %rdx
        imulq   0xc8(%rsp), %r10
        imulq   0xd8(%rsp), %r11
        addq    %r10, %r11
        leaq    (%rax,%rdx), %r13
        movq    $0xfffffffffffffffe, %rax
        movl    $0x2, %edx
        movq    %rbx, %rdi
        movq    %rax, %r8
        testq   %rsi, %rsi
        cmovs   %rbp, %r8
        testq   $0x1, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        cmovs   %rbp, %r8
        movq    %rbx, %rdi
        testq   %rdx, %rcx
        cmoveq  %rbp, %r8
        cmoveq  %rbp, %rdi
        sarq    $1, %rcx
        xorq    %r8, %rdi
        xorq    %r8, %rsi
        btq     $0x3f, %r8
        cmovbq  %rcx, %rbx
        movq    %rax, %r8
        subq    %rax, %rsi
        leaq    (%rcx,%rdi), %rcx
        sarq    $1, %rcx
        movl    $0x100000, %eax
        leaq    (%rbx,%rax), %r8
        leaq    (%rcx,%rax), %r12
        shlq    $0x15, %r8
        shlq    $0x15, %r12
        sarq    $0x2b, %r8
        sarq    $0x2b, %r12
        movabsq $0x20000100000, %rax
        leaq    (%rbx,%rax), %r10
        leaq    (%rcx,%rax), %r14
        sarq    $0x2b, %r10
        sarq    $0x2b, %r14
        movq    %r9, %rax
        imulq   %r8, %rax
        movq    %r13, %rdx
        imulq   %r10, %rdx
        imulq   %r15, %r8
        imulq   %r11, %r10
        addq    %r8, %r10
        leaq    (%rax,%rdx), %r8
        movq    %r9, %rax
        imulq   %r12, %rax
        movq    %r13, %rdx
        imulq   %r14, %rdx
        imulq   %r15, %r12
        imulq   %r11, %r14
        addq    %r12, %r14
        leaq    (%rax,%rdx), %r12
        movq    %rsi, 0xb8(%rsp)
        decq     0xb0(%rsp)
        jne     Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_inv_loop
        movq    (%rsp), %rax
        movq    0x28(%rsp), %rcx
        imulq   %r8, %rax
        imulq   %r10, %rcx
        addq    %rcx, %rax
        sarq    $0x3f, %rax
        movq    %r8, %r9
        sarq    $0x3f, %r9
        xorq    %r9, %r8
        subq    %r9, %r8
        xorq    %rax, %r9
        movq    %r10, %r11
        sarq    $0x3f, %r11
        xorq    %r11, %r10
        subq    %r11, %r10
        xorq    %rax, %r11
        movq    %r12, %r13
        sarq    $0x3f, %r13
        xorq    %r13, %r12
        subq    %r13, %r12
        xorq    %rax, %r13
        movq    %r14, %r15
        sarq    $0x3f, %r15
        xorq    %r15, %r14
        subq    %r15, %r14
        xorq    %rax, %r15
        movq    %r8, %rax
        andq    %r9, %rax
        movq    %r10, %r12
        andq    %r11, %r12
        addq    %rax, %r12
        xorl    %r13d, %r13d
        movq    0x50(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %r12
        adcq    %rdx, %r13
        movq    0x78(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %r12
        adcq    %rdx, %r13
        xorl    %r14d, %r14d
        movq    0x58(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %r13
        adcq    %rdx, %r14
        movq    0x80(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %r13
        adcq    %rdx, %r14
        xorl    %r15d, %r15d
        movq    0x60(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %r14
        adcq    %rdx, %r15
        movq    0x88(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %r14
        adcq    %rdx, %r15
        movq    0x68(%rsp), %rax
        xorq    %r9, %rax
        andq    %r8, %r9
        negq    %r9
        mulq    %r8
        addq    %rax, %r15
        adcq    %rdx, %r9
        movq    0x90(%rsp), %rax
        xorq    %r11, %rax
        movq    %r11, %rdx
        andq    %r10, %rdx
        subq    %rdx, %r9
        mulq    %r10
        addq    %rax, %r15
        adcq    %rdx, %r9
        movq    %r12, 0x50(%rsp)
        movq    %r13, 0x58(%rsp)
        movq    %r14, 0x60(%rsp)
        movq    %r15, 0x68(%rsp)
        movq    %r9, 0x70(%rsp)
        movabsq $0xe000000000000000, %r8
        addq    0x50(%rsp), %r8
        movabsq $0x1fffffffffffffff, %r9
        adcq    0x58(%rsp), %r9
        movq    $0xffffffffe0000000, %r10
        adcq    0x60(%rsp), %r10
        movq    $0xffffffffffffffff, %r11
        adcq    0x68(%rsp), %r11
        movabsq $0x1fffffffdfffffff, %r12
        adcq    0x70(%rsp), %r12
        movq    %r8, %rbx
        movq    %r8, %rcx
        shrq    $0x20, %rcx
        shlq    $0x20, %rbx
        movl    $0xffffffff, %eax
        mulq    %r8
        subq    %rax, %r9
        sbbq    %rdx, %r10
        sbbq    %rbx, %r11
        sbbq    %rcx, %r8
        addq    %r8, %r12
        sbbq    %rax, %rax
        movl    $0xffffffff, %ebx
        notq    %rbx
        andq    %rax, %rbx
        movq    %rax, %rdx
        btr     $0x20, %rdx
        subq    %rax, %r9
        movq    %r9, 0x50(%rsp)
        sbbq    %rbx, %r10
        movq    %r10, 0x58(%rsp)
        sbbq    %rax, %r11
        movq    %r11, 0x60(%rsp)
        sbbq    %rdx, %r12
        movq    %r12, 0x68(%rsp)
        movq    0x50(%rsp), %r8
        movq    0x58(%rsp), %r9
        movq    0x60(%rsp), %r10
        movq    0x68(%rsp), %r11
        movl    $0x1, %eax
        movl    $0xffffffff, %ebx
        xorl    %ecx, %ecx
        xorl    %edx, %edx
        bts     $0x20, %rdx
        addq    %r8, %rax
        adcq    %r9, %rbx
        adcq    %r10, %rcx
        adcq    %r11, %rdx
        cmovaeq %r8, %rax
        cmovaeq %r9, %rbx
        cmovaeq %r10, %rcx
        cmovaeq %r11, %rdx
        movq    0xe0(%rsp), %rdi
        movq    %rax, (%rdi)
        movq    %rbx, 0x8(%rdi)
        movq    %rcx, 0x10(%rdi)
        movq    %rdx, 0x18(%rdi)
        CFI_INC_RSP(240)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montinv_sm2)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        movq    %rdx, %rcx
        movq    (%rsi), %rax
        mulq     (%rcx)
        movq    %rax, %r8
        movq    %rdx, %r9
        xorq    %r10, %r10
        xorq    %r11, %r11
        movq    (%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    0x8(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    %r11, %r11
        xorq    %r12, %r12
        movq    (%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    %r12, %r12
        movq    0x8(%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        movq    0x10(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0x0, %r12
        xorq    %r13, %r13
        movq    (%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    %r13, %r13
        movq    0x8(%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        movq    0x10(%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        movq    0x18(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0x0, %r13
        xorq    %r14, %r14
        movq    0x8(%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    %r14, %r14
        movq    0x10(%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        movq    0x18(%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        xorq    %r15, %r15
        movq    0x10(%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    %r15, %r15
        movq    0x18(%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0x0, %r15
        movq    0x18(%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r14
        adcq    %rdx, %r15
        movq    %r8, %rax
        shlq    $0x20, %rax
        movq    %r8, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r8, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r9
        sbbq    %rcx, %r10
        sbbq    %rdx, %r11
        sbbq    %rbx, %r8
        movq    %r9, %rax
        shlq    $0x20, %rax
        movq    %r9, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r9, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r10
        sbbq    %rcx, %r11
        sbbq    %rdx, %r8
        sbbq    %rbx, %r9
        movq    %r10, %rax
        shlq    $0x20, %rax
        movq    %r10, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r10, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r11
        sbbq    %rcx, %r8
        sbbq    %rdx, %r9
        sbbq    %rbx, %r10
        movq    %r11, %rax
        shlq    $0x20, %rax
        movq    %r11, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r11, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r8
        sbbq    %rcx, %r9
        sbbq    %rdx, %r10
        sbbq    %rbx, %r11
        xorl    %eax, %eax
        addq    %r8, %r12
        adcq    %r9, %r13
        adcq    %r10, %r14
        adcq    %r11, %r15
        adcq    %rax, %rax
        movl    $0x1, %ecx
        movl    $0xffffffff, %edx
        xorl    %ebx, %ebx
        addq    %r12, %rcx
        leaq    0x1(%rdx), %r11
        adcq    %r13, %rdx
        leaq    -0x1(%rbx), %r8
        adcq    %r14, %rbx
        adcq    %r15, %r11
        adcq    %rax, %r8
        cmovbq  %rcx, %r12
        cmovbq  %rdx, %r13
        cmovbq  %rbx, %r14
        cmovbq  %r11, %r15
        movq    %r12, (%rdi)
        movq    %r13, 0x8(%rdi)
        movq    %r14, 0x10(%rdi)
        movq    %r15, 0x18(%rdi)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_sm2)

Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_sm2:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        movq    (%rsi), %rax
        movq    %rax, %rbx
        mulq    %rax
        movq    %rax, %r8
        movq    %rdx, %r15
        movq    0x8(%rsi), %rax
        mulq    %rbx
        movq    %rax, %r9
        movq    %rdx, %r10
        movq    0x18(%rsi), %rax
        movq    %rax, %r13
        mulq    %rbx
        movq    %rax, %r11
        movq    %rdx, %r12
        movq    0x10(%rsi), %rax
        movq    %rax, %rbx
        mulq    %r13
        movq    %rax, %r13
        movq    %rdx, %r14
        movq    (%rsi), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rcx, %rcx
        movq    0x8(%rsi), %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rcx, %rcx
        movq    0x18(%rsi), %rbx
        movq    0x8(%rsi), %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0x0, %r14
        xorl    %ecx, %ecx
        addq    %r9, %r9
        adcq    %r10, %r10
        adcq    %r11, %r11
        adcq    %r12, %r12
        adcq    %r13, %r13
        adcq    %r14, %r14
        adcq    %rcx, %rcx
        movq    0x8(%rsi), %rax
        mulq    %rax
        addq    %r15, %r9
        adcq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r15, %r15
        movq    0x10(%rsi), %rax
        mulq    %rax
        negq    %r15
        adcq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r15, %r15
        movq    0x18(%rsi), %rax
        mulq    %rax
        negq    %r15
        adcq    %rax, %r14
        adcq    %rcx, %rdx
        movq    %rdx, %r15
        movq    %r8, %rax
        shlq    $0x20, %rax
        movq    %r8, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r8, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r9
        sbbq    %rcx, %r10
        sbbq    %rdx, %r11
        sbbq    %rbx, %r8
        movq    %r9, %rax
        shlq    $0x20, %rax
        movq    %r9, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r9, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r10
        sbbq    %rcx, %r11
        sbbq    %rdx, %r8
        sbbq    %rbx, %r9
        movq    %r10, %rax
        shlq    $0x20, %rax
        movq    %r10, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r10, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r11
        sbbq    %rcx, %r8
        sbbq    %rdx, %r9
        sbbq    %rbx, %r10
        movq    %r11, %rax
        shlq    $0x20, %rax
        movq    %r11, %rcx
        shrq    $0x20, %rcx
        movq    %rax, %rdx
        movq    %rcx, %rbx
        subq    %r11, %rax
        sbbq    $0x0, %rcx
        subq    %rax, %r8
        sbbq    %rcx, %r9
        sbbq    %rdx, %r10
        sbbq    %rbx, %r11
        xorl    %eax, %eax
        addq    %r8, %r12
        adcq    %r9, %r13
        adcq    %r10, %r14
        adcq    %r11, %r15
        adcq    %rax, %rax
        movl    $0x1, %ecx
        movl    $0xffffffff, %edx
        xorl    %ebx, %ebx
        addq    %r12, %rcx
        leaq    0x1(%rdx), %r11
        adcq    %r13, %rdx
        leaq    -0x1(%rbx), %r8
        adcq    %r14, %rbx
        adcq    %r15, %r11
        adcq    %rax, %r8
        cmovbq  %rcx, %r12
        cmovbq  %rdx, %r13
        cmovbq  %rbx, %r14
        cmovbq  %r11, %r15
        movq    %r12, (%rdi)
        movq    %r13, 0x8(%rdi)
        movq    %r14, 0x10(%rdi)
        movq    %r15, 0x18(%rdi)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_sm2)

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
.type S2N_BN_SYMBOL(sm2_montjscalarmuldouble_VARIABLE_TIME_alt_table), %object
.size S2N_BN_SYMBOL(sm2_montjscalarmuldouble_VARIABLE_TIME_alt_table), 4096
#elif defined(__APPLE__)
.const_data
#endif

        .balign 64
S2N_BN_SYMBOL(sm2_montjscalarmuldouble_VARIABLE_TIME_alt_table):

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
