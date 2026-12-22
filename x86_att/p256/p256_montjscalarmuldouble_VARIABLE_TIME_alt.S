// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Double scalar multiplication for P-256, variable time, scalar * point +
// bscalar * G for the standard generator G
// Inputs scalar[4], point[12], bscalar[4]; output res[12]
//
// extern void p256_montjscalarmuldouble_VARIABLE_TIME_alt
//   (uint64_t res[static 12],
//    const uint64_t scalar[static 4],
//    const uint64_t point[static 12],
//    const uint64_t bscalar[static 4]);
//
// Input and output points are assumed to be in Jacobian form with
// their coordinates in the Montgomery domain, as for p256_montjscalarmul.
// Thus, if priming indicates Montgomery form, x' = (2^256 * x) mod p_256
// etc., each point argument is a triple (x',y',z') representing the affine
// point (x/z^2,y/z^3) when z' is nonzero or the point at infinity (group
// identity) if z' = 0.
//
// Given scalar = n, point = P and bscalar = m, with P assumed to be on the
// NIST elliptic curve P-256, returns a representation of n * P + m * G,
// where G is the standard generator. The scalars can be any 256-bit numbers
// (they are not reduced modulo n_256). If the result is the point at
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

#include "_internal_s2n_bignum_x86_att.h"



        S2N_BN_SYM_VISIBILITY_DIRECTIVE(p256_montjscalarmuldouble_VARIABLE_TIME_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(p256_montjscalarmuldouble_VARIABLE_TIME_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(p256_montjscalarmuldouble_VARIABLE_TIME_alt)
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

S2N_BN_SYMBOL(p256_montjscalarmuldouble_VARIABLE_TIME_alt):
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
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_standard)
        CFI_POP(%rsi)
        CFI_POP(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(p256_montjscalarmuldouble_VARIABLE_TIME_alt)
S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_standard)
Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_standard:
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
        leaq    S2N_BN_SYMBOL(p256_montjscalarmuldouble_VARIABLE_TIME_alt_table)(%rip), gtab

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
// result, and the point used for the table then always has order n_256.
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
// Montgomery form (2^256 mod p_256)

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
        movq    $0xffffffff00000000, %r9
        cmovzq  %r9, %r8
        movq    %r8, JTAB+72(%rsp)
        movq    80(%rdx), %r8
        movq    $0xffffffffffffffff, %r9
        cmovzq  %r9, %r8
        movq    %r8, JTAB+80(%rsp)
        movq    88(%rdx), %r8
        movq    $0x00000000fffffffe, %r9
        cmovzq  %r9, %r8
        movq    %r8, JTAB+88(%rsp)

// Recode the scalars in wNAF form, width 5 for scalar and 8 for bscalar

        leaq    DIGQ(%rsp), %rdi
        leaq    SCALARQ(%rsp), %rsi
        movl    $5, %edx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_recode)

        leaq    DIGG(%rsp), %rdi
        leaq    SCALARG(%rsp), %rsi
        movl    $8, %edx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_recode)

// Compute the odd multiples P, 3 * P, ..., 15 * P in Jacobian form as
// successive sums with 2 * P, which is put in "tmp". Since P has order
// n_256, none of these additions is exceptional.

        leaq    TMP(%rsp), %rdi
        leaq    JTAB(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjdouble)

        leaq    JTAB+JACSIZE*1(%rsp), %rdi
        leaq    JTAB(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjadd)

        leaq    JTAB+JACSIZE*2(%rsp), %rdi
        leaq    JTAB+JACSIZE*1(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjadd)

        leaq    JTAB+JACSIZE*3(%rsp), %rdi
        leaq    JTAB+JACSIZE*2(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjadd)

        leaq    JTAB+JACSIZE*4(%rsp), %rdi
        leaq    JTAB+JACSIZE*3(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjadd)

        leaq    JTAB+JACSIZE*5(%rsp), %rdi
        leaq    JTAB+JACSIZE*4(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjadd)

        leaq    JTAB+JACSIZE*6(%rsp), %rdi
        leaq    JTAB+JACSIZE*5(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjadd)

        leaq    JTAB+JACSIZE*7(%rsp), %rdi
        leaq    JTAB+JACSIZE*6(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjadd)

// Convert the table entries to affine form in "atab" with a single modular
// inversion (Montgomery's simultaneous inversion trick). All of them are
// finite, so all their z coordinates are nonzero. First compute the prefix
// products z_0 * ... * z_k for k = 1, ..., 7 (Montgomery multiplications).

        leaq    PRODZ(%rsp), %rdi
        leaq    JTAB+2*NUMSIZE(%rsp), %rsi
        leaq    JTAB+JACSIZE*1+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    PRODZ+NUMSIZE*1(%rsp), %rdi
        leaq    PRODZ(%rsp), %rsi
        leaq    JTAB+JACSIZE*2+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    PRODZ+NUMSIZE*2(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*1(%rsp), %rsi
        leaq    JTAB+JACSIZE*3+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    PRODZ+NUMSIZE*3(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*2(%rsp), %rsi
        leaq    JTAB+JACSIZE*4+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    PRODZ+NUMSIZE*4(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*3(%rsp), %rsi
        leaq    JTAB+JACSIZE*5+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    PRODZ+NUMSIZE*5(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*4(%rsp), %rsi
        leaq    JTAB+JACSIZE*6+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    PRODZ+NUMSIZE*6(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*5(%rsp), %rsi
        leaq    JTAB+JACSIZE*7+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

// Invert the full product

        leaq    INVP(%rsp), %rdi
        leaq    PRODZ+NUMSIZE*6(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montinv_p256)

// Now for k = 7, ..., 1 get the inverse of z_k as invp * (z_0 * ... * z_{k-1})
// and update invp := invp * z_k, the inverse of z_0 * ... * z_{k-1}. Use the
// inverse of z_k to convert entry k, x := x / z_k^2 and y := y / z_k^3,
// and finally convert entry 0 the same way using invp = 1 / z_0.

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*5(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*7+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

// Convert entry 7

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    ATAB+AFFSIZE*7(%rsp), %rdi
        leaq    JTAB+JACSIZE*7(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    ATAB+AFFSIZE*7+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*7+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*4(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*6+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

// Convert entry 6

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    ATAB+AFFSIZE*6(%rsp), %rdi
        leaq    JTAB+JACSIZE*6(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    ATAB+AFFSIZE*6+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*6+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*3(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*5+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

// Convert entry 5

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    ATAB+AFFSIZE*5(%rsp), %rdi
        leaq    JTAB+JACSIZE*5(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    ATAB+AFFSIZE*5+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*5+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*2(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*4+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

// Convert entry 4

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    ATAB+AFFSIZE*4(%rsp), %rdi
        leaq    JTAB+JACSIZE*4(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    ATAB+AFFSIZE*4+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*4+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ+NUMSIZE*1(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*3+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

// Convert entry 3

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    ATAB+AFFSIZE*3(%rsp), %rdi
        leaq    JTAB+JACSIZE*3(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    ATAB+AFFSIZE*3+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*3+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    PRODZ(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*2+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

// Convert entry 2

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    ATAB+AFFSIZE*2(%rsp), %rdi
        leaq    JTAB+JACSIZE*2(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    ATAB+AFFSIZE*2+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*2+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    INVZ(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    INVP(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    JTAB+JACSIZE*1+2*NUMSIZE(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

// Convert entry 1

        leaq    INVZ2(%rsp), %rdi
        leaq    INVZ(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVZ(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    ATAB+AFFSIZE*1(%rsp), %rdi
        leaq    JTAB+JACSIZE*1(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    ATAB+AFFSIZE*1+NUMSIZE(%rsp), %rdi
        leaq    JTAB+JACSIZE*1+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

// Convert entry 0

        leaq    INVZ2(%rsp), %rdi
        leaq    INVP(%rsp), %rsi
        leaq    INVP(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    INVZ3(%rsp), %rdi
        leaq    INVZ2(%rsp), %rsi
        leaq    INVP(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    ATAB(%rsp), %rdi
        leaq    JTAB(%rsp), %rsi
        leaq    INVZ2(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    ATAB+NUMSIZE(%rsp), %rdi
        leaq    JTAB+NUMSIZE(%rsp), %rsi
        leaq    INVZ3(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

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

Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_mainloop:
        leaq    ACC(%rsp), %rdi
        leaq    ACC(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjdouble)

        movzbl (digq,j), %esi
        testl   %esi, %esi
        jz      Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_skipq
        xorl    $0x80, %esi
        subq    $0x80, %rsi
        leaq    ATAB(%rsp), %rdi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_addchk)
Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_skipq:

        movzbl (digg,j), %esi
        testl   %esi, %esi
        jz      Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_skipg
        xorl    $0x80, %esi
        subq    $0x80, %rsi
        movq    gtab, %rdi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_addchk)
Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_skipg:

        subq    $1, j
        jnc     Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_mainloop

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
S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_standard)
#else
S2N_BN_SIZE_DIRECTIVE(p256_montjscalarmuldouble_VARIABLE_TIME_alt)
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

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_recode)

Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_recode:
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
Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_recode_loop:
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
        jnz     Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_recode_loop
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_recode)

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

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_addchk)

Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_addchk:
        CFI_START

// Point at the table entry, RDI + 64 * (|d| >> 1)

        movq    %rsi, %rax
        negq    %rax
        cmovs   %rsi, %rax
        shrq    $1, %rax
        shlq    $6, %rax
        addq    %rax, %rdi

// Copy it to "tabent", with y replaced by p_256 - y if d < 0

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
        movq    $0x00000000ffffffff, %rcx
        sbbq    40(%rdi), %rcx
        movq    $0x0000000000000000, %rdx
        sbbq    48(%rdi), %rdx
        movq    $0xffffffff00000001, %r8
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
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjmixadd)

// If its z coordinate is nonzero, it is the sum: copy it to acc

        movq    TMP_C+64(%rsp), %rax
        orq     TMP_C+72(%rsp), %rax
        orq     TMP_C+80(%rsp), %rax
        orq     TMP_C+88(%rsp), %rax
        jnz     Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_addchk_copy

// Otherwise acc = T or acc = -T. If y(acc) = y(T) * z(acc)^3 then acc = T
// and the sum is 2 * acc, computed in place. Otherwise acc = -T and the sum
// is the point at infinity, which "tmp" already represents (z = 0).

        leaq    ZZ2_C(%rsp), %rdi
        leaq    ACC_C+64(%rsp), %rsi
        leaq    ACC_C+64(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    ZZ3_C(%rsp), %rdi
        leaq    ZZ2_C(%rsp), %rsi
        leaq    ACC_C+64(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        leaq    ZZ2_C(%rsp), %rdi
        leaq    TABENT_C+32(%rsp), %rsi
        leaq    ZZ3_C(%rsp), %rdx
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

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
        jnz     Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_addchk_copy

        leaq    ACC_C(%rsp), %rdi
        leaq    ACC_C(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjdouble)
        jmp     Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_addchk_end

Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_addchk_copy:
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

Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_addchk_end:
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_addchk)

// Local copies of subroutines. The point operations p256_montjadd_alt and
// p256_montjmixadd_alt are the library code with each field multiplication and
// squaring done by a call of the local copy of bignum_montmul_p256_alt or
// bignum_montsqr_p256_alt, followed by a reload of the pointers that the call
// overwrites; p256_montjdouble_alt and the other subroutines are complete
// clones.

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjadd)

Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjadd:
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
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_p256)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        leaq    0xa0(%rsp), %rdi
        leaq    0x40(%rbp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_p256)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        leaq    0x20(%rsi), %rdx
        leaq    0xc0(%rsp), %rdi
        leaq    0x40(%rbp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        leaq    0x20(%rbp), %rdx
        leaq    0x20(%rsp), %rdi
        leaq    0x40(%rsi), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        leaq    (%rbp), %rdx
        leaq    0x40(%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        leaq    (%rsi), %rdx
        leaq    0x80(%rsp), %rdi
        leaq    0xa0(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        leaq    0x20(%rsp), %rdx
        leaq    0x20(%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        leaq    0xc0(%rsp), %rdx
        leaq    0xc0(%rsp), %rdi
        leaq    0xa0(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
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
        movl    $0xffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        addq    %r11, %rax
        movq    %rax, 0xa0(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0xa8(%rsp)
        adcq    $0x0, %r8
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
        movl    $0xffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        addq    %r11, %rax
        movq    %rax, 0x20(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x28(%rsp)
        adcq    $0x0, %r8
        movq    %r8, 0x30(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x38(%rsp)
        leaq    0x60(%rsp), %rdi
        leaq    0xa0(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_p256)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        leaq    (%rsp), %rdi
        leaq    0x20(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_p256)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        leaq    0x80(%rsp), %rdx
        leaq    0x80(%rsp), %rdi
        leaq    0x60(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        leaq    0x40(%rsp), %rdx
        leaq    0x40(%rsp), %rdi
        leaq    0x60(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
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
        movl    $0xffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        addq    %r11, %rax
        movq    %rax, (%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x8(%rsp)
        adcq    $0x0, %r8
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
        movl    $0xffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        addq    %r11, %rax
        movq    %rax, 0x60(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x68(%rsp)
        adcq    $0x0, %r8
        movq    %r8, 0x70(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x78(%rsp)
        leaq    0x40(%rsi), %rdx
        leaq    0xa0(%rsp), %rdi
        leaq    0xa0(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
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
        movl    $0xffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        addq    %r11, %rax
        movq    %rax, (%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x8(%rsp)
        adcq    $0x0, %r8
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
        movl    $0xffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        addq    %r11, %rax
        movq    %rax, 0x80(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x88(%rsp)
        adcq    $0x0, %r8
        movq    %r8, 0x90(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x98(%rsp)
        leaq    0xc0(%rsp), %rdx
        leaq    0x60(%rsp), %rdi
        leaq    0x60(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        leaq    0x40(%rbp), %rdx
        leaq    0xa0(%rsp), %rdi
        leaq    0xa0(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
        movq    0xe0(%rsp), %rdi
        movq    0xe8(%rsp), %rsi
        leaq    0x80(%rsp), %rdx
        leaq    0x80(%rsp), %rdi
        leaq    0x20(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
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
        movl    $0xffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        addq    %r11, %rax
        movq    %rax, 0x80(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x88(%rsp)
        adcq    $0x0, %r8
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

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjdouble)

Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjdouble:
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
        movabsq $0x100000000, %rbx
        movq    %r8, %rax
        mulq    %rbx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %rcx, %rcx
        movq    %r9, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rcx, %rcx
        notq    %rbx
        leaq    0x2(%rbx), %rbx
        movq    %r8, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rcx, %rcx
        xorl    %r8d, %r8d
        movq    %r9, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    %r8, %r14
        adcq    %r8, %r15
        adcq    %r8, %r8
        movabsq $0x100000000, %rbx
        movq    %r10, %rax
        mulq    %rbx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rcx, %rcx
        movq    %r11, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rcx, %rcx
        notq    %rbx
        leaq    0x2(%rbx), %rbx
        movq    %r10, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rcx, %rcx
        xorl    %r9d, %r9d
        movq    %r11, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    %r9, %r8
        movl    $0x1, %ecx
        addq    %r12, %rcx
        leaq    -0x1(%rbx), %rbx
        adcq    %r13, %rbx
        leaq    -0x1(%r9), %r9
        movq    %r9, %rax
        adcq    %r14, %r9
        movl    $0xfffffffe, %r11d
        adcq    %r15, %r11
        adcq    %r8, %rax
        cmovbq  %rcx, %r12
        cmovbq  %rbx, %r13
        cmovbq  %r9, %r14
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
        movabsq $0x100000000, %rbx
        movq    %r8, %rax
        mulq    %rbx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %rcx, %rcx
        movq    %r9, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rcx, %rcx
        notq    %rbx
        leaq    0x2(%rbx), %rbx
        movq    %r8, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rcx, %rcx
        xorl    %r8d, %r8d
        movq    %r9, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    %r8, %r14
        adcq    %r8, %r15
        adcq    %r8, %r8
        movabsq $0x100000000, %rbx
        movq    %r10, %rax
        mulq    %rbx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rcx, %rcx
        movq    %r11, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rcx, %rcx
        notq    %rbx
        leaq    0x2(%rbx), %rbx
        movq    %r10, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rcx, %rcx
        xorl    %r9d, %r9d
        movq    %r11, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    %r9, %r8
        movl    $0x1, %ecx
        addq    %r12, %rcx
        leaq    -0x1(%rbx), %rbx
        adcq    %r13, %rbx
        leaq    -0x1(%r9), %r9
        movq    %r9, %rax
        adcq    %r14, %r9
        movl    $0xfffffffe, %r11d
        adcq    %r15, %r11
        adcq    %r8, %rax
        cmovbq  %rcx, %r12
        cmovbq  %rbx, %r13
        cmovbq  %r9, %r14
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
        movl    $0xffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        addq    %r11, %rax
        movq    %rax, 0x60(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x68(%rsp)
        adcq    $0x0, %r8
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
        movl    $0xffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        subq    %r11, %rax
        movq    %rax, 0x40(%rsp)
        sbbq    %r10, %rcx
        movq    %rcx, 0x48(%rsp)
        sbbq    $0x0, %r8
        movq    %r8, 0x50(%rsp)
        sbbq    %rdx, %r9
        movq    %r9, 0x58(%rsp)
        movq    0x60(%rsp), %rbx
        movq    0x40(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r8
        movq    %rdx, %r9
        movq    0x48(%rsp), %rax
        mulq    %rbx
        xorl    %r10d, %r10d
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    0x50(%rsp), %rax
        mulq    %rbx
        xorl    %r11d, %r11d
        addq    %rax, %r10
        adcq    %rdx, %r11
        movq    0x58(%rsp), %rax
        mulq    %rbx
        xorl    %r12d, %r12d
        addq    %rax, %r11
        adcq    %rdx, %r12
        movq    0x68(%rsp), %rbx
        xorl    %r13d, %r13d
        movq    0x40(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r14, %r14
        movq    0x48(%rsp), %rax
        mulq    %rbx
        subq    %r14, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r14, %r14
        movq    0x50(%rsp), %rax
        mulq    %rbx
        subq    %r14, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r14, %r14
        movq    0x58(%rsp), %rax
        mulq    %rbx
        subq    %r14, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        xorl    %r14d, %r14d
        movabsq $0x100000000, %rbx
        movq    %r8, %rax
        mulq    %rbx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r15, %r15
        movq    %r9, %rax
        mulq    %rbx
        subq    %r15, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r15, %r15
        notq    %rbx
        leaq    0x2(%rbx), %rbx
        movq    %r8, %rax
        mulq    %rbx
        subq    %r15, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r15, %r15
        movq    %r9, %rax
        mulq    %rbx
        subq    %r15, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    %r14, %r14
        movq    0x70(%rsp), %rbx
        xorl    %r15d, %r15d
        movq    0x40(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r8, %r8
        movq    0x48(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r8, %r8
        movq    0x50(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r8, %r8
        movq    0x58(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    %r15, %r15
        movq    0x78(%rsp), %rbx
        xorl    %r8d, %r8d
        movq    0x40(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r9, %r9
        movq    0x48(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r9, %r9
        movq    0x50(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r9, %r9
        movq    0x58(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    %r8, %r8
        xorl    %r9d, %r9d
        movabsq $0x100000000, %rbx
        movq    %r10, %rax
        mulq    %rbx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rcx, %rcx
        movq    %r11, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rcx, %rcx
        notq    %rbx
        leaq    0x2(%rbx), %rbx
        movq    %r10, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rcx, %rcx
        movq    %r11, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    %r9, %r8
        movl    $0x1, %ecx
        addq    %r12, %rcx
        decq    %rbx
        adcq    %r13, %rbx
        decq    %r9
        movq    %r9, %rax
        adcq    %r14, %r9
        movl    $0xfffffffe, %r11d
        adcq    %r15, %r11
        adcq    %r8, %rax
        cmovbq  %rcx, %r12
        cmovbq  %rbx, %r13
        cmovbq  %r9, %r14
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
        movl    $0xffffffff, %r10d
        sbbq    %r10, %rcx
        sbbq    $0x0, %r8
        movabsq $0xffffffff00000001, %rdx
        sbbq    %rdx, %r9
        sbbq    $0x0, %r11
        andq    %r11, %r10
        andq    %r11, %rdx
        addq    %r11, %rax
        movq    %rax, 0x40(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x48(%rsp)
        adcq    $0x0, %r8
        movq    %r8, 0x50(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x58(%rsp)
        movq    0x20(%rsp), %rbx
        movq    (%rsi), %rax
        mulq    %rbx
        movq    %rax, %r8
        movq    %rdx, %r9
        movq    0x8(%rsi), %rax
        mulq    %rbx
        xorl    %r10d, %r10d
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    0x10(%rsi), %rax
        mulq    %rbx
        xorl    %r11d, %r11d
        addq    %rax, %r10
        adcq    %rdx, %r11
        movq    0x18(%rsi), %rax
        mulq    %rbx
        xorl    %r12d, %r12d
        addq    %rax, %r11
        adcq    %rdx, %r12
        movq    0x28(%rsp), %rbx
        xorl    %r13d, %r13d
        movq    (%rsi), %rax
        mulq    %rbx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r14, %r14
        movq    0x8(%rsi), %rax
        mulq    %rbx
        subq    %r14, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r14, %r14
        movq    0x10(%rsi), %rax
        mulq    %rbx
        subq    %r14, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r14, %r14
        movq    0x18(%rsi), %rax
        mulq    %rbx
        subq    %r14, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        xorl    %r14d, %r14d
        movabsq $0x100000000, %rbx
        movq    %r8, %rax
        mulq    %rbx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r15, %r15
        movq    %r9, %rax
        mulq    %rbx
        subq    %r15, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r15, %r15
        notq    %rbx
        leaq    0x2(%rbx), %rbx
        movq    %r8, %rax
        mulq    %rbx
        subq    %r15, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r15, %r15
        movq    %r9, %rax
        mulq    %rbx
        subq    %r15, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    %r14, %r14
        movq    0x30(%rsp), %rbx
        xorl    %r15d, %r15d
        movq    (%rsi), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r8, %r8
        movq    0x8(%rsi), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r8, %r8
        movq    0x10(%rsi), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r8, %r8
        movq    0x18(%rsi), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    %r15, %r15
        movq    0x38(%rsp), %rbx
        xorl    %r8d, %r8d
        movq    (%rsi), %rax
        mulq    %rbx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r9, %r9
        movq    0x8(%rsi), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r9, %r9
        movq    0x10(%rsi), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r9, %r9
        movq    0x18(%rsi), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    %r8, %r8
        xorl    %r9d, %r9d
        movabsq $0x100000000, %rbx
        movq    %r10, %rax
        mulq    %rbx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rcx, %rcx
        movq    %r11, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rcx, %rcx
        notq    %rbx
        leaq    0x2(%rbx), %rbx
        movq    %r10, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rcx, %rcx
        movq    %r11, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    %r9, %r8
        movl    $0x1, %ecx
        addq    %r12, %rcx
        decq    %rbx
        adcq    %r13, %rbx
        decq    %r9
        movq    %r9, %rax
        adcq    %r14, %r9
        movl    $0xfffffffe, %r11d
        adcq    %r15, %r11
        adcq    %r8, %rax
        cmovbq  %rcx, %r12
        cmovbq  %rbx, %r13
        cmovbq  %r9, %r14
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
        movabsq $0x100000000, %rbx
        movq    %r8, %rax
        mulq    %rbx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %rcx, %rcx
        movq    %r9, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rcx, %rcx
        notq    %rbx
        leaq    0x2(%rbx), %rbx
        movq    %r8, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rcx, %rcx
        xorl    %r8d, %r8d
        movq    %r9, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    %r8, %r14
        adcq    %r8, %r15
        adcq    %r8, %r8
        movabsq $0x100000000, %rbx
        movq    %r10, %rax
        mulq    %rbx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rcx, %rcx
        movq    %r11, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rcx, %rcx
        notq    %rbx
        leaq    0x2(%rbx), %rbx
        movq    %r10, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rcx, %rcx
        xorl    %r9d, %r9d
        movq    %r11, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    %r9, %r8
        movl    $0x1, %ecx
        addq    %r12, %rcx
        leaq    -0x1(%rbx), %rbx
        adcq    %r13, %rbx
        leaq    -0x1(%r9), %r9
        movq    %r9, %rax
        adcq    %r14, %r9
        movl    $0xfffffffe, %r11d
        adcq    %r15, %r11
        adcq    %r8, %rax
        cmovbq  %rcx, %r12
        cmovbq  %rbx, %r13
        cmovbq  %r9, %r14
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
        movabsq $0x100000000, %rbx
        movq    %r8, %rax
        mulq    %rbx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %rcx, %rcx
        movq    %r9, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rcx, %rcx
        notq    %rbx
        leaq    0x2(%rbx), %rbx
        movq    %r8, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rcx, %rcx
        xorl    %r8d, %r8d
        movq    %r9, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    %r8, %r14
        adcq    %r8, %r15
        adcq    %r8, %r8
        movabsq $0x100000000, %rbx
        movq    %r10, %rax
        mulq    %rbx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rcx, %rcx
        movq    %r11, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rcx, %rcx
        notq    %rbx
        leaq    0x2(%rbx), %rbx
        movq    %r10, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rcx, %rcx
        xorl    %r9d, %r9d
        movq    %r11, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    %r9, %r8
        movl    $0x1, %ecx
        addq    %r12, %rcx
        leaq    -0x1(%rbx), %rbx
        adcq    %r13, %rbx
        leaq    -0x1(%r9), %r9
        movq    %r9, %rax
        adcq    %r14, %r9
        movl    $0xfffffffe, %r11d
        adcq    %r15, %r11
        adcq    %r8, %rax
        cmovbq  %rcx, %r12
        cmovbq  %rbx, %r13
        cmovbq  %r9, %r14
        cmovbq  %r11, %r15
        movq    %r12, 0x40(%rsp)
        movq    %r13, 0x48(%rsp)
        movq    %r14, 0x50(%rsp)
        movq    %r15, 0x58(%rsp)
        movq    $0xffffffffffffffff, %r9
        xorl    %r11d, %r11d
        subq    0xa0(%rsp), %r9
        movabsq $0xffffffff, %r10
        sbbq    0xa8(%rsp), %r10
        sbbq    0xb0(%rsp), %r11
        movabsq $0xffffffff00000001, %r12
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
        leaq    0x1(%r12), %rcx
        movabsq $0xffffffff00000001, %rax
        mulq    %rcx
        movq    %rcx, %rbx
        shlq    $0x20, %rbx
        addq    %rcx, %r8
        sbbq    $0x0, %rbx
        subq    %rbx, %r9
        sbbq    $0x0, %r10
        sbbq    %rax, %r11
        sbbq    %rdx, %rcx
        decq    %rcx
        movl    $0xffffffff, %eax
        andq    %rcx, %rax
        xorl    %edx, %edx
        subq    %rax, %rdx
        addq    %rcx, %r8
        movq    %r8, 0xa0(%rsp)
        adcq    %rax, %r9
        movq    %r9, 0xa8(%rsp)
        adcq    $0x0, %r10
        movq    %r10, 0xb0(%rsp)
        adcq    %rdx, %r11
        movq    %r11, 0xb8(%rsp)
        movq    0x40(%rsp), %rax
        subq    (%rsp), %rax
        movq    0x48(%rsp), %rcx
        sbbq    0x8(%rsp), %rcx
        movq    0x50(%rsp), %r8
        sbbq    0x10(%rsp), %r8
        movq    0x58(%rsp), %r9
        sbbq    0x18(%rsp), %r9
        movl    $0xffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        addq    %r11, %rax
        movq    %rax, 0x40(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x48(%rsp)
        adcq    $0x0, %r8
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
        movabsq $0x100000000, %rbx
        movq    %r8, %rax
        mulq    %rbx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %rcx, %rcx
        movq    %r9, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rcx, %rcx
        notq    %rbx
        leaq    0x2(%rbx), %rbx
        movq    %r8, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rcx, %rcx
        xorl    %r8d, %r8d
        movq    %r9, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    %r8, %r14
        adcq    %r8, %r15
        adcq    %r8, %r8
        movabsq $0x100000000, %rbx
        movq    %r10, %rax
        mulq    %rbx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rcx, %rcx
        movq    %r11, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rcx, %rcx
        notq    %rbx
        leaq    0x2(%rbx), %rbx
        movq    %r10, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rcx, %rcx
        xorl    %r9d, %r9d
        movq    %r11, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    %r9, %r8
        movl    $0x1, %ecx
        addq    %r12, %rcx
        leaq    -0x1(%rbx), %rbx
        adcq    %r13, %rbx
        leaq    -0x1(%r9), %r9
        movq    %r9, %rax
        adcq    %r14, %r9
        movl    $0xfffffffe, %r11d
        adcq    %r15, %r11
        adcq    %r8, %rax
        cmovbq  %rcx, %r12
        cmovbq  %rbx, %r13
        cmovbq  %r9, %r14
        cmovbq  %r11, %r15
        movq    %r12, (%rsp)
        movq    %r13, 0x8(%rsp)
        movq    %r14, 0x10(%rsp)
        movq    %r15, 0x18(%rsp)
        movq    0x60(%rsp), %rbx
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        movq    %rax, %r8
        movq    %rdx, %r9
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        xorl    %r10d, %r10d
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        xorl    %r11d, %r11d
        addq    %rax, %r10
        adcq    %rdx, %r11
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        xorl    %r12d, %r12d
        addq    %rax, %r11
        adcq    %rdx, %r12
        movq    0x68(%rsp), %rbx
        xorl    %r13d, %r13d
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r14, %r14
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        subq    %r14, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r14, %r14
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        subq    %r14, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r14, %r14
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        subq    %r14, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        xorl    %r14d, %r14d
        movabsq $0x100000000, %rbx
        movq    %r8, %rax
        mulq    %rbx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r15, %r15
        movq    %r9, %rax
        mulq    %rbx
        subq    %r15, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r15, %r15
        notq    %rbx
        leaq    0x2(%rbx), %rbx
        movq    %r8, %rax
        mulq    %rbx
        subq    %r15, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r15, %r15
        movq    %r9, %rax
        mulq    %rbx
        subq    %r15, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    %r14, %r14
        movq    0x70(%rsp), %rbx
        xorl    %r15d, %r15d
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r8, %r8
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r8, %r8
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r8, %r8
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    %r15, %r15
        movq    0x78(%rsp), %rbx
        xorl    %r8d, %r8d
        movq    0xa0(%rsp), %rax
        mulq    %rbx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r9, %r9
        movq    0xa8(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r9, %r9
        movq    0xb0(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r9, %r9
        movq    0xb8(%rsp), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    %r8, %r8
        xorl    %r9d, %r9d
        movabsq $0x100000000, %rbx
        movq    %r10, %rax
        mulq    %rbx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rcx, %rcx
        movq    %r11, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rcx, %rcx
        notq    %rbx
        leaq    0x2(%rbx), %rbx
        movq    %r10, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rcx, %rcx
        movq    %r11, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    %r9, %r8
        movl    $0x1, %ecx
        addq    %r12, %rcx
        decq    %rbx
        adcq    %r13, %rbx
        decq    %r9
        movq    %r9, %rax
        adcq    %r14, %r9
        movl    $0xfffffffe, %r11d
        adcq    %r15, %r11
        adcq    %r8, %rax
        cmovbq  %rcx, %r12
        cmovbq  %rbx, %r13
        cmovbq  %r9, %r14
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
        movl    $0xffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        addq    %r11, %rax
        movq    %rax, 0x40(%rdi)
        adcq    %r10, %rcx
        movq    %rcx, 0x48(%rdi)
        adcq    $0x0, %r8
        movq    %r8, 0x50(%rdi)
        adcq    %rdx, %r9
        movq    %r9, 0x58(%rdi)
        movq    0x98(%rsp), %r11
        movq    %r11, %rcx
        movq    0x90(%rsp), %r10
        shldq   $0x2, %r10, %r11
        movq    0x88(%rsp), %r9
        shldq   $0x2, %r9, %r10
        movq    0x80(%rsp), %r8
        shldq   $0x2, %r8, %r9
        shlq    $0x2, %r8
        shrq    $0x3e, %rcx
        addq    $0x1, %rcx
        subq    0xa0(%rsp), %r8
        sbbq    0xa8(%rsp), %r9
        sbbq    0xb0(%rsp), %r10
        sbbq    0xb8(%rsp), %r11
        sbbq    $0x0, %rcx
        movabsq $0xffffffff00000001, %rax
        mulq    %rcx
        movq    %rcx, %rbx
        shlq    $0x20, %rbx
        addq    %rcx, %r8
        sbbq    $0x0, %rbx
        subq    %rbx, %r9
        sbbq    $0x0, %r10
        sbbq    %rax, %r11
        sbbq    %rdx, %rcx
        decq    %rcx
        movl    $0xffffffff, %eax
        andq    %rcx, %rax
        xorl    %edx, %edx
        subq    %rax, %rdx
        addq    %rcx, %r8
        movq    %r8, (%rdi)
        adcq    %rax, %r9
        movq    %r9, 0x8(%rdi)
        adcq    $0x0, %r10
        movq    %r10, 0x10(%rdi)
        adcq    %rdx, %r11
        movq    %r11, 0x18(%rdi)
        movq    $0xffffffffffffffff, %r8
        xorl    %r10d, %r10d
        subq    (%rsp), %r8
        movabsq $0xffffffff, %r9
        sbbq    0x8(%rsp), %r9
        sbbq    0x10(%rsp), %r10
        movabsq $0xffffffff00000001, %r11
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
        leaq    0x1(%r12), %rcx
        movabsq $0xffffffff00000001, %rax
        mulq    %rcx
        movq    %rcx, %rbx
        shlq    $0x20, %rbx
        addq    %rcx, %r8
        sbbq    $0x0, %rbx
        subq    %rbx, %r9
        sbbq    $0x0, %r10
        sbbq    %rax, %r11
        sbbq    %rdx, %rcx
        decq    %rcx
        movl    $0xffffffff, %eax
        andq    %rcx, %rax
        xorl    %edx, %edx
        subq    %rax, %rdx
        addq    %rcx, %r8
        movq    %r8, 0x20(%rdi)
        adcq    %rax, %r9
        movq    %r9, 0x28(%rdi)
        adcq    $0x0, %r10
        movq    %r10, 0x30(%rdi)
        adcq    %rdx, %r11
        movq    %r11, 0x38(%rdi)
        CFI_INC_RSP(192)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjdouble)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjmixadd)

Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjmixadd:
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
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_p256)
        movq    0xc0(%rsp), %rdi
        movq    0xc8(%rsp), %rsi
        leaq    0x20(%rbp), %rdx
        leaq    0x20(%rsp), %rdi
        leaq    0x40(%rsi), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
        movq    0xc0(%rsp), %rdi
        movq    0xc8(%rsp), %rsi
        leaq    (%rbp), %rdx
        leaq    0x40(%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
        movq    0xc0(%rsp), %rdi
        movq    0xc8(%rsp), %rsi
        leaq    0x20(%rsp), %rdx
        leaq    0x20(%rsp), %rdi
        leaq    (%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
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
        movl    $0xffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        addq    %r11, %rax
        movq    %rax, 0xa0(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0xa8(%rsp)
        adcq    $0x0, %r8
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
        movl    $0xffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        addq    %r11, %rax
        movq    %rax, 0x20(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x28(%rsp)
        adcq    $0x0, %r8
        movq    %r8, 0x30(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x38(%rsp)
        leaq    0x60(%rsp), %rdi
        leaq    0xa0(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_p256)
        movq    0xc0(%rsp), %rdi
        movq    0xc8(%rsp), %rsi
        leaq    (%rsp), %rdi
        leaq    0x20(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_p256)
        movq    0xc0(%rsp), %rdi
        movq    0xc8(%rsp), %rsi
        leaq    (%rsi), %rdx
        leaq    0x80(%rsp), %rdi
        leaq    0x60(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
        movq    0xc0(%rsp), %rdi
        movq    0xc8(%rsp), %rsi
        leaq    0x40(%rsp), %rdx
        leaq    0x40(%rsp), %rdi
        leaq    0x60(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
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
        movl    $0xffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        addq    %r11, %rax
        movq    %rax, (%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x8(%rsp)
        adcq    $0x0, %r8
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
        movl    $0xffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        addq    %r11, %rax
        movq    %rax, 0x60(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x68(%rsp)
        adcq    $0x0, %r8
        movq    %r8, 0x70(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x78(%rsp)
        leaq    0x40(%rsi), %rdx
        leaq    0xa0(%rsp), %rdi
        leaq    0xa0(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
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
        movl    $0xffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        addq    %r11, %rax
        movq    %rax, (%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x8(%rsp)
        adcq    $0x0, %r8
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
        movl    $0xffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        addq    %r11, %rax
        movq    %rax, 0x80(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x88(%rsp)
        adcq    $0x0, %r8
        movq    %r8, 0x90(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x98(%rsp)
        leaq    0x20(%rsi), %rdx
        leaq    0x60(%rsp), %rdi
        leaq    0x60(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
        movq    0xc0(%rsp), %rdi
        movq    0xc8(%rsp), %rsi
        leaq    0x80(%rsp), %rdx
        leaq    0x80(%rsp), %rdi
        leaq    0x20(%rsp), %rsi
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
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
        movl    $0xffffffff, %r10d
        sbbq    %r11, %r11
        xorq    %rdx, %rdx
        andq    %r11, %r10
        subq    %r10, %rdx
        addq    %r11, %rax
        movq    %rax, 0x80(%rsp)
        adcq    %r10, %rcx
        movq    %rcx, 0x88(%rsp)
        adcq    $0x0, %r8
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
        movq    $0xffffffff00000000, %rax
        cmovzq  %rax, %r9
        movq    $0xffffffffffffffff, %rax
        cmovzq  %rax, %r10
        movl    $0x00000000fffffffe, %eax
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

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjmixadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montinv_p256)

Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montinv_p256:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(240)
        movq    %rdi, 0xe0(%rsp)
        xorl    %ecx, %ecx
        movl    $0xffffffff, %edx
        movq    %rdx, %rbx
        leaq    -0x1(%rcx), %rax
        negq    %rdx
        movq    %rax, (%rsp)
        movq    %rbx, 0x8(%rsp)
        movq    %rcx, 0x10(%rsp)
        movq    %rdx, 0x18(%rsp)
        movq    %rcx, 0x20(%rsp)
        movq    (%rsi), %r8
        movq    0x8(%rsi), %r9
        movq    0x10(%rsi), %r10
        movq    0x18(%rsi), %r11
        leaq    0x1(%rcx), %rax
        addq    %r8, %rax
        leaq    -0x1(%rdx), %rbx
        adcq    %r9, %rbx
        notq    %rcx
        adcq    %r10, %rcx
        notq    %rdx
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
        movabsq $0xc000000140000, %rax
        movq    %rax, 0x78(%rsp)
        movabsq $0xffe8000000000000, %rax
        movq    %rax, 0x80(%rsp)
        movabsq $0xfffbffffffefffff, %rax
        movq    %rax, 0x88(%rsp)
        movabsq $0xbffffffebffff, %rax
        movq    %rax, 0x90(%rsp)
        movq    $0xa,  0xb0(%rsp)
        movq    $0x1,  0xb8(%rsp)
        jmp     Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_inv_midloop
Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_inv_loop:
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
        movq    $0xffffffffffffffff, %r9
        adcq    0x58(%rsp), %r9
        movq    $0x1fffffff, %r10
        adcq    0x60(%rsp), %r10
        movabsq $0x2000000000000000, %r11
        adcq    0x68(%rsp), %r11
        movabsq $0x1fffffffe0000000, %r12
        adcq    0x70(%rsp), %r12
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %r8
        shrq    $0x20, %r8
        addq    %rbx, %r9
        adcq    %r8, %r10
        adcq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rax, %rax
        movl    $0xffffffff, %ebx
        andq    %rax, %rbx
        movabsq $0xffffffff00000001, %rdx
        andq    %rax, %rdx
        subq    %rax, %r9
        movq    %r9, 0x50(%rsp)
        sbbq    %rbx, %r10
        movq    %r10, 0x58(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x60(%rsp)
        sbbq    %rdx, %r12
        movq    %r12, 0x68(%rsp)
        movabsq $0xe000000000000000, %r8
        addq    0x78(%rsp), %r8
        movq    $0xffffffffffffffff, %r9
        adcq    0x80(%rsp), %r9
        movq    $0x1fffffff, %r10
        adcq    0x88(%rsp), %r10
        movabsq $0x2000000000000000, %r11
        adcq    0x90(%rsp), %r11
        movabsq $0x1fffffffe0000000, %r12
        adcq    0x98(%rsp), %r12
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %r8
        shrq    $0x20, %r8
        addq    %rbx, %r9
        adcq    %r8, %r10
        adcq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rax, %rax
        movl    $0xffffffff, %ebx
        andq    %rax, %rbx
        movabsq $0xffffffff00000001, %rdx
        andq    %rax, %rdx
        subq    %rax, %r9
        movq    %r9, 0x78(%rsp)
        sbbq    %rbx, %r10
        movq    %r10, 0x80(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x88(%rsp)
        sbbq    %rdx, %r12
        movq    %r12, 0x90(%rsp)
Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_inv_midloop:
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
        jne     Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_inv_loop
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
        movq    $0xffffffffffffffff, %r9
        adcq    0x58(%rsp), %r9
        movq    $0x1fffffff, %r10
        adcq    0x60(%rsp), %r10
        movabsq $0x2000000000000000, %r11
        adcq    0x68(%rsp), %r11
        movabsq $0x1fffffffe0000000, %r12
        adcq    0x70(%rsp), %r12
        movq    %r8, %rbx
        shlq    $0x20, %rbx
        movabsq $0xffffffff00000001, %rax
        mulq    %r8
        shrq    $0x20, %r8
        addq    %rbx, %r9
        adcq    %r8, %r10
        adcq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rax, %rax
        movl    $0xffffffff, %ebx
        andq    %rax, %rbx
        movabsq $0xffffffff00000001, %rdx
        andq    %rax, %rdx
        subq    %rax, %r9
        movq    %r9, 0x50(%rsp)
        sbbq    %rbx, %r10
        movq    %r10, 0x58(%rsp)
        sbbq    $0x0, %r11
        movq    %r11, 0x60(%rsp)
        sbbq    %rdx, %r12
        movq    %r12, 0x68(%rsp)
        movq    0x50(%rsp), %r8
        movq    0x58(%rsp), %r9
        movq    0x60(%rsp), %r10
        movq    0x68(%rsp), %r11
        movl    $0x1, %eax
        movl    $0xffffffff, %ebx
        leaq    -0x2(%rax), %rcx
        leaq    -0x1(%rbx), %rdx
        notq    %rbx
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

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montinv_p256)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        movq    %rdx, %rcx
        movq    (%rcx), %rbx
        movq    (%rsi), %rax
        mulq    %rbx
        movq    %rax, %r8
        movq    %rdx, %r9
        movq    0x8(%rsi), %rax
        mulq    %rbx
        xorl    %r10d, %r10d
        addq    %rax, %r9
        adcq    %rdx, %r10
        movq    0x10(%rsi), %rax
        mulq    %rbx
        xorl    %r11d, %r11d
        addq    %rax, %r10
        adcq    %rdx, %r11
        movq    0x18(%rsi), %rax
        mulq    %rbx
        xorl    %r12d, %r12d
        addq    %rax, %r11
        adcq    %rdx, %r12
        movq    0x8(%rcx), %rbx
        xorl    %r13d, %r13d
        movq    (%rsi), %rax
        mulq    %rbx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r14, %r14
        movq    0x8(%rsi), %rax
        mulq    %rbx
        subq    %r14, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r14, %r14
        movq    0x10(%rsi), %rax
        mulq    %rbx
        subq    %r14, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r14, %r14
        movq    0x18(%rsi), %rax
        mulq    %rbx
        subq    %r14, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        xorl    %r14d, %r14d
        movabsq $0x100000000, %rbx
        movq    %r8, %rax
        mulq    %rbx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %r15, %r15
        movq    %r9, %rax
        mulq    %rbx
        subq    %r15, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r15, %r15
        notq    %rbx
        leaq    0x2(%rbx), %rbx
        movq    %r8, %rax
        mulq    %rbx
        subq    %r15, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r15, %r15
        movq    %r9, %rax
        mulq    %rbx
        subq    %r15, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    %r14, %r14
        movq    0x10(%rcx), %rbx
        xorl    %r15d, %r15d
        movq    (%rsi), %rax
        mulq    %rbx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %r8, %r8
        movq    0x8(%rsi), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r8, %r8
        movq    0x10(%rsi), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r8, %r8
        movq    0x18(%rsi), %rax
        mulq    %rbx
        subq    %r8, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    %r15, %r15
        movq    0x18(%rcx), %rbx
        xorl    %r8d, %r8d
        movq    (%rsi), %rax
        mulq    %rbx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %r9, %r9
        movq    0x8(%rsi), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %r9, %r9
        movq    0x10(%rsi), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %r9, %r9
        movq    0x18(%rsi), %rax
        mulq    %rbx
        subq    %r9, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    %r8, %r8
        xorl    %r9d, %r9d
        movabsq $0x100000000, %rbx
        movq    %r10, %rax
        mulq    %rbx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rcx, %rcx
        movq    %r11, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rcx, %rcx
        notq    %rbx
        leaq    0x2(%rbx), %rbx
        movq    %r10, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rcx, %rcx
        movq    %r11, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    %r9, %r8
        movl    $0x1, %ecx
        addq    %r12, %rcx
        decq    %rbx
        adcq    %r13, %rbx
        decq    %r9
        movq    %r9, %rax
        adcq    %r14, %r9
        movl    $0xfffffffe, %r11d
        adcq    %r15, %r11
        adcq    %r8, %rax
        cmovbq  %rcx, %r12
        cmovbq  %rbx, %r13
        cmovbq  %r9, %r14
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

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_p256)

Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_p256:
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
        movabsq $0x100000000, %rbx
        movq    %r8, %rax
        mulq    %rbx
        addq    %rax, %r9
        adcq    %rdx, %r10
        sbbq    %rcx, %rcx
        movq    %r9, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r10
        adcq    %rdx, %r11
        sbbq    %rcx, %rcx
        notq    %rbx
        leaq    0x2(%rbx), %rbx
        movq    %r8, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rcx, %rcx
        xorl    %r8d, %r8d
        movq    %r9, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    %r8, %r14
        adcq    %r8, %r15
        adcq    %r8, %r8
        movabsq $0x100000000, %rbx
        movq    %r10, %rax
        mulq    %rbx
        addq    %rax, %r11
        adcq    %rdx, %r12
        sbbq    %rcx, %rcx
        movq    %r11, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r12
        adcq    %rdx, %r13
        sbbq    %rcx, %rcx
        notq    %rbx
        leaq    0x2(%rbx), %rbx
        movq    %r10, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r13
        adcq    %rdx, %r14
        sbbq    %rcx, %rcx
        xorl    %r9d, %r9d
        movq    %r11, %rax
        mulq    %rbx
        subq    %rcx, %rdx
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    %r9, %r8
        movl    $0x1, %ecx
        addq    %r12, %rcx
        leaq    -0x1(%rbx), %rbx
        adcq    %r13, %rbx
        leaq    -0x1(%r9), %r9
        movq    %r9, %rax
        adcq    %r14, %r9
        movl    $0xfffffffe, %r11d
        adcq    %r15, %r11
        adcq    %r8, %rax
        cmovbq  %rcx, %r12
        cmovbq  %rbx, %r13
        cmovbq  %r9, %r14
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

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_p256)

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
.type S2N_BN_SYMBOL(p256_montjscalarmuldouble_VARIABLE_TIME_alt_table), %object
.size S2N_BN_SYMBOL(p256_montjscalarmuldouble_VARIABLE_TIME_alt_table), 4096
#elif defined(__APPLE__)
.const_data
#endif

        .balign 64
S2N_BN_SYMBOL(p256_montjscalarmuldouble_VARIABLE_TIME_alt_table):

// 1 * G

        .quad   0x79e730d418a9143c, 0x75ba95fc5fedb601
        .quad   0x79fb732b77622510, 0x18905f76a53755c6
        .quad   0xddf25357ce95560a, 0x8b4ab8e4ba19e45c
        .quad   0xd2e88688dd21f325, 0x8571ff1825885d85

// 3 * G

        .quad   0xffac3f904eebc127, 0xb027f84a087d81fb
        .quad   0x66ad77dd87cbbc98, 0x26936a3fb6ff747e
        .quad   0xb04c5c1fc983a7eb, 0x583e47ad0861fe1a
        .quad   0x788208311a2ee98e, 0xd5f06a29e587cc07

// 5 * G

        .quad   0xbe1b8aaec45c61f5, 0x90ec649a94b9537d
        .quad   0x941cb5aad076c20c, 0xc9079605890523c8
        .quad   0xeb309b4ae7ba4f10, 0x73c568efe5eb882b
        .quad   0x3540a9877e7a1f68, 0x73a076bb2dd1e916

// 7 * G

        .quad   0x0746354ea0173b4f, 0x2bd20213d23c00f7
        .quad   0xf43eaab50c23bb08, 0x13ba5119c3123e03
        .quad   0x2847d0303f5b9d4d, 0x6742f2f25da67bdd
        .quad   0xef933bdc77c94195, 0xeaedd9156e240867

// 9 * G

        .quad   0x75c96e8f264e20e8, 0xabe6bfed59a7a841
        .quad   0x2cc09c0444c8eb00, 0xe05b3080f0c4e16b
        .quad   0x1eb7777aa45f3314, 0x56af7bedce5d45e3
        .quad   0x2b6e019a88b12f1a, 0x086659cdfd835f9b

// 11 * G

        .quad   0xea7d260a6245e404, 0x9de407956e7fdfe0
        .quad   0x1ff3a4158dac1ab5, 0x3e7090f1649c9073
        .quad   0x1a7685612b944e88, 0x250f939ee57f61c8
        .quad   0x0c0daa891ead643d, 0x68930023e125b88e

// 13 * G

        .quad   0xccc425634b2ed709, 0x0e356769856fd30d
        .quad   0xbcbcd43f559e9811, 0x738477ac5395b759
        .quad   0x35752b90c00ee17f, 0x68748390742ed2e3
        .quad   0x7cd06422bd1f5bc1, 0xfbc08769c9e7b797

// 15 * G

        .quad   0x72bcd8b7bc60055b, 0x03cc23ee56e27e4b
        .quad   0xee337424e4819370, 0xe2aa0e430ad3da09
        .quad   0x40b8524f6383c45d, 0xd766355442a41b25
        .quad   0x64efa6de778a4797, 0x2042170a7079adf4

// 17 * G

        .quad   0x97091dcbd53c5c9d, 0xf17624b6ac0a177b
        .quad   0xb0f139752cfe2dff, 0xc1a35c0a6c7a574e
        .quad   0x227d314693e79987, 0x0575bf30e89cb80e
        .quad   0x2f4e247f0d1883bb, 0xebd512263274c3d0

// 19 * G

        .quad   0xfea912baa5659ae8, 0x68363aba25e1a16e
        .quad   0xb8842277752c41ac, 0xfe545c282897c3fc
        .quad   0x2d36e9e7dc4c696b, 0x5806244afba977c5
        .quad   0x85665e9be39508c1, 0xf720ee256d12597b

// 21 * G

        .quad   0x562e4cecc135b208, 0x74e1b2654783f47d
        .quad   0x6d2a506c5a3f3b30, 0xecead9f4c16762fc
        .quad   0xf29dd4b2e286e5b9, 0x1b0fadc083bb3c61
        .quad   0x7a75023e7fac29a4, 0xc086d5f1c9477fa3

// 23 * G

        .quad   0xf4f876532de45068, 0x37c7a7e89e2e1f6e
        .quad   0xd0825fa2a3584069, 0xaf2cea7c1727bf42
        .quad   0x0360a4fb9e4785a9, 0xe5fda49c27299f4a
        .quad   0x48068e1371ac2f71, 0x83d0687b9077666f

// 25 * G

        .quad   0xa4a319acd837879f, 0x6fc1b49eed6b67b0
        .quad   0xe395993332f1f3af, 0x966742eb65432a2e
        .quad   0x4b8dc9feb4966228, 0x96cc631243f43950
        .quad   0x12068859c9b731ee, 0x7b948dc356f79968

// 27 * G

        .quad   0x042c2af497e2feb4, 0xd36a42d7aebf7313
        .quad   0x49d2c9eb084ffdd7, 0x9f8aa54b2ef7c76a
        .quad   0x9200b7ba09895e70, 0x3bd0c66fddb7fb58
        .quad   0x2d97d10878eb4cbb, 0x2d431068d84bde31

// 29 * G

        .quad   0x5e5db46acb66e132, 0xf1be963a0d925880
        .quad   0x944a70270317b9e2, 0xe266f95948603d48
        .quad   0x98db66735c208899, 0x90472447a2fb18a3
        .quad   0x8a966939777c619f, 0x3798142a2a3be21b

// 31 * G

        .quad   0xe2f73c696755ff89, 0xdd3cf7e7473017e6
        .quad   0x8ef5689d3cf7600d, 0x948dc4f8b1fc87b4
        .quad   0xd9e9fe814ea53299, 0x2d921ca298eb6028
        .quad   0xfaecedfd0c9803fc, 0xf38ae8914d7b4745

// 33 * G

        .quad   0x871514560f664534, 0x85ceae7c4b68f103
        .quad   0xac09c4ae65578ab9, 0x33ec6868f044b10c
        .quad   0x6ac4832b3a8ec1f1, 0x5509d1285847d5ef
        .quad   0xf909604f763f1574, 0xb16c4303c32f63c4

// 35 * G

        .quad   0xfd16847fdec67ef5, 0x742ee464233e76b7
        .quad   0x0b8e4134efc2b4c8, 0xca640b8642a3e521
        .quad   0x653a01908ceb6aa9, 0x313c300c547852d5
        .quad   0x24e4ab126b237af7, 0x2ba901628bb47af8

// 37 * G

        .quad   0x00467bc58cce08b5, 0xb636458c7f178d55
        .quad   0xc5748baea677d806, 0x2763a387dfa394eb
        .quad   0xa12b448a7d3cebb6, 0xe7adda3e6f20d850
        .quad   0xf63ebce51558462c, 0x58b36143620088a8

// 39 * G

        .quad   0xa9d89488a059c142, 0x6f5ae714ff0b9346
        .quad   0x068f237d16fb3664, 0x5853e4c4363186ac
        .quad   0xe2d87d2363c52f98, 0x2ec4a76681828876
        .quad   0x47b864fae14e7b1c, 0x0c0bc0e569192408

// 41 * G

        .quad   0x624d60492ed22e91, 0x6fdfe0b56f072822
        .quad   0xeeca111539ce2271, 0x98100a4fdb01614f
        .quad   0xb6b0daa2a35c628f, 0xb6f94d2ec87e9a47
        .quad   0xc67732591d57d9ce, 0xf70bfeec03884a7b

// 43 * G

        .quad   0x4ff23ffd248a7d06, 0x80c5bfb4878873fa
        .quad   0xb7d9ad9005745981, 0x179c85db3db01994
        .quad   0xba41b06261a6966c, 0x4d82d052eadce5a8
        .quad   0x9e91cd3ba5e6a318, 0x47795f4f95b2dda0

// 45 * G

        .quad   0x1ee426ccd5cd79bf, 0x0032940b946c6e18
        .quad   0x1b1e8ae057477f58, 0xe94f7d346d823278
        .quad   0xc747cb96782ba21a, 0xc5254469f72b33a5
        .quad   0x772ef6dec7f80c81, 0xd73acbfe2cd9e6b5

// 47 * G

        .quad   0x283c7513caa76097, 0x0a624fa936c83906
        .quad   0x6b20afec715af2c7, 0x4b969974eba78bfd
        .quad   0x220755ccd921d60e, 0x9b944e107baeca13
        .quad   0x04819d515ded93d4, 0x9bbff86e6dddfd27

// 49 * G

        .quad   0x21950b421ff6acd3, 0xffe7048453dc6909
        .quad   0xff4cd0b228766127, 0xabdbe6084fb7db2b
        .quad   0x837c92285e1109e8, 0x26147d27f4645b5a
        .quad   0x4d78f592f7818ed8, 0xd394077ef247fa36

// 51 * G

        .quad   0x508cec1c3b3f64c9, 0xe20bc0ba1e5edf3f
        .quad   0xda1deb852f4318d4, 0xd20ebe0d5c3fa443
        .quad   0x370b4ea773241ea3, 0x61f1511c5e1a5f65
        .quad   0x99a5e23d82681c62, 0xd731e383a2f54c2d

// 53 * G

        .quad   0x97359638546c4d8d, 0x5f9c3fc492f24679
        .quad   0x912e8beda8c8acd9, 0xec3a318d306634b0
        .quad   0x80167f41c31cb264, 0x3db82f6f522113f2
        .quad   0xb155bcd2dcafe197, 0xfba1da5943465283

// 55 * G

        .quad   0x258bbbf9e7305683, 0x31eea5bf07ef5be6
        .quad   0x0deb0e4a46c814c1, 0x5cee8449a7b730dd
        .quad   0xeab495c5a0182bde, 0xee759f879e27a6b4
        .quad   0xc2cf6a6880e518ca, 0x25e8013ff14cf3f4

// 57 * G

        .quad   0x3ec832e77acaca28, 0x1bfeea57c7385b29
        .quad   0x068212e3fd1eaf38, 0xc13298306acf8ccc
        .quad   0xb909f2db2aac9e59, 0x5748060db661782a
        .quad   0xc5ab2632c79b7a01, 0xda44c6c600017626

// 59 * G

        .quad   0x69d44ed65c46aa8e, 0x2100d5d3a8d063d1
        .quad   0xcb9727eaa2d17c36, 0x4c2bab1b8add53b7
        .quad   0xa084e90c15426704, 0x778afcd3a837ebea
        .quad   0x6651f7017ce477f8, 0xa062499846fb7a8b

// 61 * G

        .quad   0x3667eb1a7f4c04cc, 0x59556621a9404f84
        .quad   0x71cdf6537eceb50a, 0x994a44a69b8335fa
        .quad   0xd7faf819dbeb9b69, 0x473c5680eed4350d
        .quad   0xb6658466da44bba2, 0x0d1bc780872bdbf3

// 63 * G

        .quad   0xb8d3d9319ff91fe5, 0x039c4800f0518eed
        .quad   0x95c376329182cb26, 0x0763a43482fc568d
        .quad   0x707c04d5383e76ba, 0xac98b930824e8197
        .quad   0x92bf7c8f91230de0, 0x90876a0140959b70

// 65 * G

        .quad   0xdc2306ebfcdbb2b2, 0x79527db7ba66f4b9
        .quad   0xbf639ed67765765e, 0x01628c4706b6090a
        .quad   0x66eb62f1b957b4a1, 0x33cb7691ba659f46
        .quad   0x2c90d98cf3e055d6, 0x7d096ac42f174750

// 67 * G

        .quad   0x86f04d3b51f9c391, 0xc16d0c52a48a4ddd
        .quad   0xfc88362a891ea186, 0xe8218ad07de96a54
        .quad   0x2c735ac12f33af7a, 0x05af456a06620ae8
        .quad   0xde3ec728c30a96a0, 0xfd59d7eb9a8f62d9

// 69 * G

        .quad   0x9e5da11cc5e79347, 0x87986a54361bfe25
        .quad   0xc856868891e9ae09, 0x49d3ad05548efa2a
        .quad   0x987b0687f4eb5cf6, 0x9bea0d0f2655d14f
        .quad   0x2126ac553a8dd126, 0x6d37b1fa546fbecc

// 71 * G

        .quad   0xf19f382e92aa7864, 0x49c7cb94fc05804b
        .quad   0xf94aa89b40750d01, 0xdd421b5d4a210364
        .quad   0x56cd001e39df3672, 0x030a119fdd4af1ec
        .quad   0x11f947e696cd0572, 0x574cc7b293786791

// 73 * G

        .quad   0xae8f8fe1eeb03d1a, 0x2b34a7dc096fb852
        .quad   0x794922ef17e29b1a, 0xb2dacdf66ef82fce
        .quad   0xdb8dcc81f42911ee, 0xb871ba63e405ca09
        .quad   0xa66d92525e82d5b3, 0xc39725521af82878

// 75 * G

        .quad   0x616d2c02fb760095, 0xcfa8ca0e2a7aa6ab
        .quad   0xf123716223af72e0, 0xa22f8fbea42fd1f6
        .quad   0x5072758b78f3d040, 0x7be19f0ded4437a8
        .quad   0xe79807a770456a7e, 0x24a1bde1d0c2302d

// 77 * G

        .quad   0x0a2193bfc266f85c, 0x719a87be5a0ec9ce
        .quad   0x9c30c6422b2f9c49, 0xdb15e4963d5baeb1
        .quad   0x83c3139be0d37321, 0x4788522b2e9fdbb2
        .quad   0x2b4f0c7877eb94ea, 0x854dc9d595105f9e

// 79 * G

        .quad   0xa40206d330ff0e92, 0xdd306e2a05176f8b
        .quad   0x58f6428165f89e14, 0x5ed556aae89327fc
        .quad   0xc2b1870af8321bb8, 0x097a54ff99227b16
        .quad   0xd07370c450128375, 0xb75df5ec191a421f

// 81 * G

        .quad   0xd3a5d81fc63d5e79, 0x8e9d0af402ba3183
        .quad   0xb097c711165c6e4c, 0xe0beeb1aebff18d3
        .quad   0xfe657f130801937b, 0xa02dbc426fe5b29d
        .quad   0xcbdbfdb9cf290d1f, 0x7acf4419e85bc145

// 83 * G

        .quad   0x2c9ee62dc3363a22, 0x125d4714ec67199a
        .quad   0xf87abebf2ab80485, 0xcf3086e87a243ca4
        .quad   0x5c52b051c64e09dd, 0x5e9b16125625aad7
        .quad   0x0536a39db19c6126, 0x97f0013247b64be5

// 85 * G

        .quad   0x3646b0dd7e1ee314, 0xef617e0025af7677
        .quad   0x36bf2f65ea65641a, 0xabfc8457b5e11eff
        .quad   0x998dfac18f1192b6, 0xce91ee270142811b
        .quad   0xbb0066ae1f282369, 0x159751e2e1cbaebe

// 87 * G

        .quad   0x516329ff7b4d8b2c, 0xb856664a2d4b409b
        .quad   0x041252997f6b0670, 0x2bd0204360826caa
        .quad   0x010e522661ddbcb1, 0xcd07bc34c235d56c
        .quad   0xa8f439ab06e58e3e, 0xaf490825d5cff157

// 89 * G

        .quad   0xc1ee6264a7eabe67, 0x62d51e29fd54487d
        .quad   0x3ea123446310eb5a, 0xbd88aca74765b805
        .quad   0xb7b284be14fb691a, 0x640388f83b9fffef
        .quad   0x7ab49dd209f98f9a, 0x7150f87e7211e445

// 91 * G

        .quad   0xd81ad9386982f865, 0x27113bb4ae6a94b8
        .quad   0x4a39f02bbedd4f47, 0x0211de8fd5692705
        .quad   0xd587138c63c92f69, 0x2354719f6237fc68
        .quad   0xfa8a5b9b0b46a59f, 0x4a70abf75c554ed3

// 93 * G

        .quad   0x64cfdc70d9453d29, 0x0aeaca9afd36b1af
        .quad   0x4a278686e1639607, 0x0581b4711fdf2498
        .quad   0x82290e253d61f6d2, 0x20b021c3df219dc5
        .quad   0xff6c1a78f9a2852f, 0x435ac466954ffbb3

// 95 * G

        .quad   0x263e039bb308cc40, 0x6684ad762b346fd2
        .quad   0x9a127f2bcaa12d0d, 0x76a8f9fea974291f
        .quad   0xc802049b68aa19e4, 0x65499c990c5dbba0
        .quad   0xee1b1cb5344455a1, 0x3f293fda2cd6f439

// 97 * G

        .quad   0xdc90323bafceb64d, 0xda8cdb78397e43f4
        .quad   0xee848e1d2566805e, 0xf1ae5380578181c7
        .quad   0x2dc7b8e69c70c77c, 0x85f4d9c45b68b7e7
        .quad   0x84577f1f3260b767, 0x1fbd470f53cf3e69

// 99 * G

        .quad   0x2d037bf83f9432b4, 0xb1f1abb66a7b4371
        .quad   0x650522fd4a9a3b17, 0xbc438ae1a4e65b07
        .quad   0x31b57ea284693c04, 0x7ab58a3f75503e46
        .quad   0x03a3c2c7b98ff4b3, 0x4a673fe054fcd65a

// 101 * G

        .quad   0xb7a96e0a4ea6fdf7, 0xbbe914d3b99cd026
        .quad   0x6a610374c569a602, 0xe9b1c23914da499e
        .quad   0xb5f6f0feadc19a99, 0x731251826f21687c
        .quad   0x5a8a14644be77793, 0x94ce9e0adba8bfc7

// 103 * G

        .quad   0x564bdda6c71f8d02, 0xd0a875e919f7f72c
        .quad   0x57670e41bf619241, 0xf51ec8724c3c386f
        .quad   0x00aec19ee8bf7d17, 0x5df79360286166f3
        .quad   0xa6fae60930a4f924, 0x1429b1f8ae1d3ed8

// 105 * G

        .quad   0xde6ddcb77b371390, 0xcb11125c02a9ba44
        .quad   0xc08ec1602b1d28fd, 0x680d5abf65e03a86
        .quad   0xd5ec7bbbf5327839, 0xc87057ca3bce7fe5
        .quad   0x4e346db071cbfc97, 0xd3d6d111ee9e512f

// 107 * G

        .quad   0x2ca0ba9c3796f4c7, 0x3571e4d1592ce334
        .quad   0x28f9cdebe9f6e877, 0xee206023efce1a70
        .quad   0xb2159e08b76369dc, 0x2754e4260a7f687c
        .quad   0xe008039e02de2ff1, 0xccd7e9418ea700c1

// 109 * G

        .quad   0xaec63acbdd10edd0, 0xfd4f61e491ae8d13
        .quad   0xe7b092174df861f4, 0x3720b2475548de20
        .quad   0xaf419847ebf3df78, 0xe7229d8956cd660d
        .quad   0x0cd622baeb879899, 0x5fdaee391cab12c7

// 111 * G

        .quad   0xd87f4ae086653aa8, 0x327dac318072f08d
        .quad   0x098f37bb0832c416, 0x0cf804d77a9b6a20
        .quad   0x4b9c5438a67e2173, 0x1cc0d4cea23afa67
        .quad   0x270adcc57148b135, 0xf9af0acd904d4731

// 113 * G

        .quad   0xa125e6c1b7ebcb88, 0x3289e86e10ec0d40
        .quad   0xcc3a5ecb98353869, 0x734e0d078a2b0d3a
        .quad   0xe0d92e9a51933360, 0xfa6bcdb1786076b9
        .quad   0xd13cca90747f19ec, 0x61d8209d49f3a53d

// 115 * G

        .quad   0xad19e039119f6cab, 0xf15b920fa8dfce56
        .quad   0x8a2627c4851b5bc7, 0x7c3ff661d8ecca6e
        .quad   0xb9dd2bf2d5f5b5bf, 0x56b76c57baa43b27
        .quad   0xdc8df855fe2f4937, 0xe95dd9d8889821b2

// 117 * G

        .quad   0x08e4c4901b620dc4, 0x55a3bb1ad9699e92
        .quad   0x7890e8d547968833, 0xbbdbec7d79af29b1
        .quad   0x92750de73e51e1bc, 0x50cf6d11ad91a350
        .quad   0x9dc33392fa67285c, 0x2cdf7f854480ffe3

// 119 * G

        .quad   0x87af199e6cc47305, 0x062afb7c1e314dde
        .quad   0x2be22ba0f3a49fb4, 0x6ed0b988157b7f56
        .quad   0x8162cf502d653fd9, 0x17d29c64877b7497
        .quad   0xd7e814380f67b514, 0xfedf1014fe6ee703

// 121 * G

        .quad   0x14d7251a8c03e3f4, 0xd71602d5b0e5fe20
        .quad   0x27d2bf4f683b30d1, 0xe1a8d418f77f10e1
        .quad   0xa4941a1e76a0ead7, 0xff318484da0a4996
        .quad   0xaaf4d4e193394872, 0xae839cd80e99505c

// 123 * G

        .quad   0x62ea859803b58b02, 0x5a71497198a5ea8c
        .quad   0x1783d1b6917e4725, 0x2d7ca4d8f1e35487
        .quad   0x3f69b4d49b4d4324, 0xda04cc898e17ff54
        .quad   0x5870726c16e3e02a, 0xaeb9041c69e788c5

// 125 * G

        .quad   0xaab54cfc93740130, 0xf72dab6d225733fa
        .quad   0x04b76d2d1ed32559, 0xa9fe2396bb85b9cb
        .quad   0x128b0d24bf2219f0, 0x2292393b579f3ce2
        .quad   0x51dc5fac145ff0d5, 0xb16d6af8c3febbc1

// 127 * G

        .quad   0x36e84bb6dee35b41, 0x70e9016cdddfd928
        .quad   0x6072a061ae619f28, 0x15fe6a86904a36cf
        .quad   0x9ab6968bf6005965, 0xfd1c4a970ad602d0
        .quad   0xd0a8879244f403f2, 0x76759223abe3c14b
