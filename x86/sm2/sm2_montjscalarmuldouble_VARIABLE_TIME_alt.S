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

#include "_internal_s2n_bignum_x86.h"


        .intel_syntax noprefix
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
        CFI_PUSH(rdi)
        CFI_PUSH(rsi)
        mov     rdi, rcx
        mov     rsi, rdx
        mov     rdx, r8
        mov     rcx, r9
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_standard)
        CFI_POP(rsi)
        CFI_POP(rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(sm2_montjscalarmuldouble_VARIABLE_TIME_alt)
S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_standard)
Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_standard:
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

// Preserve the "res" input argument and point at the table of G multiples

        mov     res, rdi
        lea     gtab, [rip+S2N_BN_SYMBOL(sm2_montjscalarmuldouble_VARIABLE_TIME_alt_table)]

// Copy bscalar to "scalarg", zero-extended to 5 words, and zero the top
// word of "scalarq"

        mov     rax, [rcx]
        mov     [rsp+SCALARG], rax
        mov     rax, [rcx+8]
        mov     [rsp+SCALARG+8], rax
        mov     rax, [rcx+16]
        mov     [rsp+SCALARG+16], rax
        mov     rax, [rcx+24]
        mov     [rsp+SCALARG+24], rax
        xor     eax, eax
        mov     [rsp+SCALARG+32], rax
        mov     [rsp+SCALARQ+32], rax

// Test whether the input point is the point at infinity (z = 0). In that
// case replace the point by G and the scalar by 0: this gives the same
// result, and the point used for the table then always has order n_sm2.
// In the following, ZF is set iff the point is at infinity, and then rax
// is zero.

        mov     rax, [rdx+64]
        or      rax, [rdx+72]
        or      rax, [rdx+80]
        or      rax, [rdx+88]

// Copy the scalar, or 0, to the low 4 words of "scalarq"

        mov     r8, [rsi]
        cmovz   r8, rax
        mov     [rsp+SCALARQ], r8
        mov     r8, [rsi+8]
        cmovz   r8, rax
        mov     [rsp+SCALARQ+8], r8
        mov     r8, [rsi+16]
        cmovz   r8, rax
        mov     [rsp+SCALARQ+16], r8
        mov     r8, [rsi+24]
        cmovz   r8, rax
        mov     [rsp+SCALARQ+24], r8

// Set the first Jacobian table entry to the point, or to G with z = 1 in
// Montgomery form (2^256 mod p_sm2)

        mov     r8, [rdx]
        cmovz   r8, [gtab]
        mov     [rsp+JTAB], r8
        mov     r8, [rdx+8]
        cmovz   r8, [gtab+8]
        mov     [rsp+JTAB+8], r8
        mov     r8, [rdx+16]
        cmovz   r8, [gtab+16]
        mov     [rsp+JTAB+16], r8
        mov     r8, [rdx+24]
        cmovz   r8, [gtab+24]
        mov     [rsp+JTAB+24], r8
        mov     r8, [rdx+32]
        cmovz   r8, [gtab+32]
        mov     [rsp+JTAB+32], r8
        mov     r8, [rdx+40]
        cmovz   r8, [gtab+40]
        mov     [rsp+JTAB+40], r8
        mov     r8, [rdx+48]
        cmovz   r8, [gtab+48]
        mov     [rsp+JTAB+48], r8
        mov     r8, [rdx+56]
        cmovz   r8, [gtab+56]
        mov     [rsp+JTAB+56], r8
        mov     r8, [rdx+64]
        mov     r9, 0x0000000000000001
        cmovz   r8, r9
        mov     [rsp+JTAB+64], r8
        mov     r8, [rdx+72]
        mov     r9, 0x00000000ffffffff
        cmovz   r8, r9
        mov     [rsp+JTAB+72], r8
        mov     r8, [rdx+80]
        mov     r9, 0x0000000000000000
        cmovz   r8, r9
        mov     [rsp+JTAB+80], r8
        mov     r8, [rdx+88]
        mov     r9, 0x0000000100000000
        cmovz   r8, r9
        mov     [rsp+JTAB+88], r8

// Recode the scalars in wNAF form, width 5 for scalar and 8 for bscalar

        lea     rdi, [rsp+DIGQ]
        lea     rsi, [rsp+SCALARQ]
        mov     edx, 5
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_recode)

        lea     rdi, [rsp+DIGG]
        lea     rsi, [rsp+SCALARG]
        mov     edx, 8
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_recode)

// Compute the odd multiples P, 3 * P, ..., 15 * P in Jacobian form as
// successive sums with 2 * P, which is put in "tmp". Since P has order
// n_sm2, none of these additions is exceptional.

        lea     rdi, [rsp+TMP]
        lea     rsi, [rsp+JTAB]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjdouble)

        lea     rdi, [rsp+JTAB+JACSIZE*1]
        lea     rsi, [rsp+JTAB]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjadd)

        lea     rdi, [rsp+JTAB+JACSIZE*2]
        lea     rsi, [rsp+JTAB+JACSIZE*1]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjadd)

        lea     rdi, [rsp+JTAB+JACSIZE*3]
        lea     rsi, [rsp+JTAB+JACSIZE*2]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjadd)

        lea     rdi, [rsp+JTAB+JACSIZE*4]
        lea     rsi, [rsp+JTAB+JACSIZE*3]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjadd)

        lea     rdi, [rsp+JTAB+JACSIZE*5]
        lea     rsi, [rsp+JTAB+JACSIZE*4]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjadd)

        lea     rdi, [rsp+JTAB+JACSIZE*6]
        lea     rsi, [rsp+JTAB+JACSIZE*5]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjadd)

        lea     rdi, [rsp+JTAB+JACSIZE*7]
        lea     rsi, [rsp+JTAB+JACSIZE*6]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjadd)

// Convert the table entries to affine form in "atab" with a single modular
// inversion (Montgomery's simultaneous inversion trick). All of them are
// finite, so all their z coordinates are nonzero. First compute the prefix
// products z_0 * ... * z_k for k = 1, ..., 7 (Montgomery multiplications).

        lea     rdi, [rsp+PRODZ]
        lea     rsi, [rsp+JTAB+2*NUMSIZE]
        lea     rdx, [rsp+JTAB+JACSIZE*1+2*NUMSIZE]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+PRODZ+NUMSIZE*1]
        lea     rsi, [rsp+PRODZ]
        lea     rdx, [rsp+JTAB+JACSIZE*2+2*NUMSIZE]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+PRODZ+NUMSIZE*2]
        lea     rsi, [rsp+PRODZ+NUMSIZE*1]
        lea     rdx, [rsp+JTAB+JACSIZE*3+2*NUMSIZE]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+PRODZ+NUMSIZE*3]
        lea     rsi, [rsp+PRODZ+NUMSIZE*2]
        lea     rdx, [rsp+JTAB+JACSIZE*4+2*NUMSIZE]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+PRODZ+NUMSIZE*4]
        lea     rsi, [rsp+PRODZ+NUMSIZE*3]
        lea     rdx, [rsp+JTAB+JACSIZE*5+2*NUMSIZE]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+PRODZ+NUMSIZE*5]
        lea     rsi, [rsp+PRODZ+NUMSIZE*4]
        lea     rdx, [rsp+JTAB+JACSIZE*6+2*NUMSIZE]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+PRODZ+NUMSIZE*6]
        lea     rsi, [rsp+PRODZ+NUMSIZE*5]
        lea     rdx, [rsp+JTAB+JACSIZE*7+2*NUMSIZE]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

// Invert the full product

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+PRODZ+NUMSIZE*6]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montinv_sm2)

// Now for k = 7, ..., 1 get the inverse of z_k as invp * (z_0 * ... * z_{k-1})
// and update invp := invp * z_k, the inverse of z_0 * ... * z_{k-1}. Use the
// inverse of z_k to convert entry k, x := x / z_k^2 and y := y / z_k^3,
// and finally convert entry 0 the same way using invp = 1 / z_0.

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*5]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*7+2*NUMSIZE]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

// Convert entry 7

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+ATAB+AFFSIZE*7]
        lea     rsi, [rsp+JTAB+JACSIZE*7]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+ATAB+AFFSIZE*7+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*7+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*4]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*6+2*NUMSIZE]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

// Convert entry 6

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+ATAB+AFFSIZE*6]
        lea     rsi, [rsp+JTAB+JACSIZE*6]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+ATAB+AFFSIZE*6+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*6+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*3]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*5+2*NUMSIZE]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

// Convert entry 5

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+ATAB+AFFSIZE*5]
        lea     rsi, [rsp+JTAB+JACSIZE*5]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+ATAB+AFFSIZE*5+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*5+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*2]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*4+2*NUMSIZE]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

// Convert entry 4

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+ATAB+AFFSIZE*4]
        lea     rsi, [rsp+JTAB+JACSIZE*4]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+ATAB+AFFSIZE*4+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*4+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*1]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*3+2*NUMSIZE]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

// Convert entry 3

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+ATAB+AFFSIZE*3]
        lea     rsi, [rsp+JTAB+JACSIZE*3]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+ATAB+AFFSIZE*3+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*3+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*2+2*NUMSIZE]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

// Convert entry 2

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+ATAB+AFFSIZE*2]
        lea     rsi, [rsp+JTAB+JACSIZE*2]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+ATAB+AFFSIZE*2+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*2+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+2*NUMSIZE]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*1+2*NUMSIZE]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

// Convert entry 1

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+ATAB+AFFSIZE*1]
        lea     rsi, [rsp+JTAB+JACSIZE*1]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+ATAB+AFFSIZE*1+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*1+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

// Convert entry 0

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+INVP]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVP]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+ATAB]
        lea     rsi, [rsp+JTAB]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+ATAB+NUMSIZE]
        lea     rsi, [rsp+JTAB+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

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

// Main loop over the digit positions from the top, j = 256, ..., 0: double
// the accumulator, then add the signed table entries for the two digits
// at position j (if they are nonzero) with checked mixed additions. The
// digit bytes are loaded zero-extended and then sign-extended arithmetically.

        lea     digq, [rsp+DIGQ]
        lea     digg, [rsp+DIGG]
        mov     ebp, 256

Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_mainloop:
        lea     rdi, [rsp+ACC]
        lea     rsi, [rsp+ACC]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjdouble)

        movzx   esi, BYTE PTR [digq+j]
        test    esi, esi
        jz      Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_skipq
        xor     esi, 0x80
        sub     rsi, 0x80
        lea     rdi, [rsp+ATAB]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_addchk)
Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_skipq:

        movzx   esi, BYTE PTR [digg+j]
        test    esi, esi
        jz      Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_skipg
        xor     esi, 0x80
        sub     rsi, 0x80
        mov     rdi, gtab
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_addchk)
Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_skipg:

        sub     j, 1
        jnc     Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_mainloop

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
// Registers: r8 = w, r9 = 0, r10 = 2^(w-1), r11 = i, rax = win.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_recode)

Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_recode:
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
Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_recode_loop:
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
        cmp     r11, 257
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
// Only rax, rcx, rdx, rsi, rdi and r8 are modified here; the local
// subroutines called preserve rbx, rbp and r12-r15.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_addchk)

Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_addchk:
        CFI_START

// Point at the table entry, RDI + 64 * (|d| >> 1)

        mov     rax, rsi
        neg     rax
        cmovs   rax, rsi
        shr     rax, 1
        shl     rax, 6
        add     rdi, rax

// Copy it to "tabent", with y replaced by p_sm2 - y if d < 0

        mov     rax, [rdi]
        mov     [rsp+TABENT_C], rax
        mov     rax, [rdi+8]
        mov     [rsp+TABENT_C+8], rax
        mov     rax, [rdi+16]
        mov     [rsp+TABENT_C+16], rax
        mov     rax, [rdi+24]
        mov     [rsp+TABENT_C+24], rax
        mov     rax, 0xffffffffffffffff
        sub     rax, [rdi+32]
        mov     rcx, 0xffffffff00000000
        sbb     rcx, [rdi+40]
        mov     rdx, 0xffffffffffffffff
        sbb     rdx, [rdi+48]
        mov     r8, 0xfffffffeffffffff
        sbb     r8, [rdi+56]
        test    rsi, rsi
        cmovns  rax, [rdi+32]
        cmovns  rcx, [rdi+40]
        cmovns  rdx, [rdi+48]
        cmovns  r8, [rdi+56]
        mov     [rsp+TABENT_C+32], rax
        mov     [rsp+TABENT_C+40], rcx
        mov     [rsp+TABENT_C+48], rdx
        mov     [rsp+TABENT_C+56], r8

// Mixed addition tmp := acc + tabent

        lea     rdi, [rsp+TMP_C]
        lea     rsi, [rsp+ACC_C]
        lea     rdx, [rsp+TABENT_C]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjmixadd)

// If its z coordinate is nonzero, it is the sum: copy it to acc

        mov     rax, [rsp+TMP_C+64]
        or      rax, [rsp+TMP_C+72]
        or      rax, [rsp+TMP_C+80]
        or      rax, [rsp+TMP_C+88]
        jnz     Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_addchk_copy

// Otherwise acc = T or acc = -T. If y(acc) = y(T) * z(acc)^3 then acc = T
// and the sum is 2 * acc, computed in place. Otherwise acc = -T and the sum
// is the point at infinity, which "tmp" already represents (z = 0).

        lea     rdi, [rsp+ZZ2_C]
        lea     rsi, [rsp+ACC_C+64]
        lea     rdx, [rsp+ACC_C+64]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+ZZ3_C]
        lea     rsi, [rsp+ZZ2_C]
        lea     rdx, [rsp+ACC_C+64]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        lea     rdi, [rsp+ZZ2_C]
        lea     rsi, [rsp+TABENT_C+32]
        lea     rdx, [rsp+ZZ3_C]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

        mov     rax, [rsp+ZZ2_C]
        xor     rax, [rsp+ACC_C+32]
        mov     rcx, [rsp+ZZ2_C+8]
        xor     rcx, [rsp+ACC_C+40]
        mov     rdx, [rsp+ZZ2_C+16]
        xor     rdx, [rsp+ACC_C+48]
        mov     r8, [rsp+ZZ2_C+24]
        xor     r8, [rsp+ACC_C+56]
        or      rax, rcx
        or      rdx, r8
        or      rax, rdx
        jnz     Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_addchk_copy

        lea     rdi, [rsp+ACC_C]
        lea     rsi, [rsp+ACC_C]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjdouble)
        jmp     Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_addchk_end

Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_addchk_copy:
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
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(240)
        mov     [rsp+0xe0], rdi
        mov     [rsp+0xe8], rsi
        mov     rbp, rdx
        lea     rdi, [rsp]
        lea     rsi, [rsi+0x40]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_sm2)
        mov     rdi, [rsp+0xe0]
        mov     rsi, [rsp+0xe8]
        lea     rdi, [rsp+0xa0]
        lea     rsi, [rbp+0x40]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_sm2)
        mov     rdi, [rsp+0xe0]
        mov     rsi, [rsp+0xe8]
        lea     rdx, [rsi+0x20]
        lea     rdi, [rsp+0xc0]
        lea     rsi, [rbp+0x40]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        mov     rdi, [rsp+0xe0]
        mov     rsi, [rsp+0xe8]
        lea     rdx, [rbp+0x20]
        lea     rdi, [rsp+0x20]
        lea     rsi, [rsi+0x40]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        mov     rdi, [rsp+0xe0]
        mov     rsi, [rsp+0xe8]
        lea     rdx, [rbp]
        lea     rdi, [rsp+0x40]
        lea     rsi, [rsp]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        mov     rdi, [rsp+0xe0]
        mov     rsi, [rsp+0xe8]
        lea     rdx, [rsi]
        lea     rdi, [rsp+0x80]
        lea     rsi, [rsp+0xa0]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        mov     rdi, [rsp+0xe0]
        mov     rsi, [rsp+0xe8]
        lea     rdx, [rsp+0x20]
        lea     rdi, [rsp+0x20]
        lea     rsi, [rsp]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        mov     rdi, [rsp+0xe0]
        mov     rsi, [rsp+0xe8]
        lea     rdx, [rsp+0xc0]
        lea     rdi, [rsp+0xc0]
        lea     rsi, [rsp+0xa0]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        mov     rdi, [rsp+0xe0]
        mov     rsi, [rsp+0xe8]
        mov     rax, [rsp+0x40]
        sub     rax, [rsp+0x80]
        mov     rcx, [rsp+0x48]
        sbb     rcx, [rsp+0x88]
        mov     r8, [rsp+0x50]
        sbb     r8, [rsp+0x90]
        mov     r9, [rsp+0x58]
        sbb     r9, [rsp+0x98]
        mov     r10, 0xffffffff00000000
        sbb     r11, r11
        and     r10, r11
        mov     rdx, r11
        btr     rdx, 0x20
        add     rax, r11
        mov     [rsp+0xa0], rax
        adc     rcx, r10
        mov     [rsp+0xa8], rcx
        adc     r8, r11
        mov     [rsp+0xb0], r8
        adc     r9, rdx
        mov     [rsp+0xb8], r9
        mov     rax, [rsp+0x20]
        sub     rax, [rsp+0xc0]
        mov     rcx, [rsp+0x28]
        sbb     rcx, [rsp+0xc8]
        mov     r8, [rsp+0x30]
        sbb     r8, [rsp+0xd0]
        mov     r9, [rsp+0x38]
        sbb     r9, [rsp+0xd8]
        mov     r10, 0xffffffff00000000
        sbb     r11, r11
        and     r10, r11
        mov     rdx, r11
        btr     rdx, 0x20
        add     rax, r11
        mov     [rsp+0x20], rax
        adc     rcx, r10
        mov     [rsp+0x28], rcx
        adc     r8, r11
        mov     [rsp+0x30], r8
        adc     r9, rdx
        mov     [rsp+0x38], r9
        lea     rdi, [rsp+0x60]
        lea     rsi, [rsp+0xa0]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_sm2)
        mov     rdi, [rsp+0xe0]
        mov     rsi, [rsp+0xe8]
        lea     rdi, [rsp]
        lea     rsi, [rsp+0x20]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_sm2)
        mov     rdi, [rsp+0xe0]
        mov     rsi, [rsp+0xe8]
        lea     rdx, [rsp+0x80]
        lea     rdi, [rsp+0x80]
        lea     rsi, [rsp+0x60]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        mov     rdi, [rsp+0xe0]
        mov     rsi, [rsp+0xe8]
        lea     rdx, [rsp+0x40]
        lea     rdi, [rsp+0x40]
        lea     rsi, [rsp+0x60]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        mov     rdi, [rsp+0xe0]
        mov     rsi, [rsp+0xe8]
        mov     rax, [rsp]
        sub     rax, [rsp+0x80]
        mov     rcx, [rsp+0x8]
        sbb     rcx, [rsp+0x88]
        mov     r8, [rsp+0x10]
        sbb     r8, [rsp+0x90]
        mov     r9, [rsp+0x18]
        sbb     r9, [rsp+0x98]
        mov     r10, 0xffffffff00000000
        sbb     r11, r11
        and     r10, r11
        mov     rdx, r11
        btr     rdx, 0x20
        add     rax, r11
        mov     [rsp], rax
        adc     rcx, r10
        mov     [rsp+0x8], rcx
        adc     r8, r11
        mov     [rsp+0x10], r8
        adc     r9, rdx
        mov     [rsp+0x18], r9
        mov     rax, [rsp+0x40]
        sub     rax, [rsp+0x80]
        mov     rcx, [rsp+0x48]
        sbb     rcx, [rsp+0x88]
        mov     r8, [rsp+0x50]
        sbb     r8, [rsp+0x90]
        mov     r9, [rsp+0x58]
        sbb     r9, [rsp+0x98]
        mov     r10, 0xffffffff00000000
        sbb     r11, r11
        and     r10, r11
        mov     rdx, r11
        btr     rdx, 0x20
        add     rax, r11
        mov     [rsp+0x60], rax
        adc     rcx, r10
        mov     [rsp+0x68], rcx
        adc     r8, r11
        mov     [rsp+0x70], r8
        adc     r9, rdx
        mov     [rsp+0x78], r9
        lea     rdx, [rsi+0x40]
        lea     rdi, [rsp+0xa0]
        lea     rsi, [rsp+0xa0]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        mov     rdi, [rsp+0xe0]
        mov     rsi, [rsp+0xe8]
        mov     rax, [rsp]
        sub     rax, [rsp+0x40]
        mov     rcx, [rsp+0x8]
        sbb     rcx, [rsp+0x48]
        mov     r8, [rsp+0x10]
        sbb     r8, [rsp+0x50]
        mov     r9, [rsp+0x18]
        sbb     r9, [rsp+0x58]
        mov     r10, 0xffffffff00000000
        sbb     r11, r11
        and     r10, r11
        mov     rdx, r11
        btr     rdx, 0x20
        add     rax, r11
        mov     [rsp], rax
        adc     rcx, r10
        mov     [rsp+0x8], rcx
        adc     r8, r11
        mov     [rsp+0x10], r8
        adc     r9, rdx
        mov     [rsp+0x18], r9
        mov     rax, [rsp+0x80]
        sub     rax, [rsp]
        mov     rcx, [rsp+0x88]
        sbb     rcx, [rsp+0x8]
        mov     r8, [rsp+0x90]
        sbb     r8, [rsp+0x10]
        mov     r9, [rsp+0x98]
        sbb     r9, [rsp+0x18]
        mov     r10, 0xffffffff00000000
        sbb     r11, r11
        and     r10, r11
        mov     rdx, r11
        btr     rdx, 0x20
        add     rax, r11
        mov     [rsp+0x80], rax
        adc     rcx, r10
        mov     [rsp+0x88], rcx
        adc     r8, r11
        mov     [rsp+0x90], r8
        adc     r9, rdx
        mov     [rsp+0x98], r9
        lea     rdx, [rsp+0xc0]
        lea     rdi, [rsp+0x60]
        lea     rsi, [rsp+0x60]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        mov     rdi, [rsp+0xe0]
        mov     rsi, [rsp+0xe8]
        lea     rdx, [rbp+0x40]
        lea     rdi, [rsp+0xa0]
        lea     rsi, [rsp+0xa0]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        mov     rdi, [rsp+0xe0]
        mov     rsi, [rsp+0xe8]
        lea     rdx, [rsp+0x80]
        lea     rdi, [rsp+0x80]
        lea     rsi, [rsp+0x20]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        mov     rdi, [rsp+0xe0]
        mov     rsi, [rsp+0xe8]
        mov     rax, [rsp+0x80]
        sub     rax, [rsp+0x60]
        mov     rcx, [rsp+0x88]
        sbb     rcx, [rsp+0x68]
        mov     r8, [rsp+0x90]
        sbb     r8, [rsp+0x70]
        mov     r9, [rsp+0x98]
        sbb     r9, [rsp+0x78]
        mov     r10, 0xffffffff00000000
        sbb     r11, r11
        and     r10, r11
        mov     rdx, r11
        btr     rdx, 0x20
        add     rax, r11
        mov     [rsp+0x80], rax
        adc     rcx, r10
        mov     [rsp+0x88], rcx
        adc     r8, r11
        mov     [rsp+0x90], r8
        adc     r9, rdx
        mov     [rsp+0x98], r9
        mov     r8, [rsi+0x40]
        mov     r9, [rsi+0x48]
        mov     r10, [rsi+0x50]
        mov     r11, [rsi+0x58]
        mov     rax, r8
        mov     rdx, r9
        or      rax, r10
        or      rdx, r11
        or      rax, rdx
        neg     rax
        sbb     rax, rax
        mov     r12, [rbp+0x40]
        mov     r13, [rbp+0x48]
        mov     r14, [rbp+0x50]
        mov     r15, [rbp+0x58]
        mov     rbx, r12
        mov     rdx, r13
        or      rbx, r14
        or      rdx, r15
        or      rbx, rdx
        neg     rbx
        sbb     rbx, rbx
        cmp     rbx, rax
        cmovb   r12, r8
        cmovb   r13, r9
        cmovb   r14, r10
        cmovb   r15, r11
        cmovz   r12, [rsp+0xa0]
        cmovz   r13, [rsp+0xa8]
        cmovz   r14, [rsp+0xb0]
        cmovz   r15, [rsp+0xb8]
        mov     rax, [rsp]
        cmovb   rax, [rsi]
        cmovnbe rax, [rbp]
        mov     rbx, [rsp+0x8]
        cmovb   rbx, [rsi+0x8]
        cmovnbe rbx, [rbp+0x8]
        mov     rcx, [rsp+0x10]
        cmovb   rcx, [rsi+0x10]
        cmovnbe rcx, [rbp+0x10]
        mov     rdx, [rsp+0x18]
        cmovb   rdx, [rsi+0x18]
        cmovnbe rdx, [rbp+0x18]
        mov     r8, [rsp+0x80]
        cmovb   r8, [rsi+0x20]
        cmovnbe r8, [rbp+0x20]
        mov     r9, [rsp+0x88]
        cmovb   r9, [rsi+0x28]
        cmovnbe r9, [rbp+0x28]
        mov     r10, [rsp+0x90]
        cmovb   r10, [rsi+0x30]
        cmovnbe r10, [rbp+0x30]
        mov     r11, [rsp+0x98]
        cmovb   r11, [rsi+0x38]
        cmovnbe r11, [rbp+0x38]
        mov     [rdi], rax
        mov     [rdi+0x8], rbx
        mov     [rdi+0x10], rcx
        mov     [rdi+0x18], rdx
        mov     [rdi+0x20], r8
        mov     [rdi+0x28], r9
        mov     [rdi+0x30], r10
        mov     [rdi+0x38], r11
        mov     [rdi+0x40], r12
        mov     [rdi+0x48], r13
        mov     [rdi+0x50], r14
        mov     [rdi+0x58], r15
        CFI_INC_RSP(240)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjdouble)

Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjdouble:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(192)
        mov     rax, [rsi+0x40]
        mov     rbx, rax
        mul     rax
        mov     r8, rax
        mov     r15, rdx
        mov     rax, [rsi+0x48]
        mul     rbx
        mov     r9, rax
        mov     r10, rdx
        mov     rax, [rsi+0x58]
        mov     r13, rax
        mul     rbx
        mov     r11, rax
        mov     r12, rdx
        mov     rax, [rsi+0x50]
        mov     rbx, rax
        mul     r13
        mov     r13, rax
        mov     r14, rdx
        mov     rax, [rsi+0x40]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     rcx, rcx
        mov     rax, [rsi+0x48]
        mul     rbx
        sub     rdx, rcx
        add     r11, rax
        adc     r12, rdx
        sbb     rcx, rcx
        mov     rbx, [rsi+0x58]
        mov     rax, [rsi+0x48]
        mul     rbx
        sub     rdx, rcx
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        xor     ecx, ecx
        add     r9, r9
        adc     r10, r10
        adc     r11, r11
        adc     r12, r12
        adc     r13, r13
        adc     r14, r14
        adc     rcx, rcx
        mov     rax, [rsi+0x48]
        mul     rax
        add     r9, r15
        adc     r10, rax
        adc     r11, rdx
        sbb     r15, r15
        mov     rax, [rsi+0x50]
        mul     rax
        neg     r15
        adc     r12, rax
        adc     r13, rdx
        sbb     r15, r15
        mov     rax, [rsi+0x58]
        mul     rax
        neg     r15
        adc     r14, rax
        adc     rdx, rcx
        mov     r15, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rcx, r8
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r8
        sbb     rcx, 0x0
        sub     r9, rax
        sbb     r10, rcx
        sbb     r11, rdx
        sbb     r8, rbx
        mov     rax, r9
        shl     rax, 0x20
        mov     rcx, r9
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r9
        sbb     rcx, 0x0
        sub     r10, rax
        sbb     r11, rcx
        sbb     r8, rdx
        sbb     r9, rbx
        mov     rax, r10
        shl     rax, 0x20
        mov     rcx, r10
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r10
        sbb     rcx, 0x0
        sub     r11, rax
        sbb     r8, rcx
        sbb     r9, rdx
        sbb     r10, rbx
        mov     rax, r11
        shl     rax, 0x20
        mov     rcx, r11
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r11
        sbb     rcx, 0x0
        sub     r8, rax
        sbb     r9, rcx
        sbb     r10, rdx
        sbb     r11, rbx
        xor     eax, eax
        add     r12, r8
        adc     r13, r9
        adc     r14, r10
        adc     r15, r11
        adc     rax, rax
        mov     ecx, 0x1
        mov     edx, 0xffffffff
        xor     ebx, ebx
        add     rcx, r12
        lea     r11, [rdx+0x1]
        adc     rdx, r13
        lea     r8, [rbx-0x1]
        adc     rbx, r14
        adc     r11, r15
        adc     r8, rax
        cmovb   r12, rcx
        cmovb   r13, rdx
        cmovb   r14, rbx
        cmovb   r15, r11
        mov     [rsp], r12
        mov     [rsp+0x8], r13
        mov     [rsp+0x10], r14
        mov     [rsp+0x18], r15
        mov     rax, [rsi+0x20]
        mov     rbx, rax
        mul     rax
        mov     r8, rax
        mov     r15, rdx
        mov     rax, [rsi+0x28]
        mul     rbx
        mov     r9, rax
        mov     r10, rdx
        mov     rax, [rsi+0x38]
        mov     r13, rax
        mul     rbx
        mov     r11, rax
        mov     r12, rdx
        mov     rax, [rsi+0x30]
        mov     rbx, rax
        mul     r13
        mov     r13, rax
        mov     r14, rdx
        mov     rax, [rsi+0x20]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     rcx, rcx
        mov     rax, [rsi+0x28]
        mul     rbx
        sub     rdx, rcx
        add     r11, rax
        adc     r12, rdx
        sbb     rcx, rcx
        mov     rbx, [rsi+0x38]
        mov     rax, [rsi+0x28]
        mul     rbx
        sub     rdx, rcx
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        xor     ecx, ecx
        add     r9, r9
        adc     r10, r10
        adc     r11, r11
        adc     r12, r12
        adc     r13, r13
        adc     r14, r14
        adc     rcx, rcx
        mov     rax, [rsi+0x28]
        mul     rax
        add     r9, r15
        adc     r10, rax
        adc     r11, rdx
        sbb     r15, r15
        mov     rax, [rsi+0x30]
        mul     rax
        neg     r15
        adc     r12, rax
        adc     r13, rdx
        sbb     r15, r15
        mov     rax, [rsi+0x38]
        mul     rax
        neg     r15
        adc     r14, rax
        adc     rdx, rcx
        mov     r15, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rcx, r8
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r8
        sbb     rcx, 0x0
        sub     r9, rax
        sbb     r10, rcx
        sbb     r11, rdx
        sbb     r8, rbx
        mov     rax, r9
        shl     rax, 0x20
        mov     rcx, r9
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r9
        sbb     rcx, 0x0
        sub     r10, rax
        sbb     r11, rcx
        sbb     r8, rdx
        sbb     r9, rbx
        mov     rax, r10
        shl     rax, 0x20
        mov     rcx, r10
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r10
        sbb     rcx, 0x0
        sub     r11, rax
        sbb     r8, rcx
        sbb     r9, rdx
        sbb     r10, rbx
        mov     rax, r11
        shl     rax, 0x20
        mov     rcx, r11
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r11
        sbb     rcx, 0x0
        sub     r8, rax
        sbb     r9, rcx
        sbb     r10, rdx
        sbb     r11, rbx
        xor     eax, eax
        add     r12, r8
        adc     r13, r9
        adc     r14, r10
        adc     r15, r11
        adc     rax, rax
        mov     ecx, 0x1
        mov     edx, 0xffffffff
        xor     ebx, ebx
        add     rcx, r12
        lea     r11, [rdx+0x1]
        adc     rdx, r13
        lea     r8, [rbx-0x1]
        adc     rbx, r14
        adc     r11, r15
        adc     r8, rax
        cmovb   r12, rcx
        cmovb   r13, rdx
        cmovb   r14, rbx
        cmovb   r15, r11
        mov     [rsp+0x20], r12
        mov     [rsp+0x28], r13
        mov     [rsp+0x30], r14
        mov     [rsp+0x38], r15
        mov     rax, [rsi]
        sub     rax, [rsp]
        mov     rcx, [rsi+0x8]
        sbb     rcx, [rsp+0x8]
        mov     r8, [rsi+0x10]
        sbb     r8, [rsp+0x10]
        mov     r9, [rsi+0x18]
        sbb     r9, [rsp+0x18]
        movabs  r10, 0xffffffff00000000
        sbb     r11, r11
        and     r10, r11
        mov     rdx, r11
        btr     rdx, 0x20
        add     rax, r11
        mov     [rsp+0x60], rax
        adc     rcx, r10
        mov     [rsp+0x68], rcx
        adc     r8, r11
        mov     [rsp+0x70], r8
        adc     r9, rdx
        mov     [rsp+0x78], r9
        mov     rax, [rsi]
        add     rax, [rsp]
        mov     rcx, [rsi+0x8]
        adc     rcx, [rsp+0x8]
        mov     r8, [rsi+0x10]
        adc     r8, [rsp+0x10]
        mov     r9, [rsi+0x18]
        adc     r9, [rsp+0x18]
        movabs  r10, 0xffffffff00000000
        sbb     r11, r11
        and     r10, r11
        mov     rdx, r11
        btr     rdx, 0x20
        sub     rax, r11
        mov     [rsp+0x40], rax
        sbb     rcx, r10
        mov     [rsp+0x48], rcx
        sbb     r8, r11
        mov     [rsp+0x50], r8
        sbb     r9, rdx
        mov     [rsp+0x58], r9
        mov     rax, [rsp+0x40]
        mul     QWORD PTR [rsp+0x60]
        mov     r8, rax
        mov     r9, rdx
        xor     r10, r10
        xor     r11, r11
        mov     rax, [rsp+0x40]
        mul     QWORD PTR [rsp+0x68]
        add     r9, rax
        adc     r10, rdx
        mov     rax, [rsp+0x48]
        mul     QWORD PTR [rsp+0x60]
        add     r9, rax
        adc     r10, rdx
        adc     r11, r11
        xor     r12, r12
        mov     rax, [rsp+0x40]
        mul     QWORD PTR [rsp+0x70]
        add     r10, rax
        adc     r11, rdx
        adc     r12, r12
        mov     rax, [rsp+0x48]
        mul     QWORD PTR [rsp+0x68]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0x50]
        mul     QWORD PTR [rsp+0x60]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13, r13
        mov     rax, [rsp+0x40]
        mul     QWORD PTR [rsp+0x78]
        add     r11, rax
        adc     r12, rdx
        adc     r13, r13
        mov     rax, [rsp+0x48]
        mul     QWORD PTR [rsp+0x70]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0x50]
        mul     QWORD PTR [rsp+0x68]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0x58]
        mul     QWORD PTR [rsp+0x60]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        xor     r14, r14
        mov     rax, [rsp+0x48]
        mul     QWORD PTR [rsp+0x78]
        add     r12, rax
        adc     r13, rdx
        adc     r14, r14
        mov     rax, [rsp+0x50]
        mul     QWORD PTR [rsp+0x70]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     rax, [rsp+0x58]
        mul     QWORD PTR [rsp+0x68]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        xor     r15, r15
        mov     rax, [rsp+0x50]
        mul     QWORD PTR [rsp+0x78]
        add     r13, rax
        adc     r14, rdx
        adc     r15, r15
        mov     rax, [rsp+0x58]
        mul     QWORD PTR [rsp+0x70]
        add     r13, rax
        adc     r14, rdx
        adc     r15, 0x0
        mov     rax, [rsp+0x58]
        mul     QWORD PTR [rsp+0x78]
        add     r14, rax
        adc     r15, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rcx, r8
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r8
        sbb     rcx, 0x0
        sub     r9, rax
        sbb     r10, rcx
        sbb     r11, rdx
        sbb     r8, rbx
        mov     rax, r9
        shl     rax, 0x20
        mov     rcx, r9
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r9
        sbb     rcx, 0x0
        sub     r10, rax
        sbb     r11, rcx
        sbb     r8, rdx
        sbb     r9, rbx
        mov     rax, r10
        shl     rax, 0x20
        mov     rcx, r10
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r10
        sbb     rcx, 0x0
        sub     r11, rax
        sbb     r8, rcx
        sbb     r9, rdx
        sbb     r10, rbx
        mov     rax, r11
        shl     rax, 0x20
        mov     rcx, r11
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r11
        sbb     rcx, 0x0
        sub     r8, rax
        sbb     r9, rcx
        sbb     r10, rdx
        sbb     r11, rbx
        xor     eax, eax
        add     r12, r8
        adc     r13, r9
        adc     r14, r10
        adc     r15, r11
        adc     rax, rax
        mov     ecx, 0x1
        mov     edx, 0xffffffff
        xor     ebx, ebx
        add     rcx, r12
        lea     r11, [rdx+0x1]
        adc     rdx, r13
        lea     r8, [rbx-0x1]
        adc     rbx, r14
        adc     r11, r15
        adc     r8, rax
        cmovb   r12, rcx
        cmovb   r13, rdx
        cmovb   r14, rbx
        cmovb   r15, r11
        mov     [rsp+0x60], r12
        mov     [rsp+0x68], r13
        mov     [rsp+0x70], r14
        mov     [rsp+0x78], r15
        xor     r11, r11
        mov     rax, [rsi+0x20]
        add     rax, [rsi+0x40]
        mov     rcx, [rsi+0x28]
        adc     rcx, [rsi+0x48]
        mov     r8, [rsi+0x30]
        adc     r8, [rsi+0x50]
        mov     r9, [rsi+0x38]
        adc     r9, [rsi+0x58]
        adc     r11, r11
        sub     rax, 0xffffffffffffffff
        movabs  r10, 0xffffffff00000000
        sbb     rcx, r10
        sbb     r8, 0xffffffffffffffff
        movabs  rdx, 0xfffffffeffffffff
        sbb     r9, rdx
        sbb     r11, 0x0
        and     r10, r11
        and     rdx, r11
        add     rax, r11
        mov     [rsp+0x40], rax
        adc     rcx, r10
        mov     [rsp+0x48], rcx
        adc     r8, r11
        mov     [rsp+0x50], r8
        adc     r9, rdx
        mov     [rsp+0x58], r9
        mov     rax, [rsi]
        mul     QWORD PTR [rsp+0x20]
        mov     r8, rax
        mov     r9, rdx
        xor     r10, r10
        xor     r11, r11
        mov     rax, [rsi]
        mul     QWORD PTR [rsp+0x28]
        add     r9, rax
        adc     r10, rdx
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rsp+0x20]
        add     r9, rax
        adc     r10, rdx
        adc     r11, r11
        xor     r12, r12
        mov     rax, [rsi]
        mul     QWORD PTR [rsp+0x30]
        add     r10, rax
        adc     r11, rdx
        adc     r12, r12
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rsp+0x28]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rsp+0x20]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13, r13
        mov     rax, [rsi]
        mul     QWORD PTR [rsp+0x38]
        add     r11, rax
        adc     r12, rdx
        adc     r13, r13
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rsp+0x30]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rsp+0x28]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rsp+0x20]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        xor     r14, r14
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rsp+0x38]
        add     r12, rax
        adc     r13, rdx
        adc     r14, r14
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rsp+0x30]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rsp+0x28]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        xor     r15, r15
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rsp+0x38]
        add     r13, rax
        adc     r14, rdx
        adc     r15, r15
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rsp+0x30]
        add     r13, rax
        adc     r14, rdx
        adc     r15, 0x0
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rsp+0x38]
        add     r14, rax
        adc     r15, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rcx, r8
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r8
        sbb     rcx, 0x0
        sub     r9, rax
        sbb     r10, rcx
        sbb     r11, rdx
        sbb     r8, rbx
        mov     rax, r9
        shl     rax, 0x20
        mov     rcx, r9
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r9
        sbb     rcx, 0x0
        sub     r10, rax
        sbb     r11, rcx
        sbb     r8, rdx
        sbb     r9, rbx
        mov     rax, r10
        shl     rax, 0x20
        mov     rcx, r10
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r10
        sbb     rcx, 0x0
        sub     r11, rax
        sbb     r8, rcx
        sbb     r9, rdx
        sbb     r10, rbx
        mov     rax, r11
        shl     rax, 0x20
        mov     rcx, r11
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r11
        sbb     rcx, 0x0
        sub     r8, rax
        sbb     r9, rcx
        sbb     r10, rdx
        sbb     r11, rbx
        xor     eax, eax
        add     r12, r8
        adc     r13, r9
        adc     r14, r10
        adc     r15, r11
        adc     rax, rax
        mov     ecx, 0x1
        mov     edx, 0xffffffff
        xor     ebx, ebx
        add     rcx, r12
        lea     r11, [rdx+0x1]
        adc     rdx, r13
        lea     r8, [rbx-0x1]
        adc     rbx, r14
        adc     r11, r15
        adc     r8, rax
        cmovb   r12, rcx
        cmovb   r13, rdx
        cmovb   r14, rbx
        cmovb   r15, r11
        mov     [rsp+0x80], r12
        mov     [rsp+0x88], r13
        mov     [rsp+0x90], r14
        mov     [rsp+0x98], r15
        mov     rax, [rsp+0x60]
        mov     rbx, rax
        mul     rax
        mov     r8, rax
        mov     r15, rdx
        mov     rax, [rsp+0x68]
        mul     rbx
        mov     r9, rax
        mov     r10, rdx
        mov     rax, [rsp+0x78]
        mov     r13, rax
        mul     rbx
        mov     r11, rax
        mov     r12, rdx
        mov     rax, [rsp+0x70]
        mov     rbx, rax
        mul     r13
        mov     r13, rax
        mov     r14, rdx
        mov     rax, [rsp+0x60]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     rcx, rcx
        mov     rax, [rsp+0x68]
        mul     rbx
        sub     rdx, rcx
        add     r11, rax
        adc     r12, rdx
        sbb     rcx, rcx
        mov     rbx, [rsp+0x78]
        mov     rax, [rsp+0x68]
        mul     rbx
        sub     rdx, rcx
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        xor     ecx, ecx
        add     r9, r9
        adc     r10, r10
        adc     r11, r11
        adc     r12, r12
        adc     r13, r13
        adc     r14, r14
        adc     rcx, rcx
        mov     rax, [rsp+0x68]
        mul     rax
        add     r9, r15
        adc     r10, rax
        adc     r11, rdx
        sbb     r15, r15
        mov     rax, [rsp+0x70]
        mul     rax
        neg     r15
        adc     r12, rax
        adc     r13, rdx
        sbb     r15, r15
        mov     rax, [rsp+0x78]
        mul     rax
        neg     r15
        adc     r14, rax
        adc     rdx, rcx
        mov     r15, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rcx, r8
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r8
        sbb     rcx, 0x0
        sub     r9, rax
        sbb     r10, rcx
        sbb     r11, rdx
        sbb     r8, rbx
        mov     rax, r9
        shl     rax, 0x20
        mov     rcx, r9
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r9
        sbb     rcx, 0x0
        sub     r10, rax
        sbb     r11, rcx
        sbb     r8, rdx
        sbb     r9, rbx
        mov     rax, r10
        shl     rax, 0x20
        mov     rcx, r10
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r10
        sbb     rcx, 0x0
        sub     r11, rax
        sbb     r8, rcx
        sbb     r9, rdx
        sbb     r10, rbx
        mov     rax, r11
        shl     rax, 0x20
        mov     rcx, r11
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r11
        sbb     rcx, 0x0
        sub     r8, rax
        sbb     r9, rcx
        sbb     r10, rdx
        sbb     r11, rbx
        xor     eax, eax
        add     r12, r8
        adc     r13, r9
        adc     r14, r10
        adc     r15, r11
        adc     rax, rax
        mov     ecx, 0x1
        mov     edx, 0xffffffff
        xor     ebx, ebx
        add     rcx, r12
        lea     r11, [rdx+0x1]
        adc     rdx, r13
        lea     r8, [rbx-0x1]
        adc     rbx, r14
        adc     r11, r15
        adc     r8, rax
        cmovb   r12, rcx
        cmovb   r13, rdx
        cmovb   r14, rbx
        cmovb   r15, r11
        mov     [rsp+0xa0], r12
        mov     [rsp+0xa8], r13
        mov     [rsp+0xb0], r14
        mov     [rsp+0xb8], r15
        mov     rax, [rsp+0x40]
        mov     rbx, rax
        mul     rax
        mov     r8, rax
        mov     r15, rdx
        mov     rax, [rsp+0x48]
        mul     rbx
        mov     r9, rax
        mov     r10, rdx
        mov     rax, [rsp+0x58]
        mov     r13, rax
        mul     rbx
        mov     r11, rax
        mov     r12, rdx
        mov     rax, [rsp+0x50]
        mov     rbx, rax
        mul     r13
        mov     r13, rax
        mov     r14, rdx
        mov     rax, [rsp+0x40]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     rcx, rcx
        mov     rax, [rsp+0x48]
        mul     rbx
        sub     rdx, rcx
        add     r11, rax
        adc     r12, rdx
        sbb     rcx, rcx
        mov     rbx, [rsp+0x58]
        mov     rax, [rsp+0x48]
        mul     rbx
        sub     rdx, rcx
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        xor     ecx, ecx
        add     r9, r9
        adc     r10, r10
        adc     r11, r11
        adc     r12, r12
        adc     r13, r13
        adc     r14, r14
        adc     rcx, rcx
        mov     rax, [rsp+0x48]
        mul     rax
        add     r9, r15
        adc     r10, rax
        adc     r11, rdx
        sbb     r15, r15
        mov     rax, [rsp+0x50]
        mul     rax
        neg     r15
        adc     r12, rax
        adc     r13, rdx
        sbb     r15, r15
        mov     rax, [rsp+0x58]
        mul     rax
        neg     r15
        adc     r14, rax
        adc     rdx, rcx
        mov     r15, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rcx, r8
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r8
        sbb     rcx, 0x0
        sub     r9, rax
        sbb     r10, rcx
        sbb     r11, rdx
        sbb     r8, rbx
        mov     rax, r9
        shl     rax, 0x20
        mov     rcx, r9
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r9
        sbb     rcx, 0x0
        sub     r10, rax
        sbb     r11, rcx
        sbb     r8, rdx
        sbb     r9, rbx
        mov     rax, r10
        shl     rax, 0x20
        mov     rcx, r10
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r10
        sbb     rcx, 0x0
        sub     r11, rax
        sbb     r8, rcx
        sbb     r9, rdx
        sbb     r10, rbx
        mov     rax, r11
        shl     rax, 0x20
        mov     rcx, r11
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r11
        sbb     rcx, 0x0
        sub     r8, rax
        sbb     r9, rcx
        sbb     r10, rdx
        sbb     r11, rbx
        xor     eax, eax
        add     r12, r8
        adc     r13, r9
        adc     r14, r10
        adc     r15, r11
        adc     rax, rax
        mov     ecx, 0x1
        mov     edx, 0xffffffff
        xor     ebx, ebx
        add     rcx, r12
        lea     r11, [rdx+0x1]
        adc     rdx, r13
        lea     r8, [rbx-0x1]
        adc     rbx, r14
        adc     r11, r15
        adc     r8, rax
        cmovb   r12, rcx
        cmovb   r13, rdx
        cmovb   r14, rbx
        cmovb   r15, r11
        mov     [rsp+0x40], r12
        mov     [rsp+0x48], r13
        mov     [rsp+0x50], r14
        mov     [rsp+0x58], r15
        mov     r9, 0xffffffffffffffff
        mov     r11, r9
        sub     r9, [rsp+0xa0]
        movabs  r10, 0xffffffff00000000
        sbb     r10, [rsp+0xa8]
        sbb     r11, [rsp+0xb0]
        movabs  r12, 0xfffffffeffffffff
        sbb     r12, [rsp+0xb8]
        mov     rcx, 0x9
        mov     rax, r9
        mul     rcx
        mov     r8, rax
        mov     r9, rdx
        mov     rax, r10
        xor     r10d, r10d
        mul     rcx
        add     r9, rax
        adc     r10, rdx
        mov     rax, r11
        xor     r11d, r11d
        mul     rcx
        add     r10, rax
        adc     r11, rdx
        mov     rax, r12
        xor     r12d, r12d
        mul     rcx
        add     r11, rax
        adc     r12, rdx
        mov     ecx, 0xc
        mov     rax, [rsp+0x80]
        mul     rcx
        add     r8, rax
        adc     r9, rdx
        sbb     rbx, rbx
        mov     rax, [rsp+0x88]
        mul     rcx
        sub     rdx, rbx
        add     r9, rax
        adc     r10, rdx
        sbb     rbx, rbx
        mov     rax, [rsp+0x90]
        mul     rcx
        sub     rdx, rbx
        add     r10, rax
        adc     r11, rdx
        sbb     rbx, rbx
        mov     rax, [rsp+0x98]
        mul     rcx
        sub     rdx, rbx
        add     r11, rax
        adc     r12, rdx
        lea     rdx, [r12+0x1]
        mov     rax, rdx
        shl     rax, 0x20
        mov     rcx, rax
        sub     rax, rdx
        add     r8, rdx
        adc     r9, rax
        adc     r10, 0x0
        adc     r11, rcx
        sbb     rdx, rdx
        not     rdx
        movabs  rax, 0xffffffff00000000
        and     rax, rdx
        mov     rcx, rdx
        btr     rcx, 0x20
        add     r8, rdx
        mov     [rsp+0xa0], r8
        adc     r9, rax
        mov     [rsp+0xa8], r9
        adc     r10, rdx
        mov     [rsp+0xb0], r10
        adc     r11, rcx
        mov     [rsp+0xb8], r11
        mov     rax, [rsp+0x40]
        sub     rax, [rsp]
        mov     rcx, [rsp+0x48]
        sbb     rcx, [rsp+0x8]
        mov     r8, [rsp+0x50]
        sbb     r8, [rsp+0x10]
        mov     r9, [rsp+0x58]
        sbb     r9, [rsp+0x18]
        movabs  r10, 0xffffffff00000000
        sbb     r11, r11
        and     r10, r11
        mov     rdx, r11
        btr     rdx, 0x20
        add     rax, r11
        mov     [rsp+0x40], rax
        adc     rcx, r10
        mov     [rsp+0x48], rcx
        adc     r8, r11
        mov     [rsp+0x50], r8
        adc     r9, rdx
        mov     [rsp+0x58], r9
        mov     rax, [rsp+0x20]
        mov     rbx, rax
        mul     rax
        mov     r8, rax
        mov     r15, rdx
        mov     rax, [rsp+0x28]
        mul     rbx
        mov     r9, rax
        mov     r10, rdx
        mov     rax, [rsp+0x38]
        mov     r13, rax
        mul     rbx
        mov     r11, rax
        mov     r12, rdx
        mov     rax, [rsp+0x30]
        mov     rbx, rax
        mul     r13
        mov     r13, rax
        mov     r14, rdx
        mov     rax, [rsp+0x20]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     rcx, rcx
        mov     rax, [rsp+0x28]
        mul     rbx
        sub     rdx, rcx
        add     r11, rax
        adc     r12, rdx
        sbb     rcx, rcx
        mov     rbx, [rsp+0x38]
        mov     rax, [rsp+0x28]
        mul     rbx
        sub     rdx, rcx
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        xor     ecx, ecx
        add     r9, r9
        adc     r10, r10
        adc     r11, r11
        adc     r12, r12
        adc     r13, r13
        adc     r14, r14
        adc     rcx, rcx
        mov     rax, [rsp+0x28]
        mul     rax
        add     r9, r15
        adc     r10, rax
        adc     r11, rdx
        sbb     r15, r15
        mov     rax, [rsp+0x30]
        mul     rax
        neg     r15
        adc     r12, rax
        adc     r13, rdx
        sbb     r15, r15
        mov     rax, [rsp+0x38]
        mul     rax
        neg     r15
        adc     r14, rax
        adc     rdx, rcx
        mov     r15, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rcx, r8
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r8
        sbb     rcx, 0x0
        sub     r9, rax
        sbb     r10, rcx
        sbb     r11, rdx
        sbb     r8, rbx
        mov     rax, r9
        shl     rax, 0x20
        mov     rcx, r9
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r9
        sbb     rcx, 0x0
        sub     r10, rax
        sbb     r11, rcx
        sbb     r8, rdx
        sbb     r9, rbx
        mov     rax, r10
        shl     rax, 0x20
        mov     rcx, r10
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r10
        sbb     rcx, 0x0
        sub     r11, rax
        sbb     r8, rcx
        sbb     r9, rdx
        sbb     r10, rbx
        mov     rax, r11
        shl     rax, 0x20
        mov     rcx, r11
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r11
        sbb     rcx, 0x0
        sub     r8, rax
        sbb     r9, rcx
        sbb     r10, rdx
        sbb     r11, rbx
        xor     eax, eax
        add     r12, r8
        adc     r13, r9
        adc     r14, r10
        adc     r15, r11
        adc     rax, rax
        mov     ecx, 0x1
        mov     edx, 0xffffffff
        xor     ebx, ebx
        add     rcx, r12
        lea     r11, [rdx+0x1]
        adc     rdx, r13
        lea     r8, [rbx-0x1]
        adc     rbx, r14
        adc     r11, r15
        adc     r8, rax
        cmovb   r12, rcx
        cmovb   r13, rdx
        cmovb   r14, rbx
        cmovb   r15, r11
        mov     [rsp], r12
        mov     [rsp+0x8], r13
        mov     [rsp+0x10], r14
        mov     [rsp+0x18], r15
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0x60]
        mov     r8, rax
        mov     r9, rdx
        xor     r10, r10
        xor     r11, r11
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0x68]
        add     r9, rax
        adc     r10, rdx
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0x60]
        add     r9, rax
        adc     r10, rdx
        adc     r11, r11
        xor     r12, r12
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0x70]
        add     r10, rax
        adc     r11, rdx
        adc     r12, r12
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0x68]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsp+0x60]
        add     r10, rax
        adc     r11, rdx
        adc     r12, 0x0
        xor     r13, r13
        mov     rax, [rsp+0xa0]
        mul     QWORD PTR [rsp+0x78]
        add     r11, rax
        adc     r12, rdx
        adc     r13, r13
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0x70]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsp+0x68]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsp+0x60]
        add     r11, rax
        adc     r12, rdx
        adc     r13, 0x0
        xor     r14, r14
        mov     rax, [rsp+0xa8]
        mul     QWORD PTR [rsp+0x78]
        add     r12, rax
        adc     r13, rdx
        adc     r14, r14
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsp+0x70]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsp+0x68]
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        xor     r15, r15
        mov     rax, [rsp+0xb0]
        mul     QWORD PTR [rsp+0x78]
        add     r13, rax
        adc     r14, rdx
        adc     r15, r15
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsp+0x70]
        add     r13, rax
        adc     r14, rdx
        adc     r15, 0x0
        mov     rax, [rsp+0xb8]
        mul     QWORD PTR [rsp+0x78]
        add     r14, rax
        adc     r15, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rcx, r8
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r8
        sbb     rcx, 0x0
        sub     r9, rax
        sbb     r10, rcx
        sbb     r11, rdx
        sbb     r8, rbx
        mov     rax, r9
        shl     rax, 0x20
        mov     rcx, r9
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r9
        sbb     rcx, 0x0
        sub     r10, rax
        sbb     r11, rcx
        sbb     r8, rdx
        sbb     r9, rbx
        mov     rax, r10
        shl     rax, 0x20
        mov     rcx, r10
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r10
        sbb     rcx, 0x0
        sub     r11, rax
        sbb     r8, rcx
        sbb     r9, rdx
        sbb     r10, rbx
        mov     rax, r11
        shl     rax, 0x20
        mov     rcx, r11
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r11
        sbb     rcx, 0x0
        sub     r8, rax
        sbb     r9, rcx
        sbb     r10, rdx
        sbb     r11, rbx
        xor     eax, eax
        add     r12, r8
        adc     r13, r9
        adc     r14, r10
        adc     r15, r11
        adc     rax, rax
        mov     ecx, 0x1
        mov     edx, 0xffffffff
        xor     ebx, ebx
        add     rcx, r12
        lea     r11, [rdx+0x1]
        adc     rdx, r13
        lea     r8, [rbx-0x1]
        adc     rbx, r14
        adc     r11, r15
        adc     r8, rax
        cmovb   r12, rcx
        cmovb   r13, rdx
        cmovb   r14, rbx
        cmovb   r15, r11
        mov     [rsp+0x60], r12
        mov     [rsp+0x68], r13
        mov     [rsp+0x70], r14
        mov     [rsp+0x78], r15
        mov     rax, [rsp+0x40]
        sub     rax, [rsp+0x20]
        mov     rcx, [rsp+0x48]
        sbb     rcx, [rsp+0x28]
        mov     r8, [rsp+0x50]
        sbb     r8, [rsp+0x30]
        mov     r9, [rsp+0x58]
        sbb     r9, [rsp+0x38]
        movabs  r10, 0xffffffff00000000
        sbb     r11, r11
        and     r10, r11
        mov     rdx, r11
        btr     rdx, 0x20
        add     rax, r11
        mov     [rdi+0x40], rax
        adc     rcx, r10
        mov     [rdi+0x48], rcx
        adc     r8, r11
        mov     [rdi+0x50], r8
        adc     r9, rdx
        mov     [rdi+0x58], r9
        mov     r11, [rsp+0x98]
        mov     rdx, r11
        mov     r10, [rsp+0x90]
        shld    r11, r10, 0x2
        mov     r9, [rsp+0x88]
        shld    r10, r9, 0x2
        mov     r8, [rsp+0x80]
        shld    r9, r8, 0x2
        shl     r8, 0x2
        shr     rdx, 0x3e
        add     rdx, 0x1
        sub     r8, [rsp+0xa0]
        sbb     r9, [rsp+0xa8]
        sbb     r10, [rsp+0xb0]
        sbb     r11, [rsp+0xb8]
        sbb     rdx, 0x0
        mov     rax, rdx
        shl     rax, 0x20
        mov     rcx, rax
        sub     rax, rdx
        add     r8, rdx
        adc     r9, rax
        adc     r10, 0x0
        adc     r11, rcx
        sbb     rdx, rdx
        not     rdx
        movabs  rax, 0xffffffff00000000
        and     rax, rdx
        mov     rcx, rdx
        btr     rcx, 0x20
        add     r8, rdx
        mov     [rdi], r8
        adc     r9, rax
        mov     [rdi+0x8], r9
        adc     r10, rdx
        mov     [rdi+0x10], r10
        adc     r11, rcx
        mov     [rdi+0x18], r11
        mov     r8, 0xffffffffffffffff
        mov     r10, r8
        sub     r8, [rsp]
        movabs  r9, 0xffffffff00000000
        sbb     r9, [rsp+0x8]
        sbb     r10, [rsp+0x10]
        movabs  r11, 0xfffffffeffffffff
        sbb     r11, [rsp+0x18]
        mov     r12, r11
        shld    r11, r10, 0x3
        shld    r10, r9, 0x3
        shld    r9, r8, 0x3
        shl     r8, 0x3
        shr     r12, 0x3d
        mov     ecx, 0x3
        mov     rax, [rsp+0x60]
        mul     rcx
        add     r8, rax
        adc     r9, rdx
        sbb     rbx, rbx
        mov     rax, [rsp+0x68]
        mul     rcx
        sub     rdx, rbx
        add     r9, rax
        adc     r10, rdx
        sbb     rbx, rbx
        mov     rax, [rsp+0x70]
        mul     rcx
        sub     rdx, rbx
        add     r10, rax
        adc     r11, rdx
        sbb     rbx, rbx
        mov     rax, [rsp+0x78]
        mul     rcx
        sub     rdx, rbx
        add     r11, rax
        adc     r12, rdx
        lea     rdx, [r12+0x1]
        mov     rax, rdx
        shl     rax, 0x20
        mov     rcx, rax
        sub     rax, rdx
        add     r8, rdx
        adc     r9, rax
        adc     r10, 0x0
        adc     r11, rcx
        sbb     rdx, rdx
        not     rdx
        movabs  rax, 0xffffffff00000000
        and     rax, rdx
        mov     rcx, rdx
        btr     rcx, 0x20
        add     r8, rdx
        mov     [rdi+0x20], r8
        adc     r9, rax
        mov     [rdi+0x28], r9
        adc     r10, rdx
        mov     [rdi+0x30], r10
        adc     r11, rcx
        mov     [rdi+0x38], r11
        CFI_INC_RSP(192)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjdouble)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjmixadd)

Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjmixadd:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(208)
        mov     [rsp+0xc0], rdi
        mov     [rsp+0xc8], rsi
        mov     rbp, rdx
        lea     rdi, [rsp]
        lea     rsi, [rsi+0x40]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_sm2)
        mov     rdi, [rsp+0xc0]
        mov     rsi, [rsp+0xc8]
        lea     rdx, [rbp+0x20]
        lea     rdi, [rsp+0x20]
        lea     rsi, [rsi+0x40]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        mov     rdi, [rsp+0xc0]
        mov     rsi, [rsp+0xc8]
        lea     rdx, [rbp]
        lea     rdi, [rsp+0x40]
        lea     rsi, [rsp]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        mov     rdi, [rsp+0xc0]
        mov     rsi, [rsp+0xc8]
        lea     rdx, [rsp+0x20]
        lea     rdi, [rsp+0x20]
        lea     rsi, [rsp]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        mov     rdi, [rsp+0xc0]
        mov     rsi, [rsp+0xc8]
        mov     rax, [rsp+0x40]
        sub     rax, [rsi]
        mov     rcx, [rsp+0x48]
        sbb     rcx, [rsi+0x8]
        mov     r8, [rsp+0x50]
        sbb     r8, [rsi+0x10]
        mov     r9, [rsp+0x58]
        sbb     r9, [rsi+0x18]
        mov     r10, 0xffffffff00000000
        sbb     r11, r11
        and     r10, r11
        mov     rdx, r11
        btr     rdx, 0x20
        add     rax, r11
        mov     [rsp+0xa0], rax
        adc     rcx, r10
        mov     [rsp+0xa8], rcx
        adc     r8, r11
        mov     [rsp+0xb0], r8
        adc     r9, rdx
        mov     [rsp+0xb8], r9
        mov     rax, [rsp+0x20]
        sub     rax, [rsi+0x20]
        mov     rcx, [rsp+0x28]
        sbb     rcx, [rsi+0x28]
        mov     r8, [rsp+0x30]
        sbb     r8, [rsi+0x30]
        mov     r9, [rsp+0x38]
        sbb     r9, [rsi+0x38]
        mov     r10, 0xffffffff00000000
        sbb     r11, r11
        and     r10, r11
        mov     rdx, r11
        btr     rdx, 0x20
        add     rax, r11
        mov     [rsp+0x20], rax
        adc     rcx, r10
        mov     [rsp+0x28], rcx
        adc     r8, r11
        mov     [rsp+0x30], r8
        adc     r9, rdx
        mov     [rsp+0x38], r9
        lea     rdi, [rsp+0x60]
        lea     rsi, [rsp+0xa0]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_sm2)
        mov     rdi, [rsp+0xc0]
        mov     rsi, [rsp+0xc8]
        lea     rdi, [rsp]
        lea     rsi, [rsp+0x20]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_sm2)
        mov     rdi, [rsp+0xc0]
        mov     rsi, [rsp+0xc8]
        lea     rdx, [rsi]
        lea     rdi, [rsp+0x80]
        lea     rsi, [rsp+0x60]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        mov     rdi, [rsp+0xc0]
        mov     rsi, [rsp+0xc8]
        lea     rdx, [rsp+0x40]
        lea     rdi, [rsp+0x40]
        lea     rsi, [rsp+0x60]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        mov     rdi, [rsp+0xc0]
        mov     rsi, [rsp+0xc8]
        mov     rax, [rsp]
        sub     rax, [rsp+0x80]
        mov     rcx, [rsp+0x8]
        sbb     rcx, [rsp+0x88]
        mov     r8, [rsp+0x10]
        sbb     r8, [rsp+0x90]
        mov     r9, [rsp+0x18]
        sbb     r9, [rsp+0x98]
        mov     r10, 0xffffffff00000000
        sbb     r11, r11
        and     r10, r11
        mov     rdx, r11
        btr     rdx, 0x20
        add     rax, r11
        mov     [rsp], rax
        adc     rcx, r10
        mov     [rsp+0x8], rcx
        adc     r8, r11
        mov     [rsp+0x10], r8
        adc     r9, rdx
        mov     [rsp+0x18], r9
        mov     rax, [rsp+0x40]
        sub     rax, [rsp+0x80]
        mov     rcx, [rsp+0x48]
        sbb     rcx, [rsp+0x88]
        mov     r8, [rsp+0x50]
        sbb     r8, [rsp+0x90]
        mov     r9, [rsp+0x58]
        sbb     r9, [rsp+0x98]
        mov     r10, 0xffffffff00000000
        sbb     r11, r11
        and     r10, r11
        mov     rdx, r11
        btr     rdx, 0x20
        add     rax, r11
        mov     [rsp+0x60], rax
        adc     rcx, r10
        mov     [rsp+0x68], rcx
        adc     r8, r11
        mov     [rsp+0x70], r8
        adc     r9, rdx
        mov     [rsp+0x78], r9
        lea     rdx, [rsi+0x40]
        lea     rdi, [rsp+0xa0]
        lea     rsi, [rsp+0xa0]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        mov     rdi, [rsp+0xc0]
        mov     rsi, [rsp+0xc8]
        mov     rax, [rsp]
        sub     rax, [rsp+0x40]
        mov     rcx, [rsp+0x8]
        sbb     rcx, [rsp+0x48]
        mov     r8, [rsp+0x10]
        sbb     r8, [rsp+0x50]
        mov     r9, [rsp+0x18]
        sbb     r9, [rsp+0x58]
        mov     r10, 0xffffffff00000000
        sbb     r11, r11
        and     r10, r11
        mov     rdx, r11
        btr     rdx, 0x20
        add     rax, r11
        mov     [rsp], rax
        adc     rcx, r10
        mov     [rsp+0x8], rcx
        adc     r8, r11
        mov     [rsp+0x10], r8
        adc     r9, rdx
        mov     [rsp+0x18], r9
        mov     rax, [rsp+0x80]
        sub     rax, [rsp]
        mov     rcx, [rsp+0x88]
        sbb     rcx, [rsp+0x8]
        mov     r8, [rsp+0x90]
        sbb     r8, [rsp+0x10]
        mov     r9, [rsp+0x98]
        sbb     r9, [rsp+0x18]
        mov     r10, 0xffffffff00000000
        sbb     r11, r11
        and     r10, r11
        mov     rdx, r11
        btr     rdx, 0x20
        add     rax, r11
        mov     [rsp+0x80], rax
        adc     rcx, r10
        mov     [rsp+0x88], rcx
        adc     r8, r11
        mov     [rsp+0x90], r8
        adc     r9, rdx
        mov     [rsp+0x98], r9
        lea     rdx, [rsi+0x20]
        lea     rdi, [rsp+0x60]
        lea     rsi, [rsp+0x60]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        mov     rdi, [rsp+0xc0]
        mov     rsi, [rsp+0xc8]
        lea     rdx, [rsp+0x80]
        lea     rdi, [rsp+0x80]
        lea     rsi, [rsp+0x20]
        CFI_CALL(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)
        mov     rdi, [rsp+0xc0]
        mov     rsi, [rsp+0xc8]
        mov     rax, [rsp+0x80]
        sub     rax, [rsp+0x60]
        mov     rcx, [rsp+0x88]
        sbb     rcx, [rsp+0x68]
        mov     r8, [rsp+0x90]
        sbb     r8, [rsp+0x70]
        mov     r9, [rsp+0x98]
        sbb     r9, [rsp+0x78]
        mov     r10, 0xffffffff00000000
        sbb     r11, r11
        and     r10, r11
        mov     rdx, r11
        btr     rdx, 0x20
        add     rax, r11
        mov     [rsp+0x80], rax
        adc     rcx, r10
        mov     [rsp+0x88], rcx
        adc     r8, r11
        mov     [rsp+0x90], r8
        adc     r9, rdx
        mov     [rsp+0x98], r9
        mov     rax, [rsi+0x40]
        mov     rdx, [rsi+0x48]
        or      rax, [rsi+0x50]
        or      rdx, [rsi+0x58]
        or      rax, rdx
        mov     r8, [rsp]
        mov     rax, [rbp]
        cmovz   r8, rax
        mov     r9, [rsp+0x8]
        mov     rax, [rbp+0x8]
        cmovz   r9, rax
        mov     r10, [rsp+0x10]
        mov     rax, [rbp+0x10]
        cmovz   r10, rax
        mov     r11, [rsp+0x18]
        mov     rax, [rbp+0x18]
        cmovz   r11, rax
        mov     r12, [rsp+0x80]
        mov     rax, [rbp+0x20]
        cmovz   r12, rax
        mov     r13, [rsp+0x88]
        mov     rax, [rbp+0x28]
        cmovz   r13, rax
        mov     r14, [rsp+0x90]
        mov     rax, [rbp+0x30]
        cmovz   r14, rax
        mov     r15, [rsp+0x98]
        mov     rax, [rbp+0x38]
        cmovz   r15, rax
        mov     [rdi], r8
        mov     [rdi+0x8], r9
        mov     [rdi+0x10], r10
        mov     [rdi+0x18], r11
        mov     [rdi+0x20], r12
        mov     [rdi+0x28], r13
        mov     [rdi+0x30], r14
        mov     [rdi+0x38], r15
        mov     r8, [rsp+0xa0]
        mov     r9, [rsp+0xa8]
        mov     r10, [rsp+0xb0]
        mov     r11, [rsp+0xb8]
        mov     eax, 1
        cmovz   r8, rax
        mov     eax, 0x00000000ffffffff
        cmovz   r9, rax
        mov     eax, 0
        cmovz   r10, rax
        mov     rax, 0x0000000100000000
        cmovz   r11, rax
        mov     [rdi+0x40], r8
        mov     [rdi+0x48], r9
        mov     [rdi+0x50], r10
        mov     [rdi+0x58], r11
        CFI_INC_RSP(208)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_sm2_montjmixadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montinv_sm2)

Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montinv_sm2:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(240)
        mov     [rsp+0xe0], rdi
        xor     ebp, ebp
        lea     rax, [rbp-0x1]
        mov     ebx, 0xffffffff
        not     rbx
        mov     rcx, rax
        mov     rdx, rax
        btr     rdx, 0x20
        mov     [rsp], rax
        mov     [rsp+0x8], rbx
        mov     [rsp+0x10], rcx
        mov     [rsp+0x18], rdx
        mov     [rsp+0x20], rbp
        mov     r8, [rsi]
        mov     r9, [rsi+0x8]
        mov     r10, [rsi+0x10]
        mov     r11, [rsi+0x18]
        mov     eax, 0x1
        not     rbx
        xor     ecx, ecx
        not     rdx
        add     rax, r8
        adc     rbx, r9
        adc     rcx, r10
        adc     rdx, r11
        cmovae  rax, r8
        cmovae  rbx, r9
        cmovae  rcx, r10
        cmovae  rdx, r11
        mov     [rsp+0x28], rax
        mov     [rsp+0x30], rbx
        mov     [rsp+0x38], rcx
        mov     [rsp+0x40], rdx
        xor     eax, eax
        mov     [rsp+0x48], rax
        xor     eax, eax
        mov     [rsp+0x50], rax
        mov     [rsp+0x58], rax
        mov     [rsp+0x60], rax
        mov     [rsp+0x68], rax
        movabs  rax, 0xc000000100000
        mov     [rsp+0x78], rax
        movabs  rax, 0xbfffffff80000
        mov     [rsp+0x80], rax
        movabs  rax, 0x40000000c0000
        mov     [rsp+0x88], rax
        movabs  rax, 0x18000000040000
        mov     [rsp+0x90], rax
        mov     QWORD PTR [rsp+0xb0], 0xa
        mov     QWORD PTR [rsp+0xb8], 0x1
        jmp     Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_inv_midloop
Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_inv_loop:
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
        mov     [rsp+0xa0], rdi
        mov     rax, r12
        and     rax, r13
        mov     rsi, r14
        and     rsi, r15
        add     rsi, rax
        mov     [rsp+0xa8], rsi
        xor     ebx, ebx
        mov     rax, [rsp]
        xor     rax, r9
        mul     r8
        add     rdi, rax
        adc     rbx, rdx
        mov     rax, [rsp+0x28]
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
        mov     rax, [rsp+0x28]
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
        mov     rax, [rsp+0x30]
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
        mov     rax, [rsp+0x30]
        xor     rax, r15
        mul     r14
        add     rbp, rax
        adc     rdi, rdx
        shrd    rsi, rbp, 0x3b
        mov     [rsp+0x28], rsi
        xor     esi, esi
        mov     rax, [rsp+0x10]
        xor     rax, r9
        mul     r8
        add     rcx, rax
        adc     rsi, rdx
        mov     rax, [rsp+0x38]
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
        mov     rax, [rsp+0x38]
        xor     rax, r15
        mul     r14
        add     rdi, rax
        adc     rbx, rdx
        shrd    rbp, rdi, 0x3b
        mov     [rsp+0x30], rbp
        mov     rax, [rsp+0x18]
        xor     rax, r9
        mov     rbp, [rsp+0x20]
        xor     rbp, r9
        and     rbp, r8
        neg     rbp
        mul     r8
        add     rsi, rax
        adc     rbp, rdx
        mov     rax, [rsp+0x40]
        xor     rax, r11
        mov     rdx, [rsp+0x48]
        xor     rdx, r11
        and     rdx, r10
        sub     rbp, rdx
        mul     r10
        add     rsi, rax
        adc     rbp, rdx
        shrd    rcx, rsi, 0x3b
        mov     [rsp+0x10], rcx
        shrd    rsi, rbp, 0x3b
        sar     rbp, 0x3b
        mov     rax, [rsp+0x18]
        mov     [rsp+0x18], rsi
        mov     rsi, [rsp+0x20]
        mov     [rsp+0x20], rbp
        xor     rax, r13
        xor     rsi, r13
        and     rsi, r12
        neg     rsi
        mul     r12
        add     rbx, rax
        adc     rsi, rdx
        mov     rax, [rsp+0x40]
        xor     rax, r15
        mov     rdx, [rsp+0x48]
        xor     rdx, r15
        and     rdx, r14
        sub     rsi, rdx
        mul     r14
        add     rbx, rax
        adc     rsi, rdx
        shrd    rdi, rbx, 0x3b
        mov     [rsp+0x38], rdi
        shrd    rbx, rsi, 0x3b
        mov     [rsp+0x40], rbx
        sar     rsi, 0x3b
        mov     [rsp+0x48], rsi
        mov     rbx, [rsp+0xa0]
        mov     rbp, [rsp+0xa8]
        xor     ecx, ecx
        mov     rax, [rsp+0x50]
        xor     rax, r9
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0x78]
        xor     rax, r11
        mul     r10
        add     rbx, rax
        adc     rcx, rdx
        xor     esi, esi
        mov     rax, [rsp+0x50]
        xor     rax, r13
        mul     r12
        mov     [rsp+0x50], rbx
        add     rbp, rax
        adc     rsi, rdx
        mov     rax, [rsp+0x78]
        xor     rax, r15
        mul     r14
        add     rbp, rax
        adc     rsi, rdx
        mov     [rsp+0x78], rbp
        xor     ebx, ebx
        mov     rax, [rsp+0x58]
        xor     rax, r9
        mul     r8
        add     rcx, rax
        adc     rbx, rdx
        mov     rax, [rsp+0x80]
        xor     rax, r11
        mul     r10
        add     rcx, rax
        adc     rbx, rdx
        xor     ebp, ebp
        mov     rax, [rsp+0x58]
        xor     rax, r13
        mul     r12
        mov     [rsp+0x58], rcx
        add     rsi, rax
        adc     rbp, rdx
        mov     rax, [rsp+0x80]
        xor     rax, r15
        mul     r14
        add     rsi, rax
        adc     rbp, rdx
        mov     [rsp+0x80], rsi
        xor     ecx, ecx
        mov     rax, [rsp+0x60]
        xor     rax, r9
        mul     r8
        add     rbx, rax
        adc     rcx, rdx
        mov     rax, [rsp+0x88]
        xor     rax, r11
        mul     r10
        add     rbx, rax
        adc     rcx, rdx
        xor     esi, esi
        mov     rax, [rsp+0x60]
        xor     rax, r13
        mul     r12
        mov     [rsp+0x60], rbx
        add     rbp, rax
        adc     rsi, rdx
        mov     rax, [rsp+0x88]
        xor     rax, r15
        mul     r14
        add     rbp, rax
        adc     rsi, rdx
        mov     [rsp+0x88], rbp
        mov     rax, [rsp+0x68]
        xor     rax, r9
        mov     rbx, r9
        and     rbx, r8
        neg     rbx
        mul     r8
        add     rcx, rax
        adc     rbx, rdx
        mov     rax, [rsp+0x90]
        xor     rax, r11
        mov     rdx, r11
        and     rdx, r10
        sub     rbx, rdx
        mul     r10
        add     rcx, rax
        adc     rdx, rbx
        mov     rax, [rsp+0x68]
        mov     [rsp+0x68], rcx
        mov     [rsp+0x70], rdx
        xor     rax, r13
        mov     rcx, r13
        and     rcx, r12
        neg     rcx
        mul     r12
        add     rsi, rax
        adc     rcx, rdx
        mov     rax, [rsp+0x90]
        xor     rax, r15
        mov     rdx, r15
        and     rdx, r14
        sub     rcx, rdx
        mul     r14
        add     rsi, rax
        adc     rdx, rcx
        mov     [rsp+0x90], rsi
        mov     [rsp+0x98], rdx
        movabs  r8, 0xe000000000000000
        add     r8, [rsp+0x50]
        movabs  r9, 0x1fffffffffffffff
        adc     r9, [rsp+0x58]
        mov     r10, 0xffffffffe0000000
        adc     r10, [rsp+0x60]
        mov     r11, 0xffffffffffffffff
        adc     r11, [rsp+0x68]
        movabs  r12, 0x1fffffffdfffffff
        adc     r12, [rsp+0x70]
        mov     rbx, r8
        mov     rcx, r8
        shr     rcx, 0x20
        shl     rbx, 0x20
        mov     eax, 0xffffffff
        mul     r8
        sub     r9, rax
        sbb     r10, rdx
        sbb     r11, rbx
        sbb     r8, rcx
        add     r12, r8
        sbb     rax, rax
        mov     ebx, 0xffffffff
        not     rbx
        and     rbx, rax
        mov     rdx, rax
        btr     rdx, 0x20
        sub     r9, rax
        mov     [rsp+0x50], r9
        sbb     r10, rbx
        mov     [rsp+0x58], r10
        sbb     r11, rax
        mov     [rsp+0x60], r11
        sbb     r12, rdx
        mov     [rsp+0x68], r12
        movabs  r8, 0xe000000000000000
        add     r8, [rsp+0x78]
        movabs  r9, 0x1fffffffffffffff
        adc     r9, [rsp+0x80]
        mov     r10, 0xffffffffe0000000
        adc     r10, [rsp+0x88]
        mov     r11, 0xffffffffffffffff
        adc     r11, [rsp+0x90]
        movabs  r12, 0x1fffffffdfffffff
        adc     r12, [rsp+0x98]
        mov     rbx, r8
        mov     rcx, r8
        shr     rcx, 0x20
        shl     rbx, 0x20
        mov     eax, 0xffffffff
        mul     r8
        sub     r9, rax
        sbb     r10, rdx
        sbb     r11, rbx
        sbb     r8, rcx
        add     r12, r8
        sbb     rax, rax
        mov     ebx, 0xffffffff
        not     rbx
        and     rbx, rax
        mov     rdx, rax
        btr     rdx, 0x20
        sub     r9, rax
        mov     [rsp+0x78], r9
        sbb     r10, rbx
        mov     [rsp+0x80], r10
        sbb     r11, rax
        mov     [rsp+0x88], r11
        sbb     r12, rdx
        mov     [rsp+0x90], r12
Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_inv_midloop:
        mov     rsi, [rsp+0xb8]
        mov     rdx, [rsp]
        mov     rcx, [rsp+0x28]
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
        mov     [rsp+0xc0], rdx
        mov     [rsp+0xc8], rbx
        mov     [rsp+0xd0], rdi
        mov     [rsp+0xd8], rcx
        mov     r12, [rsp]
        imul    rdi, r12
        imul    r12, rdx
        mov     r13, [rsp+0x28]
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
        mov     rax, [rsp+0xc0]
        imul    rax, r8
        mov     rdx, [rsp+0xd0]
        imul    rdx, r15
        imul    r8, [rsp+0xc8]
        imul    r15, [rsp+0xd8]
        add     r15, r8
        lea     r9, [rax+rdx]
        mov     rax, [rsp+0xc0]
        imul    rax, r10
        mov     rdx, [rsp+0xd0]
        imul    rdx, r11
        imul    r10, [rsp+0xc8]
        imul    r11, [rsp+0xd8]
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
        mov     [rsp+0xb8], rsi
        dec     QWORD PTR [rsp+0xb0]
        jne     Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_inv_loop
        mov     rax, [rsp]
        mov     rcx, [rsp+0x28]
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
        mov     r12, r10
        and     r12, r11
        add     r12, rax
        xor     r13d, r13d
        mov     rax, [rsp+0x50]
        xor     rax, r9
        mul     r8
        add     r12, rax
        adc     r13, rdx
        mov     rax, [rsp+0x78]
        xor     rax, r11
        mul     r10
        add     r12, rax
        adc     r13, rdx
        xor     r14d, r14d
        mov     rax, [rsp+0x58]
        xor     rax, r9
        mul     r8
        add     r13, rax
        adc     r14, rdx
        mov     rax, [rsp+0x80]
        xor     rax, r11
        mul     r10
        add     r13, rax
        adc     r14, rdx
        xor     r15d, r15d
        mov     rax, [rsp+0x60]
        xor     rax, r9
        mul     r8
        add     r14, rax
        adc     r15, rdx
        mov     rax, [rsp+0x88]
        xor     rax, r11
        mul     r10
        add     r14, rax
        adc     r15, rdx
        mov     rax, [rsp+0x68]
        xor     rax, r9
        and     r9, r8
        neg     r9
        mul     r8
        add     r15, rax
        adc     r9, rdx
        mov     rax, [rsp+0x90]
        xor     rax, r11
        mov     rdx, r11
        and     rdx, r10
        sub     r9, rdx
        mul     r10
        add     r15, rax
        adc     r9, rdx
        mov     [rsp+0x50], r12
        mov     [rsp+0x58], r13
        mov     [rsp+0x60], r14
        mov     [rsp+0x68], r15
        mov     [rsp+0x70], r9
        movabs  r8, 0xe000000000000000
        add     r8, [rsp+0x50]
        movabs  r9, 0x1fffffffffffffff
        adc     r9, [rsp+0x58]
        mov     r10, 0xffffffffe0000000
        adc     r10, [rsp+0x60]
        mov     r11, 0xffffffffffffffff
        adc     r11, [rsp+0x68]
        movabs  r12, 0x1fffffffdfffffff
        adc     r12, [rsp+0x70]
        mov     rbx, r8
        mov     rcx, r8
        shr     rcx, 0x20
        shl     rbx, 0x20
        mov     eax, 0xffffffff
        mul     r8
        sub     r9, rax
        sbb     r10, rdx
        sbb     r11, rbx
        sbb     r8, rcx
        add     r12, r8
        sbb     rax, rax
        mov     ebx, 0xffffffff
        not     rbx
        and     rbx, rax
        mov     rdx, rax
        btr     rdx, 0x20
        sub     r9, rax
        mov     [rsp+0x50], r9
        sbb     r10, rbx
        mov     [rsp+0x58], r10
        sbb     r11, rax
        mov     [rsp+0x60], r11
        sbb     r12, rdx
        mov     [rsp+0x68], r12
        mov     r8, [rsp+0x50]
        mov     r9, [rsp+0x58]
        mov     r10, [rsp+0x60]
        mov     r11, [rsp+0x68]
        mov     eax, 0x1
        mov     ebx, 0xffffffff
        xor     ecx, ecx
        xor     edx, edx
        bts     rdx, 0x20
        add     rax, r8
        adc     rbx, r9
        adc     rcx, r10
        adc     rdx, r11
        cmovae  rax, r8
        cmovae  rbx, r9
        cmovae  rcx, r10
        cmovae  rdx, r11
        mov     rdi, [rsp+0xe0]
        mov     [rdi], rax
        mov     [rdi+0x8], rbx
        mov     [rdi+0x10], rcx
        mov     [rdi+0x18], rdx
        CFI_INC_RSP(240)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montinv_sm2)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        mov     rcx, rdx
        mov     rax, [rsi]
        mul     QWORD PTR [rcx]
        mov     r8, rax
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
        xor     r14, r14
        mov     rax, [rsi+0x8]
        mul     QWORD PTR [rcx+0x18]
        add     r12, rax
        adc     r13, rdx
        adc     r14, r14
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
        xor     r15, r15
        mov     rax, [rsi+0x10]
        mul     QWORD PTR [rcx+0x18]
        add     r13, rax
        adc     r14, rdx
        adc     r15, r15
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rcx+0x10]
        add     r13, rax
        adc     r14, rdx
        adc     r15, 0x0
        mov     rax, [rsi+0x18]
        mul     QWORD PTR [rcx+0x18]
        add     r14, rax
        adc     r15, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rcx, r8
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r8
        sbb     rcx, 0x0
        sub     r9, rax
        sbb     r10, rcx
        sbb     r11, rdx
        sbb     r8, rbx
        mov     rax, r9
        shl     rax, 0x20
        mov     rcx, r9
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r9
        sbb     rcx, 0x0
        sub     r10, rax
        sbb     r11, rcx
        sbb     r8, rdx
        sbb     r9, rbx
        mov     rax, r10
        shl     rax, 0x20
        mov     rcx, r10
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r10
        sbb     rcx, 0x0
        sub     r11, rax
        sbb     r8, rcx
        sbb     r9, rdx
        sbb     r10, rbx
        mov     rax, r11
        shl     rax, 0x20
        mov     rcx, r11
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r11
        sbb     rcx, 0x0
        sub     r8, rax
        sbb     r9, rcx
        sbb     r10, rdx
        sbb     r11, rbx
        xor     eax, eax
        add     r12, r8
        adc     r13, r9
        adc     r14, r10
        adc     r15, r11
        adc     rax, rax
        mov     ecx, 0x1
        mov     edx, 0xffffffff
        xor     ebx, ebx
        add     rcx, r12
        lea     r11, [rdx+0x1]
        adc     rdx, r13
        lea     r8, [rbx-0x1]
        adc     rbx, r14
        adc     r11, r15
        adc     r8, rax
        cmovb   r12, rcx
        cmovb   r13, rdx
        cmovb   r14, rbx
        cmovb   r15, r11
        mov     [rdi], r12
        mov     [rdi+0x8], r13
        mov     [rdi+0x10], r14
        mov     [rdi+0x18], r15
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_sm2)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_sm2)

Lsm2_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_sm2:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        mov     rax, [rsi]
        mov     rbx, rax
        mul     rax
        mov     r8, rax
        mov     r15, rdx
        mov     rax, [rsi+0x8]
        mul     rbx
        mov     r9, rax
        mov     r10, rdx
        mov     rax, [rsi+0x18]
        mov     r13, rax
        mul     rbx
        mov     r11, rax
        mov     r12, rdx
        mov     rax, [rsi+0x10]
        mov     rbx, rax
        mul     r13
        mov     r13, rax
        mov     r14, rdx
        mov     rax, [rsi]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     rcx, rcx
        mov     rax, [rsi+0x8]
        mul     rbx
        sub     rdx, rcx
        add     r11, rax
        adc     r12, rdx
        sbb     rcx, rcx
        mov     rbx, [rsi+0x18]
        mov     rax, [rsi+0x8]
        mul     rbx
        sub     rdx, rcx
        add     r12, rax
        adc     r13, rdx
        adc     r14, 0x0
        xor     ecx, ecx
        add     r9, r9
        adc     r10, r10
        adc     r11, r11
        adc     r12, r12
        adc     r13, r13
        adc     r14, r14
        adc     rcx, rcx
        mov     rax, [rsi+0x8]
        mul     rax
        add     r9, r15
        adc     r10, rax
        adc     r11, rdx
        sbb     r15, r15
        mov     rax, [rsi+0x10]
        mul     rax
        neg     r15
        adc     r12, rax
        adc     r13, rdx
        sbb     r15, r15
        mov     rax, [rsi+0x18]
        mul     rax
        neg     r15
        adc     r14, rax
        adc     rdx, rcx
        mov     r15, rdx
        mov     rax, r8
        shl     rax, 0x20
        mov     rcx, r8
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r8
        sbb     rcx, 0x0
        sub     r9, rax
        sbb     r10, rcx
        sbb     r11, rdx
        sbb     r8, rbx
        mov     rax, r9
        shl     rax, 0x20
        mov     rcx, r9
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r9
        sbb     rcx, 0x0
        sub     r10, rax
        sbb     r11, rcx
        sbb     r8, rdx
        sbb     r9, rbx
        mov     rax, r10
        shl     rax, 0x20
        mov     rcx, r10
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r10
        sbb     rcx, 0x0
        sub     r11, rax
        sbb     r8, rcx
        sbb     r9, rdx
        sbb     r10, rbx
        mov     rax, r11
        shl     rax, 0x20
        mov     rcx, r11
        shr     rcx, 0x20
        mov     rdx, rax
        mov     rbx, rcx
        sub     rax, r11
        sbb     rcx, 0x0
        sub     r8, rax
        sbb     r9, rcx
        sbb     r10, rdx
        sbb     r11, rbx
        xor     eax, eax
        add     r12, r8
        adc     r13, r9
        adc     r14, r10
        adc     r15, r11
        adc     rax, rax
        mov     ecx, 0x1
        mov     edx, 0xffffffff
        xor     ebx, ebx
        add     rcx, r12
        lea     r11, [rdx+0x1]
        adc     rdx, r13
        lea     r8, [rbx-0x1]
        adc     rbx, r14
        adc     r11, r15
        adc     r8, rax
        cmovb   r12, rcx
        cmovb   r13, rdx
        cmovb   r14, rbx
        cmovb   r15, r11
        mov     [rdi], r12
        mov     [rdi+0x8], r13
        mov     [rdi+0x10], r14
        mov     [rdi+0x18], r15
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbx)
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
