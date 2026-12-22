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

#include "_internal_s2n_bignum_x86.h"


        .intel_syntax noprefix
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

S2N_BN_SYMBOL(p256_montjscalarmuldouble_VARIABLE_TIME_alt):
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
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_standard)
        CFI_POP(rsi)
        CFI_POP(rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(p256_montjscalarmuldouble_VARIABLE_TIME_alt)
S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_standard)
Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_standard:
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
        lea     gtab, [rip+S2N_BN_SYMBOL(p256_montjscalarmuldouble_VARIABLE_TIME_alt_table)]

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
// result, and the point used for the table then always has order n_256.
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
// Montgomery form (2^256 mod p_256)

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
        mov     r9, 0xffffffff00000000
        cmovz   r8, r9
        mov     [rsp+JTAB+72], r8
        mov     r8, [rdx+80]
        mov     r9, 0xffffffffffffffff
        cmovz   r8, r9
        mov     [rsp+JTAB+80], r8
        mov     r8, [rdx+88]
        mov     r9, 0x00000000fffffffe
        cmovz   r8, r9
        mov     [rsp+JTAB+88], r8

// Recode the scalars in wNAF form, width 5 for scalar and 8 for bscalar

        lea     rdi, [rsp+DIGQ]
        lea     rsi, [rsp+SCALARQ]
        mov     edx, 5
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_recode)

        lea     rdi, [rsp+DIGG]
        lea     rsi, [rsp+SCALARG]
        mov     edx, 8
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_recode)

// Compute the odd multiples P, 3 * P, ..., 15 * P in Jacobian form as
// successive sums with 2 * P, which is put in "tmp". Since P has order
// n_256, none of these additions is exceptional.

        lea     rdi, [rsp+TMP]
        lea     rsi, [rsp+JTAB]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjdouble)

        lea     rdi, [rsp+JTAB+JACSIZE*1]
        lea     rsi, [rsp+JTAB]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjadd)

        lea     rdi, [rsp+JTAB+JACSIZE*2]
        lea     rsi, [rsp+JTAB+JACSIZE*1]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjadd)

        lea     rdi, [rsp+JTAB+JACSIZE*3]
        lea     rsi, [rsp+JTAB+JACSIZE*2]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjadd)

        lea     rdi, [rsp+JTAB+JACSIZE*4]
        lea     rsi, [rsp+JTAB+JACSIZE*3]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjadd)

        lea     rdi, [rsp+JTAB+JACSIZE*5]
        lea     rsi, [rsp+JTAB+JACSIZE*4]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjadd)

        lea     rdi, [rsp+JTAB+JACSIZE*6]
        lea     rsi, [rsp+JTAB+JACSIZE*5]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjadd)

        lea     rdi, [rsp+JTAB+JACSIZE*7]
        lea     rsi, [rsp+JTAB+JACSIZE*6]
        lea     rdx, [rsp+TMP]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjadd)

// Convert the table entries to affine form in "atab" with a single modular
// inversion (Montgomery's simultaneous inversion trick). All of them are
// finite, so all their z coordinates are nonzero. First compute the prefix
// products z_0 * ... * z_k for k = 1, ..., 7 (Montgomery multiplications).

        lea     rdi, [rsp+PRODZ]
        lea     rsi, [rsp+JTAB+2*NUMSIZE]
        lea     rdx, [rsp+JTAB+JACSIZE*1+2*NUMSIZE]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+PRODZ+NUMSIZE*1]
        lea     rsi, [rsp+PRODZ]
        lea     rdx, [rsp+JTAB+JACSIZE*2+2*NUMSIZE]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+PRODZ+NUMSIZE*2]
        lea     rsi, [rsp+PRODZ+NUMSIZE*1]
        lea     rdx, [rsp+JTAB+JACSIZE*3+2*NUMSIZE]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+PRODZ+NUMSIZE*3]
        lea     rsi, [rsp+PRODZ+NUMSIZE*2]
        lea     rdx, [rsp+JTAB+JACSIZE*4+2*NUMSIZE]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+PRODZ+NUMSIZE*4]
        lea     rsi, [rsp+PRODZ+NUMSIZE*3]
        lea     rdx, [rsp+JTAB+JACSIZE*5+2*NUMSIZE]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+PRODZ+NUMSIZE*5]
        lea     rsi, [rsp+PRODZ+NUMSIZE*4]
        lea     rdx, [rsp+JTAB+JACSIZE*6+2*NUMSIZE]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+PRODZ+NUMSIZE*6]
        lea     rsi, [rsp+PRODZ+NUMSIZE*5]
        lea     rdx, [rsp+JTAB+JACSIZE*7+2*NUMSIZE]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

// Invert the full product

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+PRODZ+NUMSIZE*6]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montinv_p256)

// Now for k = 7, ..., 1 get the inverse of z_k as invp * (z_0 * ... * z_{k-1})
// and update invp := invp * z_k, the inverse of z_0 * ... * z_{k-1}. Use the
// inverse of z_k to convert entry k, x := x / z_k^2 and y := y / z_k^3,
// and finally convert entry 0 the same way using invp = 1 / z_0.

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*5]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*7+2*NUMSIZE]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

// Convert entry 7

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+ATAB+AFFSIZE*7]
        lea     rsi, [rsp+JTAB+JACSIZE*7]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+ATAB+AFFSIZE*7+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*7+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*4]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*6+2*NUMSIZE]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

// Convert entry 6

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+ATAB+AFFSIZE*6]
        lea     rsi, [rsp+JTAB+JACSIZE*6]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+ATAB+AFFSIZE*6+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*6+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*3]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*5+2*NUMSIZE]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

// Convert entry 5

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+ATAB+AFFSIZE*5]
        lea     rsi, [rsp+JTAB+JACSIZE*5]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+ATAB+AFFSIZE*5+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*5+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*2]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*4+2*NUMSIZE]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

// Convert entry 4

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+ATAB+AFFSIZE*4]
        lea     rsi, [rsp+JTAB+JACSIZE*4]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+ATAB+AFFSIZE*4+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*4+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ+NUMSIZE*1]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*3+2*NUMSIZE]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

// Convert entry 3

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+ATAB+AFFSIZE*3]
        lea     rsi, [rsp+JTAB+JACSIZE*3]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+ATAB+AFFSIZE*3+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*3+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+PRODZ]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*2+2*NUMSIZE]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

// Convert entry 2

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+ATAB+AFFSIZE*2]
        lea     rsi, [rsp+JTAB+JACSIZE*2]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+ATAB+AFFSIZE*2+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*2+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+INVZ]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+2*NUMSIZE]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+INVP]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+JTAB+JACSIZE*1+2*NUMSIZE]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

// Convert entry 1

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVZ]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVZ]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+ATAB+AFFSIZE*1]
        lea     rsi, [rsp+JTAB+JACSIZE*1]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+ATAB+AFFSIZE*1+NUMSIZE]
        lea     rsi, [rsp+JTAB+JACSIZE*1+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

// Convert entry 0

        lea     rdi, [rsp+INVZ2]
        lea     rsi, [rsp+INVP]
        lea     rdx, [rsp+INVP]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+INVZ3]
        lea     rsi, [rsp+INVZ2]
        lea     rdx, [rsp+INVP]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+ATAB]
        lea     rsi, [rsp+JTAB]
        lea     rdx, [rsp+INVZ2]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+ATAB+NUMSIZE]
        lea     rsi, [rsp+JTAB+NUMSIZE]
        lea     rdx, [rsp+INVZ3]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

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

Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_mainloop:
        lea     rdi, [rsp+ACC]
        lea     rsi, [rsp+ACC]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjdouble)

        movzx   esi, BYTE PTR [digq+j]
        test    esi, esi
        jz      Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_skipq
        xor     esi, 0x80
        sub     rsi, 0x80
        lea     rdi, [rsp+ATAB]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_addchk)
Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_skipq:

        movzx   esi, BYTE PTR [digg+j]
        test    esi, esi
        jz      Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_skipg
        xor     esi, 0x80
        sub     rsi, 0x80
        mov     rdi, gtab
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_addchk)
Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_skipg:

        sub     j, 1
        jnc     Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_mainloop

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
// Registers: r8 = w, r9 = 0, r10 = 2^(w-1), r11 = i, rax = win.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_recode)

Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_recode:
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
Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_recode_loop:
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
// Only rax, rcx, rdx, rsi, rdi and r8 are modified here; the local
// subroutines called preserve rbx, rbp and r12-r15.
// ----------------------------------------------------------------------------

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_addchk)

Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_addchk:
        CFI_START

// Point at the table entry, RDI + 64 * (|d| >> 1)

        mov     rax, rsi
        neg     rax
        cmovs   rax, rsi
        shr     rax, 1
        shl     rax, 6
        add     rdi, rax

// Copy it to "tabent", with y replaced by p_256 - y if d < 0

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
        mov     rcx, 0x00000000ffffffff
        sbb     rcx, [rdi+40]
        mov     rdx, 0x0000000000000000
        sbb     rdx, [rdi+48]
        mov     r8, 0xffffffff00000001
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
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjmixadd)

// If its z coordinate is nonzero, it is the sum: copy it to acc

        mov     rax, [rsp+TMP_C+64]
        or      rax, [rsp+TMP_C+72]
        or      rax, [rsp+TMP_C+80]
        or      rax, [rsp+TMP_C+88]
        jnz     Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_addchk_copy

// Otherwise acc = T or acc = -T. If y(acc) = y(T) * z(acc)^3 then acc = T
// and the sum is 2 * acc, computed in place. Otherwise acc = -T and the sum
// is the point at infinity, which "tmp" already represents (z = 0).

        lea     rdi, [rsp+ZZ2_C]
        lea     rsi, [rsp+ACC_C+64]
        lea     rdx, [rsp+ACC_C+64]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+ZZ3_C]
        lea     rsi, [rsp+ZZ2_C]
        lea     rdx, [rsp+ACC_C+64]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

        lea     rdi, [rsp+ZZ2_C]
        lea     rsi, [rsp+TABENT_C+32]
        lea     rdx, [rsp+ZZ3_C]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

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
        jnz     Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_addchk_copy

        lea     rdi, [rsp+ACC_C]
        lea     rsi, [rsp+ACC_C]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjdouble)
        jmp     Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_addchk_end

Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_addchk_copy:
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
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_p256)
        mov     rdi, [rsp+0xe0]
        mov     rsi, [rsp+0xe8]
        lea     rdi, [rsp+0xa0]
        lea     rsi, [rbp+0x40]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_p256)
        mov     rdi, [rsp+0xe0]
        mov     rsi, [rsp+0xe8]
        lea     rdx, [rsi+0x20]
        lea     rdi, [rsp+0xc0]
        lea     rsi, [rbp+0x40]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
        mov     rdi, [rsp+0xe0]
        mov     rsi, [rsp+0xe8]
        lea     rdx, [rbp+0x20]
        lea     rdi, [rsp+0x20]
        lea     rsi, [rsi+0x40]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
        mov     rdi, [rsp+0xe0]
        mov     rsi, [rsp+0xe8]
        lea     rdx, [rbp]
        lea     rdi, [rsp+0x40]
        lea     rsi, [rsp]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
        mov     rdi, [rsp+0xe0]
        mov     rsi, [rsp+0xe8]
        lea     rdx, [rsi]
        lea     rdi, [rsp+0x80]
        lea     rsi, [rsp+0xa0]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
        mov     rdi, [rsp+0xe0]
        mov     rsi, [rsp+0xe8]
        lea     rdx, [rsp+0x20]
        lea     rdi, [rsp+0x20]
        lea     rsi, [rsp]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
        mov     rdi, [rsp+0xe0]
        mov     rsi, [rsp+0xe8]
        lea     rdx, [rsp+0xc0]
        lea     rdi, [rsp+0xc0]
        lea     rsi, [rsp+0xa0]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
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
        mov     r10d, 0xffffffff
        sbb     r11, r11
        xor     rdx, rdx
        and     r10, r11
        sub     rdx, r10
        add     rax, r11
        mov     [rsp+0xa0], rax
        adc     rcx, r10
        mov     [rsp+0xa8], rcx
        adc     r8, 0x0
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
        mov     r10d, 0xffffffff
        sbb     r11, r11
        xor     rdx, rdx
        and     r10, r11
        sub     rdx, r10
        add     rax, r11
        mov     [rsp+0x20], rax
        adc     rcx, r10
        mov     [rsp+0x28], rcx
        adc     r8, 0x0
        mov     [rsp+0x30], r8
        adc     r9, rdx
        mov     [rsp+0x38], r9
        lea     rdi, [rsp+0x60]
        lea     rsi, [rsp+0xa0]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_p256)
        mov     rdi, [rsp+0xe0]
        mov     rsi, [rsp+0xe8]
        lea     rdi, [rsp]
        lea     rsi, [rsp+0x20]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_p256)
        mov     rdi, [rsp+0xe0]
        mov     rsi, [rsp+0xe8]
        lea     rdx, [rsp+0x80]
        lea     rdi, [rsp+0x80]
        lea     rsi, [rsp+0x60]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
        mov     rdi, [rsp+0xe0]
        mov     rsi, [rsp+0xe8]
        lea     rdx, [rsp+0x40]
        lea     rdi, [rsp+0x40]
        lea     rsi, [rsp+0x60]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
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
        mov     r10d, 0xffffffff
        sbb     r11, r11
        xor     rdx, rdx
        and     r10, r11
        sub     rdx, r10
        add     rax, r11
        mov     [rsp], rax
        adc     rcx, r10
        mov     [rsp+0x8], rcx
        adc     r8, 0x0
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
        mov     r10d, 0xffffffff
        sbb     r11, r11
        xor     rdx, rdx
        and     r10, r11
        sub     rdx, r10
        add     rax, r11
        mov     [rsp+0x60], rax
        adc     rcx, r10
        mov     [rsp+0x68], rcx
        adc     r8, 0x0
        mov     [rsp+0x70], r8
        adc     r9, rdx
        mov     [rsp+0x78], r9
        lea     rdx, [rsi+0x40]
        lea     rdi, [rsp+0xa0]
        lea     rsi, [rsp+0xa0]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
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
        mov     r10d, 0xffffffff
        sbb     r11, r11
        xor     rdx, rdx
        and     r10, r11
        sub     rdx, r10
        add     rax, r11
        mov     [rsp], rax
        adc     rcx, r10
        mov     [rsp+0x8], rcx
        adc     r8, 0x0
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
        mov     r10d, 0xffffffff
        sbb     r11, r11
        xor     rdx, rdx
        and     r10, r11
        sub     rdx, r10
        add     rax, r11
        mov     [rsp+0x80], rax
        adc     rcx, r10
        mov     [rsp+0x88], rcx
        adc     r8, 0x0
        mov     [rsp+0x90], r8
        adc     r9, rdx
        mov     [rsp+0x98], r9
        lea     rdx, [rsp+0xc0]
        lea     rdi, [rsp+0x60]
        lea     rsi, [rsp+0x60]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
        mov     rdi, [rsp+0xe0]
        mov     rsi, [rsp+0xe8]
        lea     rdx, [rbp+0x40]
        lea     rdi, [rsp+0xa0]
        lea     rsi, [rsp+0xa0]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
        mov     rdi, [rsp+0xe0]
        mov     rsi, [rsp+0xe8]
        lea     rdx, [rsp+0x80]
        lea     rdi, [rsp+0x80]
        lea     rsi, [rsp+0x20]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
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
        mov     r10d, 0xffffffff
        sbb     r11, r11
        xor     rdx, rdx
        and     r10, r11
        sub     rdx, r10
        add     rax, r11
        mov     [rsp+0x80], rax
        adc     rcx, r10
        mov     [rsp+0x88], rcx
        adc     r8, 0x0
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

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjdouble)

Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjdouble:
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
        movabs  rbx, 0x100000000
        mov     rax, r8
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     rcx, rcx
        mov     rax, r9
        mul     rbx
        sub     rdx, rcx
        add     r10, rax
        adc     r11, rdx
        sbb     rcx, rcx
        not     rbx
        lea     rbx, [rbx+0x2]
        mov     rax, r8
        mul     rbx
        sub     rdx, rcx
        add     r11, rax
        adc     r12, rdx
        sbb     rcx, rcx
        xor     r8d, r8d
        mov     rax, r9
        mul     rbx
        sub     rdx, rcx
        add     r12, rax
        adc     r13, rdx
        adc     r14, r8
        adc     r15, r8
        adc     r8, r8
        movabs  rbx, 0x100000000
        mov     rax, r10
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     rcx, rcx
        mov     rax, r11
        mul     rbx
        sub     rdx, rcx
        add     r12, rax
        adc     r13, rdx
        sbb     rcx, rcx
        not     rbx
        lea     rbx, [rbx+0x2]
        mov     rax, r10
        mul     rbx
        sub     rdx, rcx
        add     r13, rax
        adc     r14, rdx
        sbb     rcx, rcx
        xor     r9d, r9d
        mov     rax, r11
        mul     rbx
        sub     rdx, rcx
        add     r14, rax
        adc     r15, rdx
        adc     r8, r9
        mov     ecx, 0x1
        add     rcx, r12
        lea     rbx, [rbx-0x1]
        adc     rbx, r13
        lea     r9, [r9-0x1]
        mov     rax, r9
        adc     r9, r14
        mov     r11d, 0xfffffffe
        adc     r11, r15
        adc     rax, r8
        cmovb   r12, rcx
        cmovb   r13, rbx
        cmovb   r14, r9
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
        movabs  rbx, 0x100000000
        mov     rax, r8
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     rcx, rcx
        mov     rax, r9
        mul     rbx
        sub     rdx, rcx
        add     r10, rax
        adc     r11, rdx
        sbb     rcx, rcx
        not     rbx
        lea     rbx, [rbx+0x2]
        mov     rax, r8
        mul     rbx
        sub     rdx, rcx
        add     r11, rax
        adc     r12, rdx
        sbb     rcx, rcx
        xor     r8d, r8d
        mov     rax, r9
        mul     rbx
        sub     rdx, rcx
        add     r12, rax
        adc     r13, rdx
        adc     r14, r8
        adc     r15, r8
        adc     r8, r8
        movabs  rbx, 0x100000000
        mov     rax, r10
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     rcx, rcx
        mov     rax, r11
        mul     rbx
        sub     rdx, rcx
        add     r12, rax
        adc     r13, rdx
        sbb     rcx, rcx
        not     rbx
        lea     rbx, [rbx+0x2]
        mov     rax, r10
        mul     rbx
        sub     rdx, rcx
        add     r13, rax
        adc     r14, rdx
        sbb     rcx, rcx
        xor     r9d, r9d
        mov     rax, r11
        mul     rbx
        sub     rdx, rcx
        add     r14, rax
        adc     r15, rdx
        adc     r8, r9
        mov     ecx, 0x1
        add     rcx, r12
        lea     rbx, [rbx-0x1]
        adc     rbx, r13
        lea     r9, [r9-0x1]
        mov     rax, r9
        adc     r9, r14
        mov     r11d, 0xfffffffe
        adc     r11, r15
        adc     rax, r8
        cmovb   r12, rcx
        cmovb   r13, rbx
        cmovb   r14, r9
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
        mov     r10d, 0xffffffff
        sbb     r11, r11
        xor     rdx, rdx
        and     r10, r11
        sub     rdx, r10
        add     rax, r11
        mov     [rsp+0x60], rax
        adc     rcx, r10
        mov     [rsp+0x68], rcx
        adc     r8, 0x0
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
        mov     r10d, 0xffffffff
        sbb     r11, r11
        xor     rdx, rdx
        and     r10, r11
        sub     rdx, r10
        sub     rax, r11
        mov     [rsp+0x40], rax
        sbb     rcx, r10
        mov     [rsp+0x48], rcx
        sbb     r8, 0x0
        mov     [rsp+0x50], r8
        sbb     r9, rdx
        mov     [rsp+0x58], r9
        mov     rbx, [rsp+0x60]
        mov     rax, [rsp+0x40]
        mul     rbx
        mov     r8, rax
        mov     r9, rdx
        mov     rax, [rsp+0x48]
        mul     rbx
        xor     r10d, r10d
        add     r9, rax
        adc     r10, rdx
        mov     rax, [rsp+0x50]
        mul     rbx
        xor     r11d, r11d
        add     r10, rax
        adc     r11, rdx
        mov     rax, [rsp+0x58]
        mul     rbx
        xor     r12d, r12d
        add     r11, rax
        adc     r12, rdx
        mov     rbx, [rsp+0x68]
        xor     r13d, r13d
        mov     rax, [rsp+0x40]
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     r14, r14
        mov     rax, [rsp+0x48]
        mul     rbx
        sub     rdx, r14
        add     r10, rax
        adc     r11, rdx
        sbb     r14, r14
        mov     rax, [rsp+0x50]
        mul     rbx
        sub     rdx, r14
        add     r11, rax
        adc     r12, rdx
        sbb     r14, r14
        mov     rax, [rsp+0x58]
        mul     rbx
        sub     rdx, r14
        add     r12, rax
        adc     r13, rdx
        xor     r14d, r14d
        movabs  rbx, 0x100000000
        mov     rax, r8
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     r15, r15
        mov     rax, r9
        mul     rbx
        sub     rdx, r15
        add     r10, rax
        adc     r11, rdx
        sbb     r15, r15
        not     rbx
        lea     rbx, [rbx+0x2]
        mov     rax, r8
        mul     rbx
        sub     rdx, r15
        add     r11, rax
        adc     r12, rdx
        sbb     r15, r15
        mov     rax, r9
        mul     rbx
        sub     rdx, r15
        add     r12, rax
        adc     r13, rdx
        adc     r14, r14
        mov     rbx, [rsp+0x70]
        xor     r15d, r15d
        mov     rax, [rsp+0x40]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x48]
        mul     rbx
        sub     rdx, r8
        add     r11, rax
        adc     r12, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x50]
        mul     rbx
        sub     rdx, r8
        add     r12, rax
        adc     r13, rdx
        sbb     r8, r8
        mov     rax, [rsp+0x58]
        mul     rbx
        sub     rdx, r8
        add     r13, rax
        adc     r14, rdx
        adc     r15, r15
        mov     rbx, [rsp+0x78]
        xor     r8d, r8d
        mov     rax, [rsp+0x40]
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x48]
        mul     rbx
        sub     rdx, r9
        add     r12, rax
        adc     r13, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x50]
        mul     rbx
        sub     rdx, r9
        add     r13, rax
        adc     r14, rdx
        sbb     r9, r9
        mov     rax, [rsp+0x58]
        mul     rbx
        sub     rdx, r9
        add     r14, rax
        adc     r15, rdx
        adc     r8, r8
        xor     r9d, r9d
        movabs  rbx, 0x100000000
        mov     rax, r10
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     rcx, rcx
        mov     rax, r11
        mul     rbx
        sub     rdx, rcx
        add     r12, rax
        adc     r13, rdx
        sbb     rcx, rcx
        not     rbx
        lea     rbx, [rbx+0x2]
        mov     rax, r10
        mul     rbx
        sub     rdx, rcx
        add     r13, rax
        adc     r14, rdx
        sbb     rcx, rcx
        mov     rax, r11
        mul     rbx
        sub     rdx, rcx
        add     r14, rax
        adc     r15, rdx
        adc     r8, r9
        mov     ecx, 0x1
        add     rcx, r12
        dec     rbx
        adc     rbx, r13
        dec     r9
        mov     rax, r9
        adc     r9, r14
        mov     r11d, 0xfffffffe
        adc     r11, r15
        adc     rax, r8
        cmovb   r12, rcx
        cmovb   r13, rbx
        cmovb   r14, r9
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
        mov     r10d, 0xffffffff
        sbb     rcx, r10
        sbb     r8, 0x0
        movabs  rdx, 0xffffffff00000001
        sbb     r9, rdx
        sbb     r11, 0x0
        and     r10, r11
        and     rdx, r11
        add     rax, r11
        mov     [rsp+0x40], rax
        adc     rcx, r10
        mov     [rsp+0x48], rcx
        adc     r8, 0x0
        mov     [rsp+0x50], r8
        adc     r9, rdx
        mov     [rsp+0x58], r9
        mov     rbx, [rsp+0x20]
        mov     rax, [rsi]
        mul     rbx
        mov     r8, rax
        mov     r9, rdx
        mov     rax, [rsi+0x8]
        mul     rbx
        xor     r10d, r10d
        add     r9, rax
        adc     r10, rdx
        mov     rax, [rsi+0x10]
        mul     rbx
        xor     r11d, r11d
        add     r10, rax
        adc     r11, rdx
        mov     rax, [rsi+0x18]
        mul     rbx
        xor     r12d, r12d
        add     r11, rax
        adc     r12, rdx
        mov     rbx, [rsp+0x28]
        xor     r13d, r13d
        mov     rax, [rsi]
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     r14, r14
        mov     rax, [rsi+0x8]
        mul     rbx
        sub     rdx, r14
        add     r10, rax
        adc     r11, rdx
        sbb     r14, r14
        mov     rax, [rsi+0x10]
        mul     rbx
        sub     rdx, r14
        add     r11, rax
        adc     r12, rdx
        sbb     r14, r14
        mov     rax, [rsi+0x18]
        mul     rbx
        sub     rdx, r14
        add     r12, rax
        adc     r13, rdx
        xor     r14d, r14d
        movabs  rbx, 0x100000000
        mov     rax, r8
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     r15, r15
        mov     rax, r9
        mul     rbx
        sub     rdx, r15
        add     r10, rax
        adc     r11, rdx
        sbb     r15, r15
        not     rbx
        lea     rbx, [rbx+0x2]
        mov     rax, r8
        mul     rbx
        sub     rdx, r15
        add     r11, rax
        adc     r12, rdx
        sbb     r15, r15
        mov     rax, r9
        mul     rbx
        sub     rdx, r15
        add     r12, rax
        adc     r13, rdx
        adc     r14, r14
        mov     rbx, [rsp+0x30]
        xor     r15d, r15d
        mov     rax, [rsi]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     r8, r8
        mov     rax, [rsi+0x8]
        mul     rbx
        sub     rdx, r8
        add     r11, rax
        adc     r12, rdx
        sbb     r8, r8
        mov     rax, [rsi+0x10]
        mul     rbx
        sub     rdx, r8
        add     r12, rax
        adc     r13, rdx
        sbb     r8, r8
        mov     rax, [rsi+0x18]
        mul     rbx
        sub     rdx, r8
        add     r13, rax
        adc     r14, rdx
        adc     r15, r15
        mov     rbx, [rsp+0x38]
        xor     r8d, r8d
        mov     rax, [rsi]
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     r9, r9
        mov     rax, [rsi+0x8]
        mul     rbx
        sub     rdx, r9
        add     r12, rax
        adc     r13, rdx
        sbb     r9, r9
        mov     rax, [rsi+0x10]
        mul     rbx
        sub     rdx, r9
        add     r13, rax
        adc     r14, rdx
        sbb     r9, r9
        mov     rax, [rsi+0x18]
        mul     rbx
        sub     rdx, r9
        add     r14, rax
        adc     r15, rdx
        adc     r8, r8
        xor     r9d, r9d
        movabs  rbx, 0x100000000
        mov     rax, r10
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     rcx, rcx
        mov     rax, r11
        mul     rbx
        sub     rdx, rcx
        add     r12, rax
        adc     r13, rdx
        sbb     rcx, rcx
        not     rbx
        lea     rbx, [rbx+0x2]
        mov     rax, r10
        mul     rbx
        sub     rdx, rcx
        add     r13, rax
        adc     r14, rdx
        sbb     rcx, rcx
        mov     rax, r11
        mul     rbx
        sub     rdx, rcx
        add     r14, rax
        adc     r15, rdx
        adc     r8, r9
        mov     ecx, 0x1
        add     rcx, r12
        dec     rbx
        adc     rbx, r13
        dec     r9
        mov     rax, r9
        adc     r9, r14
        mov     r11d, 0xfffffffe
        adc     r11, r15
        adc     rax, r8
        cmovb   r12, rcx
        cmovb   r13, rbx
        cmovb   r14, r9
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
        movabs  rbx, 0x100000000
        mov     rax, r8
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     rcx, rcx
        mov     rax, r9
        mul     rbx
        sub     rdx, rcx
        add     r10, rax
        adc     r11, rdx
        sbb     rcx, rcx
        not     rbx
        lea     rbx, [rbx+0x2]
        mov     rax, r8
        mul     rbx
        sub     rdx, rcx
        add     r11, rax
        adc     r12, rdx
        sbb     rcx, rcx
        xor     r8d, r8d
        mov     rax, r9
        mul     rbx
        sub     rdx, rcx
        add     r12, rax
        adc     r13, rdx
        adc     r14, r8
        adc     r15, r8
        adc     r8, r8
        movabs  rbx, 0x100000000
        mov     rax, r10
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     rcx, rcx
        mov     rax, r11
        mul     rbx
        sub     rdx, rcx
        add     r12, rax
        adc     r13, rdx
        sbb     rcx, rcx
        not     rbx
        lea     rbx, [rbx+0x2]
        mov     rax, r10
        mul     rbx
        sub     rdx, rcx
        add     r13, rax
        adc     r14, rdx
        sbb     rcx, rcx
        xor     r9d, r9d
        mov     rax, r11
        mul     rbx
        sub     rdx, rcx
        add     r14, rax
        adc     r15, rdx
        adc     r8, r9
        mov     ecx, 0x1
        add     rcx, r12
        lea     rbx, [rbx-0x1]
        adc     rbx, r13
        lea     r9, [r9-0x1]
        mov     rax, r9
        adc     r9, r14
        mov     r11d, 0xfffffffe
        adc     r11, r15
        adc     rax, r8
        cmovb   r12, rcx
        cmovb   r13, rbx
        cmovb   r14, r9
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
        movabs  rbx, 0x100000000
        mov     rax, r8
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     rcx, rcx
        mov     rax, r9
        mul     rbx
        sub     rdx, rcx
        add     r10, rax
        adc     r11, rdx
        sbb     rcx, rcx
        not     rbx
        lea     rbx, [rbx+0x2]
        mov     rax, r8
        mul     rbx
        sub     rdx, rcx
        add     r11, rax
        adc     r12, rdx
        sbb     rcx, rcx
        xor     r8d, r8d
        mov     rax, r9
        mul     rbx
        sub     rdx, rcx
        add     r12, rax
        adc     r13, rdx
        adc     r14, r8
        adc     r15, r8
        adc     r8, r8
        movabs  rbx, 0x100000000
        mov     rax, r10
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     rcx, rcx
        mov     rax, r11
        mul     rbx
        sub     rdx, rcx
        add     r12, rax
        adc     r13, rdx
        sbb     rcx, rcx
        not     rbx
        lea     rbx, [rbx+0x2]
        mov     rax, r10
        mul     rbx
        sub     rdx, rcx
        add     r13, rax
        adc     r14, rdx
        sbb     rcx, rcx
        xor     r9d, r9d
        mov     rax, r11
        mul     rbx
        sub     rdx, rcx
        add     r14, rax
        adc     r15, rdx
        adc     r8, r9
        mov     ecx, 0x1
        add     rcx, r12
        lea     rbx, [rbx-0x1]
        adc     rbx, r13
        lea     r9, [r9-0x1]
        mov     rax, r9
        adc     r9, r14
        mov     r11d, 0xfffffffe
        adc     r11, r15
        adc     rax, r8
        cmovb   r12, rcx
        cmovb   r13, rbx
        cmovb   r14, r9
        cmovb   r15, r11
        mov     [rsp+0x40], r12
        mov     [rsp+0x48], r13
        mov     [rsp+0x50], r14
        mov     [rsp+0x58], r15
        mov     r9, 0xffffffffffffffff
        xor     r11d, r11d
        sub     r9, [rsp+0xa0]
        movabs  r10, 0xffffffff
        sbb     r10, [rsp+0xa8]
        sbb     r11, [rsp+0xb0]
        movabs  r12, 0xffffffff00000001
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
        lea     rcx, [r12+0x1]
        movabs  rax, 0xffffffff00000001
        mul     rcx
        mov     rbx, rcx
        shl     rbx, 0x20
        add     r8, rcx
        sbb     rbx, 0x0
        sub     r9, rbx
        sbb     r10, 0x0
        sbb     r11, rax
        sbb     rcx, rdx
        dec     rcx
        mov     eax, 0xffffffff
        and     rax, rcx
        xor     edx, edx
        sub     rdx, rax
        add     r8, rcx
        mov     [rsp+0xa0], r8
        adc     r9, rax
        mov     [rsp+0xa8], r9
        adc     r10, 0x0
        mov     [rsp+0xb0], r10
        adc     r11, rdx
        mov     [rsp+0xb8], r11
        mov     rax, [rsp+0x40]
        sub     rax, [rsp]
        mov     rcx, [rsp+0x48]
        sbb     rcx, [rsp+0x8]
        mov     r8, [rsp+0x50]
        sbb     r8, [rsp+0x10]
        mov     r9, [rsp+0x58]
        sbb     r9, [rsp+0x18]
        mov     r10d, 0xffffffff
        sbb     r11, r11
        xor     rdx, rdx
        and     r10, r11
        sub     rdx, r10
        add     rax, r11
        mov     [rsp+0x40], rax
        adc     rcx, r10
        mov     [rsp+0x48], rcx
        adc     r8, 0x0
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
        movabs  rbx, 0x100000000
        mov     rax, r8
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     rcx, rcx
        mov     rax, r9
        mul     rbx
        sub     rdx, rcx
        add     r10, rax
        adc     r11, rdx
        sbb     rcx, rcx
        not     rbx
        lea     rbx, [rbx+0x2]
        mov     rax, r8
        mul     rbx
        sub     rdx, rcx
        add     r11, rax
        adc     r12, rdx
        sbb     rcx, rcx
        xor     r8d, r8d
        mov     rax, r9
        mul     rbx
        sub     rdx, rcx
        add     r12, rax
        adc     r13, rdx
        adc     r14, r8
        adc     r15, r8
        adc     r8, r8
        movabs  rbx, 0x100000000
        mov     rax, r10
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     rcx, rcx
        mov     rax, r11
        mul     rbx
        sub     rdx, rcx
        add     r12, rax
        adc     r13, rdx
        sbb     rcx, rcx
        not     rbx
        lea     rbx, [rbx+0x2]
        mov     rax, r10
        mul     rbx
        sub     rdx, rcx
        add     r13, rax
        adc     r14, rdx
        sbb     rcx, rcx
        xor     r9d, r9d
        mov     rax, r11
        mul     rbx
        sub     rdx, rcx
        add     r14, rax
        adc     r15, rdx
        adc     r8, r9
        mov     ecx, 0x1
        add     rcx, r12
        lea     rbx, [rbx-0x1]
        adc     rbx, r13
        lea     r9, [r9-0x1]
        mov     rax, r9
        adc     r9, r14
        mov     r11d, 0xfffffffe
        adc     r11, r15
        adc     rax, r8
        cmovb   r12, rcx
        cmovb   r13, rbx
        cmovb   r14, r9
        cmovb   r15, r11
        mov     [rsp], r12
        mov     [rsp+0x8], r13
        mov     [rsp+0x10], r14
        mov     [rsp+0x18], r15
        mov     rbx, [rsp+0x60]
        mov     rax, [rsp+0xa0]
        mul     rbx
        mov     r8, rax
        mov     r9, rdx
        mov     rax, [rsp+0xa8]
        mul     rbx
        xor     r10d, r10d
        add     r9, rax
        adc     r10, rdx
        mov     rax, [rsp+0xb0]
        mul     rbx
        xor     r11d, r11d
        add     r10, rax
        adc     r11, rdx
        mov     rax, [rsp+0xb8]
        mul     rbx
        xor     r12d, r12d
        add     r11, rax
        adc     r12, rdx
        mov     rbx, [rsp+0x68]
        xor     r13d, r13d
        mov     rax, [rsp+0xa0]
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     r14, r14
        mov     rax, [rsp+0xa8]
        mul     rbx
        sub     rdx, r14
        add     r10, rax
        adc     r11, rdx
        sbb     r14, r14
        mov     rax, [rsp+0xb0]
        mul     rbx
        sub     rdx, r14
        add     r11, rax
        adc     r12, rdx
        sbb     r14, r14
        mov     rax, [rsp+0xb8]
        mul     rbx
        sub     rdx, r14
        add     r12, rax
        adc     r13, rdx
        xor     r14d, r14d
        movabs  rbx, 0x100000000
        mov     rax, r8
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     r15, r15
        mov     rax, r9
        mul     rbx
        sub     rdx, r15
        add     r10, rax
        adc     r11, rdx
        sbb     r15, r15
        not     rbx
        lea     rbx, [rbx+0x2]
        mov     rax, r8
        mul     rbx
        sub     rdx, r15
        add     r11, rax
        adc     r12, rdx
        sbb     r15, r15
        mov     rax, r9
        mul     rbx
        sub     rdx, r15
        add     r12, rax
        adc     r13, rdx
        adc     r14, r14
        mov     rbx, [rsp+0x70]
        xor     r15d, r15d
        mov     rax, [rsp+0xa0]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     r8, r8
        mov     rax, [rsp+0xa8]
        mul     rbx
        sub     rdx, r8
        add     r11, rax
        adc     r12, rdx
        sbb     r8, r8
        mov     rax, [rsp+0xb0]
        mul     rbx
        sub     rdx, r8
        add     r12, rax
        adc     r13, rdx
        sbb     r8, r8
        mov     rax, [rsp+0xb8]
        mul     rbx
        sub     rdx, r8
        add     r13, rax
        adc     r14, rdx
        adc     r15, r15
        mov     rbx, [rsp+0x78]
        xor     r8d, r8d
        mov     rax, [rsp+0xa0]
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     r9, r9
        mov     rax, [rsp+0xa8]
        mul     rbx
        sub     rdx, r9
        add     r12, rax
        adc     r13, rdx
        sbb     r9, r9
        mov     rax, [rsp+0xb0]
        mul     rbx
        sub     rdx, r9
        add     r13, rax
        adc     r14, rdx
        sbb     r9, r9
        mov     rax, [rsp+0xb8]
        mul     rbx
        sub     rdx, r9
        add     r14, rax
        adc     r15, rdx
        adc     r8, r8
        xor     r9d, r9d
        movabs  rbx, 0x100000000
        mov     rax, r10
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     rcx, rcx
        mov     rax, r11
        mul     rbx
        sub     rdx, rcx
        add     r12, rax
        adc     r13, rdx
        sbb     rcx, rcx
        not     rbx
        lea     rbx, [rbx+0x2]
        mov     rax, r10
        mul     rbx
        sub     rdx, rcx
        add     r13, rax
        adc     r14, rdx
        sbb     rcx, rcx
        mov     rax, r11
        mul     rbx
        sub     rdx, rcx
        add     r14, rax
        adc     r15, rdx
        adc     r8, r9
        mov     ecx, 0x1
        add     rcx, r12
        dec     rbx
        adc     rbx, r13
        dec     r9
        mov     rax, r9
        adc     r9, r14
        mov     r11d, 0xfffffffe
        adc     r11, r15
        adc     rax, r8
        cmovb   r12, rcx
        cmovb   r13, rbx
        cmovb   r14, r9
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
        mov     r10d, 0xffffffff
        sbb     r11, r11
        xor     rdx, rdx
        and     r10, r11
        sub     rdx, r10
        add     rax, r11
        mov     [rdi+0x40], rax
        adc     rcx, r10
        mov     [rdi+0x48], rcx
        adc     r8, 0x0
        mov     [rdi+0x50], r8
        adc     r9, rdx
        mov     [rdi+0x58], r9
        mov     r11, [rsp+0x98]
        mov     rcx, r11
        mov     r10, [rsp+0x90]
        shld    r11, r10, 0x2
        mov     r9, [rsp+0x88]
        shld    r10, r9, 0x2
        mov     r8, [rsp+0x80]
        shld    r9, r8, 0x2
        shl     r8, 0x2
        shr     rcx, 0x3e
        add     rcx, 0x1
        sub     r8, [rsp+0xa0]
        sbb     r9, [rsp+0xa8]
        sbb     r10, [rsp+0xb0]
        sbb     r11, [rsp+0xb8]
        sbb     rcx, 0x0
        movabs  rax, 0xffffffff00000001
        mul     rcx
        mov     rbx, rcx
        shl     rbx, 0x20
        add     r8, rcx
        sbb     rbx, 0x0
        sub     r9, rbx
        sbb     r10, 0x0
        sbb     r11, rax
        sbb     rcx, rdx
        dec     rcx
        mov     eax, 0xffffffff
        and     rax, rcx
        xor     edx, edx
        sub     rdx, rax
        add     r8, rcx
        mov     [rdi], r8
        adc     r9, rax
        mov     [rdi+0x8], r9
        adc     r10, 0x0
        mov     [rdi+0x10], r10
        adc     r11, rdx
        mov     [rdi+0x18], r11
        mov     r8, 0xffffffffffffffff
        xor     r10d, r10d
        sub     r8, [rsp]
        movabs  r9, 0xffffffff
        sbb     r9, [rsp+0x8]
        sbb     r10, [rsp+0x10]
        movabs  r11, 0xffffffff00000001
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
        lea     rcx, [r12+0x1]
        movabs  rax, 0xffffffff00000001
        mul     rcx
        mov     rbx, rcx
        shl     rbx, 0x20
        add     r8, rcx
        sbb     rbx, 0x0
        sub     r9, rbx
        sbb     r10, 0x0
        sbb     r11, rax
        sbb     rcx, rdx
        dec     rcx
        mov     eax, 0xffffffff
        and     rax, rcx
        xor     edx, edx
        sub     rdx, rax
        add     r8, rcx
        mov     [rdi+0x20], r8
        adc     r9, rax
        mov     [rdi+0x28], r9
        adc     r10, 0x0
        mov     [rdi+0x30], r10
        adc     r11, rdx
        mov     [rdi+0x38], r11
        CFI_INC_RSP(192)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjdouble)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjmixadd)

Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjmixadd:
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
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_p256)
        mov     rdi, [rsp+0xc0]
        mov     rsi, [rsp+0xc8]
        lea     rdx, [rbp+0x20]
        lea     rdi, [rsp+0x20]
        lea     rsi, [rsi+0x40]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
        mov     rdi, [rsp+0xc0]
        mov     rsi, [rsp+0xc8]
        lea     rdx, [rbp]
        lea     rdi, [rsp+0x40]
        lea     rsi, [rsp]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
        mov     rdi, [rsp+0xc0]
        mov     rsi, [rsp+0xc8]
        lea     rdx, [rsp+0x20]
        lea     rdi, [rsp+0x20]
        lea     rsi, [rsp]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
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
        mov     r10d, 0xffffffff
        sbb     r11, r11
        xor     rdx, rdx
        and     r10, r11
        sub     rdx, r10
        add     rax, r11
        mov     [rsp+0xa0], rax
        adc     rcx, r10
        mov     [rsp+0xa8], rcx
        adc     r8, 0x0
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
        mov     r10d, 0xffffffff
        sbb     r11, r11
        xor     rdx, rdx
        and     r10, r11
        sub     rdx, r10
        add     rax, r11
        mov     [rsp+0x20], rax
        adc     rcx, r10
        mov     [rsp+0x28], rcx
        adc     r8, 0x0
        mov     [rsp+0x30], r8
        adc     r9, rdx
        mov     [rsp+0x38], r9
        lea     rdi, [rsp+0x60]
        lea     rsi, [rsp+0xa0]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_p256)
        mov     rdi, [rsp+0xc0]
        mov     rsi, [rsp+0xc8]
        lea     rdi, [rsp]
        lea     rsi, [rsp+0x20]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_p256)
        mov     rdi, [rsp+0xc0]
        mov     rsi, [rsp+0xc8]
        lea     rdx, [rsi]
        lea     rdi, [rsp+0x80]
        lea     rsi, [rsp+0x60]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
        mov     rdi, [rsp+0xc0]
        mov     rsi, [rsp+0xc8]
        lea     rdx, [rsp+0x40]
        lea     rdi, [rsp+0x40]
        lea     rsi, [rsp+0x60]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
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
        mov     r10d, 0xffffffff
        sbb     r11, r11
        xor     rdx, rdx
        and     r10, r11
        sub     rdx, r10
        add     rax, r11
        mov     [rsp], rax
        adc     rcx, r10
        mov     [rsp+0x8], rcx
        adc     r8, 0x0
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
        mov     r10d, 0xffffffff
        sbb     r11, r11
        xor     rdx, rdx
        and     r10, r11
        sub     rdx, r10
        add     rax, r11
        mov     [rsp+0x60], rax
        adc     rcx, r10
        mov     [rsp+0x68], rcx
        adc     r8, 0x0
        mov     [rsp+0x70], r8
        adc     r9, rdx
        mov     [rsp+0x78], r9
        lea     rdx, [rsi+0x40]
        lea     rdi, [rsp+0xa0]
        lea     rsi, [rsp+0xa0]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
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
        mov     r10d, 0xffffffff
        sbb     r11, r11
        xor     rdx, rdx
        and     r10, r11
        sub     rdx, r10
        add     rax, r11
        mov     [rsp], rax
        adc     rcx, r10
        mov     [rsp+0x8], rcx
        adc     r8, 0x0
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
        mov     r10d, 0xffffffff
        sbb     r11, r11
        xor     rdx, rdx
        and     r10, r11
        sub     rdx, r10
        add     rax, r11
        mov     [rsp+0x80], rax
        adc     rcx, r10
        mov     [rsp+0x88], rcx
        adc     r8, 0x0
        mov     [rsp+0x90], r8
        adc     r9, rdx
        mov     [rsp+0x98], r9
        lea     rdx, [rsi+0x20]
        lea     rdi, [rsp+0x60]
        lea     rsi, [rsp+0x60]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
        mov     rdi, [rsp+0xc0]
        mov     rsi, [rsp+0xc8]
        lea     rdx, [rsp+0x80]
        lea     rdi, [rsp+0x80]
        lea     rsi, [rsp+0x20]
        CFI_CALL(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)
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
        mov     r10d, 0xffffffff
        sbb     r11, r11
        xor     rdx, rdx
        and     r10, r11
        sub     rdx, r10
        add     rax, r11
        mov     [rsp+0x80], rax
        adc     rcx, r10
        mov     [rsp+0x88], rcx
        adc     r8, 0x0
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
        mov     rax, 0xffffffff00000000
        cmovz   r9, rax
        mov     rax, 0xffffffffffffffff
        cmovz   r10, rax
        mov     eax, 0x00000000fffffffe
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

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_p256_montjmixadd)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montinv_p256)

Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montinv_p256:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(240)
        mov     [rsp+0xe0], rdi
        xor     ecx, ecx
        mov     edx, 0xffffffff
        mov     rbx, rdx
        lea     rax, [rcx-0x1]
        neg     rdx
        mov     [rsp], rax
        mov     [rsp+0x8], rbx
        mov     [rsp+0x10], rcx
        mov     [rsp+0x18], rdx
        mov     [rsp+0x20], rcx
        mov     r8, [rsi]
        mov     r9, [rsi+0x8]
        mov     r10, [rsi+0x10]
        mov     r11, [rsi+0x18]
        lea     rax, [rcx+0x1]
        add     rax, r8
        lea     rbx, [rdx-0x1]
        adc     rbx, r9
        not     rcx
        adc     rcx, r10
        not     rdx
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
        movabs  rax, 0xc000000140000
        mov     [rsp+0x78], rax
        movabs  rax, 0xffe8000000000000
        mov     [rsp+0x80], rax
        movabs  rax, 0xfffbffffffefffff
        mov     [rsp+0x88], rax
        movabs  rax, 0xbffffffebffff
        mov     [rsp+0x90], rax
        mov     QWORD PTR [rsp+0xb0], 0xa
        mov     QWORD PTR [rsp+0xb8], 0x1
        jmp     Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_inv_midloop
Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_inv_loop:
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
        mov     r9, 0xffffffffffffffff
        adc     r9, [rsp+0x58]
        mov     r10, 0x1fffffff
        adc     r10, [rsp+0x60]
        movabs  r11, 0x2000000000000000
        adc     r11, [rsp+0x68]
        movabs  r12, 0x1fffffffe0000000
        adc     r12, [rsp+0x70]
        mov     rbx, r8
        shl     rbx, 0x20
        movabs  rax, 0xffffffff00000001
        mul     r8
        shr     r8, 0x20
        add     r9, rbx
        adc     r10, r8
        adc     r11, rax
        adc     r12, rdx
        sbb     rax, rax
        mov     ebx, 0xffffffff
        and     rbx, rax
        movabs  rdx, 0xffffffff00000001
        and     rdx, rax
        sub     r9, rax
        mov     [rsp+0x50], r9
        sbb     r10, rbx
        mov     [rsp+0x58], r10
        sbb     r11, 0x0
        mov     [rsp+0x60], r11
        sbb     r12, rdx
        mov     [rsp+0x68], r12
        movabs  r8, 0xe000000000000000
        add     r8, [rsp+0x78]
        mov     r9, 0xffffffffffffffff
        adc     r9, [rsp+0x80]
        mov     r10, 0x1fffffff
        adc     r10, [rsp+0x88]
        movabs  r11, 0x2000000000000000
        adc     r11, [rsp+0x90]
        movabs  r12, 0x1fffffffe0000000
        adc     r12, [rsp+0x98]
        mov     rbx, r8
        shl     rbx, 0x20
        movabs  rax, 0xffffffff00000001
        mul     r8
        shr     r8, 0x20
        add     r9, rbx
        adc     r10, r8
        adc     r11, rax
        adc     r12, rdx
        sbb     rax, rax
        mov     ebx, 0xffffffff
        and     rbx, rax
        movabs  rdx, 0xffffffff00000001
        and     rdx, rax
        sub     r9, rax
        mov     [rsp+0x78], r9
        sbb     r10, rbx
        mov     [rsp+0x80], r10
        sbb     r11, 0x0
        mov     [rsp+0x88], r11
        sbb     r12, rdx
        mov     [rsp+0x90], r12
Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_inv_midloop:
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
        jne     Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_inv_loop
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
        mov     r9, 0xffffffffffffffff
        adc     r9, [rsp+0x58]
        mov     r10, 0x1fffffff
        adc     r10, [rsp+0x60]
        movabs  r11, 0x2000000000000000
        adc     r11, [rsp+0x68]
        movabs  r12, 0x1fffffffe0000000
        adc     r12, [rsp+0x70]
        mov     rbx, r8
        shl     rbx, 0x20
        movabs  rax, 0xffffffff00000001
        mul     r8
        shr     r8, 0x20
        add     r9, rbx
        adc     r10, r8
        adc     r11, rax
        adc     r12, rdx
        sbb     rax, rax
        mov     ebx, 0xffffffff
        and     rbx, rax
        movabs  rdx, 0xffffffff00000001
        and     rdx, rax
        sub     r9, rax
        mov     [rsp+0x50], r9
        sbb     r10, rbx
        mov     [rsp+0x58], r10
        sbb     r11, 0x0
        mov     [rsp+0x60], r11
        sbb     r12, rdx
        mov     [rsp+0x68], r12
        mov     r8, [rsp+0x50]
        mov     r9, [rsp+0x58]
        mov     r10, [rsp+0x60]
        mov     r11, [rsp+0x68]
        mov     eax, 0x1
        mov     ebx, 0xffffffff
        lea     rcx, [rax-0x2]
        lea     rdx, [rbx-0x1]
        not     rbx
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

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montinv_p256)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        mov     rcx, rdx
        mov     rbx, [rcx]
        mov     rax, [rsi]
        mul     rbx
        mov     r8, rax
        mov     r9, rdx
        mov     rax, [rsi+0x8]
        mul     rbx
        xor     r10d, r10d
        add     r9, rax
        adc     r10, rdx
        mov     rax, [rsi+0x10]
        mul     rbx
        xor     r11d, r11d
        add     r10, rax
        adc     r11, rdx
        mov     rax, [rsi+0x18]
        mul     rbx
        xor     r12d, r12d
        add     r11, rax
        adc     r12, rdx
        mov     rbx, [rcx+0x8]
        xor     r13d, r13d
        mov     rax, [rsi]
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     r14, r14
        mov     rax, [rsi+0x8]
        mul     rbx
        sub     rdx, r14
        add     r10, rax
        adc     r11, rdx
        sbb     r14, r14
        mov     rax, [rsi+0x10]
        mul     rbx
        sub     rdx, r14
        add     r11, rax
        adc     r12, rdx
        sbb     r14, r14
        mov     rax, [rsi+0x18]
        mul     rbx
        sub     rdx, r14
        add     r12, rax
        adc     r13, rdx
        xor     r14d, r14d
        movabs  rbx, 0x100000000
        mov     rax, r8
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     r15, r15
        mov     rax, r9
        mul     rbx
        sub     rdx, r15
        add     r10, rax
        adc     r11, rdx
        sbb     r15, r15
        not     rbx
        lea     rbx, [rbx+0x2]
        mov     rax, r8
        mul     rbx
        sub     rdx, r15
        add     r11, rax
        adc     r12, rdx
        sbb     r15, r15
        mov     rax, r9
        mul     rbx
        sub     rdx, r15
        add     r12, rax
        adc     r13, rdx
        adc     r14, r14
        mov     rbx, [rcx+0x10]
        xor     r15d, r15d
        mov     rax, [rsi]
        mul     rbx
        add     r10, rax
        adc     r11, rdx
        sbb     r8, r8
        mov     rax, [rsi+0x8]
        mul     rbx
        sub     rdx, r8
        add     r11, rax
        adc     r12, rdx
        sbb     r8, r8
        mov     rax, [rsi+0x10]
        mul     rbx
        sub     rdx, r8
        add     r12, rax
        adc     r13, rdx
        sbb     r8, r8
        mov     rax, [rsi+0x18]
        mul     rbx
        sub     rdx, r8
        add     r13, rax
        adc     r14, rdx
        adc     r15, r15
        mov     rbx, [rcx+0x18]
        xor     r8d, r8d
        mov     rax, [rsi]
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     r9, r9
        mov     rax, [rsi+0x8]
        mul     rbx
        sub     rdx, r9
        add     r12, rax
        adc     r13, rdx
        sbb     r9, r9
        mov     rax, [rsi+0x10]
        mul     rbx
        sub     rdx, r9
        add     r13, rax
        adc     r14, rdx
        sbb     r9, r9
        mov     rax, [rsi+0x18]
        mul     rbx
        sub     rdx, r9
        add     r14, rax
        adc     r15, rdx
        adc     r8, r8
        xor     r9d, r9d
        movabs  rbx, 0x100000000
        mov     rax, r10
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     rcx, rcx
        mov     rax, r11
        mul     rbx
        sub     rdx, rcx
        add     r12, rax
        adc     r13, rdx
        sbb     rcx, rcx
        not     rbx
        lea     rbx, [rbx+0x2]
        mov     rax, r10
        mul     rbx
        sub     rdx, rcx
        add     r13, rax
        adc     r14, rdx
        sbb     rcx, rcx
        mov     rax, r11
        mul     rbx
        sub     rdx, rcx
        add     r14, rax
        adc     r15, rdx
        adc     r8, r9
        mov     ecx, 0x1
        add     rcx, r12
        dec     rbx
        adc     rbx, r13
        dec     r9
        mov     rax, r9
        adc     r9, r14
        mov     r11d, 0xfffffffe
        adc     r11, r15
        adc     rax, r8
        cmovb   r12, rcx
        cmovb   r13, rbx
        cmovb   r14, r9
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

S2N_BN_SIZE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montmul_p256)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_p256)

Lp256_montjscalarmuldouble_VARIABLE_TIME_alt_bignum_montsqr_p256:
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
        movabs  rbx, 0x100000000
        mov     rax, r8
        mul     rbx
        add     r9, rax
        adc     r10, rdx
        sbb     rcx, rcx
        mov     rax, r9
        mul     rbx
        sub     rdx, rcx
        add     r10, rax
        adc     r11, rdx
        sbb     rcx, rcx
        not     rbx
        lea     rbx, [rbx+0x2]
        mov     rax, r8
        mul     rbx
        sub     rdx, rcx
        add     r11, rax
        adc     r12, rdx
        sbb     rcx, rcx
        xor     r8d, r8d
        mov     rax, r9
        mul     rbx
        sub     rdx, rcx
        add     r12, rax
        adc     r13, rdx
        adc     r14, r8
        adc     r15, r8
        adc     r8, r8
        movabs  rbx, 0x100000000
        mov     rax, r10
        mul     rbx
        add     r11, rax
        adc     r12, rdx
        sbb     rcx, rcx
        mov     rax, r11
        mul     rbx
        sub     rdx, rcx
        add     r12, rax
        adc     r13, rdx
        sbb     rcx, rcx
        not     rbx
        lea     rbx, [rbx+0x2]
        mov     rax, r10
        mul     rbx
        sub     rdx, rcx
        add     r13, rax
        adc     r14, rdx
        sbb     rcx, rcx
        xor     r9d, r9d
        mov     rax, r11
        mul     rbx
        sub     rdx, rcx
        add     r14, rax
        adc     r15, rdx
        adc     r8, r9
        mov     ecx, 0x1
        add     rcx, r12
        lea     rbx, [rbx-0x1]
        adc     rbx, r13
        lea     r9, [r9-0x1]
        mov     rax, r9
        adc     r9, r14
        mov     r11d, 0xfffffffe
        adc     r11, r15
        adc     rax, r8
        cmovb   r12, rcx
        cmovb   r13, rbx
        cmovb   r14, r9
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
