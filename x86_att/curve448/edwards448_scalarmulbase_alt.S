// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Scalar multiplication for the edwards448 standard basepoint
// Input scalar[7]; output res[14]
//
// extern void edwards448_scalarmulbase_alt
//   (uint64_t res[static 14],const uint64_t scalar[static 7]);
//
// Given a scalar n, returns the point (X,Y) = n * B where B = (...,...) is
// the standard basepoint for the edwards448 (Ed448) curve of RFC 8032. Any
// 448-bit scalar can be used. The output is in affine form, X and Y each
// reduced mod p_448 = 2^448 - 2^224 - 1 (7 little-endian words each).
//
// The method is a signed comb (after Mike Hamburg, "Fast and compact
// elliptic-curve cryptography", Section 3.3) with 5 blocks of 6 teeth of
// spacing 15, computed with the complete extended-coordinate formulas on
// edwards448 itself, so no case is exceptional. With c0 = 2^450 - 1 -
// 16 * n_448 and e = (k + c0) MOD 2, the recoded scalar u = (k + c0 + e *
// n_448) / 2 < 2^450 satisfies sum_{p < 450} (2 * u_p - 1) * 2^p =
// k - (16 - e) * n_448, i.e. k modulo the order n_448 of B. Position
// p = 90 * m + 15 * t + i (t < 6, i < 15) is tooth t of block m in round i,
// and for i = 14 down to 0 the comb doubles the accumulator (except in the
// first round) and adds d(m,i) * B for m = 4, ..., 0, where
// d(m,i) = sum_t (2 * u_{90m+15t+i} - 1) * 2^(90m+15t). Each d(m,i) * B is
// a precomputed affine point (the digit with its top tooth +1, indexed by
// the other teeth) or its negation.
//
// Each table lookup scans the 32 entries of a block's window in full, so
// the timing and memory access pattern do not depend on the scalar. Except
// for the first two, the scans are interleaved with the mixed addition
// before the one that uses their result, a group of four entries after
// each of its eight field multiplications. The field multiplications,
// squarings and the final inversion are calls of local copies of
// bignum_mul_p448_alt, bignum_sqr_p448_alt and bignum_inv_p448.
//
// This version uses only the base instruction set and SSE2 (for the table
// scan), with field operations like bignum_mul_p448_alt.
//
// Standard x86-64 ABI: RDI = res, RSI = scalar
// Microsoft x64 ABI:   RCX = res, RDX = scalar
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(edwards448_scalarmulbase_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(edwards448_scalarmulbase_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(edwards448_scalarmulbase_alt)
        .text
        .balign 32

// Intermediate variables on the stack: the accumulator (X,Y,Z,T), the
// selected table entry (x,y,k), the scalar word w (9 words, the top one
// zero), the result pointer and a temporary. The offsets are written as
// numerals since the AWS-LC FIPS delocator rejects nested expressions.

#define ACC 0
#define TABENT 224
#define SCALARW 392
#define RES 464
#define TMP 472

#define NSPACE 528

// Stable homes for the table pointer and the round counter. The local
// routines preserve %rbx, %rbp and %r12-r15.

#define tab %r12
#define iter %r13

S2N_BN_SYMBOL(edwards448_scalarmulbase_alt):
        CFI_START
        _CET_ENDBR

// The Windows version literally calls the standard ABI version, saving
// the callee-saved registers %xmm6-xmm15 (the table scan uses %xmm0-xmm15).
// This simplifies the proofs since subroutine offsets are fixed.

#if WINDOWS_ABI
        CFI_PUSH(%rdi)
        CFI_PUSH(%rsi)
        CFI_DEC_RSP(168)
        CFI_STACKSAVEU(%xmm6,0)
        CFI_STACKSAVEU(%xmm7,16)
        CFI_STACKSAVEU(%xmm8,32)
        CFI_STACKSAVEU(%xmm9,48)
        CFI_STACKSAVEU(%xmm10,64)
        CFI_STACKSAVEU(%xmm11,80)
        CFI_STACKSAVEU(%xmm12,96)
        CFI_STACKSAVEU(%xmm13,112)
        CFI_STACKSAVEU(%xmm14,128)
        CFI_STACKSAVEU(%xmm15,144)
        movq    %rcx, %rdi
        movq    %rdx, %rsi
        CFI_CALL(Ledwards448_scalarmulbase_alt_standard)
        CFI_STACKLOADU(%xmm6,0)
        CFI_STACKLOADU(%xmm7,16)
        CFI_STACKLOADU(%xmm8,32)
        CFI_STACKLOADU(%xmm9,48)
        CFI_STACKLOADU(%xmm10,64)
        CFI_STACKLOADU(%xmm11,80)
        CFI_STACKLOADU(%xmm12,96)
        CFI_STACKLOADU(%xmm13,112)
        CFI_STACKLOADU(%xmm14,128)
        CFI_STACKLOADU(%xmm15,144)
        CFI_INC_RSP(168)
        CFI_POP(%rsi)
        CFI_POP(%rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(edwards448_scalarmulbase_alt)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmulbase_alt_standard)

Ledwards448_scalarmulbase_alt_standard:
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

// Preserve the "res" input argument

        movq    %rdi, RES(%rsp)

// Load the scalar k

        movq    0(%rsi), %r8
        movq    8(%rsi), %r9
        movq    16(%rsi), %r10
        movq    24(%rsi), %r11
        movq    32(%rsi), %rbx
        movq    40(%rsi), %rbp
        movq    48(%rsi), %r13

// The scalar word w = u = (k + c0 + e * n_448) / 2 where
// c0 = 2^450 - 1 - 16 * n_448 and e = (k + c0) MOD 2, so that
// sum_{p < 450} (2 * u_p - 1) * 2^p = k - (16 - e) * n_448 and u < 2^450

        xorl    %r14d, %r14d
        movq    $0xc873d6d54a7bb0cf, %rax
        addq    %rax, %r8
        movq    $0xe933d8d723a70aad, %rax
        adcq    %rax, %r9
        movq    $0xbb124b65129c96fd, %rax
        adcq    %rax, %r10
        movq    $0x00000008335dc163, %rax
        adcq    %rax, %r11
        adcq    $0, %rbx
        adcq    $0, %rbp
        adcq    $0, %r13
        adcq    $0, %r14
        movl    %r8d, %ecx
        andl    $1, %ecx
        negq    %rcx
        movq    $0x2378c292ab5844f3, %rax
        andq    %rcx, %rax
        movq    $0x216cc2728dc58f55, %rdx
        andq    %rcx, %rdx
        movq    $0xc44edb49aed63690, %rsi
        andq    %rcx, %rsi
        movq    $0xffffffff7cca23e9, %rdi
        andq    %rcx, %rdi
        movq    %rcx, %r12
        movq    %rcx, %r15
        shrq    $2, %rcx
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    %rsi, %r10
        adcq    %rdi, %r11
        adcq    %r12, %rbx
        adcq    %r15, %rbp
        adcq    %rcx, %r13
        adcq    $0, %r14
        shrdq   $1, %r9, %r8
        shrdq   $1, %r10, %r9
        shrdq   $1, %r11, %r10
        shrdq   $1, %rbx, %r11
        shrdq   $1, %rbp, %rbx
        shrdq   $1, %r13, %rbp
        shrdq   $1, %r14, %r13
        shrq    $1, %r14
        movq    %r8, 392(%rsp)
        movq    %r9, 400(%rsp)
        movq    %r10, 408(%rsp)
        movq    %r11, 416(%rsp)
        movq    %rbx, 424(%rsp)
        movq    %rbp, 432(%rsp)
        movq    %r13, 440(%rsp)
        movq    %r14, 448(%rsp)
        movq    $0,  456(%rsp)

// Point at the table

        leaq    S2N_BN_SYMBOL(edwards448_scalarmulbase_alt_table)(%rip), tab

// Round i = 14 (w = u): the accumulator starts as the entry of block 4,
// selected into it and made extended with Z = 1 and T = x * y, then
// block 3's entry is selected and added, and so on. Tooth t of block m
// is bit 14 + 90 * m + 15 * t of w in every round, as w = u * 2^(14 - i)
// in round i. The addition of the last block of a round also selects
// the entry of block 4 for the next round (from w shifted first).

// Digit of block 4: teeth at bits 374, 389, ..., 449 of w
        movq    432(%rsp), %rax
        movq    440(%rsp), %rdx
        shrdq   $54, %rdx, %rax
        movl    %eax, %ecx
        andl    $1, %ecx
        movq    %rax, %rdx
        shrq    $15, %rdx
        andl    $1, %edx
        shll    $1, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $30, %rdx
        andl    $1, %edx
        shll    $2, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $45, %rdx
        andl    $1, %edx
        shll    $3, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $60, %rdx
        andl    $1, %edx
        shll    $4, %edx
        orl     %edx, %ecx
        movq    448(%rsp), %rax
        movq    456(%rsp), %rdx
        shrdq   $1, %rdx, %rax
        movq    %rax, %rdx
        andl    $1, %edx
        shll    $5, %edx
        orl     %edx, %ecx
        movl    %ecx, %r9d
        shrl    $5, %r9d
        xorl    $1, %r9d
        movl    %r9d, %eax
        negl    %eax
        xorl    %eax, %ecx
        andl    $31, %ecx
        leal    1(%rcx), %r8d
        movq    tab, %rcx
        leaq    ACC(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_alt_select)
        movq    $1,  ACC+112(%rsp)
        xorl    %eax, %eax
        movq    %rax, ACC+120(%rsp)
        movq    %rax, ACC+128(%rsp)
        movq    %rax, ACC+136(%rsp)
        movq    %rax, ACC+144(%rsp)
        movq    %rax, ACC+152(%rsp)
        movq    %rax, ACC+160(%rsp)
        leaq    168(%rsp), %rdi
        leaq    0(%rsp), %rsi
        leaq    56(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_alt_bignum_mul_p448_alt)

// Digit of block 3: teeth at bits 284, 299, ..., 359 of w
        movq    424(%rsp), %rax
        movq    432(%rsp), %rdx
        shrdq   $28, %rdx, %rax
        movl    %eax, %ecx
        andl    $1, %ecx
        movq    %rax, %rdx
        shrq    $15, %rdx
        andl    $1, %edx
        shll    $1, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $30, %rdx
        andl    $1, %edx
        shll    $2, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $45, %rdx
        andl    $1, %edx
        shll    $3, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $60, %rdx
        andl    $1, %edx
        shll    $4, %edx
        orl     %edx, %ecx
        movq    432(%rsp), %rax
        movq    440(%rsp), %rdx
        shrdq   $39, %rdx, %rax
        movq    %rax, %rdx
        andl    $1, %edx
        shll    $5, %edx
        orl     %edx, %ecx
        movl    %ecx, %r9d
        shrl    $5, %r9d
        xorl    $1, %r9d
        movl    %r9d, %eax
        negl    %eax
        xorl    %eax, %ecx
        andl    $31, %ecx
        leal    1(%rcx), %r8d
        leaq    5376(tab), %rcx
        leaq    TABENT(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_alt_select)

// Add the entry of block 3, selecting block 2's entry

// Digit of block 2: teeth at bits 194, 209, ..., 269 of w
        movq    416(%rsp), %rax
        movq    424(%rsp), %rdx
        shrdq   $2, %rdx, %rax
        movl    %eax, %ecx
        andl    $1, %ecx
        movq    %rax, %rdx
        shrq    $15, %rdx
        andl    $1, %edx
        shll    $1, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $30, %rdx
        andl    $1, %edx
        shll    $2, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $45, %rdx
        andl    $1, %edx
        shll    $3, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $60, %rdx
        andl    $1, %edx
        shll    $4, %edx
        orl     %edx, %ecx
        movq    424(%rsp), %rax
        movq    432(%rsp), %rdx
        shrdq   $13, %rdx, %rax
        movq    %rax, %rdx
        andl    $1, %edx
        shll    $5, %edx
        orl     %edx, %ecx
        movl    %ecx, %r9d
        shrl    $5, %r9d
        xorl    $1, %r9d
        movl    %r9d, %eax
        negl    %eax
        xorl    %eax, %ecx
        andl    $31, %ecx
        leal    1(%rcx), %r8d
        leaq    10752(tab), %rcx
        CFI_CALL(Ledwards448_scalarmulbase_alt_edwards448_pepadd)

// Add the entry of block 2, selecting block 1's entry

// Digit of block 1: teeth at bits 104, 119, ..., 179 of w
        movq    400(%rsp), %rax
        movq    408(%rsp), %rdx
        shrdq   $40, %rdx, %rax
        movl    %eax, %ecx
        andl    $1, %ecx
        movq    %rax, %rdx
        shrq    $15, %rdx
        andl    $1, %edx
        shll    $1, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $30, %rdx
        andl    $1, %edx
        shll    $2, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $45, %rdx
        andl    $1, %edx
        shll    $3, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $60, %rdx
        andl    $1, %edx
        shll    $4, %edx
        orl     %edx, %ecx
        movq    408(%rsp), %rax
        movq    416(%rsp), %rdx
        shrdq   $51, %rdx, %rax
        movq    %rax, %rdx
        andl    $1, %edx
        shll    $5, %edx
        orl     %edx, %ecx
        movl    %ecx, %r9d
        shrl    $5, %r9d
        xorl    $1, %r9d
        movl    %r9d, %eax
        negl    %eax
        xorl    %eax, %ecx
        andl    $31, %ecx
        leal    1(%rcx), %r8d
        leaq    16128(tab), %rcx
        CFI_CALL(Ledwards448_scalarmulbase_alt_edwards448_pepadd)

// Add the entry of block 1, selecting block 0's entry

// Digit of block 0: teeth at bits 14, 29, ..., 89 of w
        movq    392(%rsp), %rax
        movq    400(%rsp), %rdx
        shrdq   $14, %rdx, %rax
        movl    %eax, %ecx
        andl    $1, %ecx
        movq    %rax, %rdx
        shrq    $15, %rdx
        andl    $1, %edx
        shll    $1, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $30, %rdx
        andl    $1, %edx
        shll    $2, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $45, %rdx
        andl    $1, %edx
        shll    $3, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $60, %rdx
        andl    $1, %edx
        shll    $4, %edx
        orl     %edx, %ecx
        movq    400(%rsp), %rax
        movq    408(%rsp), %rdx
        shrdq   $25, %rdx, %rax
        movq    %rax, %rdx
        andl    $1, %edx
        shll    $5, %edx
        orl     %edx, %ecx
        movl    %ecx, %r9d
        shrl    $5, %r9d
        xorl    $1, %r9d
        movl    %r9d, %eax
        negl    %eax
        xorl    %eax, %ecx
        andl    $31, %ecx
        leal    1(%rcx), %r8d
        leaq    21504(tab), %rcx
        CFI_CALL(Ledwards448_scalarmulbase_alt_edwards448_pepadd)

// Shift w left one bit for the next round

        movq    392(%rsp), %rax
        addq    %rax, %rax
        movq    %rax, 392(%rsp)
        movq    400(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, 400(%rsp)
        movq    408(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, 408(%rsp)
        movq    416(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, 416(%rsp)
        movq    424(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, 424(%rsp)
        movq    432(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, 432(%rsp)
        movq    440(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, 440(%rsp)
        movq    448(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, 448(%rsp)

// Add the entry of block 0, selecting block 4's entry for the next round

// Digit of block 4: teeth at bits 374, 389, ..., 449 of w
        movq    432(%rsp), %rax
        movq    440(%rsp), %rdx
        shrdq   $54, %rdx, %rax
        movl    %eax, %ecx
        andl    $1, %ecx
        movq    %rax, %rdx
        shrq    $15, %rdx
        andl    $1, %edx
        shll    $1, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $30, %rdx
        andl    $1, %edx
        shll    $2, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $45, %rdx
        andl    $1, %edx
        shll    $3, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $60, %rdx
        andl    $1, %edx
        shll    $4, %edx
        orl     %edx, %ecx
        movq    448(%rsp), %rax
        movq    456(%rsp), %rdx
        shrdq   $1, %rdx, %rax
        movq    %rax, %rdx
        andl    $1, %edx
        shll    $5, %edx
        orl     %edx, %ecx
        movl    %ecx, %r9d
        shrl    $5, %r9d
        xorl    $1, %r9d
        movl    %r9d, %eax
        negl    %eax
        xorl    %eax, %ecx
        andl    $31, %ecx
        leal    1(%rcx), %r8d
        movq    tab, %rcx
        CFI_CALL(Ledwards448_scalarmulbase_alt_edwards448_pepadd)

// Main loop: rounds i = 13, 12, ..., 0 (iter = i + 1)

        movq    $14, iter

Ledwards448_scalarmulbase_alt_loop:

// Double the accumulator

        CFI_CALL(Ledwards448_scalarmulbase_alt_edwards448_epdouble)

// Add the entry of block 4, selecting block 3's entry

// Digit of block 3: teeth at bits 284, 299, ..., 359 of w
        movq    424(%rsp), %rax
        movq    432(%rsp), %rdx
        shrdq   $28, %rdx, %rax
        movl    %eax, %ecx
        andl    $1, %ecx
        movq    %rax, %rdx
        shrq    $15, %rdx
        andl    $1, %edx
        shll    $1, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $30, %rdx
        andl    $1, %edx
        shll    $2, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $45, %rdx
        andl    $1, %edx
        shll    $3, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $60, %rdx
        andl    $1, %edx
        shll    $4, %edx
        orl     %edx, %ecx
        movq    432(%rsp), %rax
        movq    440(%rsp), %rdx
        shrdq   $39, %rdx, %rax
        movq    %rax, %rdx
        andl    $1, %edx
        shll    $5, %edx
        orl     %edx, %ecx
        movl    %ecx, %r9d
        shrl    $5, %r9d
        xorl    $1, %r9d
        movl    %r9d, %eax
        negl    %eax
        xorl    %eax, %ecx
        andl    $31, %ecx
        leal    1(%rcx), %r8d
        leaq    5376(tab), %rcx
        CFI_CALL(Ledwards448_scalarmulbase_alt_edwards448_pepadd)

// Add the entry of block 3, selecting block 2's entry

// Digit of block 2: teeth at bits 194, 209, ..., 269 of w
        movq    416(%rsp), %rax
        movq    424(%rsp), %rdx
        shrdq   $2, %rdx, %rax
        movl    %eax, %ecx
        andl    $1, %ecx
        movq    %rax, %rdx
        shrq    $15, %rdx
        andl    $1, %edx
        shll    $1, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $30, %rdx
        andl    $1, %edx
        shll    $2, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $45, %rdx
        andl    $1, %edx
        shll    $3, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $60, %rdx
        andl    $1, %edx
        shll    $4, %edx
        orl     %edx, %ecx
        movq    424(%rsp), %rax
        movq    432(%rsp), %rdx
        shrdq   $13, %rdx, %rax
        movq    %rax, %rdx
        andl    $1, %edx
        shll    $5, %edx
        orl     %edx, %ecx
        movl    %ecx, %r9d
        shrl    $5, %r9d
        xorl    $1, %r9d
        movl    %r9d, %eax
        negl    %eax
        xorl    %eax, %ecx
        andl    $31, %ecx
        leal    1(%rcx), %r8d
        leaq    10752(tab), %rcx
        CFI_CALL(Ledwards448_scalarmulbase_alt_edwards448_pepadd)

// Add the entry of block 2, selecting block 1's entry

// Digit of block 1: teeth at bits 104, 119, ..., 179 of w
        movq    400(%rsp), %rax
        movq    408(%rsp), %rdx
        shrdq   $40, %rdx, %rax
        movl    %eax, %ecx
        andl    $1, %ecx
        movq    %rax, %rdx
        shrq    $15, %rdx
        andl    $1, %edx
        shll    $1, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $30, %rdx
        andl    $1, %edx
        shll    $2, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $45, %rdx
        andl    $1, %edx
        shll    $3, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $60, %rdx
        andl    $1, %edx
        shll    $4, %edx
        orl     %edx, %ecx
        movq    408(%rsp), %rax
        movq    416(%rsp), %rdx
        shrdq   $51, %rdx, %rax
        movq    %rax, %rdx
        andl    $1, %edx
        shll    $5, %edx
        orl     %edx, %ecx
        movl    %ecx, %r9d
        shrl    $5, %r9d
        xorl    $1, %r9d
        movl    %r9d, %eax
        negl    %eax
        xorl    %eax, %ecx
        andl    $31, %ecx
        leal    1(%rcx), %r8d
        leaq    16128(tab), %rcx
        CFI_CALL(Ledwards448_scalarmulbase_alt_edwards448_pepadd)

// Add the entry of block 1, selecting block 0's entry

// Digit of block 0: teeth at bits 14, 29, ..., 89 of w
        movq    392(%rsp), %rax
        movq    400(%rsp), %rdx
        shrdq   $14, %rdx, %rax
        movl    %eax, %ecx
        andl    $1, %ecx
        movq    %rax, %rdx
        shrq    $15, %rdx
        andl    $1, %edx
        shll    $1, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $30, %rdx
        andl    $1, %edx
        shll    $2, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $45, %rdx
        andl    $1, %edx
        shll    $3, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $60, %rdx
        andl    $1, %edx
        shll    $4, %edx
        orl     %edx, %ecx
        movq    400(%rsp), %rax
        movq    408(%rsp), %rdx
        shrdq   $25, %rdx, %rax
        movq    %rax, %rdx
        andl    $1, %edx
        shll    $5, %edx
        orl     %edx, %ecx
        movl    %ecx, %r9d
        shrl    $5, %r9d
        xorl    $1, %r9d
        movl    %r9d, %eax
        negl    %eax
        xorl    %eax, %ecx
        andl    $31, %ecx
        leal    1(%rcx), %r8d
        leaq    21504(tab), %rcx
        CFI_CALL(Ledwards448_scalarmulbase_alt_edwards448_pepadd)

// Shift w left one bit for the next round

        movq    392(%rsp), %rax
        addq    %rax, %rax
        movq    %rax, 392(%rsp)
        movq    400(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, 400(%rsp)
        movq    408(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, 408(%rsp)
        movq    416(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, 416(%rsp)
        movq    424(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, 424(%rsp)
        movq    432(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, 432(%rsp)
        movq    440(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, 440(%rsp)
        movq    448(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, 448(%rsp)

// Add the entry of block 0, selecting block 4's entry for the next round
// (not used after the last round)

// Digit of block 4: teeth at bits 374, 389, ..., 449 of w
        movq    432(%rsp), %rax
        movq    440(%rsp), %rdx
        shrdq   $54, %rdx, %rax
        movl    %eax, %ecx
        andl    $1, %ecx
        movq    %rax, %rdx
        shrq    $15, %rdx
        andl    $1, %edx
        shll    $1, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $30, %rdx
        andl    $1, %edx
        shll    $2, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $45, %rdx
        andl    $1, %edx
        shll    $3, %edx
        orl     %edx, %ecx
        movq    %rax, %rdx
        shrq    $60, %rdx
        andl    $1, %edx
        shll    $4, %edx
        orl     %edx, %ecx
        movq    448(%rsp), %rax
        movq    456(%rsp), %rdx
        shrdq   $1, %rdx, %rax
        movq    %rax, %rdx
        andl    $1, %edx
        shll    $5, %edx
        orl     %edx, %ecx
        movl    %ecx, %r9d
        shrl    $5, %r9d
        xorl    $1, %r9d
        movl    %r9d, %eax
        negl    %eax
        xorl    %eax, %ecx
        andl    $31, %ecx
        leal    1(%rcx), %r8d
        movq    tab, %rcx
        CFI_CALL(Ledwards448_scalarmulbase_alt_edwards448_pepadd)

        subq    $1, iter
        jnz     Ledwards448_scalarmulbase_alt_loop

// Now the accumulator is k * B. Convert it to affine form,
// x = X / Z and y = Y / Z, writing to the output

        leaq    TMP(%rsp), %rdi
        leaq    ACC+112(%rsp), %rsi
        CFI_CALL(Ledwards448_scalarmulbase_alt_bignum_inv_p448)
        movq    RES(%rsp), %rdi
        leaq    ACC(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_alt_bignum_mul_p448_alt)
        movq    RES(%rsp), %rdi
        addq    $56, %rdi
        leaq    ACC+56(%rsp), %rsi
        leaq    TMP(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_alt_bignum_mul_p448_alt)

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
S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmulbase_alt_standard)
#else
S2N_BN_SIZE_DIRECTIVE(edwards448_scalarmulbase_alt)
#endif

// ****************************************************************************
// Local doubling (X3,Y3,Z3,T3) = 2 * (X1,Y1,Z1) of the accumulator acc of
// the caller's frame (T1 unused), by edwards_prexprojdouble with a = 1:
//
//   A = X1^2, B = Y1^2, G = A + B, H = B - A, E = (X1+Y1)^2 - G,
//   F = 2 * Z1^2 - G, X3 = E * F, Y3 = G * H, Z3 = G * F, T3 = E * H.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmulbase_alt_edwards448_epdouble)

Ledwards448_scalarmulbase_alt_edwards448_epdouble:
        CFI_START
        CFI_DEC_RSP(280)
// sqr_p448(0,288)
        leaq    0(%rsp), %rdi
        leaq    288(%rsp), %rsi
        CFI_CALL(Ledwards448_scalarmulbase_alt_bignum_sqr_p448_alt)
// sqr_p448(56,344)
        leaq    56(%rsp), %rdi
        leaq    344(%rsp), %rsi
        CFI_CALL(Ledwards448_scalarmulbase_alt_bignum_sqr_p448_alt)
// sqr_p448(112,400)
        leaq    112(%rsp), %rdi
        leaq    400(%rsp), %rsi
        CFI_CALL(Ledwards448_scalarmulbase_alt_bignum_sqr_p448_alt)
// add_p448(168,288,344)
        leaq    168(%rsp), %rdi
        leaq    288(%rsp), %rsi
        leaq    344(%rsp), %rdx
        movq    $0x100000000, %rcx
        movq    0x18(%rsi), %r8
        addq    %rcx, %r8
        movq    0x20(%rsi), %r9
        adcq    $0, %r9
        movq    0x28(%rsi), %r10
        adcq    $0, %r10
        movq    0x30(%rsi), %r11
        adcq    $0, %r11
        movq    (%rsi), %rax
        movq    0x8(%rsi), %rcx
        movq    0x10(%rsi), %rsi
        stc
        adcq    (%rdx), %rax
        adcq    0x8(%rdx), %rcx
        adcq    0x10(%rdx), %rsi
        adcq    0x18(%rdx), %r8
        adcq    0x20(%rdx), %r9
        adcq    0x28(%rdx), %r10
        adcq    0x30(%rdx), %r11
        cmc
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %rsi
        sbbq    %rdx, %r8
        sbbq    $0, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %rsi, 0x10(%rdi)
        movq    %r8, 0x18(%rdi)
        movq    %r9, 0x20(%rdi)
        movq    %r10, 0x28(%rdi)
        movq    %r11, 0x30(%rdi)
// sqr_p448(168,168)
        leaq    168(%rsp), %rdi
        leaq    168(%rsp), %rsi
        CFI_CALL(Ledwards448_scalarmulbase_alt_bignum_sqr_p448_alt)
// add_p448(224,0,56)
        leaq    224(%rsp), %rdi
        leaq    0(%rsp), %rsi
        leaq    56(%rsp), %rdx
        movq    $0x100000000, %rcx
        movq    0x18(%rsi), %r8
        addq    %rcx, %r8
        movq    0x20(%rsi), %r9
        adcq    $0, %r9
        movq    0x28(%rsi), %r10
        adcq    $0, %r10
        movq    0x30(%rsi), %r11
        adcq    $0, %r11
        movq    (%rsi), %rax
        movq    0x8(%rsi), %rcx
        movq    0x10(%rsi), %rsi
        stc
        adcq    (%rdx), %rax
        adcq    0x8(%rdx), %rcx
        adcq    0x10(%rdx), %rsi
        adcq    0x18(%rdx), %r8
        adcq    0x20(%rdx), %r9
        adcq    0x28(%rdx), %r10
        adcq    0x30(%rdx), %r11
        cmc
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %rsi
        sbbq    %rdx, %r8
        sbbq    $0, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %rsi, 0x10(%rdi)
        movq    %r8, 0x18(%rdi)
        movq    %r9, 0x20(%rdi)
        movq    %r10, 0x28(%rdi)
        movq    %r11, 0x30(%rdi)
// sub_p448(0,56,0)
        leaq    0(%rsp), %rdi
        leaq    56(%rsp), %rsi
        leaq    0(%rsp), %rdx
        movq    (%rsi), %rax
        subq    (%rdx), %rax
        movq    0x8(%rsi), %rcx
        sbbq    0x8(%rdx), %rcx
        movq    0x10(%rsi), %r8
        sbbq    0x10(%rdx), %r8
        movq    0x18(%rsi), %r9
        sbbq    0x18(%rdx), %r9
        movq    0x20(%rsi), %r10
        sbbq    0x20(%rdx), %r10
        movq    0x28(%rsi), %r11
        sbbq    0x28(%rdx), %r11
        movq    0x30(%rsi), %rsi
        sbbq    0x30(%rdx), %rsi
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %r8
        sbbq    %rdx, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        sbbq    $0, %rsi
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %r8, 0x10(%rdi)
        movq    %r9, 0x18(%rdi)
        movq    %r10, 0x20(%rdi)
        movq    %r11, 0x28(%rdi)
        movq    %rsi, 0x30(%rdi)
// sub_p448(168,168,224)
        leaq    168(%rsp), %rdi
        leaq    168(%rsp), %rsi
        leaq    224(%rsp), %rdx
        movq    (%rsi), %rax
        subq    (%rdx), %rax
        movq    0x8(%rsi), %rcx
        sbbq    0x8(%rdx), %rcx
        movq    0x10(%rsi), %r8
        sbbq    0x10(%rdx), %r8
        movq    0x18(%rsi), %r9
        sbbq    0x18(%rdx), %r9
        movq    0x20(%rsi), %r10
        sbbq    0x20(%rdx), %r10
        movq    0x28(%rsi), %r11
        sbbq    0x28(%rdx), %r11
        movq    0x30(%rsi), %rsi
        sbbq    0x30(%rdx), %rsi
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %r8
        sbbq    %rdx, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        sbbq    $0, %rsi
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %r8, 0x10(%rdi)
        movq    %r9, 0x18(%rdi)
        movq    %r10, 0x20(%rdi)
        movq    %r11, 0x28(%rdi)
        movq    %rsi, 0x30(%rdi)
// add_p448(112,112,112)
        leaq    112(%rsp), %rdi
        leaq    112(%rsp), %rsi
        leaq    112(%rsp), %rdx
        movq    $0x100000000, %rcx
        movq    0x18(%rsi), %r8
        addq    %rcx, %r8
        movq    0x20(%rsi), %r9
        adcq    $0, %r9
        movq    0x28(%rsi), %r10
        adcq    $0, %r10
        movq    0x30(%rsi), %r11
        adcq    $0, %r11
        movq    (%rsi), %rax
        movq    0x8(%rsi), %rcx
        movq    0x10(%rsi), %rsi
        stc
        adcq    (%rdx), %rax
        adcq    0x8(%rdx), %rcx
        adcq    0x10(%rdx), %rsi
        adcq    0x18(%rdx), %r8
        adcq    0x20(%rdx), %r9
        adcq    0x28(%rdx), %r10
        adcq    0x30(%rdx), %r11
        cmc
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %rsi
        sbbq    %rdx, %r8
        sbbq    $0, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %rsi, 0x10(%rdi)
        movq    %r8, 0x18(%rdi)
        movq    %r9, 0x20(%rdi)
        movq    %r10, 0x28(%rdi)
        movq    %r11, 0x30(%rdi)
// sub_p448(56,112,224)
        leaq    56(%rsp), %rdi
        leaq    112(%rsp), %rsi
        leaq    224(%rsp), %rdx
        movq    (%rsi), %rax
        subq    (%rdx), %rax
        movq    0x8(%rsi), %rcx
        sbbq    0x8(%rdx), %rcx
        movq    0x10(%rsi), %r8
        sbbq    0x10(%rdx), %r8
        movq    0x18(%rsi), %r9
        sbbq    0x18(%rdx), %r9
        movq    0x20(%rsi), %r10
        sbbq    0x20(%rdx), %r10
        movq    0x28(%rsi), %r11
        sbbq    0x28(%rdx), %r11
        movq    0x30(%rsi), %rsi
        sbbq    0x30(%rdx), %rsi
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %r8
        sbbq    %rdx, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        sbbq    $0, %rsi
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %r8, 0x10(%rdi)
        movq    %r9, 0x18(%rdi)
        movq    %r10, 0x20(%rdi)
        movq    %r11, 0x28(%rdi)
        movq    %rsi, 0x30(%rdi)
// mul_p448(288,168,56)
        leaq    288(%rsp), %rdi
        leaq    168(%rsp), %rsi
        leaq    56(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_alt_bignum_mul_p448_alt)
// mul_p448(344,224,0)
        leaq    344(%rsp), %rdi
        leaq    224(%rsp), %rsi
        leaq    0(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_alt_bignum_mul_p448_alt)
// mul_p448(400,224,56)
        leaq    400(%rsp), %rdi
        leaq    224(%rsp), %rsi
        leaq    56(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_alt_bignum_mul_p448_alt)
// mul_p448(456,168,0)
        leaq    456(%rsp), %rdi
        leaq    168(%rsp), %rsi
        leaq    0(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_alt_bignum_mul_p448_alt)
        CFI_INC_RSP(280)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmulbase_alt_edwards448_epdouble)

// ****************************************************************************
// Local mixed addition (X3,Y3,Z3,T3) = (X1,Y1,Z1,T1) + (x2,y2,k2), with
// the accumulator acc and the entry tabent of the caller's frame, by
// the complete formulas edwards_exprojadd with a = 1 for the affine
// point (x2,y2,1,x2*y2) and k2 = d_448 * x2 * y2:
//
//   A = X1 * x2, B = Y1 * y2, C = T1 * k2, E = (X1+Y1)*(x2+y2) - (A+B),
//   F = Z1 - C, G = Z1 + C, H = B - A,
//   X3 = E * F, Y3 = G * H, Z3 = F * G, T3 = E * H.
//
// A group of four entries of the scan of the window %rcx (32 entries)
// follows each multiplication. Arguments: %rcx = window, %r8 = bf (entry
// bf - 1 is selected), %r9 = negation flag; the selected entry, negated
// (x,k := -x,-k) if %r9 is nonzero, is stored over tabent at the end.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmulbase_alt_edwards448_pepadd)

Ledwards448_scalarmulbase_alt_edwards448_pepadd:
        CFI_START
        CFI_DEC_RSP(304)
        movq    %rcx, 280(%rsp)
        movq    %r8, 288(%rsp)
        movq    %r9, 296(%rsp)
        movd    %r8d, %xmm15
        pshufd  $0, %xmm15, %xmm15
        movl    $1, %eax
        movd    %eax, %xmm13
        pshufd  $0, %xmm13, %xmm13
        pxor    %xmm14, %xmm14
        pxor    %xmm0, %xmm0
        pxor    %xmm1, %xmm1
        pxor    %xmm2, %xmm2
        pxor    %xmm3, %xmm3
        pxor    %xmm4, %xmm4
        pxor    %xmm5, %xmm5
        pxor    %xmm6, %xmm6
        pxor    %xmm7, %xmm7
        pxor    %xmm8, %xmm8
        pxor    %xmm9, %xmm9
        pxor    %xmm10, %xmm10
// mul_p448(0,312,536)
        leaq    0(%rsp), %rdi
        leaq    312(%rsp), %rsi
        leaq    536(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_alt_bignum_mul_p448_alt)
// Table scan, entries 0..3
        movq    280(%rsp), %rax
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  0(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  16(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  32(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  48(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  64(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  80(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  96(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  112(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  128(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  144(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5120(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  160(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  176(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  192(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  208(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  224(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  240(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  256(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  272(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  288(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  304(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5128(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  320(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  336(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  352(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  368(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  384(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  400(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  416(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  432(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  448(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  464(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5136(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  480(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  496(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  512(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  528(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  544(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  560(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  576(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  592(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  608(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  624(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5144(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
// mul_p448(56,368,592)
        leaq    56(%rsp), %rdi
        leaq    368(%rsp), %rsi
        leaq    592(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_alt_bignum_mul_p448_alt)
// Table scan, entries 4..7
        movq    280(%rsp), %rax
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  640(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  656(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  672(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  688(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  704(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  720(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  736(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  752(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  768(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  784(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5152(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  800(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  816(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  832(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  848(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  864(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  880(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  896(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  912(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  928(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  944(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5160(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  960(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  976(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  992(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  1008(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  1024(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  1040(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  1056(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  1072(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  1088(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  1104(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5168(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  1120(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  1136(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  1152(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  1168(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  1184(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  1200(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  1216(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  1232(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  1248(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  1264(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5176(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
// mul_p448(112,480,648)
        leaq    112(%rsp), %rdi
        leaq    480(%rsp), %rsi
        leaq    648(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_alt_bignum_mul_p448_alt)
// Table scan, entries 8..11
        movq    280(%rsp), %rax
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  1280(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  1296(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  1312(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  1328(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  1344(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  1360(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  1376(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  1392(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  1408(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  1424(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5184(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  1440(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  1456(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  1472(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  1488(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  1504(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  1520(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  1536(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  1552(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  1568(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  1584(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5192(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  1600(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  1616(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  1632(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  1648(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  1664(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  1680(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  1696(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  1712(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  1728(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  1744(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5200(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  1760(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  1776(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  1792(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  1808(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  1824(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  1840(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  1856(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  1872(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  1888(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  1904(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5208(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
// add_p448(168,312,368)
        leaq    168(%rsp), %rdi
        leaq    312(%rsp), %rsi
        leaq    368(%rsp), %rdx
        movq    $0x100000000, %rcx
        movq    0x18(%rsi), %r8
        addq    %rcx, %r8
        movq    0x20(%rsi), %r9
        adcq    $0, %r9
        movq    0x28(%rsi), %r10
        adcq    $0, %r10
        movq    0x30(%rsi), %r11
        adcq    $0, %r11
        movq    (%rsi), %rax
        movq    0x8(%rsi), %rcx
        movq    0x10(%rsi), %rsi
        stc
        adcq    (%rdx), %rax
        adcq    0x8(%rdx), %rcx
        adcq    0x10(%rdx), %rsi
        adcq    0x18(%rdx), %r8
        adcq    0x20(%rdx), %r9
        adcq    0x28(%rdx), %r10
        adcq    0x30(%rdx), %r11
        cmc
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %rsi
        sbbq    %rdx, %r8
        sbbq    $0, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %rsi, 0x10(%rdi)
        movq    %r8, 0x18(%rdi)
        movq    %r9, 0x20(%rdi)
        movq    %r10, 0x28(%rdi)
        movq    %r11, 0x30(%rdi)
// add_p448(224,536,592)
        leaq    224(%rsp), %rdi
        leaq    536(%rsp), %rsi
        leaq    592(%rsp), %rdx
        movq    $0x100000000, %rcx
        movq    0x18(%rsi), %r8
        addq    %rcx, %r8
        movq    0x20(%rsi), %r9
        adcq    $0, %r9
        movq    0x28(%rsi), %r10
        adcq    $0, %r10
        movq    0x30(%rsi), %r11
        adcq    $0, %r11
        movq    (%rsi), %rax
        movq    0x8(%rsi), %rcx
        movq    0x10(%rsi), %rsi
        stc
        adcq    (%rdx), %rax
        adcq    0x8(%rdx), %rcx
        adcq    0x10(%rdx), %rsi
        adcq    0x18(%rdx), %r8
        adcq    0x20(%rdx), %r9
        adcq    0x28(%rdx), %r10
        adcq    0x30(%rdx), %r11
        cmc
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %rsi
        sbbq    %rdx, %r8
        sbbq    $0, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %rsi, 0x10(%rdi)
        movq    %r8, 0x18(%rdi)
        movq    %r9, 0x20(%rdi)
        movq    %r10, 0x28(%rdi)
        movq    %r11, 0x30(%rdi)
// mul_p448(168,168,224)
        leaq    168(%rsp), %rdi
        leaq    168(%rsp), %rsi
        leaq    224(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_alt_bignum_mul_p448_alt)
// Table scan, entries 12..15
        movq    280(%rsp), %rax
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  1920(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  1936(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  1952(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  1968(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  1984(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  2000(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  2016(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  2032(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  2048(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  2064(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5216(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  2080(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  2096(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  2112(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  2128(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  2144(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  2160(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  2176(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  2192(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  2208(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  2224(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5224(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  2240(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  2256(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  2272(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  2288(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  2304(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  2320(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  2336(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  2352(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  2368(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  2384(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5232(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  2400(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  2416(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  2432(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  2448(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  2464(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  2480(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  2496(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  2512(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  2528(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  2544(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5240(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
// sub_p448(224,56,0)
        leaq    224(%rsp), %rdi
        leaq    56(%rsp), %rsi
        leaq    0(%rsp), %rdx
        movq    (%rsi), %rax
        subq    (%rdx), %rax
        movq    0x8(%rsi), %rcx
        sbbq    0x8(%rdx), %rcx
        movq    0x10(%rsi), %r8
        sbbq    0x10(%rdx), %r8
        movq    0x18(%rsi), %r9
        sbbq    0x18(%rdx), %r9
        movq    0x20(%rsi), %r10
        sbbq    0x20(%rdx), %r10
        movq    0x28(%rsi), %r11
        sbbq    0x28(%rdx), %r11
        movq    0x30(%rsi), %rsi
        sbbq    0x30(%rdx), %rsi
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %r8
        sbbq    %rdx, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        sbbq    $0, %rsi
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %r8, 0x10(%rdi)
        movq    %r9, 0x18(%rdi)
        movq    %r10, 0x20(%rdi)
        movq    %r11, 0x28(%rdi)
        movq    %rsi, 0x30(%rdi)
// add_p448(0,0,56)
        leaq    0(%rsp), %rdi
        leaq    0(%rsp), %rsi
        leaq    56(%rsp), %rdx
        movq    $0x100000000, %rcx
        movq    0x18(%rsi), %r8
        addq    %rcx, %r8
        movq    0x20(%rsi), %r9
        adcq    $0, %r9
        movq    0x28(%rsi), %r10
        adcq    $0, %r10
        movq    0x30(%rsi), %r11
        adcq    $0, %r11
        movq    (%rsi), %rax
        movq    0x8(%rsi), %rcx
        movq    0x10(%rsi), %rsi
        stc
        adcq    (%rdx), %rax
        adcq    0x8(%rdx), %rcx
        adcq    0x10(%rdx), %rsi
        adcq    0x18(%rdx), %r8
        adcq    0x20(%rdx), %r9
        adcq    0x28(%rdx), %r10
        adcq    0x30(%rdx), %r11
        cmc
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %rsi
        sbbq    %rdx, %r8
        sbbq    $0, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %rsi, 0x10(%rdi)
        movq    %r8, 0x18(%rdi)
        movq    %r9, 0x20(%rdi)
        movq    %r10, 0x28(%rdi)
        movq    %r11, 0x30(%rdi)
// sub_p448(168,168,0)
        leaq    168(%rsp), %rdi
        leaq    168(%rsp), %rsi
        leaq    0(%rsp), %rdx
        movq    (%rsi), %rax
        subq    (%rdx), %rax
        movq    0x8(%rsi), %rcx
        sbbq    0x8(%rdx), %rcx
        movq    0x10(%rsi), %r8
        sbbq    0x10(%rdx), %r8
        movq    0x18(%rsi), %r9
        sbbq    0x18(%rdx), %r9
        movq    0x20(%rsi), %r10
        sbbq    0x20(%rdx), %r10
        movq    0x28(%rsi), %r11
        sbbq    0x28(%rdx), %r11
        movq    0x30(%rsi), %rsi
        sbbq    0x30(%rdx), %rsi
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %r8
        sbbq    %rdx, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        sbbq    $0, %rsi
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %r8, 0x10(%rdi)
        movq    %r9, 0x18(%rdi)
        movq    %r10, 0x20(%rdi)
        movq    %r11, 0x28(%rdi)
        movq    %rsi, 0x30(%rdi)
// sub_p448(0,424,112)
        leaq    0(%rsp), %rdi
        leaq    424(%rsp), %rsi
        leaq    112(%rsp), %rdx
        movq    (%rsi), %rax
        subq    (%rdx), %rax
        movq    0x8(%rsi), %rcx
        sbbq    0x8(%rdx), %rcx
        movq    0x10(%rsi), %r8
        sbbq    0x10(%rdx), %r8
        movq    0x18(%rsi), %r9
        sbbq    0x18(%rdx), %r9
        movq    0x20(%rsi), %r10
        sbbq    0x20(%rdx), %r10
        movq    0x28(%rsi), %r11
        sbbq    0x28(%rdx), %r11
        movq    0x30(%rsi), %rsi
        sbbq    0x30(%rdx), %rsi
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %r8
        sbbq    %rdx, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        sbbq    $0, %rsi
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %r8, 0x10(%rdi)
        movq    %r9, 0x18(%rdi)
        movq    %r10, 0x20(%rdi)
        movq    %r11, 0x28(%rdi)
        movq    %rsi, 0x30(%rdi)
// add_p448(56,424,112)
        leaq    56(%rsp), %rdi
        leaq    424(%rsp), %rsi
        leaq    112(%rsp), %rdx
        movq    $0x100000000, %rcx
        movq    0x18(%rsi), %r8
        addq    %rcx, %r8
        movq    0x20(%rsi), %r9
        adcq    $0, %r9
        movq    0x28(%rsi), %r10
        adcq    $0, %r10
        movq    0x30(%rsi), %r11
        adcq    $0, %r11
        movq    (%rsi), %rax
        movq    0x8(%rsi), %rcx
        movq    0x10(%rsi), %rsi
        stc
        adcq    (%rdx), %rax
        adcq    0x8(%rdx), %rcx
        adcq    0x10(%rdx), %rsi
        adcq    0x18(%rdx), %r8
        adcq    0x20(%rdx), %r9
        adcq    0x28(%rdx), %r10
        adcq    0x30(%rdx), %r11
        cmc
        sbbq    %rdx, %rdx
        shlq    $32, %rdx
        negq    %rdx
        sbbq    $0, %rax
        sbbq    $0, %rcx
        sbbq    $0, %rsi
        sbbq    %rdx, %r8
        sbbq    $0, %r9
        sbbq    $0, %r10
        sbbq    $0, %r11
        movq    %rax, (%rdi)
        movq    %rcx, 0x8(%rdi)
        movq    %rsi, 0x10(%rdi)
        movq    %r8, 0x18(%rdi)
        movq    %r9, 0x20(%rdi)
        movq    %r10, 0x28(%rdi)
        movq    %r11, 0x30(%rdi)
// mul_p448(312,168,0)
        leaq    312(%rsp), %rdi
        leaq    168(%rsp), %rsi
        leaq    0(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_alt_bignum_mul_p448_alt)
// Table scan, entries 16..19
        movq    280(%rsp), %rax
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  2560(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  2576(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  2592(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  2608(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  2624(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  2640(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  2656(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  2672(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  2688(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  2704(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5248(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  2720(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  2736(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  2752(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  2768(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  2784(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  2800(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  2816(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  2832(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  2848(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  2864(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5256(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  2880(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  2896(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  2912(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  2928(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  2944(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  2960(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  2976(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  2992(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  3008(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  3024(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5264(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  3040(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  3056(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  3072(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  3088(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  3104(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  3120(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  3136(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  3152(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  3168(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  3184(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5272(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
// mul_p448(368,56,224)
        leaq    368(%rsp), %rdi
        leaq    56(%rsp), %rsi
        leaq    224(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_alt_bignum_mul_p448_alt)
// Table scan, entries 20..23
        movq    280(%rsp), %rax
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  3200(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  3216(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  3232(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  3248(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  3264(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  3280(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  3296(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  3312(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  3328(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  3344(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5280(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  3360(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  3376(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  3392(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  3408(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  3424(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  3440(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  3456(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  3472(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  3488(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  3504(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5288(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  3520(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  3536(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  3552(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  3568(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  3584(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  3600(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  3616(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  3632(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  3648(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  3664(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5296(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  3680(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  3696(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  3712(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  3728(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  3744(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  3760(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  3776(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  3792(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  3808(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  3824(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5304(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
// mul_p448(424,0,56)
        leaq    424(%rsp), %rdi
        leaq    0(%rsp), %rsi
        leaq    56(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_alt_bignum_mul_p448_alt)
// Table scan, entries 24..27
        movq    280(%rsp), %rax
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  3840(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  3856(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  3872(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  3888(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  3904(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  3920(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  3936(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  3952(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  3968(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  3984(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5312(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  4000(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  4016(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  4032(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  4048(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  4064(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  4080(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  4096(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  4112(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  4128(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  4144(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5320(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  4160(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  4176(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  4192(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  4208(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  4224(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  4240(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  4256(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  4272(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  4288(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  4304(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5328(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  4320(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  4336(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  4352(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  4368(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  4384(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  4400(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  4416(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  4432(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  4448(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  4464(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5336(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
// mul_p448(480,168,224)
        leaq    480(%rsp), %rdi
        leaq    168(%rsp), %rsi
        leaq    224(%rsp), %rdx
        CFI_CALL(Ledwards448_scalarmulbase_alt_bignum_mul_p448_alt)
// Table scan, entries 28..31
        movq    280(%rsp), %rax
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  4480(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  4496(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  4512(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  4528(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  4544(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  4560(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  4576(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  4592(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  4608(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  4624(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5344(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  4640(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  4656(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  4672(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  4688(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  4704(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  4720(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  4736(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  4752(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  4768(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  4784(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5352(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  4800(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  4816(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  4832(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  4848(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  4864(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  4880(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  4896(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  4912(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  4928(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  4944(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5360(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  4960(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  4976(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  4992(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  5008(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  5024(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  5040(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  5056(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  5072(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  5088(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  5104(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5368(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
// Store the selected entry, negating x and k if required
        leaq    536(%rsp), %rsi
        movdqu  %xmm0, 0(%rsi)
        movdqu  %xmm1, 16(%rsi)
        movdqu  %xmm2, 32(%rsi)
        movdqu  %xmm3, 48(%rsi)
        movdqu  %xmm4, 64(%rsi)
        movdqu  %xmm5, 80(%rsi)
        movdqu  %xmm6, 96(%rsi)
        movdqu  %xmm7, 112(%rsi)
        movdqu  %xmm8, 128(%rsi)
        movdqu  %xmm9, 144(%rsi)
        movq    %xmm10, 160(%rsi)
        movq    %rsi, %rdi
        movq    296(%rsp), %rsi
        movq    %rdi, %rdx
        movq    (%rdx), %rax
        movq    0x8(%rdx), %rcx
        orq     %rcx, %rax
        movq    0x10(%rdx), %r8
        orq     %r8, %rax
        movq    0x18(%rdx), %r9
        orq     %r9, %rax
        movq    0x20(%rdx), %r10
        orq     %r10, %rax
        movq    0x28(%rdx), %r11
        orq     %r11, %rax
        orq     0x30(%rdx), %rax
        testq   %rsi, %rsi
        cmovzq  %rsi, %rax
        negq    %rax
        sbbq    %rax, %rax
        movq    (%rdx), %rsi
        movq    0x30(%rdx), %rdx
        xorq    %rax, %rsi
        movq    %rsi, (%rdi)
        xorq    %rax, %rcx
        movq    %rcx, 0x8(%rdi)
        xorq    %rax, %r8
        movq    %r8, 0x10(%rdi)
        movq    %rax, %rsi
        shlq    $32, %rsi
        xorq    %rax, %r9
        xorq    %rax, %r10
        xorq    %rax, %r11
        xorq    %rax, %rdx
        addq    %rsi, %r9
        movq    %r9, 0x18(%rdi)
        adcq    %rax, %r10
        movq    %r10, 0x20(%rdi)
        adcq    %rax, %r11
        movq    %r11, 0x28(%rdi)
        adcq    %rax, %rdx
        movq    %rdx, 0x30(%rdi)
        leaq    112(%rdi), %rdi
        movq    296(%rsp), %rsi
        movq    %rdi, %rdx
        movq    (%rdx), %rax
        movq    0x8(%rdx), %rcx
        orq     %rcx, %rax
        movq    0x10(%rdx), %r8
        orq     %r8, %rax
        movq    0x18(%rdx), %r9
        orq     %r9, %rax
        movq    0x20(%rdx), %r10
        orq     %r10, %rax
        movq    0x28(%rdx), %r11
        orq     %r11, %rax
        orq     0x30(%rdx), %rax
        testq   %rsi, %rsi
        cmovzq  %rsi, %rax
        negq    %rax
        sbbq    %rax, %rax
        movq    (%rdx), %rsi
        movq    0x30(%rdx), %rdx
        xorq    %rax, %rsi
        movq    %rsi, (%rdi)
        xorq    %rax, %rcx
        movq    %rcx, 0x8(%rdi)
        xorq    %rax, %r8
        movq    %r8, 0x10(%rdi)
        movq    %rax, %rsi
        shlq    $32, %rsi
        xorq    %rax, %r9
        xorq    %rax, %r10
        xorq    %rax, %r11
        xorq    %rax, %rdx
        addq    %rsi, %r9
        movq    %r9, 0x18(%rdi)
        adcq    %rax, %r10
        movq    %r10, 0x20(%rdi)
        adcq    %rax, %r11
        movq    %r11, 0x28(%rdi)
        adcq    %rax, %rdx
        movq    %rdx, 0x30(%rdi)
        CFI_INC_RSP(304)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmulbase_alt_edwards448_pepadd)

// ****************************************************************************
// Local selection: the scan of the 32-entry window %rcx, selecting entry
// %r8 - 1, stored at %rdx, negated (x,k := -x,-k) if %r9 is nonzero, exactly
// as in the mixed addition above.
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmulbase_alt_select)

Ledwards448_scalarmulbase_alt_select:
        CFI_START
        CFI_DEC_RSP(8)
        movq    %r9, (%rsp)
        movq    %rdx, %rsi
        movd    %r8d, %xmm15
        pshufd  $0, %xmm15, %xmm15
        movl    $1, %eax
        movd    %eax, %xmm13
        pshufd  $0, %xmm13, %xmm13
        pxor    %xmm14, %xmm14
        pxor    %xmm0, %xmm0
        pxor    %xmm1, %xmm1
        pxor    %xmm2, %xmm2
        pxor    %xmm3, %xmm3
        pxor    %xmm4, %xmm4
        pxor    %xmm5, %xmm5
        pxor    %xmm6, %xmm6
        pxor    %xmm7, %xmm7
        pxor    %xmm8, %xmm8
        pxor    %xmm9, %xmm9
        pxor    %xmm10, %xmm10
        movq    %rcx, %rax
// Table scan, entries 0..3
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  0(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  16(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  32(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  48(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  64(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  80(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  96(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  112(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  128(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  144(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5120(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  160(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  176(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  192(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  208(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  224(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  240(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  256(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  272(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  288(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  304(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5128(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  320(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  336(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  352(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  368(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  384(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  400(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  416(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  432(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  448(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  464(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5136(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  480(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  496(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  512(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  528(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  544(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  560(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  576(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  592(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  608(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  624(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5144(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
// Table scan, entries 4..7
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  640(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  656(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  672(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  688(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  704(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  720(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  736(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  752(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  768(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  784(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5152(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  800(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  816(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  832(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  848(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  864(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  880(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  896(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  912(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  928(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  944(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5160(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  960(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  976(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  992(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  1008(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  1024(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  1040(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  1056(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  1072(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  1088(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  1104(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5168(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  1120(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  1136(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  1152(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  1168(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  1184(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  1200(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  1216(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  1232(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  1248(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  1264(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5176(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
// Table scan, entries 8..11
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  1280(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  1296(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  1312(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  1328(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  1344(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  1360(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  1376(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  1392(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  1408(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  1424(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5184(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  1440(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  1456(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  1472(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  1488(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  1504(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  1520(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  1536(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  1552(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  1568(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  1584(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5192(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  1600(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  1616(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  1632(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  1648(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  1664(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  1680(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  1696(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  1712(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  1728(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  1744(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5200(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  1760(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  1776(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  1792(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  1808(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  1824(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  1840(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  1856(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  1872(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  1888(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  1904(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5208(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
// Table scan, entries 12..15
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  1920(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  1936(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  1952(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  1968(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  1984(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  2000(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  2016(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  2032(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  2048(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  2064(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5216(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  2080(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  2096(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  2112(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  2128(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  2144(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  2160(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  2176(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  2192(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  2208(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  2224(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5224(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  2240(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  2256(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  2272(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  2288(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  2304(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  2320(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  2336(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  2352(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  2368(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  2384(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5232(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  2400(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  2416(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  2432(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  2448(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  2464(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  2480(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  2496(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  2512(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  2528(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  2544(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5240(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
// Table scan, entries 16..19
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  2560(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  2576(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  2592(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  2608(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  2624(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  2640(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  2656(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  2672(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  2688(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  2704(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5248(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  2720(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  2736(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  2752(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  2768(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  2784(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  2800(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  2816(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  2832(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  2848(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  2864(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5256(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  2880(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  2896(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  2912(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  2928(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  2944(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  2960(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  2976(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  2992(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  3008(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  3024(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5264(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  3040(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  3056(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  3072(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  3088(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  3104(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  3120(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  3136(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  3152(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  3168(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  3184(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5272(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
// Table scan, entries 20..23
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  3200(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  3216(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  3232(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  3248(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  3264(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  3280(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  3296(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  3312(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  3328(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  3344(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5280(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  3360(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  3376(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  3392(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  3408(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  3424(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  3440(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  3456(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  3472(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  3488(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  3504(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5288(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  3520(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  3536(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  3552(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  3568(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  3584(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  3600(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  3616(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  3632(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  3648(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  3664(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5296(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  3680(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  3696(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  3712(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  3728(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  3744(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  3760(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  3776(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  3792(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  3808(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  3824(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5304(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
// Table scan, entries 24..27
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  3840(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  3856(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  3872(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  3888(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  3904(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  3920(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  3936(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  3952(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  3968(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  3984(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5312(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  4000(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  4016(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  4032(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  4048(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  4064(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  4080(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  4096(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  4112(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  4128(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  4144(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5320(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  4160(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  4176(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  4192(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  4208(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  4224(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  4240(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  4256(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  4272(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  4288(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  4304(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5328(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  4320(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  4336(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  4352(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  4368(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  4384(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  4400(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  4416(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  4432(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  4448(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  4464(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5336(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
// Table scan, entries 28..31
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  4480(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  4496(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  4512(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  4528(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  4544(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  4560(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  4576(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  4592(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  4608(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  4624(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5344(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  4640(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  4656(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  4672(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  4688(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  4704(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  4720(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  4736(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  4752(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  4768(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  4784(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5352(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  4800(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  4816(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  4832(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  4848(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  4864(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  4880(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  4896(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  4912(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  4928(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  4944(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5360(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
        movdqa  %xmm15, %xmm11
        pcmpgtd %xmm14, %xmm11
        paddd   %xmm13, %xmm14
        movdqa  %xmm15, %xmm12
        pcmpgtd %xmm14, %xmm12
        pxor    %xmm12, %xmm11
        movdqu  4960(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm0
        movdqu  4976(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm1
        movdqu  4992(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm2
        movdqu  5008(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm3
        movdqu  5024(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm4
        movdqu  5040(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm5
        movdqu  5056(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm6
        movdqu  5072(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm7
        movdqu  5088(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm8
        movdqu  5104(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm9
        movq    5368(%rax), %xmm12
        pand    %xmm11, %xmm12
        pxor    %xmm12, %xmm10
// Store the selected entry, negating x and k if required
        movdqu  %xmm0, 0(%rsi)
        movdqu  %xmm1, 16(%rsi)
        movdqu  %xmm2, 32(%rsi)
        movdqu  %xmm3, 48(%rsi)
        movdqu  %xmm4, 64(%rsi)
        movdqu  %xmm5, 80(%rsi)
        movdqu  %xmm6, 96(%rsi)
        movdqu  %xmm7, 112(%rsi)
        movdqu  %xmm8, 128(%rsi)
        movdqu  %xmm9, 144(%rsi)
        movq    %xmm10, 160(%rsi)
        movq    %rsi, %rdi
        movq    (%rsp), %rsi
        movq    %rdi, %rdx
        movq    (%rdx), %rax
        movq    0x8(%rdx), %rcx
        orq     %rcx, %rax
        movq    0x10(%rdx), %r8
        orq     %r8, %rax
        movq    0x18(%rdx), %r9
        orq     %r9, %rax
        movq    0x20(%rdx), %r10
        orq     %r10, %rax
        movq    0x28(%rdx), %r11
        orq     %r11, %rax
        orq     0x30(%rdx), %rax
        testq   %rsi, %rsi
        cmovzq  %rsi, %rax
        negq    %rax
        sbbq    %rax, %rax
        movq    (%rdx), %rsi
        movq    0x30(%rdx), %rdx
        xorq    %rax, %rsi
        movq    %rsi, (%rdi)
        xorq    %rax, %rcx
        movq    %rcx, 0x8(%rdi)
        xorq    %rax, %r8
        movq    %r8, 0x10(%rdi)
        movq    %rax, %rsi
        shlq    $32, %rsi
        xorq    %rax, %r9
        xorq    %rax, %r10
        xorq    %rax, %r11
        xorq    %rax, %rdx
        addq    %rsi, %r9
        movq    %r9, 0x18(%rdi)
        adcq    %rax, %r10
        movq    %r10, 0x20(%rdi)
        adcq    %rax, %r11
        movq    %r11, 0x28(%rdi)
        adcq    %rax, %rdx
        movq    %rdx, 0x30(%rdi)
        leaq    112(%rdi), %rdi
        movq    (%rsp), %rsi
        movq    %rdi, %rdx
        movq    (%rdx), %rax
        movq    0x8(%rdx), %rcx
        orq     %rcx, %rax
        movq    0x10(%rdx), %r8
        orq     %r8, %rax
        movq    0x18(%rdx), %r9
        orq     %r9, %rax
        movq    0x20(%rdx), %r10
        orq     %r10, %rax
        movq    0x28(%rdx), %r11
        orq     %r11, %rax
        orq     0x30(%rdx), %rax
        testq   %rsi, %rsi
        cmovzq  %rsi, %rax
        negq    %rax
        sbbq    %rax, %rax
        movq    (%rdx), %rsi
        movq    0x30(%rdx), %rdx
        xorq    %rax, %rsi
        movq    %rsi, (%rdi)
        xorq    %rax, %rcx
        movq    %rcx, 0x8(%rdi)
        xorq    %rax, %r8
        movq    %r8, 0x10(%rdi)
        movq    %rax, %rsi
        shlq    $32, %rsi
        xorq    %rax, %r9
        xorq    %rax, %r10
        xorq    %rax, %r11
        xorq    %rax, %rdx
        addq    %rsi, %r9
        movq    %r9, 0x18(%rdi)
        adcq    %rax, %r10
        movq    %r10, 0x20(%rdi)
        adcq    %rax, %r11
        movq    %r11, 0x28(%rdi)
        adcq    %rax, %rdx
        movq    %rdx, 0x30(%rdi)
        CFI_INC_RSP(8)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmulbase_alt_select)

// ****************************************************************************
// Local copies of bignum_mul_p448_alt, bignum_sqr_p448_alt and bignum_inv_p448
// ****************************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmulbase_alt_bignum_mul_p448_alt)

Ledwards448_scalarmulbase_alt_bignum_mul_p448_alt:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(64)
        movq    %rdi, 0x38(%rsp)
        movq    %rdx, %rcx
        movq    (%rsi), %rax
        mulq     (%rcx)
        movq    %rax, (%rsp)
        movq    %rdx, %rbp
        xorl    %edi, %edi
        xorl    %r8d, %r8d
        movq    (%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %rbp
        adcq    %rdx, %rdi
        adcq    $0, %r8
        movq    0x8(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %rbp
        adcq    %rdx, %rdi
        adcq    $0, %r8
        movq    %rbp, 0x8(%rsp)
        xorl    %r9d, %r9d
        movq    (%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %rdi
        adcq    %rdx, %r8
        adcq    $0, %r9
        movq    0x8(%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %rdi
        adcq    %rdx, %r8
        adcq    $0, %r9
        movq    0x10(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %rdi
        adcq    %rdx, %r8
        adcq    $0, %r9
        movq    %rdi, 0x10(%rsp)
        xorl    %r10d, %r10d
        movq    (%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0, %r10
        movq    0x8(%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0, %r10
        movq    0x10(%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0, %r10
        movq    0x18(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0, %r10
        movq    %r8, 0x18(%rsp)
        xorl    %r11d, %r11d
        movq    (%rsi), %rax
        mulq     0x20(%rcx)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0, %r11
        movq    0x8(%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0, %r11
        movq    0x10(%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0, %r11
        movq    0x18(%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0, %r11
        movq    0x20(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0, %r11
        movq    %r9, 0x20(%rsp)
        xorl    %r12d, %r12d
        movq    (%rsi), %rax
        mulq     0x28(%rcx)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0, %r12
        movq    0x8(%rsi), %rax
        mulq     0x20(%rcx)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0, %r12
        movq    0x10(%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0, %r12
        movq    0x18(%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0, %r12
        movq    0x20(%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0, %r12
        movq    0x28(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0, %r12
        movq    %r10, 0x28(%rsp)
        xorl    %r13d, %r13d
        movq    (%rsi), %rax
        mulq     0x30(%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0, %r13
        movq    0x8(%rsi), %rax
        mulq     0x28(%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0, %r13
        movq    0x10(%rsi), %rax
        mulq     0x20(%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0, %r13
        movq    0x18(%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0, %r13
        movq    0x20(%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0, %r13
        movq    0x28(%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0, %r13
        movq    0x30(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0, %r13
        movq    %r11, 0x30(%rsp)
        xorl    %r14d, %r14d
        movq    0x8(%rsi), %rax
        mulq     0x30(%rcx)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0, %r14
        movq    0x10(%rsi), %rax
        mulq     0x28(%rcx)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0, %r14
        movq    0x18(%rsi), %rax
        mulq     0x20(%rcx)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0, %r14
        movq    0x20(%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0, %r14
        movq    0x28(%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0, %r14
        movq    0x30(%rsi), %rax
        mulq     0x8(%rcx)
        addq    %rax, %r12
        adcq    %rdx, %r13
        adcq    $0, %r14
        xorl    %r15d, %r15d
        movq    0x10(%rsi), %rax
        mulq     0x30(%rcx)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0, %r15
        movq    0x18(%rsi), %rax
        mulq     0x28(%rcx)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0, %r15
        movq    0x20(%rsi), %rax
        mulq     0x20(%rcx)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0, %r15
        movq    0x28(%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0, %r15
        movq    0x30(%rsi), %rax
        mulq     0x10(%rcx)
        addq    %rax, %r13
        adcq    %rdx, %r14
        adcq    $0, %r15
        xorl    %ebx, %ebx
        movq    0x18(%rsi), %rax
        mulq     0x30(%rcx)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0, %rbx
        movq    0x20(%rsi), %rax
        mulq     0x28(%rcx)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0, %rbx
        movq    0x28(%rsi), %rax
        mulq     0x20(%rcx)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0, %rbx
        movq    0x30(%rsi), %rax
        mulq     0x18(%rcx)
        addq    %rax, %r14
        adcq    %rdx, %r15
        adcq    $0, %rbx
        xorl    %ebp, %ebp
        movq    0x20(%rsi), %rax
        mulq     0x30(%rcx)
        addq    %rax, %r15
        adcq    %rdx, %rbx
        adcq    $0, %rbp
        movq    0x28(%rsi), %rax
        mulq     0x28(%rcx)
        addq    %rax, %r15
        adcq    %rdx, %rbx
        adcq    $0, %rbp
        movq    0x30(%rsi), %rax
        mulq     0x20(%rcx)
        addq    %rax, %r15
        adcq    %rdx, %rbx
        adcq    $0, %rbp
        xorl    %edi, %edi
        movq    0x28(%rsi), %rax
        mulq     0x30(%rcx)
        addq    %rax, %rbx
        adcq    %rdx, %rbp
        adcq    $0, %rdi
        movq    0x30(%rsi), %rax
        mulq     0x28(%rcx)
        addq    %rax, %rbx
        adcq    %rdx, %rbp
        adcq    $0, %rdi
        movq    0x30(%rsi), %rax
        mulq     0x30(%rcx)
        addq    %rax, %rbp
        adcq    %rdx, %rdi
        movq    %r15, %r8
        shrdq   $32, %rbx, %r8
        movq    %rbx, %r9
        shrdq   $32, %rbp, %r9
        movq    %rbp, %r10
        shrdq   $32, %rdi, %r10
        movq    %rdi, %r11
        shrdq   $32, %r12, %r11
        movq    %r12, %rax
        shrdq   $32, %r13, %rax
        movq    %r13, %rdx
        shrdq   $32, %r14, %rdx
        movq    %r14, %rsi
        shrdq   $32, %r15, %rsi
        movq    $0xffffffff00000000, %rcx
        andq    %r15, %rcx
        addq    %rcx, %r15
        movl    $0, %ecx
        adcq    %rbx, %rbx
        adcq    %rbp, %rbp
        adcq    %rdi, %rdi
        adcq    %rcx, %rcx
        addq    (%rsp), %r12
        adcq    0x8(%rsp), %r13
        adcq    0x10(%rsp), %r14
        adcq    0x18(%rsp), %r15
        adcq    0x20(%rsp), %rbx
        adcq    0x28(%rsp), %rbp
        adcq    0x30(%rsp), %rdi
        adcq    $0, %rcx
        addq    %r8, %r12
        adcq    %r9, %r13
        adcq    %r10, %r14
        adcq    %r11, %r15
        adcq    %rax, %rbx
        adcq    %rdx, %rbp
        adcq    %rsi, %rdi
        adcq    $0, %rcx
        leaq    0x1(%rcx), %r8
        movq    %r8, %r9
        shlq    $32, %r9
        addq    %r8, %r12
        adcq    $0, %r13
        adcq    $0, %r14
        adcq    %r9, %r15
        adcq    $0, %rbx
        adcq    $0, %rbp
        adcq    $0, %rdi
        sbbq    %r8, %r8
        addq    $1, %r8
        movq    %r8, %r9
        shlq    $32, %r9
        subq    %r8, %r12
        sbbq    $0, %r13
        sbbq    $0, %r14
        sbbq    %r9, %r15
        sbbq    $0, %rbx
        sbbq    $0, %rbp
        sbbq    $0, %rdi
        movq    0x38(%rsp), %r8
        movq    %r12, (%r8)
        movq    %r13, 0x8(%r8)
        movq    %r14, 0x10(%r8)
        movq    %r15, 0x18(%r8)
        movq    %rbx, 0x20(%r8)
        movq    %rbp, 0x28(%r8)
        movq    %rdi, 0x30(%r8)
        CFI_INC_RSP(64)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmulbase_alt_bignum_mul_p448_alt)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmulbase_alt_bignum_sqr_p448_alt)

Ledwards448_scalarmulbase_alt_bignum_sqr_p448_alt:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(168)
        movq    %rdi,  0x38(%rsp)
        movq    (%rsi), %rax
        mulq    %rax
        movq    %rax, (%rsp)
        movq    %rdx,  0x40(%rsp)
        movq    0x8(%rsi), %rax
        mulq    %rax
        movq    %rax,  0x48(%rsp)
        movq    %rdx,  0x50(%rsp)
        movq    0x10(%rsi), %rax
        mulq    %rax
        movq    %rax,  0x58(%rsp)
        movq    %rdx,  0x60(%rsp)
        movq    0x18(%rsi), %rax
        mulq    %rax
        movq    %rax,  0x68(%rsp)
        movq    %rdx,  0x70(%rsp)
        movq    0x20(%rsi), %rax
        mulq    %rax
        movq    %rax,  0x78(%rsp)
        movq    %rdx,  0x80(%rsp)
        movq    0x28(%rsi), %rax
        mulq    %rax
        movq    %rax,  0x88(%rsp)
        movq    %rdx,  0x90(%rsp)
        movq    0x30(%rsi), %rax
        mulq    %rax
        movq    %rax,  0x98(%rsp)
        movq    %rdx,  0xa0(%rsp)
        movq    0x8(%rsi), %rax
        mulq     (%rsi)
        movq    %rax, %rbp
        movq    %rdx, %rbx
        movq    0x10(%rsi), %rax
        mulq     (%rsi)
        addq    %rbx, %rax
        adcq    $0, %rdx
        movq    %rax, %rcx
        movq    %rdx, %rbx
        movq    0x18(%rsi), %rax
        mulq     (%rsi)
        addq    %rbx, %rax
        adcq    $0, %rdx
        movq    %rax, %rdi
        movq    %rdx, %rbx
        movq    0x20(%rsi), %rax
        mulq     (%rsi)
        addq    %rbx, %rax
        adcq    $0, %rdx
        movq    %rax, %r8
        movq    %rdx, %rbx
        movq    0x28(%rsi), %rax
        mulq     (%rsi)
        addq    %rbx, %rax
        adcq    $0, %rdx
        movq    %rax, %r9
        movq    %rdx, %rbx
        movq    0x30(%rsi), %rax
        mulq     (%rsi)
        addq    %rbx, %rax
        adcq    $0, %rdx
        movq    %rax, %r10
        movq    %rdx, %r11
        movq    %rbp, 0x8(%rsp)
        movq    %rcx, 0x10(%rsp)
        movq    0x10(%rsi), %rax
        mulq     0x8(%rsi)
        addq    %rax, %rdi
        adcq    $0, %rdx
        movq    %rdx, %rbx
        movq    0x18(%rsi), %rax
        mulq     0x8(%rsi)
        addq    %rbx, %rax
        adcq    $0, %rdx
        addq    %rax, %r8
        adcq    $0, %rdx
        movq    %rdx, %rbx
        movq    0x20(%rsi), %rax
        mulq     0x8(%rsi)
        addq    %rbx, %rax
        adcq    $0, %rdx
        addq    %rax, %r9
        adcq    $0, %rdx
        movq    %rdx, %rbx
        movq    0x28(%rsi), %rax
        mulq     0x8(%rsi)
        addq    %rbx, %rax
        adcq    $0, %rdx
        addq    %rax, %r10
        adcq    $0, %rdx
        movq    %rdx, %rbx
        movq    0x30(%rsi), %rax
        mulq     0x8(%rsi)
        addq    %rbx, %rax
        adcq    $0, %rdx
        addq    %rax, %r11
        adcq    $0, %rdx
        movq    %rdx, %r12
        movq    %rdi, 0x18(%rsp)
        movq    %r8, 0x20(%rsp)
        movq    0x18(%rsi), %rax
        mulq     0x10(%rsi)
        addq    %rax, %r9
        adcq    $0, %rdx
        movq    %rdx, %rbx
        movq    0x20(%rsi), %rax
        mulq     0x10(%rsi)
        addq    %rbx, %rax
        adcq    $0, %rdx
        addq    %rax, %r10
        adcq    $0, %rdx
        movq    %rdx, %rbx
        movq    0x28(%rsi), %rax
        mulq     0x10(%rsi)
        addq    %rbx, %rax
        adcq    $0, %rdx
        addq    %rax, %r11
        adcq    $0, %rdx
        movq    %rdx, %rbx
        movq    0x30(%rsi), %rax
        mulq     0x10(%rsi)
        addq    %rbx, %rax
        adcq    $0, %rdx
        addq    %rax, %r12
        adcq    $0, %rdx
        movq    %rdx, %r13
        movq    %r9, 0x28(%rsp)
        movq    %r10, 0x30(%rsp)
        movq    0x20(%rsi), %rax
        mulq     0x18(%rsi)
        addq    %rax, %r11
        adcq    $0, %rdx
        movq    %rdx, %rbx
        movq    0x28(%rsi), %rax
        mulq     0x18(%rsi)
        addq    %rbx, %rax
        adcq    $0, %rdx
        addq    %rax, %r12
        adcq    $0, %rdx
        movq    %rdx, %rbx
        movq    0x30(%rsi), %rax
        mulq     0x18(%rsi)
        addq    %rbx, %rax
        adcq    $0, %rdx
        addq    %rax, %r13
        adcq    $0, %rdx
        movq    %rdx, %r14
        movq    0x28(%rsi), %rax
        mulq     0x20(%rsi)
        addq    %rax, %r13
        adcq    $0, %rdx
        movq    %rdx, %rbx
        movq    0x30(%rsi), %rax
        mulq     0x20(%rsi)
        addq    %rbx, %rax
        adcq    $0, %rdx
        addq    %rax, %r14
        adcq    $0, %rdx
        movq    %rdx, %r15
        movq    0x30(%rsi), %rax
        mulq     0x28(%rsi)
        addq    %rax, %r15
        adcq    $0, %rdx
        movq    %rdx, %rbp
        movl    $0, %ecx
        movq    0x8(%rsp), %rax
        addq    %rax, %rax
        movq    %rax, 0x8(%rsp)
        movq    0x10(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, 0x10(%rsp)
        movq    0x18(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, 0x18(%rsp)
        movq    0x20(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, 0x20(%rsp)
        movq    0x28(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, 0x28(%rsp)
        movq    0x30(%rsp), %rax
        adcq    %rax, %rax
        movq    %rax, 0x30(%rsp)
        adcq    %r11, %r11
        adcq    %r12, %r12
        adcq    %r13, %r13
        adcq    %r14, %r14
        adcq    %r15, %r15
        adcq    %rbp, %rbp
        adcq    %rcx, %rcx
        movq    0x8(%rsp), %rax
        addq     0x40(%rsp), %rax
        movq    %rax, 0x8(%rsp)
        movq    0x10(%rsp), %rax
        adcq     0x48(%rsp), %rax
        movq    %rax, 0x10(%rsp)
        movq    0x18(%rsp), %rax
        adcq     0x50(%rsp), %rax
        movq    %rax, 0x18(%rsp)
        movq    0x20(%rsp), %rax
        adcq     0x58(%rsp), %rax
        movq    %rax, 0x20(%rsp)
        movq    0x28(%rsp), %rax
        adcq     0x60(%rsp), %rax
        movq    %rax, 0x28(%rsp)
        movq    0x30(%rsp), %rax
        adcq     0x68(%rsp), %rax
        movq    %rax, 0x30(%rsp)
        adcq     0x70(%rsp), %r11
        adcq     0x78(%rsp), %r12
        adcq     0x80(%rsp), %r13
        adcq     0x88(%rsp), %r14
        adcq     0x90(%rsp), %r15
        adcq     0x98(%rsp), %rbp
        adcq     0xa0(%rsp), %rcx
        movq    %r14, %rbx
        shrdq   $32, %r15, %rbx
        movq    %r15, %rdi
        shrdq   $32, %rbp, %rdi
        movq    %rbp, %r8
        shrdq   $32, %rcx, %r8
        movq    %rcx, %r9
        shrdq   $32, %r11, %r9
        movq    %r11, %r10
        shrdq   $32, %r12, %r10
        movq    %r12, %rax
        shrdq   $32, %r13, %rax
        movq    %r13, %rdx
        shrdq   $32, %r14, %rdx
        movq    $0xffffffff00000000, %rsi
        andq    %r14, %rsi
        addq    %rsi, %r14
        movl    $0, %esi
        adcq    %r15, %r15
        adcq    %rbp, %rbp
        adcq    %rcx, %rcx
        adcq    %rsi, %rsi
        addq    (%rsp), %r11
        adcq    0x8(%rsp), %r12
        adcq    0x10(%rsp), %r13
        adcq    0x18(%rsp), %r14
        adcq    0x20(%rsp), %r15
        adcq    0x28(%rsp), %rbp
        adcq    0x30(%rsp), %rcx
        adcq    $0, %rsi
        addq    %rbx, %r11
        adcq    %rdi, %r12
        adcq    %r8, %r13
        adcq    %r9, %r14
        adcq    %r10, %r15
        adcq    %rax, %rbp
        adcq    %rdx, %rcx
        adcq    $0, %rsi
        leaq    0x1(%rsi), %rbx
        movq    %rbx, %rdi
        shlq    $32, %rdi
        addq    %rbx, %r11
        adcq    $0, %r12
        adcq    $0, %r13
        adcq    %rdi, %r14
        adcq    $0, %r15
        adcq    $0, %rbp
        adcq    $0, %rcx
        sbbq    %rbx, %rbx
        addq    $1, %rbx
        movq    %rbx, %rdi
        shlq    $32, %rdi
        subq    %rbx, %r11
        sbbq    $0, %r12
        sbbq    $0, %r13
        sbbq    %rdi, %r14
        sbbq    $0, %r15
        sbbq    $0, %rbp
        sbbq    $0, %rcx
        movq     0x38(%rsp), %rbx
        movq    %r11, (%rbx)
        movq    %r12, 0x8(%rbx)
        movq    %r13, 0x10(%rbx)
        movq    %r14, 0x18(%rbx)
        movq    %r15, 0x20(%rbx)
        movq    %rbp, 0x28(%rbx)
        movq    %rcx, 0x30(%rbx)
        CFI_INC_RSP(168)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmulbase_alt_bignum_sqr_p448_alt)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_scalarmulbase_alt_bignum_inv_p448)

Ledwards448_scalarmulbase_alt_bignum_inv_p448:
        CFI_START
        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(336)
        movq    %rdi,  0x140(%rsp)
        xorl    %ebp, %ebp
        leaq    -1(%rbp), %rax
        movq    %rax, (%rsp)
        movq    %rax, 0x8(%rsp)
        movq    %rax, 0x10(%rsp)
        movq    $0xfffffffeffffffff, %rbx
        movq    %rbx, 0x18(%rsp)
        movq    %rax, 0x20(%rsp)
        movq    %rax, 0x28(%rsp)
        movq    %rax, 0x30(%rsp)
        movq    %rbp, 0x38(%rsp)
        movq    (%rsi), %r8
        subq    %rax, %r8
        movq    0x8(%rsi), %r9
        sbbq    %rax, %r9
        movq    0x10(%rsi), %r10
        sbbq    %rax, %r10
        movq    0x18(%rsi), %r11
        sbbq    %rbx, %r11
        movq    0x20(%rsi), %r12
        sbbq    %rax, %r12
        movq    0x28(%rsi), %r13
        sbbq    %rax, %r13
        movq    0x30(%rsi), %r14
        sbbq    %rax, %r14
        cmovcq  (%rsi), %r8
        cmovcq  0x8(%rsi), %r9
        cmovcq  0x10(%rsi), %r10
        cmovcq  0x18(%rsi), %r11
        cmovcq  0x20(%rsi), %r12
        cmovcq  0x28(%rsi), %r13
        cmovcq  0x30(%rsi), %r14
        movq    %r8, 0x40(%rsp)
        movq    %r9, 0x48(%rsp)
        movq    %r10, 0x50(%rsp)
        movq    %r11, 0x58(%rsp)
        movq    %r12, 0x60(%rsp)
        movq    %r13, 0x68(%rsp)
        movq    %r14, 0x70(%rsp)
        movq    %rbp, 0x78(%rsp)
        xorl    %eax, %eax
        movq    %rax, 0x80(%rsp)
        movq    %rax, 0x88(%rsp)
        movq    %rax, 0x90(%rsp)
        movq    %rax, 0x98(%rsp)
        movq    %rax, 0xa0(%rsp)
        movq    %rax, 0xa8(%rsp)
        movq    %rax, 0xb0(%rsp)
        movl    $0x4000000, %ecx
        movq    %rax, 0xc0(%rsp)
        movq    %rcx, 0xc8(%rsp)
        movq    %rax, 0xd0(%rsp)
        movq    %rax, 0xd8(%rsp)
        movq    %rax, 0xe0(%rsp)
        movq    %rax, 0xe8(%rsp)
        movq    %rax, 0xf0(%rsp)
        movq    $18,  0x110(%rsp)
        movq    $1,  0x118(%rsp)
        jmp     Ledwards448_scalarmulbase_alt_inv_midloop
        Ledwards448_scalarmulbase_alt_inv_loop:
        movq    %r8, %r9
        sarq    $63, %r9
        xorq    %r9, %r8
        subq    %r9, %r8
        movq    %r10, %r11
        sarq    $63, %r11
        xorq    %r11, %r10
        subq    %r11, %r10
        movq    %r12, %r13
        sarq    $63, %r13
        xorq    %r13, %r12
        subq    %r13, %r12
        movq    %r14, %r15
        sarq    $63, %r15
        xorq    %r15, %r14
        subq    %r15, %r14
        movq    %r8, %rax
        andq    %r9, %rax
        movq    %r10, %rdi
        andq    %r11, %rdi
        addq    %rax, %rdi
        movq    %rdi,  0x100(%rsp)
        movq    %r12, %rax
        andq    %r13, %rax
        movq    %r14, %rsi
        andq    %r15, %rsi
        addq    %rax, %rsi
        movq    %rsi,  0x108(%rsp)
        xorl    %ebx, %ebx
        movq    (%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        movq    0x40(%rsp), %rax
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
        movq    0x40(%rsp), %rax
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
        movq    0x48(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        shrdq   $59, %rbx, %rdi
        movq    %rdi, (%rsp)
        xorl    %edi, %edi
        movq    0x8(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        addq    %rax, %rbp
        adcq    %rdx, %rdi
        movq    0x48(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rdx, %rdi
        shrdq   $59, %rbp, %rsi
        movq    %rsi, 0x40(%rsp)
        xorl    %esi, %esi
        movq    0x10(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rsi
        movq    0x50(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rcx
        adcq    %rdx, %rsi
        shrdq   $59, %rcx, %rbx
        movq    %rbx, 0x8(%rsp)
        xorl    %ebx, %ebx
        movq    0x10(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        movq    0x50(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        shrdq   $59, %rdi, %rbp
        movq    %rbp, 0x48(%rsp)
        xorl    %ebp, %ebp
        movq    0x18(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    0x58(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        shrdq   $59, %rsi, %rcx
        movq    %rcx, 0x10(%rsp)
        xorl    %ecx, %ecx
        movq    0x18(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0x58(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        shrdq   $59, %rbx, %rdi
        movq    %rdi, 0x50(%rsp)
        xorl    %edi, %edi
        movq    0x20(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbp
        adcq    %rdx, %rdi
        movq    0x60(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rbp
        adcq    %rdx, %rdi
        shrdq   $59, %rbp, %rsi
        movq    %rsi, 0x18(%rsp)
        xorl    %esi, %esi
        movq    0x20(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        addq    %rax, %rcx
        adcq    %rdx, %rsi
        movq    0x60(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rcx
        adcq    %rdx, %rsi
        shrdq   $59, %rcx, %rbx
        movq    %rbx, 0x58(%rsp)
        xorl    %ebx, %ebx
        movq    0x28(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        movq    0x68(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rdi
        adcq    %rdx, %rbx
        shrdq   $59, %rdi, %rbp
        movq    %rbp, 0x20(%rsp)
        xorl    %ebp, %ebp
        movq    0x28(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    0x68(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        shrdq   $59, %rsi, %rcx
        movq    %rcx, 0x60(%rsp)
        movq    0x30(%rsp), %rax
        xorq    %r9, %rax
        movq    0x38(%rsp), %rcx
        xorq    %r9, %rcx
        andq    %r8, %rcx
        negq    %rcx
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0x70(%rsp), %rax
        xorq    %r11, %rax
        movq    0x78(%rsp), %rdx
        xorq    %r11, %rdx
        andq    %r10, %rdx
        subq    %rdx, %rcx
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        shrdq   $59, %rbx, %rdi
        movq    %rdi, 0x28(%rsp)
        shrdq   $59, %rcx, %rbx
        sarq    $59, %rcx
        movq    0x30(%rsp), %rax
        movq    %rbx, 0x30(%rsp)
        movq    0x38(%rsp), %rbx
        movq    %rcx, 0x38(%rsp)
        xorq    %r13, %rax
        xorq    %r13, %rbx
        andq    %r12, %rbx
        negq    %rbx
        mulq    %r12
        addq    %rax, %rbp
        adcq    %rdx, %rbx
        movq    0x70(%rsp), %rax
        xorq    %r15, %rax
        movq    0x78(%rsp), %rdx
        xorq    %r15, %rdx
        andq    %r14, %rdx
        subq    %rdx, %rbx
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rdx, %rbx
        shrdq   $59, %rbp, %rsi
        movq    %rsi, 0x68(%rsp)
        shrdq   $59, %rbx, %rbp
        movq    %rbp, 0x70(%rsp)
        sarq    $59, %rbx
        movq    %rbx, 0x78(%rsp)
        movq     0x100(%rsp), %rbx
        movq     0x108(%rsp), %rbp
        xorl    %ecx, %ecx
        movq    0x80(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0xc0(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        xorl    %esi, %esi
        movq    0x80(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rbx, 0x80(%rsp)
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    0xc0(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    %rbp, 0xc0(%rsp)
        xorl    %ebx, %ebx
        movq    0x88(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        movq    0xc8(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        xorl    %ebp, %ebp
        movq    0x88(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rcx, 0x88(%rsp)
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    0xc8(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    %rsi, 0xc8(%rsp)
        xorl    %ecx, %ecx
        movq    0x90(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0xd0(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        xorl    %esi, %esi
        movq    0x90(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rbx, 0x90(%rsp)
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    0xd0(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    %rbp, 0xd0(%rsp)
        xorl    %ebx, %ebx
        movq    0x98(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        movq    0xd8(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        xorl    %ebp, %ebp
        movq    0x98(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rcx, 0x98(%rsp)
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    0xd8(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    %rsi, 0xd8(%rsp)
        xorl    %ecx, %ecx
        movq    0xa0(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0xe0(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        xorl    %esi, %esi
        movq    0xa0(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rbx, 0xa0(%rsp)
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    0xe0(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rdx, %rsi
        movq    %rbp, 0xe0(%rsp)
        xorl    %ebx, %ebx
        movq    0xa8(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        movq    0xe8(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %rcx
        adcq    %rdx, %rbx
        xorl    %ebp, %ebp
        movq    0xa8(%rsp), %rax
        xorq    %r13, %rax
        mulq    %r12
        movq    %rcx, 0xa8(%rsp)
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    0xe8(%rsp), %rax
        xorq    %r15, %rax
        mulq    %r14
        addq    %rax, %rsi
        adcq    %rdx, %rbp
        movq    %rsi, 0xe8(%rsp)
        movq    0xb0(%rsp), %rax
        xorq    %r9, %rax
        movq    %r9, %rcx
        andq    %r8, %rcx
        negq    %rcx
        mulq    %r8
        addq    %rax, %rbx
        adcq    %rdx, %rcx
        movq    0xf0(%rsp), %rax
        xorq    %r11, %rax
        movq    %r11, %rdx
        andq    %r10, %rdx
        subq    %rdx, %rcx
        mulq    %r10
        addq    %rax, %rbx
        adcq    %rcx, %rdx
        movq    0xb0(%rsp), %rax
        movq    %rbx, 0xb0(%rsp)
        movq    %rdx, 0xb8(%rsp)
        xorq    %r13, %rax
        movq    %r13, %rbx
        andq    %r12, %rbx
        negq    %rbx
        mulq    %r12
        addq    %rax, %rbp
        adcq    %rdx, %rbx
        movq    0xf0(%rsp), %rax
        xorq    %r15, %rax
        movq    %r15, %rdx
        andq    %r14, %rdx
        subq    %rdx, %rbx
        mulq    %r14
        addq    %rax, %rbp
        adcq    %rbx, %rdx
        movq    %rbp, 0xf0(%rsp)
        movq    %rdx, 0xf8(%rsp)
        movq    0x88(%rsp), %r8
        movq    0x90(%rsp), %r9
        movq    0x98(%rsp), %r10
        movq    0xa0(%rsp), %r11
        movq    0xa8(%rsp), %r12
        movq    0xb0(%rsp), %r13
        movq    0xb8(%rsp), %r14
        movq    %r14, %rcx
        sarq    $63, %rcx
        movq    0x80(%rsp), %rbx
        movq    %rbx, %rax
        shlq    $32, %rax
        movq    %rbx, %rdx
        shrq    $32, %rdx
        subq    %rax, %r10
        sbbq    %rdx, %r11
        sbbq    $0, %r12
        sbbq    $0, %r13
        sbbq    $0, %r14
        sbbq    $0, %rcx
        addq    %rbx, %r14
        adcq    $0, %rcx
        movq    %rcx, %rdx
        sarq    $63, %rdx
        movq    %rcx, %rax
        shlq    $32, %rax
        addq    %rdx, %rax
        addq    %rcx, %r8
        movq    %r8, 0x80(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x88(%rsp)
        adcq    %rdx, %r10
        movq    %r10, 0x90(%rsp)
        adcq    %rax, %r11
        movq    %r11, 0x98(%rsp)
        adcq    %rdx, %r12
        movq    %r12, 0xa0(%rsp)
        adcq    %rdx, %r13
        movq    %r13, 0xa8(%rsp)
        adcq    %rdx, %r14
        movq    %r14, 0xb0(%rsp)
        movq    0xc8(%rsp), %r8
        movq    0xd0(%rsp), %r9
        movq    0xd8(%rsp), %r10
        movq    0xe0(%rsp), %r11
        movq    0xe8(%rsp), %r12
        movq    0xf0(%rsp), %r13
        movq    0xf8(%rsp), %r14
        movq    %r14, %rcx
        sarq    $63, %rcx
        movq    0xc0(%rsp), %rbx
        movq    %rbx, %rax
        shlq    $32, %rax
        movq    %rbx, %rdx
        shrq    $32, %rdx
        subq    %rax, %r10
        sbbq    %rdx, %r11
        sbbq    $0, %r12
        sbbq    $0, %r13
        sbbq    $0, %r14
        sbbq    $0, %rcx
        addq    %rbx, %r14
        adcq    $0, %rcx
        movq    %rcx, %rdx
        sarq    $63, %rdx
        movq    %rcx, %rax
        shlq    $32, %rax
        addq    %rdx, %rax
        addq    %rcx, %r8
        movq    %r8, 0xc0(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0xc8(%rsp)
        adcq    %rdx, %r10
        movq    %r10, 0xd0(%rsp)
        adcq    %rax, %r11
        movq    %r11, 0xd8(%rsp)
        adcq    %rdx, %r12
        movq    %r12, 0xe0(%rsp)
        adcq    %rdx, %r13
        movq    %r13, 0xe8(%rsp)
        adcq    %rdx, %r14
        movq    %r14, 0xf0(%rsp)
        Ledwards448_scalarmulbase_alt_inv_midloop:
        movq     0x118(%rsp), %rsi
        movq     (%rsp), %rdx
        movq     0x40(%rsp), %rcx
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
        movq    %rdx, 0x120(%rsp)
        movq    %rbx, 0x128(%rsp)
        movq    %rdi, 0x130(%rsp)
        movq    %rcx, 0x138(%rsp)
        movq     (%rsp), %r12
        imulq   %r12, %rdi
        imulq   %rdx, %r12
        movq     0x40(%rsp), %r13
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
        movq    0x120(%rsp), %rax
        imulq   %r8, %rax
        movq    0x130(%rsp), %rdx
        imulq   %r15, %rdx
        imulq   0x128(%rsp), %r8
        imulq   0x138(%rsp), %r15
        addq    %r8, %r15
        leaq    (%rax,%rdx), %r9
        movq    0x120(%rsp), %rax
        imulq   %r10, %rax
        movq    0x130(%rsp), %rdx
        imulq   %r11, %rdx
        imulq   0x128(%rsp), %r10
        imulq   0x138(%rsp), %r11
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
        movq    %rsi,  0x118(%rsp)
        decq     0x110(%rsp)
        jnz     Ledwards448_scalarmulbase_alt_inv_loop
        movq    (%rsp), %rax
        movq    0x40(%rsp), %rcx
        imulq   %r8, %rax
        imulq   %r10, %rcx
        addq    %rcx, %rax
        sarq    $63, %rax
        movq    %r8, %r9
        sarq    $63, %r9
        xorq    %r9, %r8
        subq    %r9, %r8
        xorq    %rax, %r9
        movq    %r10, %r11
        sarq    $63, %r11
        xorq    %r11, %r10
        subq    %r11, %r10
        xorq    %rax, %r11
        movq    %r12, %r13
        sarq    $63, %r13
        xorq    %r13, %r12
        subq    %r13, %r12
        xorq    %rax, %r13
        movq    %r14, %r15
        sarq    $63, %r15
        xorq    %r15, %r14
        subq    %r15, %r14
        xorq    %rax, %r15
        movq    %r8, %rax
        andq    %r9, %rax
        movq    %r10, %r12
        andq    %r11, %r12
        addq    %rax, %r12
        xorl    %r13d, %r13d
        movq    0x80(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %r12
        adcq    %rdx, %r13
        movq    0xc0(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %r12
        movq    %r12, 0x80(%rsp)
        adcq    %rdx, %r13
        xorl    %r14d, %r14d
        movq    0x88(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %r13
        adcq    %rdx, %r14
        movq    0xc8(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %r13
        movq    %r13, 0x88(%rsp)
        adcq    %rdx, %r14
        xorl    %r15d, %r15d
        movq    0x90(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %r14
        adcq    %rdx, %r15
        movq    0xd0(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %r14
        movq    %r14, 0x90(%rsp)
        adcq    %rdx, %r15
        xorl    %r14d, %r14d
        movq    0x98(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %r15
        adcq    %rdx, %r14
        movq    0xd8(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %r15
        movq    %r15, 0x98(%rsp)
        adcq    %rdx, %r14
        xorl    %r15d, %r15d
        movq    0xa0(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %r14
        adcq    %rdx, %r15
        movq    0xe0(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %r14
        movq    %r14, 0xa0(%rsp)
        adcq    %rdx, %r15
        xorl    %r14d, %r14d
        movq    0xa8(%rsp), %rax
        xorq    %r9, %rax
        mulq    %r8
        addq    %rax, %r15
        adcq    %rdx, %r14
        movq    0xe8(%rsp), %rax
        xorq    %r11, %rax
        mulq    %r10
        addq    %rax, %r15
        movq    %r15, 0xa8(%rsp)
        adcq    %rdx, %r14
        movq    0xb0(%rsp), %rax
        xorq    %r9, %rax
        andq    %r8, %r9
        negq    %r9
        mulq    %r8
        addq    %rax, %r14
        adcq    %rdx, %r9
        movq    0xf0(%rsp), %rax
        xorq    %r11, %rax
        movq    %r11, %rdx
        andq    %r10, %rdx
        subq    %rdx, %r9
        mulq    %r10
        addq    %rax, %r14
        movq    %r14, 0xb0(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0xb8(%rsp)
        movq    0x88(%rsp), %r8
        movq    0x90(%rsp), %r9
        movq    0x98(%rsp), %r10
        movq    0xa0(%rsp), %r11
        movq    0xa8(%rsp), %r12
        movq    0xb0(%rsp), %r13
        movq    0xb8(%rsp), %r14
        movq    %r14, %rcx
        sarq    $63, %rcx
        movq    0x80(%rsp), %rbx
        movq    %rbx, %rax
        shlq    $32, %rax
        movq    %rbx, %rdx
        shrq    $32, %rdx
        subq    %rax, %r10
        sbbq    %rdx, %r11
        sbbq    $0, %r12
        sbbq    $0, %r13
        sbbq    $0, %r14
        sbbq    $0, %rcx
        addq    %rbx, %r14
        adcq    $0, %rcx
        movq    %rcx, %rdx
        sarq    $63, %rdx
        movq    %rcx, %rax
        shlq    $32, %rax
        addq    %rdx, %rax
        addq    %rcx, %r8
        movq    %r8, 0x80(%rsp)
        adcq    %rdx, %r9
        movq    %r9, 0x88(%rsp)
        adcq    %rdx, %r10
        movq    %r10, 0x90(%rsp)
        adcq    %rax, %r11
        movq    %r11, 0x98(%rsp)
        adcq    %rdx, %r12
        movq    %r12, 0xa0(%rsp)
        adcq    %rdx, %r13
        movq    %r13, 0xa8(%rsp)
        adcq    %rdx, %r14
        movq    %r14, 0xb0(%rsp)
        xorl    %ebp, %ebp
        leaq    -1(%rbp), %rax
        movq    $0xfffffffeffffffff, %rbx
        movq    0x80(%rsp), %r8
        subq    %rax, %r8
        movq    0x88(%rsp), %r9
        sbbq    %rax, %r9
        movq    0x90(%rsp), %r10
        sbbq    %rax, %r10
        movq    0x98(%rsp), %r11
        sbbq    %rbx, %r11
        movq    0xa0(%rsp), %r12
        sbbq    %rax, %r12
        movq    0xa8(%rsp), %r13
        sbbq    %rax, %r13
        movq    0xb0(%rsp), %r14
        sbbq    %rax, %r14
        cmovcq  0x80(%rsp), %r8
        cmovcq  0x88(%rsp), %r9
        cmovcq  0x90(%rsp), %r10
        cmovcq  0x98(%rsp), %r11
        cmovcq  0xa0(%rsp), %r12
        cmovcq  0xa8(%rsp), %r13
        cmovcq  0xb0(%rsp), %r14
        movq     0x140(%rsp), %rdi
        movq    %r8, (%rdi)
        movq    %r9, 0x8(%rdi)
        movq    %r10, 0x10(%rdi)
        movq    %r11, 0x18(%rdi)
        movq    %r12, 0x20(%rdi)
        movq    %r13, 0x28(%rdi)
        movq    %r14, 0x30(%rdi)
        CFI_INC_RSP(336)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_scalarmulbase_alt_bignum_inv_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack, "", %progbits
#endif

// ****************************************************************************
// The precomputed table (read-only), 26880 bytes: for each block m = 4, 3,
// 2, 1, 0 in turn a window of 32 affine points 2^(90 * m) * c * B, entry
// idx having c = 2^75 + sum_{t < 5} (2 * bit t of idx - 1) * 2^(15 * t),
// in the form (x,y,k) with k = d_448 * x * y mod p_448 (7 little-endian
// words each). Entry idx of a window occupies the 160 bytes at 160 * idx
// (x, y and words 0-5 of k) and the 8 bytes at 5120 + 8 * idx (word 6 of k).
// ****************************************************************************

#if defined(__ELF__)
.section .rodata
.type S2N_BN_SYMBOL(edwards448_scalarmulbase_alt_table), %object
.size S2N_BN_SYMBOL(edwards448_scalarmulbase_alt_table), 26880
#elif defined(__APPLE__)
.const_data
#endif

        .balign 64
S2N_BN_SYMBOL(edwards448_scalarmulbase_alt_table):

// Block 4
        .quad   0xaf1cef82ab278756, 0xd90f5574844bdd3b, 0x084dd8aef867565d, 0x6dac9dfbf4d78365
        .quad   0xece96bf11f02131f, 0x639a9ebcef6a8e1c, 0x831b9d3d96be3653, 0xda47c66e8609567f
        .quad   0xa7e47b251c767205, 0xef07fc4a5272f1de, 0x579b0771a2d833bd, 0xbb8efdb16948958a
        .quad   0x0d3e16aa00b6db1a, 0x2520fa5850197137, 0xb7afd992e367659c, 0x7283a28cd98894d5
        .quad   0xfd24e48384f5c0c8, 0x6cff4c06fcee449e, 0x9d729add779581af, 0x867095769209ae50
        .quad   0xf3aae41cecc7a5f3, 0x14143b08f9941b3c, 0xa19a052d8cf98db4, 0x2db43dc5117e06c9
        .quad   0xa3b90c9885da8545, 0x3f435e53e584f9bc, 0x0eb4c592914acc95, 0xd487bb1b641df135
        .quad   0xb3a7faa8507000e0, 0x53aea1b0c09c62f3, 0xd0ba42aad530073b, 0xabb50e2194052d06
        .quad   0xa7ac8ab03edf40c2, 0x612a0113c08766c4, 0xadeff3dd56d9d077, 0x5a0e85a00e9a7ce9
        .quad   0x300124d34eb417db, 0x339afabfc9f4140a, 0x583bc57d4ac5b3ea, 0xb695d7d834c7c383
        .quad   0x78f2c3b162dbd356, 0x676f3793707abe72, 0xe517975a389fde35, 0x0261e07dab470a6a
        .quad   0x427d8b348ccc5be5, 0xd797e1ec4c1c18ec, 0xb157f8bfe1c1e84e, 0x2927dd588d38619c
        .quad   0x452f1e017c6a20c6, 0x165d4bb2e706ecf2, 0xa87dc8d9c8bca3bf, 0x851cd7ba4f8b31d9
        .quad   0x741afca148bb33e5, 0x411f7679a196b541, 0xade8b871e5d7dffa, 0x8c8b44b942f7caba
        .quad   0x061d44bf58ba8c9f, 0x1872b124410165a0, 0xf660e937fbe0c089, 0xd6e3928841bef979
        .quad   0xdb5dbd6cecf9ce4e, 0xc693b4589da4f913, 0x13f17979dbc294ae, 0x1f2401740a51bc0b
        .quad   0xd0a2f377f452a736, 0x10b1cfc314412c7f, 0xe6ab2b60fe06f578, 0x92fa526d43d11cc5
        .quad   0x6e0920489b3fad99, 0x3109a82a68eb8d27, 0x318bbb8359c30f8e, 0x3a258d7625e4b014
        .quad   0x82f111331ded9e88, 0xa86de196e97e7301, 0x7cb3128ad5fa2dd5, 0x8db96b721409aa31
        .quad   0x07a3734e209ef789, 0x6502d50ea7bcabc3, 0xde0b449c25ffd34a, 0xac7ab0d0bb1f89f4
        .quad   0x81bcfd1924818be3, 0x7fdc54475132f37d, 0xc720a6d382511cfa, 0x0251304c4f5a3196
        .quad   0xf8386313cc71ddae, 0xe1b0de18342b5e51, 0x55772a3a03e4366e, 0xa28a617e3cd92c89
        .quad   0x0e53da16aa777300, 0x333c1139ee5f78da, 0xf71a3ff7f2b5a7d9, 0x16c78b48a4a1d354
        .quad   0x6aca423fbe135ea1, 0xf8688641ec0d9f55, 0xc8c4c8824e6ee660, 0x1a77e61616648a4f
        .quad   0xa980fbed293d7b45, 0x288b9fa260a40ed3, 0xa16d5e3c7b48c59a, 0xd8b4f40d47f51ea5
        .quad   0x7906dadf41337fd0, 0x151aeafa0b4a1fb1, 0xd61b111ba2377288, 0x0b677a94ebc6b55a
        .quad   0x635523782d9302d2, 0xc1b7272c71b0414b, 0xa41311db29b1f121, 0xdf47411adbb0550f
        .quad   0xb96d8013b48a4860, 0x1729a6d7bc9ac95b, 0x93ee76d4b7cc14b3, 0x5baf9fe1d6e56e67
        .quad   0x22dea68a402a030c, 0x806666e54464764a, 0x16d3be3f73151eaa, 0x67f60b431b6a2f2d
        .quad   0x6911b8555702aa43, 0xd8d9a50690e6489f, 0xb7beaaa2981b288a, 0xe27ab483a5f3361d
        .quad   0x6198480f90b8b693, 0x34ae834a8c1f60eb, 0xa8d08e7f6e09cf99, 0xf5bbfec0be8aa623
        .quad   0x474055c8d3243f8e, 0xf2f93df8d0a88c90, 0x7a185e81e586e620, 0x068c91c05149cd5b
        .quad   0xf13a790fba6b5411, 0x458f3f74fa96b680, 0xee5daca169817c8a, 0x59c76e438fb4c5b4
        .quad   0x4e857d15506910d5, 0x1a935d23ef56d424, 0x9ed6029f3a8e9457, 0xd33eff15703b49db
        .quad   0xa02b03da7d0d3eae, 0x9d3d27cd44b04bb8, 0x508966e4eb7cd081, 0x400d8250bebebff8
        .quad   0xad51793d50d26ff2, 0xb9c4920da03860f0, 0x6f4bee76ac6b0846, 0xad6f9096dca2b3c8
        .quad   0x9a87438a58ebae1b, 0xdc7067432bf9954f, 0x755eece985383832, 0xdbbbd8194f2c23d5
        .quad   0xf15447e976807edd, 0x080614e478674b71, 0xbe6caf57eab10736, 0x4b97ad958461d6b0
        .quad   0x3538abc3f7ab7e01, 0xad61edaf18175f44, 0xb5dce3336f574b0e, 0x743d48cd8049da87
        .quad   0xbb3ce7003b1e9d71, 0x0087e494044c0c0a, 0xafc486f2ccc530d3, 0x0dccb70a36e07717
        .quad   0x808c3841056093a1, 0x7f7ed997f24068f9, 0x6563f3268cab6a01, 0x74031cb8e0ebaf0a
        .quad   0x7e3771a09f410c2b, 0x3b0358b4485e139c, 0x1a004a054a6d0d11, 0xe380a64d089cfff3
        .quad   0x2dc4e0d90f92e388, 0x0aa7d1582902620e, 0xa56be7a080da550e, 0xb89c7ef9c46b14c7
        .quad   0x105e8f2f7b1779b2, 0x7786a08410ed5161, 0x512e5e9503ed88aa, 0xc4188a51c3e070ff
        .quad   0xc51657eaf8bc0f3a, 0x2575680fef30d4fa, 0x8e4e99549be7836c, 0x8a6a3cc3c12eb7cd
        .quad   0xa9724f15267ac389, 0x31eaeae81ebb4353, 0x722977a17e3ae6fa, 0x84836f27de184067
        .quad   0xfe7d5f4a3ead2ac3, 0x57b83b43239f9a5f, 0x25969484175a6ff7, 0x6c138df9e66fa4ab
        .quad   0xa799650ba86a7b8c, 0xf10ae7907ba35a85, 0xaebc88a5d412f63d, 0x27cb822d342093ea
        .quad   0x4c123917bb821459, 0x901022579fae75eb, 0x1861ac5cdbd21f58, 0xcc0d642a27dfceb7
        .quad   0x7bfe416161ff71ad, 0x159748dfd4f8833a, 0x3ac4d174deb39541, 0x39eb93e019d3925e
        .quad   0x36f66dfc9939bcda, 0x137855f098316100, 0x45be470272769b2d, 0xeb9cfb4498987cf7
        .quad   0x592622eb17f4df60, 0x31d019a5d966b571, 0xd5d93a70f6c5b5fa, 0x872ecee48314eaa3
        .quad   0xfcd60a24587e6b31, 0x02678caaefa9b030, 0x5fef6cdc920a989d, 0x3ec510b38d86e754
        .quad   0x0dbdda2f79c749de, 0x2aa5bf956fee5d46, 0xa14fd15013dc1f69, 0x567d1633fd31635d
        .quad   0x0f33eb05e97e2178, 0x6364d9801aa8cf07, 0x2c444485a2730bfd, 0xc94e525e0fe80d10
        .quad   0x278dc03169630c38, 0x1378d7cfb876fae5, 0x32340e9a950e8058, 0x055bd10205e7c409
        .quad   0xb4e8570d87f69a4a, 0x47aa847819d4d5af, 0x9f10d76f2b39ce70, 0x9bb790631c4a5bb3
        .quad   0x1bb4e93e8da0a921, 0xfe8e5baaccaa190a, 0x3c2c762e0edb5924, 0xcbce80cfc3c4659a
        .quad   0xaf419cef0279c5f4, 0xf493550f217632dd, 0x98a968a2be9e442f, 0x38941c71254848e0
        .quad   0x5fcf9ade573b7c0f, 0xaa212cdc3916cd3c, 0x781022ae2936af29, 0x8d8faac864621262
        .quad   0x0a3ec2d1b87d2a99, 0x967557b3345cc3dc, 0x0d43b6ef1d8239af, 0x75fe9566e90eb512
        .quad   0xcc4fa31e701c05f1, 0xc5322ea714331922, 0x5048475ff15c4be0, 0x196e7be40453c9d9
        .quad   0x258e652220b4fbf4, 0x545c7e894e905e91, 0x9d9cc0d030071657, 0x9888719c6448c617
        .quad   0x2335a61d4fedeed0, 0xb09c9d1ad7b61978, 0xe0360b2a34fddce9, 0x03e0d61dc57afb2c
        .quad   0x7fcff5ada374d0c1, 0x46e9338138080237, 0x3178e3d92c40cb72, 0xde9536a8b5908f38
        .quad   0xc8c2fc59c46b1829, 0x75ac40fa8aebadf0, 0x59b57ce418672748, 0xd0099eb325a01269
        .quad   0x075ab764df3ae0fc, 0x1ccc3100bac0abf8, 0x4f4eca80262947cf, 0xd7d3a030d86127d7
        .quad   0x16d758b6ed97bfac, 0xdc04adfd617c88a6, 0xc7b26e0986e3b09d, 0x00a2cfc8f0940c5b
        .quad   0x084673a145bfc73f, 0xf1cc607bd3d72f0e, 0x580551f9618ee5f1, 0x435e412b941ca8d1
        .quad   0x720f0f53430d5faf, 0x26131b96bfdba3e5, 0x643c3416776e6b26, 0x6fd51d2c5d7d2cd7
        .quad   0x1635f2cf25694ab9, 0xd27de09b31de1542, 0x8befdf06799f8f62, 0x2db8c3cf1091510d
        .quad   0x574a28b2d77f36ae, 0x34a7da153549f71a, 0xf0d573de831140cc, 0x1ade91556b0bb21f
        .quad   0x10edd35b8010d2db, 0xab233b7811fd3360, 0xa15c6552445f98c8, 0x0760aa2e714a9551
        .quad   0x3c5d6c6c02213bbe, 0xa5c9b3f01b1b0e70, 0x44d162d878ab93e2, 0xb0b0f345055edf5c
        .quad   0x4a6cf6c4001c8dc5, 0x3fec52003e4f67f3, 0x3bd1722f8731c105, 0xeded1e213b3c953b
        .quad   0xd9763fccba857192, 0x18fe0d4d48d84334, 0xccaabf0acd16e2e6, 0x39ac022df3ba4507
        .quad   0xbb7f00c6f2719a90, 0xa97d3f1e4310a67c, 0xbb2929fb545ba745, 0xc3ca1f840f234f63
        .quad   0xd28ac64e3316a3c1, 0x9d32aa7409c8d134, 0xb7b16fe96b3b96be, 0xbd4c453ae3c383db
        .quad   0xe99d8eacffafe0cf, 0x0a58a41a2acc478f, 0x869df7547b058f95, 0xca81262427679732
        .quad   0x67039ec6a0453432, 0x84839683defa77f6, 0xf15dbf31429c44a8, 0x901eda1b0650d256
        .quad   0x68e57283d26f6948, 0xe138490236d656d1, 0x1c57e6a5735cc5a3, 0xb467e6248fde4264
        .quad   0x5cbc515e3dbe1af1, 0x4f777da66beef75c, 0x9710ef6b9e01df9d, 0x1ecc98be2e793990
        .quad   0x0c88731a4fa2e70e, 0x7ceb926955652ec2, 0x9d42ccb403c1297d, 0x79b1c0071fefb52c
        .quad   0x289b7995166c86fb, 0xe8f0177311a08067, 0x4405073c07ab1b16, 0xa4a1c15dfcdd27cc
        .quad   0x1d1b62733bfac9b1, 0x601816e9725da83a, 0xc350c7ed57e4241c, 0x654ef59c00565639
        .quad   0x0f431a4cc2787e67, 0x9fad4d8ae79ef22e, 0x7859ea8cff351438, 0x7aebba4aed1daaa3
        .quad   0x551b67052b4e1f28, 0x5e0c2faad7cfc88b, 0xb071f40b5ac6feed, 0x23753c28637109cc
        .quad   0x466e59c1ffd5e217, 0xf9adf9dfa8ddefa1, 0x9d0e2a487796e484, 0x2d07357f1bdfeb16
        .quad   0xfcccf288fae43fba, 0x3d0505dc9f90b124, 0x757c96ede01f3f12, 0xa71717afb9100706
        .quad   0xbebf9ac02ed0aadf, 0x9abfc1d477b30de4, 0x5e18be3d37f655e9, 0xa7ad87149a53a4a7
        .quad   0x7c4950dc69fa2b13, 0xc5e9a7948ad47776, 0xe4d13a9bbca7fd4c, 0xfa921af7958b1866
        .quad   0x6bde14222f9f77c2, 0xb81183e1476d3511, 0x5c7610941ddbe767, 0x7bad65ee798615c3
        .quad   0x0a871df6e5781daf, 0xbe4206aad2d2222c, 0x41c04d0c23b88f77, 0x500826ebd4c6f520
        .quad   0xf9dba2ea1acafbab, 0x9923ebd04b67a3fd, 0x52c1498dae3e8839, 0xca99431cf56fd0f3
        .quad   0x32857a74d4e98025, 0x87997397be7e5afd, 0x4c39f9c1afc3c88b, 0x48ff856a8e2e882d
        .quad   0x157d4490afffdb50, 0x0f292063615e8d2f, 0x653f9a08257f12da, 0x721f935985dd53d2
        .quad   0xe7339e7c2e14140e, 0x9219886459cb0f07, 0xbc19c624ccb7217f, 0x55756d5714470d02
        .quad   0xac81567dfb42c780, 0x0f4c8382c59f7ddb, 0x69a551897a27891e, 0x1c1746da9cf68539
        .quad   0x7b48f669de5ccddf, 0xa89780cbc806f142, 0x45cb560704f776fc, 0x1526d415e117b29c
        .quad   0x7d8b98ba124b09ce, 0x8f5628f700a02098, 0x8b13eb6fe222d1da, 0x102e6a39299b0139
        .quad   0x1e3b5e0d297cc070, 0xc4039bc04699e8f4, 0x7daa69290f81f814, 0xe0f8a65757bc7988
        .quad   0x3285ca6976f268cb, 0xbd05940fd2ef9369, 0x850f5eb2e661d604, 0x767fbab47895c524
        .quad   0x82cafcec6b170cdc, 0x8db7f9d6e2b514e1, 0x9b6309d93797d94a, 0x0369c5dc6f113441
        .quad   0x4a00d32a16575ba2, 0x13c85f50927e39da, 0xb53188b3304d6f7c, 0x1626bc48fbe5bc97
        .quad   0xfb306f5d67bf542b, 0xa749c7446306a3b7, 0x84415450193b045c, 0xe6ec1212d3963054
        .quad   0x190d945ad71fa6b8, 0x858ca13424b3b3c3, 0xfdb0f939332a4afe, 0xf0a33df78f49ef9a
        .quad   0xa3e456f4fb890375, 0x1f512a7955c396ec, 0xb892b19a6fe7c87a, 0x16729cff5f922456
        .quad   0x5e6a4fc8ad8c9c19, 0xf27db83a7f96876f, 0xdf22892a03f38631, 0xa87a530b74145670
        .quad   0xafacc3455b324149, 0x9bc6f2b73c213265, 0x338f5c83b38bdc55, 0x11a60710d20ba829
        .quad   0x66bbe369f236e9a4, 0x747abf562c561617, 0x86a7f90aae961289, 0xe88782c45728037d
        .quad   0x1367c67fd58c4c5b, 0xb001ae61c06edb12, 0x4c2dc397eb33c683, 0x6ce20362ca283afd
        .quad   0x75e584c8ffc93127, 0xf489e3de29b61259, 0xb2662a79aa90647d, 0x41e98a3f4406b611
        .quad   0xd4e5906316a602bb, 0xc941ea60229838f4, 0x97668cc72739ea36, 0x298255e22e9c3cb9
        .quad   0xcc19cce6635f8ea3, 0x9f18c758e2e4c9a2, 0xabdf1c4a4c8b129d, 0x260996917e8c21d1
        .quad   0x9474241aac9d35ba, 0x9e72eee605279cb3, 0xb744af6cb3874af0, 0xb82e3dfac7cae666
        .quad   0x24d4e81ac91dcdc4, 0x455e2c9739eef2d4, 0xd535aab298f270a5, 0x8c38f08ab77958b8
        .quad   0x012174f3b7a13cbe, 0xb0023dbfafc658a6, 0x9c70517e721b8d76, 0xec17c3a131517efe
        .quad   0xce91b92ac72f4de4, 0xf31766059476e43a, 0x4f1802c8e8b9618b, 0x33c679fa049bc82d
        .quad   0x7f45b1a13a834609, 0x3c9af66bca0bbe9c, 0xc6eb68c7158042c2, 0x70d68e5e88e8de11
        .quad   0x74cfe984612f7995, 0x5065f5de1865c3dd, 0x3837df9bdc1f0025, 0x22cccabe91b78749
        .quad   0x4e31bacdeacb9e47, 0xa12cad77f6c72bb8, 0xc068e1ee63bcb54c, 0x202af6233f2aa58d
        .quad   0xa9ca68bb124f5fc0, 0x790ea1dc2beb8c98, 0x1ad38a01bda224d7, 0x6fd4e2b697c33ebc
        .quad   0x35d2440d83c37b34, 0x9e001e0f538cfc5d, 0x252dc5ef4722931b, 0x38a8b4908dcc8dae
        .quad   0x375a36ba160b2d58, 0x48eb9f174a2e0705, 0xe3c69b89cea5f685, 0x5cbf2e2bb7e6fd2a
        .quad   0x634488df2ddc585a, 0x0fffbeccecff9b01, 0xe7b5733ed5110bde, 0x483351ce8132b477
        .quad   0x296e6e71c52b26e5, 0xf7af4e2ba885956f, 0x315f54ebd011fb68, 0x894fa5633925bbb3
        .quad   0x2916ee103138b864, 0x95f43152def83f6f, 0x20ac4722e43ff797, 0x3525f5a0f404269d
        .quad   0x9e42d463c3933cf7, 0x9e1f0842dc4935e6, 0xdb08cbc6339df571, 0x3a4449d829a9aea9
        .quad   0xe6bf6454f87c513f, 0x5d34480e3a333675, 0xa96b2d800ef4697f, 0xd6745d53ab444cdb
        .quad   0x188e632db33e8c49, 0xd545346c87908c44, 0x798ec45b8e8046f5, 0x31cf3d459ce2ae5d
        .quad   0x0a277f327e2462eb, 0x8f03cbff7bf12a3d, 0x71dc7658a82cf3fe, 0x4c4b37abb529dfd6
        .quad   0x45c881019df74947, 0xb43d264ab9b44962, 0x9d6b71c5e5d3aa1c, 0x43c776e92969f205
        .quad   0x44d3335d14a53266, 0xdf71ed2b02c152c3, 0xbb431234c24775e0, 0x269275a6c3278540
        .quad   0xb7d94dee18bbaa56, 0x348e156d93a0aecc, 0xc9ba13eb172bb118, 0x340a19f61553957e
        .quad   0x359b141b01d078c9, 0x7d01dc7db48822d6, 0x65b3a29c41e2265c, 0xd200db53fda787bd
        .quad   0x132493d1def4bc7a, 0x07bedca0a64349ad, 0xa57cdfa79ec0aa0a, 0x4a146c2749f20abd
        .quad   0xc2b22a11f174cee3, 0x97e2b587b2827c0e, 0x9c2d3882db21dbd1, 0x1dfa928e4cc2dae8
        .quad   0xdba171c62b4c5ff1, 0x7413796e7fe5c194, 0x3fd86240bc3cdbd0, 0xaf9343bdaf21635d
        .quad   0x016883d4e5acea56, 0x4a2ab5309b3067f9, 0x9fdfbf24c627012d, 0x6e2dd751af8e8b1e
        .quad   0x50b7248c2530a033, 0x94e6189870aea70f, 0x63724705aa34c511, 0xcb6d08e634c5f6e2
        .quad   0xe350ac7ed7adcf63, 0x67ededa3b5beae8a, 0x768fa7b002f06796, 0xc359e44272e0f197
        .quad   0xdaea3b46d0a3fb94, 0x85c6bd11dc8b58bb, 0xbd5facb82d97163a, 0xbb26bf2f38bcb84a
        .quad   0x34b730e949886e3c, 0xc1e0341e14fb6713, 0x4cea07675f9eff7d, 0xc86dda65890ee915
        .quad   0xbb81999a658b6621, 0x953a2d26dfec4715, 0x375b6751c63dda88, 0xbbb0eb6dfadb77c6
        .quad   0xbef9b0b1a127cb0a, 0x198226f3b91869b5, 0x62b400784be5f7ee, 0x83f81d4aa946ba0f
        .quad   0x7dccb74b34d0dc66, 0x489eee66cc39fbb1, 0x37d44b6e249c0371, 0xe468805845d5d744
        .quad   0x4c59641d290cdb7d, 0x831ac599eb11dcb0, 0x4cb7352c9838d583, 0xf8bf1c125997a12e
        .quad   0x12bb27b4a8c2f789, 0xf693f4150285a165, 0x677fef7aef02c933, 0xb8ef20b62e0d4552
        .quad   0xe6a1363124b64bd3, 0x88dd9a6ec6f940be, 0x07c0ce785d6071b4, 0xfec45ffb136fe2a3
        .quad   0xdc5b2bdaf3c05233, 0x25f0150aa9dacd19, 0x40266cd5fd31408a, 0xfee64eb61f1b3be9
        .quad   0x2cf2cbdec703eec8, 0x0c7d2144df1ef4f4, 0x1b6a391bc4c1f180, 0x0fbc4ad92c3f3074
        .quad   0x7ad53df9313977a9, 0xfd0e42d6c347d211, 0x61aaee1fec719386, 0xe89ff5fcb14ceeb5
        .quad   0x5ab936273c0941a7, 0x5ecefbb46ec0b456, 0x21c8d551276a324c, 0x128cdd687fe9fdc1
        .quad   0xd760c1a87d1145c7, 0x0a94948e68e3d00c, 0x84938064920a7be0, 0x364cb62617c29466
        .quad   0x658bca0f1927b5c6, 0x80227bb3049802d8, 0xb0628a79f5ea06fe, 0x2c415318dff4f6b9
        .quad   0xf4c610d11193f24f, 0xc9ebd444e863618f, 0x80a8332e2b8b026c, 0x6d44444ed46063d8
        .quad   0xba24b0f79459e866, 0x084b67b7785e9df0, 0x37d294954ed32f36, 0xf255df6cb65240f4
        .quad   0xe48e3702713e21aa, 0x60bd4bed092d2025, 0x42ade95ad32f33af, 0xb7d3d8bbebc38088
        .quad   0x4cee59b466e863bb, 0xa475996c20a92ac4, 0xf2e24c9f398d6b79, 0x0a13759bf3112b80
        .quad   0xbd3a4a485e3f78b1, 0x4bd173691fba828c, 0xb5944cf22e2cd4c5, 0x2bde321274aba501
        .quad   0x8cc34abb12db47a7, 0xd3ab333d35580371, 0xf16960ddfc7f75b5, 0x0d4f17b0cccb14bd
        .quad   0x8fa28be4647da2a0, 0x73ec0277907e08b8, 0x796de39a9c2d5d8e, 0x6e429328fd7c2989
        .quad   0xac63752f618e3f44, 0xef7adc60d8c11d81, 0x29c34c4a4ade2d0e, 0x48b37ecc32aea26b
        .quad   0xd646702e7d902bac, 0xb5312a1c67d241c8, 0xab43d1b581f8ff02, 0x838a1db5ab953047
        .quad   0xeb92e5e80a78bee6, 0x37e7e7aec79fbfa0, 0x1490d36c8ea87b66, 0xa8a69c99707c3dfa
        .quad   0x0e3cf6eda2590f36, 0x875192eb62baa386, 0x349fc7187a304388, 0x285d96622577de84
        .quad   0xfa2d98494e4fb05f, 0x9cc6f021a4012e79, 0xfc95e3e243e5a7df, 0x44e207c0840fa815
        .quad   0xa4bfdf45d4b62d6b, 0xc9fbf00a1f036442, 0x21bb0795a7ea4213, 0x70355ff27d19add9

// Block 3
        .quad   0xee7f2c0a441a07b0, 0xcb3ff7d2ddea9a78, 0xdda949322b44fc7c, 0xf99073d3a97e7048
        .quad   0x778066ff7777ac81, 0xa14ad9dc95bba8ae, 0x0b0fc341775e07cb, 0xdcfdb83206d11159
        .quad   0x20a50514f57eafe1, 0x776c51b3357d66e6, 0x428fe3ee8eda8b92, 0x9fbd87fde87cfe53
        .quad   0x5c0a26f2be6c8864, 0x3e5536bf8f7379ae, 0x3fbbb293a625229c, 0x0b3f933b8fd454bf
        .quad   0x664755b3a8273489, 0xf6ab555a249823d4, 0x8721d506a7d9527c, 0x6d836ed93046bc9a
        .quad   0x46c74c50795bb1c2, 0x757e2d0cab068018, 0xda8ec375a71b5a17, 0xc7b823a89045dd7a
        .quad   0x48f8cc28897669ae, 0x561a100d2c488949, 0xb3a119ffea768bff, 0xc87a430fade8c055
        .quad   0x3b3c52844b783413, 0x4bb9b97cdc50f4fb, 0x138ce6137542c650, 0x6ef3c53e410c18fd
        .quad   0x0f462cb7308a90c6, 0x3029636fec26d5d6, 0x25c7bf938128e4c5, 0xb465cfc1c7a9f286
        .quad   0x6c7b434989ba6d20, 0xad703100159e8cfd, 0xdaae43e209b38924, 0xa54d943bc2fb0288
        .quad   0xc00dacd308842b1c, 0x6fe2a6e7c58f879c, 0x47dc4c6c7e748e0b, 0x54c17d505c0055b5
        .quad   0x1c128a3c9700caa1, 0x6a23a62431574ca0, 0xb259b72eeede9c4c, 0xf7acca3c7a92fc08
        .quad   0x843b3c24a3b4df1b, 0x70e18d6fa7666bf1, 0x737de954b9912a81, 0x32bf7460a9893c86
        .quad   0x726b2f3365cf25e9, 0x5454e35307db6ba7, 0x0efe1feff3e2e47e, 0x03da19eb473e8bb6
        .quad   0x4287b1836f9ba1c3, 0x5d8db9d563fb8a9a, 0x75855c440eed3a2f, 0xfe528af13068f87c
        .quad   0x357a3f7dda33fceb, 0xf911b3a1b19c724d, 0x7edc1cbd170324d1, 0xba5eba394b3daccf
        .quad   0x5f3988788a7a4670, 0xff2fb15d69b52905, 0x373c76167620ccf1, 0x0e5e272f9d9d2b17
        .quad   0xc25a0222c22808ab, 0x0b71cffffee7269b, 0x82b8a11af6c177bb, 0xcd51b9fbb104e717
        .quad   0x208bed3540b75563, 0x2c2c3d67a02897f1, 0x92706e639d92176d, 0x6ecf269b0270c29c
        .quad   0xcd2df7cc06f4fa68, 0xf7e9da83aa191662, 0xd85a60e9d081b950, 0x1e597857a59002c7
        .quad   0xcb2919be05458d80, 0x530a93dcb49c006c, 0x2ca88f6399735604, 0xb65671d21d20c4cd
        .quad   0x671302b3613015b5, 0x70e6e8a64ba6976d, 0xaff2cb1ffa689e75, 0x4df96dde0b6bcf14
        .quad   0x90c82ba35b19bfb2, 0x4efeb4104a8765fe, 0xe9579424f075e5fa, 0x0c9d9e26b916c843
        .quad   0xf9b61e60c9ccc958, 0xa751bb57634ac71f, 0xa0124169c3eb4c96, 0xfe535ae6a3b7f6ad
        .quad   0x15ad441762ecebb8, 0xa21cff19a7d5eb78, 0x00387241fc52700f, 0x72d1296fed189423
        .quad   0x5182197f2c691a44, 0x7c46b0feb852c428, 0x1e7a659f5b02fde5, 0xc73331a880d58dac
        .quad   0xc00149ccaca3ad59, 0xfbdb3348c609de1e, 0xac0bb21eb139ab5b, 0x23531e1365e7f51b
        .quad   0xcc4714bbca45355f, 0x8f07c1eca70cff17, 0xf249baa29c756cfe, 0x22dfcbfd285106d9
        .quad   0x51293bcb70e0287a, 0xb5608bea8c1d8950, 0x3b5cb6a04fc509fc, 0x6ed98580e79826d7
        .quad   0x3dbcba2100cad4af, 0xdc6ff36b913e971b, 0x6964e52d9478eca6, 0x7a2e8a60b7eb965b
        .quad   0xc5de893616b39a8f, 0xddd92576d9226273, 0xca0bca6dd9734ff9, 0xd35b2e0033418674
        .quad   0x6c5b674f84d29b2a, 0x53dc9592dc0055d5, 0x7a1599fc8c03fd27, 0x426ef86d725383eb
        .quad   0xd9c923b19711ba80, 0x182debe140579791, 0x90f6d123a751dca1, 0x5c1d142064cc3c84
        .quad   0xe8b87ab4a36ce753, 0x79a2fd6718c40b56, 0x2b699532594c7833, 0xc523beae035f8f35
        .quad   0x277886bbc631692b, 0xb9324311ff7378a9, 0xd6eaed77fdd58cac, 0x88a88201b933f293
        .quad   0x9a18c511d3df51c6, 0x8c9d4504496f5d29, 0x2064bbc006dd8a8e, 0x0eab7f2f8e907504
        .quad   0x63bd871f69b06459, 0x745b13cc1b0f3412, 0xc8dfe91f4e91f8f3, 0x04bb191e44915b21
        .quad   0xe246509bc267f5fb, 0x601ffa6284ffa4ad, 0x330d098a341f3387, 0xf1da8246b8b38fae
        .quad   0x5dd53a2aa2e60bab, 0x89d455452ac9c5c2, 0x1ad9c70413c29541, 0xd325fb4e2ddcd2ff
        .quad   0x3a0375aeee002b8e, 0x23ceeedb527800bd, 0x6e1c81872654e771, 0x05e74ee01142d790
        .quad   0xbb21ccdfef16d9b6, 0xb1aef9959741efe9, 0x46ef8ea31f8ccd28, 0x416b9ab7d90be2fd
        .quad   0xc8abcbc863515410, 0x09b7d804a9f5451d, 0xed730261b858df9d, 0x5438ee0866d56bcc
        .quad   0xff682224e5019670, 0x7df996ea97dc9c17, 0x37cb56dbfc923616, 0xde5366d7b432066f
        .quad   0xb5825a1f8d5dde17, 0x988a481863b64433, 0xa7981d9020327718, 0x35a1b9788312f92b
        .quad   0x3990f09370f0fe8b, 0xd19d392be73ea5fd, 0x60ac82db7083b639, 0xbc2a7598cdccf449
        .quad   0x4e8288852d18c5e4, 0x6d147e4455603f55, 0x02d75029bbbc3392, 0xe73c044ebde65f0d
        .quad   0xdc2c80d3bc6318e8, 0x372e236313fac83e, 0x2b7adea5612cf933, 0xaffbeeb2e16fb4a8
        .quad   0x47d0d776aace8f99, 0x3cdee14418af73de, 0xf40fecadcfdfaaf4, 0x792f56a9ff7a365f
        .quad   0xd280d6f41f581d63, 0xa377737d4e5f8178, 0x1a9bd0b12466a252, 0x9e88947f63c0afe3
        .quad   0x3f72a69a2a6d194c, 0x654b58ec90bc8c32, 0xf6ea2abf9e4cb3ab, 0x9263594e7d0458c7
        .quad   0x30b0cc71ebb1c153, 0x521c1ecc81374bfc, 0x8629357a8d8b9d6d, 0xa1572550ae15b559
        .quad   0xb464ca13f7b01705, 0x456e6792b9ab7e21, 0xbbb4bae7c2153bbb, 0x30f0357d77723f0e
        .quad   0x9aba02f99d82624a, 0xc0a3a9820167225b, 0x6f4b2d33d6f6ca1f, 0xe3dde0f7ceb5eb97
        .quad   0x11bc5cb37c78a29b, 0xff5701ac32c562ed, 0x80a13bc1be3f2d6f, 0x72dbd310a8d8ae0d
        .quad   0x837db99f0eee612a, 0x6f59f37c7fe39ae4, 0x0171a8ed8de38872, 0x9db5f8784bb3e50b
        .quad   0xeb9aa6f593c1e9da, 0x990a243f0fbf2a58, 0xab1cc6705d005b28, 0xa07fc25e518bbd4a
        .quad   0xe80f478aafae895f, 0xc35dcf1abe82d8df, 0x5480922e8fc67e80, 0x03cd5fec1260138c
        .quad   0x470261a6ad09d5da, 0x3cd8e48a8d9a12eb, 0xf025400fc093e7f6, 0x8265bfd8bac05959
        .quad   0x6055166824f19b20, 0xf868630c2b110917, 0xfa3ec7058ac464c2, 0x5d4f2325badbbee2
        .quad   0x848d19d17b369be6, 0x99fd16b4e2fc9ebc, 0x5ccc48fab079af04, 0xc7edc7fe7db83c93
        .quad   0x6d2d3fa5424dd422, 0x043960732551aa8a, 0xaf80728926cc0225, 0xd1eefd9e229644cb
        .quad   0x5e1609d8fb9b07e3, 0x91e92d2299b35e4c, 0x99db5dce67fa1203, 0xa0dcab456f3256e1
        .quad   0x1ea171b9d0620c45, 0x9a5d5684941406af, 0x935817b5dc9aba5e, 0xf1653a049a780dc6
        .quad   0x5d519031da348649, 0xd40ab00ca5098274, 0xb96b7dee1c0e5347, 0xa969933b0e998878
        .quad   0x989f18196a6283c5, 0x9cbf6ffaaaea04dc, 0x40afaed74676ef31, 0x650802db2d269d21
        .quad   0xe195d5d385d464d0, 0xd3b2dd6b497eb484, 0x1c1dbac4fd52be72, 0x5ed19854e9f88481
        .quad   0xac994464e1e423bd, 0x685af21bebddf38b, 0x663a6878d89007e5, 0xffa069195e9995bd
        .quad   0x9753130e14c8b368, 0x4b9c866648bb8537, 0x1637f053e9022703, 0x1dd4089b11154fb7
        .quad   0x37e946f90cbe8df6, 0x5d4946aeb7a0e98a, 0x484c0156295336f4, 0xf57d70d6eaa12110
        .quad   0x6b27e03f9886dd5b, 0xefe352ec182fb039, 0x0f3f611d5b9a6935, 0x6fe0da01b32e1da1
        .quad   0x71296f0ed859bff4, 0x2bbbb56f59239003, 0x767eb87608a25a14, 0xe442ec66daacc72e
        .quad   0xdd188a4d2f226e4e, 0x38f8e8d8c1e1f4ec, 0xa47ed6ed81eba9c2, 0x9a5be8cfda8d6ed2
        .quad   0x2ac1fdb3fa55724a, 0x39aa42cec7e79ff1, 0x75538fb23f19905a, 0x2824f076f1d2b69c
        .quad   0xe767df592df1e99a, 0xdb1682cc28968cb1, 0x86c025fc1835b748, 0x3a16da2cf16650e6
        .quad   0x3bfc626ba1e89ef7, 0x975b3d3014df8463, 0x0eabe9524063d2ff, 0x8c8bb28c3858a647
        .quad   0xdf5bb4429ea112c3, 0xab4844bcbc44a789, 0x91168fe4cfd8e6ae, 0x380a7a6ee6e9d1cc
        .quad   0xbdadf02b1eaf467f, 0x18b14dea82c835a3, 0x19c7485fd212bd80, 0x0217fc9f7086228e
        .quad   0xdde6e7424d23a347, 0xf1e5a571020816ee, 0x2d6aa27babf5b9d9, 0x92ecea292166ef66
        .quad   0xd19744575975a187, 0x86fdc397c0044742, 0xc1c11bbaba13b7c3, 0x30264686b84cef80
        .quad   0x5c4124e69defda5a, 0x54c5093fed9f90b2, 0x0617dd43dfc88b31, 0xaef743703475f89e
        .quad   0x0b682e8cdbfdbcdd, 0x36cd0f8a130174ad, 0xa13d9f99bcf50e2d, 0x760bfe1666b0358a
        .quad   0x3038b59c4056c526, 0xde8853f1514a7c24, 0xcf0459c27946612f, 0xab28ab3b8cb0f29e
        .quad   0x959bebe2c4e95189, 0x4b0f628070f264f9, 0x4de69a71e4fa645f, 0x4644dc90383b3a14
        .quad   0xfe78089db6b7d04d, 0x188a30af84c283be, 0xe838992da81790af, 0x54c449b09a10a1cf
        .quad   0xa0718278f13f1dc4, 0xb6836bb3314959a8, 0x831262748a30eb03, 0x10328adc613766d5
        .quad   0x88acc4fd6ce55f5c, 0x79c98e17e19d443e, 0xd375b35f650d0305, 0xc34ce5356995187f
        .quad   0xb8a98377d0605d0c, 0x30fe919f1bc4ab9c, 0x99d848228ddf7d53, 0xbd47ba2b6fa8e7a9
        .quad   0xa02573a761a31249, 0xcd75360c44c4230d, 0xde50f4a59d8c61fa, 0xe07105d905322cea
        .quad   0x0a27e7443cb51fb8, 0xdf02bb18f0efba43, 0xbabed1231e96d7e8, 0x412016b11a314311
        .quad   0x69e3b27627e9c2ee, 0xd903825914b8b120, 0x3cf02a832d0e710a, 0x18a23f0c86f244e4
        .quad   0xe2b9b7b68026e58e, 0xc511871a2cfc5e9d, 0xa570679dd85c3dd2, 0x57eb7202b42723d7
        .quad   0x205a71823541f405, 0x5e4c278fac7420a5, 0x17ec962e9b40c66a, 0x8c751691c4b53b4b
        .quad   0x284ad76a545bdd29, 0xe626e63a8a1d7f99, 0x723482873254b3ec, 0xc7b9fd9acbb6003e
        .quad   0xd2ecd634c729f2a8, 0xca01434a3452ece5, 0x85e392022d1d8a38, 0xcc17c04776664679
        .quad   0x5c6eeecf0f71ad28, 0x5688d138794c022a, 0x57fbae0f9472e61d, 0xe6c6cf7b63e707e6
        .quad   0x7519a427c846a5e9, 0x4e13446505dacd15, 0x1564faf35e53431c, 0x6b3ec4345636849d
        .quad   0xc28131770963dbe8, 0x5440edc7b75b8e1f, 0x1447fbf043305f67, 0x31f31fbff343a39a
        .quad   0xa7f137ad9aeb70d7, 0xc7acd8b721accd71, 0xe79e971c0cdecab4, 0x14ceaf02e66ded0d
        .quad   0xd61207f6686d4e11, 0xa84a2e861713eb22, 0xc9249192749b1c68, 0x5d3e4adf2d0e9b56
        .quad   0x006c1542c259c4b4, 0x9054548f21d136b5, 0x708929ab9bf61f19, 0x61736680e953ac57
        .quad   0x38220d7bae6569cf, 0xb0fd4848cc452598, 0x2e39a3845ae6a50a, 0xf7ff8ad401e962bc
        .quad   0xc9b778eb0812e972, 0x733d375eccd37258, 0x1ef51bbc0d5750cd, 0x1fa9005363e87128
        .quad   0xd2a1b678ef8ba7ec, 0x3aa55a27c35585a1, 0x74257a88c46bdf9a, 0x88379479b2fdcab6
        .quad   0xe4e3dafdf7205dcb, 0xb7428826edba6354, 0xe7a30994d92700cb, 0x8ef04cdbc20551c1
        .quad   0xa47911f8ebbd7726, 0xbec862658855fe28, 0x344534f588cfdde7, 0x309532fa7e9acf1a
        .quad   0xad41a4735856a490, 0x29fddce99537e467, 0xa127dec68b31971e, 0x31dd27d0d7127c5b
        .quad   0xde33992c5b9a29ea, 0xaa8d962c60661b75, 0x066936b5c6c3cbfc, 0x88438f0c59147658
        .quad   0xa6243396c528fa9d, 0xf324d06342485500, 0xae7f827cc5de94e3, 0x74f689e2de7b5867
        .quad   0xc7f1852d40a4edd1, 0xa49ad4c8adcbc8fa, 0x33485a5b86805cfb, 0x238f207e73b7c590
        .quad   0xc7f27b657038574c, 0x422049e112956261, 0xd7f21acad43359f5, 0xe76fe1ba219a8b86
        .quad   0xc48eae3116b2b078, 0x8cf4353b712143b5, 0x52f0c466651a3c54, 0xa8cc0f6b33959e05
        .quad   0xb12e25438b28f06e, 0xdd1db6907add4fd4, 0x60fa5a5b9481e819, 0x5e5b9ea224897ad7
        .quad   0x5b7b16b0e09012c4, 0x3696647b2aa65d3c, 0x6a2a944cf7b8e4ca, 0xcab44b6b7ac65979
        .quad   0xb2935a54185657df, 0xf83aefbb02cf89e6, 0x8ecc0ed769f160bc, 0x449c6b1660144414
        .quad   0x1953091764a8ee2d, 0xdacf8a0c84a6ad05, 0xbe5b85039ce0430e, 0xcef87032898afc7c
        .quad   0xaa282ae27ae27f7d, 0xf691bead393684b0, 0xa94178d729a74211, 0x3445ce3d7ce50ac5
        .quad   0x16088642593de875, 0x8abac212188a9faf, 0x41f6add29d65d5e4, 0x149f75de03fe484b
        .quad   0x146317d118e8f1d1, 0xee93c97aba4ee9e3, 0x02e09bbe68e99b3d, 0x43f85e562d059013
        .quad   0x39b0de892e6e3c88, 0x81d72d93bc77d2c9, 0xf3e5462fdfc4b3ce, 0xd9818c52f422b3e1
        .quad   0x4d5d2efbc2124fdc, 0x00d1e784ee6b51a6, 0xf8453a72ebfff1a9, 0x38288c83268a12fc
        .quad   0x958452840c981cd3, 0xa8b5895248238663, 0xc473dc478aef6cb6, 0xd7fd29d537116791
        .quad   0xf3ccfd2fc7e0e98a, 0xb7b32ef79e6118e4, 0xfebaf68c08c7d5ff, 0x07a344eadd3bbeb4
        .quad   0xf776b0c9c8d90a83, 0x2c37610ac86d3ce1, 0xc99781aa850a3520, 0xd4917ece87454e2e
        .quad   0xa6008b746bca5070, 0x790128014e1da37e, 0x87a9ce1d31063b27, 0x95ee2ca18b517968
        .quad   0x59e64b643ea86d58, 0x06440720a031e149, 0xaafc2900af7d148b, 0xfbb7b08f2d6e6e9a
        .quad   0xccadf83a73cc601a, 0xd2189260e3338091, 0x6a9f2970faaeabc2, 0xd57f49f8981fd31e
        .quad   0x97ac24df03908a47, 0xed606236998dc1ef, 0xa07f57baf6994b75, 0x97d68afef0b09db1
        .quad   0x028a9b14b7cb9243, 0x87b0fbca1b743c21, 0xb0c877272a9f1ba1, 0x71740b8f39905809
        .quad   0x00d27fabf18014ea, 0x437dc7a0e7c48293, 0xd7a49c9a91407f85, 0x12a19c15c6cc3bf8
        .quad   0xb88bfce7a09db147, 0x6873bcced51cd1ea, 0x3b38d71388a6c138, 0x90e7d5dfa0c1898e
        .quad   0xcd290255b477f597, 0xc147d82d5236ac75, 0xaf41e0ef90d30220, 0x2470f6b4caf62daf
        .quad   0x212734113191cc83, 0x38a01317ca9ef741, 0x7e4656943e98427b, 0x406f83fc98c58218
        .quad   0x31d27c3bc787f3bc, 0x828b1ed394d32521, 0xffcc9ae2c9577d7c, 0xa608e250a2f3dd55
        .quad   0xedf8ce6599724965, 0x3d9ce815f400a7a0, 0x2c5f65672930f42f, 0x2f8005ed5176b699
        .quad   0x115d74d09daa1d69, 0x0d7c5ea29908a36b, 0x8eb1b5c0b302c880, 0xba7dff7fa04bbc10
        .quad   0x48cf5c6189ce3528, 0x2caea229e6d6aa1d, 0xbc7e7074fe9cdb8f, 0x72acb87bf6be3293
        .quad   0x85a3cf30f1dc4863, 0xe60b9cc23c5de773, 0x336b6389b1b2c802, 0x01be49bbcd72b748
        .quad   0x84d8e47cc6d63895, 0xdc307face5750444, 0xc12badc23825c111, 0x21fedf24f22483c7
        .quad   0xa6b29034b473fb2a, 0x6982d55bf35e8c51, 0x4d80b3d627c741e5, 0x5f0de4220662f276
        .quad   0x9fc6b4d34cd204d9, 0x3068b3ab13a8f641, 0xa02549e96a0bff09, 0xbd967e0f685871f5
        .quad   0x5c16361462c3bcb7, 0x20b9ebee9cdb987a, 0x1a0d9c228c57dca3, 0x546279b5f2cf550b
        .quad   0xf3552475ff1295b4, 0x8d8722b5cabed2c4, 0x20573f8cc02266f7, 0x08a06efba2c40467
        .quad   0xfe98bc0609f11899, 0xb417c000e6fb5298, 0xf70921148330bc71, 0x991c925d38e35b87
        .quad   0x4fc9f8d77806fa6a, 0xfe4fc35219fb7f93, 0xf71261df80db2565, 0x37b7f1a477e62a14
        .quad   0x54da0f6ef4579425, 0xed11020bc3ec4357, 0xe3160eaaaa193909, 0xbd797fe8648dd9df
        .quad   0x02d6b38caf4b7afe, 0x589e415f51d7324b, 0xee6d7e305c3db2d4, 0xecbe341e799e7731
        .quad   0x0e2ffd79edb3c9a0, 0x70612a671db67ca2, 0x0fd136e54af70cdf, 0x80c0909cc4949fd6
        .quad   0x2b5179d9825d4419, 0x182d4888e90d77ba, 0xfe602d6dbd5139f4, 0x194ab28efb077ecb
        .quad   0xeb927c89a6891b8e, 0x64bf09479f3bfcdc, 0x6ea6734116f472ae, 0xa4e04eba6a6406e7
        .quad   0x449e374f32b7043d, 0xbb83467ec27c609f, 0x293c513e4a76fe7f, 0x07188bb94cdc04f3
        .quad   0x2d501de9f689d456, 0x28cea6de87649056, 0xb8e3cb22aef4e9e3, 0xc11579fcd5281d14
        .quad   0x1af83f2e145fac9c, 0xa11c0f5644d6038c, 0x2bfa3ec571b937df, 0xb06d01952891d371
        .quad   0x4e9d24f909c442a6, 0x6b4077e09ce8b037, 0xfec1b2e0270506cd, 0x1c191a414c647822
        .quad   0x7d48d6b8718ec261, 0x4e64eeb9e6af4d1f, 0xe1fcec2e6617df62, 0xbccbf96690f3c399
        .quad   0x0d97f2fce519e27e, 0xc1994b505083caf1, 0x2f500d31dfeade74, 0x3520fdb7d275c266
        .quad   0xd412f21fd1af7bbb, 0xd548cb85e615ecf9, 0xba8f190d034e9f1e, 0xe3398a8f7271e90e
        .quad   0x709dbee11928ca50, 0xaf15d6c86c383c91, 0x6ff0f0fb073d0613, 0xd222751f766095ca
        .quad   0x60b32bd4bd4a2ce9, 0xc6e05ec7f85b6233, 0x4510561c4b790c2f, 0xe679951b5bb88a7e
        .quad   0x3f42cb6220184eac, 0xaa0c7ff6c39fa5a7, 0x1da5cba93b2b719e, 0x2dac0ee863c441b3
        .quad   0xfab3df4ce1ca23b5, 0x7f8be6fdc38bf48c, 0xaffeea064f3646cb, 0x79fa36ac893d1e4f
        .quad   0x45209cdf21b32b44, 0x1fda38b7af97f833, 0x8be8b6e955f4f2df, 0xfb3ad31d93e5b803
        .quad   0x3cd5dfa2d8dc0501, 0x16c2a5c944201a8c, 0x61056de774106fa4, 0x0156119e956b651d
        .quad   0x01522cbe2c406586, 0xbf916ca166005677, 0x3d499940ad07f58e, 0xe236938193636c39
        .quad   0xe0ca39bbd0f631cd, 0x2fa279090b90e368, 0x6ae8bff23b7a905b, 0x77f915daeb49c26c
        .quad   0xc81b524cd154c1cd, 0x84f3ee27924b134d, 0x01df114f0c6c6c86, 0x1614bfb8e5d1ff0e
        .quad   0xa1927c657c09b5d3, 0xc1c251d359dfcf88, 0x7cd5ccd3aab47b36, 0x3f2b0d39053e24a1
        .quad   0x25234acbf67f966d, 0x1a5a803499cee083, 0x6baa476a0c6f2c5a, 0xff7115bd07b2fc4b
        .quad   0x8a220f84a8f5387e, 0xdc566c62a3152ec0, 0x9c83172447b92396, 0xee3b3a48d270addc

// Block 2
        .quad   0xea9e6048547ae412, 0x651d4a758608312d, 0xd4c51cf8995c67f3, 0xfa11247f60f5e31d
        .quad   0xe6efe0890b905de8, 0x33001d750f202227, 0x252bca1e7e394445, 0xf000565d34d8a816
        .quad   0x11815b34dd082d11, 0x621fe738ced86a55, 0x02ec6e908bc73678, 0x05cd46251fd9e7c8
        .quad   0xc645fd6ada777d77, 0x400defb6f39279eb, 0x146eba01c2ca094c, 0x14441bc6a03cf1aa
        .quad   0x65876060827ba1ce, 0x00b9a79545329af8, 0x5c356d8bb7505df7, 0xce9f1c55abba2ff3
        .quad   0xae09daf2b9cb73b5, 0xad2ff95cead89df9, 0x708dce21878bf8e0, 0x7e816872e23a920f
        .quad   0x205148b7306f6377, 0xc7e588e48c43aecc, 0xba7388020493dd74, 0x86867aafa65112b8
        .quad   0x704ebb3d0fcaa584, 0x124df74987a31761, 0x0947dd84fb717cd3, 0x36208645c7555031
        .quad   0xdab0f9ed8a33d2f5, 0xb5b5f4cb46d6b1e0, 0x794cbd6e0e89c177, 0x00c6565a6b406250
        .quad   0x6a4c1fbb91c2b5a6, 0x90d0cb27bc303e68, 0x75a4db565860fbbb, 0x9d64db756a4a4c49
        .quad   0xc03aa556643db505, 0xf35c89e8da67ba29, 0x1b8461235ecbda41, 0x63eed2c6e32fb59e
        .quad   0x1d549d8f1bef4c7b, 0xec947b92704928dd, 0xa38d8338fb79b7c6, 0x62cb2d8d5fe92c64
        .quad   0xdb15a45115e2bea8, 0xa26d583191bea677, 0xd447ae83df7d470c, 0x50fbc033507bc7bb
        .quad   0xb7fdcb16ad041331, 0x5bee93b69fbab54f, 0x01bb5df42fe19a0b, 0x323fe467ac455590
        .quad   0x5bf3dfd69254f9e2, 0xe7efc9af957212ca, 0xdcb04e3823126fd1, 0x2be68deb2556e0d3
        .quad   0xce3fd42b45cfd9ba, 0xecee54ff43142cbb, 0xd61a86173d85c223, 0xcd51ecb67275b3ff
        .quad   0xfde207319dab5083, 0x6c218909151ede3c, 0x7b5131ffbb09c7e4, 0xcbda43bb5eb7353f
        .quad   0x0afe2b77f7660f3c, 0xdf35e086559bd9f8, 0x385f11e0c6f050a7, 0xe6e1a3c355cecf7f
        .quad   0xb71616968e232ef8, 0xe69bcd7ec7f370ba, 0x2c3d95114411029b, 0x6e0b2f48312a7921
        .quad   0xfbeeb2077f878d68, 0xf5080db760ef95a6, 0xd7721bc199c294cd, 0x5a3f2786a4b1d378
        .quad   0x2444c22afcbd5ed9, 0xb86f301b40f07b75, 0xc24446efc526b165, 0xcf27d178b19d39cf
        .quad   0x5fc310ce5be85029, 0xf3a9fc551a2b275f, 0xd2ba6d2d04722eac, 0x53f704d383d42303
        .quad   0x24bf0d57b5b58565, 0x4f9cac7193f125ef, 0xc92e545c877a9645, 0x0907cf42d66801aa
        .quad   0x2d205f1dbec0a889, 0xe8755fa7a8c87afc, 0x399751c4face2bde, 0xb3a755a7a8fa90ca
        .quad   0xc4da81be092e236b, 0xb8b08d54ee5771d2, 0x11d06cbffa0ed100, 0x1cbc2214af8619f7
        .quad   0xe9b56a59bee83706, 0x7150e98b6d4fdc75, 0xc295466a20ff59cd, 0xa4e44649855aefeb
        .quad   0x4fe7bceb58735b95, 0x6901bf88457ba201, 0xd1215e333fe1931c, 0x2897e71206616053
        .quad   0xd4f6bcd07ca0495c, 0xe5f51aca7c8ba40e, 0xe644b97e373e4256, 0x8ea1e735353937ce
        .quad   0x9088a170cd9cdc09, 0x0b72e7178113f873, 0x5e3d8790ed334d19, 0xaecbe1aaf12a9b95
        .quad   0x3aa5d07e8d844d8d, 0x9878d272ca9ba30f, 0xbd07c9b1cb246235, 0x8266a09b0a24bd2b
        .quad   0x9341bf6a0b06f43b, 0x744937800bc02633, 0xa5b86acd8ce6b146, 0xd367a34f2ca26673
        .quad   0xc05fdab014501f1d, 0xa7453655e65d61ae, 0xe6859063cd1386aa, 0x3322e9f9f8ab8935
        .quad   0x53eea7bc59882951, 0xff31019c21857323, 0x6e3949e1724dfc9f, 0x5ddbe41ca0591c83
        .quad   0xb727dbb1c48c87f8, 0x0cd0e95bf267d25f, 0x25ca9ee542ff1025, 0xea8bc6dd4dd228e6
        .quad   0x1f7d17526b0c01b3, 0x620fe83717276f50, 0x92ce5f5d3d613a36, 0x6fce939255a4c314
        .quad   0x3e29ad7d65980e2a, 0x2f23fc19d891742b, 0x612f5886399e14f2, 0x87c72dce85621eec
        .quad   0x4539ce395d93edcd, 0xd067cc1f4d2e84b2, 0x06df42bbc8e1a727, 0x2dfaefdbb2b10b7d
        .quad   0x1a5b1d1916be3bb8, 0x3297f222443b7c39, 0x17050f3def141330, 0xef17a70139234bcd
        .quad   0xb93109e5c740dc63, 0x3dd664e04b49fcbe, 0x2469ebe0f7a23db8, 0x895a58a3ae60496b
        .quad   0x2f90c4e52c5ab6e7, 0x1fc30c91cec7449f, 0x5fd97fa5cd73740d, 0xd8db33ccaea4150e
        .quad   0xee362c9fa8313547, 0x82e7966b33e912f1, 0xcbc683017a77deda, 0xd1e5dbc0d38b8822
        .quad   0x3c668025df5e8fd4, 0x7ea650f31ea3e5f9, 0xbf0c992bd52fe376, 0x67a4810f9f21147a
        .quad   0x8552a244d2249886, 0xdd7577aebff8ff8e, 0xb27ef69e413dac10, 0x3b619c479724e8e7
        .quad   0x3c8546c7c1187b86, 0xa71c368453a6bd7e, 0x3cae7f0729b30589, 0x8feeef518fab5704
        .quad   0x875a08e14edc8658, 0x052a77e098fbd7f9, 0xc547924486aabcef, 0x40a3ce42b78f84d6
        .quad   0x7851fcc9ecfe9411, 0x58838f056bb846c3, 0xe41b6f736e6c85c5, 0xf10987e9196a6735
        .quad   0x2f07295bff8a2b34, 0x36015d74c5004597, 0x0b70ef6cacfb8e2e, 0xc5c268dbd61b0fe3
        .quad   0x043acb34444a4021, 0x988202b7ad7f8548, 0x3592943970922ca7, 0x64e9149f54aaf5f0
        .quad   0xbf87ef9e89fb958b, 0x4cfa7bd915a1119b, 0xb482ee04ab070656, 0xe469c0b47245133b
        .quad   0xc204f8c23935215d, 0x971f6898aa43931b, 0x0fa62cc4a7d35c3b, 0xcd2192ccf5193d0f
        .quad   0xa7408bc0e47a506c, 0xd0c9309c885f6985, 0x9177101a28cf4f51, 0x2e05ff82f91f6d7e
        .quad   0x82b39b2d4b630a55, 0x2bd0037dbe8da257, 0x5598a2a3fba8b955, 0xe4f8353e07dd61f8
        .quad   0x8c45ea688b03c28d, 0xf38d7f2c68cf6a86, 0xbbc5afd802c27f4a, 0x299fe03577c09d24
        .quad   0x6574231f8d638f7c, 0x87c83fa5e0211c99, 0x993515b0a0400f03, 0x71c40c9960dfddf8
        .quad   0xdabc66af58b77a71, 0xa983c3a0a08441ff, 0x1df68eb2f73711d5, 0x7e43aa216e12a94f
        .quad   0x8689163de90d6382, 0x1366c42c8a06d488, 0xe39674c8c931ee5d, 0xb150d4c10ebc2610
        .quad   0xe561665014079ac9, 0x8c8d7eb862bd3962, 0x22e2616601733fa6, 0x3edac8b92de818fe
        .quad   0x81d655f6980edf86, 0x91610816090dbf8e, 0x0dceb9e178698409, 0x49afc9ebd0569eb3
        .quad   0x6441d83a6ef86941, 0xb423ba3ff5da91ae, 0xf80bb5653c1677f8, 0x7ea50c814940c6b7
        .quad   0x7af857120e7e06eb, 0x07fb7ee26650502b, 0x1aa2e157fe1ea640, 0x5ff128c1a4635272
        .quad   0xc2f919d6cab75aff, 0xe58eebb413a3ee74, 0x0241e7127378a3ea, 0x37f70482eab6cd9c
        .quad   0xf7444898d52b4136, 0x949fee5acc1ee159, 0x402c142ca7d26a9c, 0xc90a47fe92295c66
        .quad   0x7d526702c2f5c18f, 0x1ab6fe618d0e9efb, 0xd756b8923707728a, 0x295d1071a81f7b92
        .quad   0xd925488fef5436e8, 0x762b90905ca6be40, 0x303aee53e6b61ec7, 0x76c42973c23365d4
        .quad   0x24549a08605d9991, 0xcbb08047461b6215, 0x4826ec881a82ccd3, 0x7c81ce891e909061
        .quad   0xb66b19ccb97e6bd5, 0xdbcaf90e02b8d688, 0x81ebee360676d16c, 0xb6410ef8fcd9bc2d
        .quad   0xcff63af4d76b7db9, 0x4b947d030673cbac, 0xaa193d8efe2bc4f8, 0xf96789ad4e1afc24
        .quad   0x384b0b0819d39a2a, 0xd8118c3591e8d61b, 0xa420e8d8d01b1c5d, 0xbc4af00745dd623d
        .quad   0xc3374ba7671e3d58, 0x32a8183040229449, 0xf66b9860230d7026, 0x8136e68f60e682e8
        .quad   0x8c1f2ecb7af46fb6, 0x190dc38dbedbc4eb, 0x06895a2d7ef17778, 0xbbaf1a12cf6be184
        .quad   0xe0fc8183b48c858f, 0x80150a305140879c, 0xf5a2655fb0df1512, 0x1c27ea5f82b40ca8
        .quad   0x140949da574576d6, 0x509d325ba4d6b5d2, 0xf7de3e9c84c386ba, 0x748f428ca051ea96
        .quad   0x5d001203aa08bcf9, 0xc6662b6d663b9f46, 0x0de6822e205b7085, 0x69d370b8b49809c1
        .quad   0xa9e7d924d4eb93d2, 0x0884c40e33a4e691, 0xc73d51fc44f305f4, 0x8f7c098e12996508
        .quad   0x4a37bebcfd68641a, 0x0bf5cd9f026734ae, 0x37ae45f3cc958150, 0x40a0a03b40936caa
        .quad   0xffd6c6c49764b644, 0xcc24d5b82d12053a, 0xe229612d8f10b27d, 0xc85a8f96249c573a
        .quad   0x93e8a97692dc5ec1, 0xaebc91a6e111d335, 0x48af7ff818326d9c, 0xa086df2f1bf5e0ae
        .quad   0xa4c2c62488ea4f19, 0x538c031d2efa86f1, 0x6a2c196fce819491, 0xeca9451616a61377
        .quad   0x550de5829ec00586, 0x2ee4d2201b00ccaa, 0x2fe62c657c8bc320, 0xc793e1f6f7166e80
        .quad   0xd292d1a9e2ea7f8a, 0x9e7d161156330136, 0x1afbbc872a4eaf1c, 0x687d3031a8da9c00
        .quad   0xd86ad11f10541dd2, 0x53d08f12b2db85e2, 0x0a2cd498ba181899, 0x95ddf53d411f434c
        .quad   0x19d9f55cac0bc7f7, 0x4b498978b8b7a702, 0x1c0e72a15464e0c4, 0x649bc0a0ee89f40c
        .quad   0x2ffe6149d619649d, 0x06888381b2bf523c, 0xf4ec3a1238f3a4d0, 0xc023c1dffa5a0d20
        .quad   0x7163105d098fdba7, 0xc9505e6f76bb6ca1, 0xa088fc2feff9abbf, 0x22154f6928629d8a
        .quad   0x61e6b71370b3e491, 0x602366f45984b922, 0xb268ebea47f9d20c, 0x3debb3d90e6b3d9d
        .quad   0xe9baf674730dd6b5, 0xc600bbb2f2893921, 0x97c6fec7145d53b5, 0xf07cd97039da04d6
        .quad   0xa97581e7bdc91027, 0x7756bb4f3c32f9db, 0x4a58259366f1b45b, 0x77997175eb4053c7
        .quad   0xa1279e3fad8a0bb8, 0x2ab17ee7ae12e2e1, 0xb9ad55117b61beef, 0xb2bd2e7c7b9804c4
        .quad   0xb6f3536ad21c4aac, 0x5f1e05ab160eda33, 0xd61bfb5ede2192ca, 0xf55dead07d109be6
        .quad   0x42b9f3ac0077e877, 0x498998d2143ddb56, 0xdb94df5ad6c40fcd, 0xc855a2ec84b098b2
        .quad   0xd47c715c2625c29b, 0xe9c93f0d01377dac, 0x28a5a6b6b3e2774d, 0x453e5fea9808ef47
        .quad   0xb87ec5b2cd879e9c, 0xd23f430d7426ddd3, 0xc1d20020f706a653, 0x5a8216ab995d788b
        .quad   0xd701527ace824366, 0x6445331e93e0c7cc, 0xb53fb9f4c2697f32, 0xf2caa83ebe00c19e
        .quad   0x82283a230a1614fd, 0xbda26d55a904b702, 0x3908e6eb6f4c87f6, 0xdd588e4dfee72bc2
        .quad   0x92c19b5da8b7eafe, 0x86d8d7f1ef9e968f, 0x9e1c1b46b1676cc4, 0xec628c174e7ef2dc
        .quad   0xbab5adf508460971, 0xbc85166178461d0b, 0x392a81e76f2ca750, 0xec0ff91e1c657e5a
        .quad   0x99cae207a1503b70, 0x3eaf70da537bab57, 0x8eedd1abf16df3f8, 0xa6c4aa84e89fb025
        .quad   0x7d5e5da59e446762, 0x210c8067080f86ea, 0x78eda87020fb8f2d, 0x635795df342e77a7
        .quad   0xa3f8b59e92f1156c, 0x2a04f6609c5b350d, 0xa24867744e98e2c2, 0x9d49f74fe1c407e0
        .quad   0x7ecc65c599dc0f1b, 0x9bcc56e0c6540a68, 0xcab27bfd796e9a77, 0xbc06de83fae93c2d
        .quad   0x0f4ea5caa0de7718, 0xfe6afc74a79e72f3, 0xcebe81d65a6ed508, 0x1ce51e7f43f30a6d
        .quad   0x3bb188b2a974edc7, 0xd7fd97632b23eef3, 0xbe033262033d5da8, 0x4688171d69bd5163
        .quad   0xfcb7e045f7195a32, 0xb165d5d3ff46a71b, 0x0bad52d251dd262d, 0xf058861b236d69f3
        .quad   0xde9b0529a0b08b3c, 0x8f4b1b161cc3c582, 0x26ceed1296eb1654, 0xfdab5abbff19f621
        .quad   0x2d3b4e39f4787af8, 0x7723a728d443bd8d, 0x9632b8a455bfd127, 0x7cacfc1813d33aa7
        .quad   0x690383941dafc6b8, 0x1d64a2a90f881304, 0xdc256340314a5021, 0x890fe571352b7e72
        .quad   0x2a45e17a21c9d037, 0xf11c2fce0b33a1fe, 0x1e487ea36fce088b, 0x00f7d00773ef4301
        .quad   0x95323f4e329814e5, 0x5d08e9968081cdaa, 0xb6fe69de00750fc5, 0x04678717deab4063
        .quad   0x29802d87fffdbf37, 0x0ff0c8ba97cd4a67, 0x88a8970a19c4409c, 0xd13ea81c68fb149b
        .quad   0xb508b6ed3400c1ee, 0xf63a59604a70772b, 0x1cdc7bed9bab5466, 0x619d13408ebaeffb
        .quad   0xd066c3e1f62e412a, 0xcfbb92a03a01bc30, 0xfbc1314a51f1fc55, 0x4c583e78e99a6205
        .quad   0x0e312b4d195caf11, 0xd431e8e26d5de944, 0x1c825b3c9f1fe986, 0xd32c5415445037bd
        .quad   0xdccbaf9ec4e21797, 0x786a70392a020c98, 0xc8f9a19278a80ac1, 0xdf7907a4789bf242
        .quad   0x344f06677ebcd347, 0x0809a32e62be7325, 0xe455626626622cb8, 0xd5b728bd5b3fb084
        .quad   0x5bf756c366747374, 0x74a85a3b17c5d45b, 0x162a1ccc122613f2, 0x549f56c61066cea0
        .quad   0xcece626ae99e2ef0, 0x8008de052cbebc5a, 0x57ed96131f607fa6, 0x8b3dc06604d6c8f7
        .quad   0xfd06f338cbd8cd59, 0x8f1bda832963cc50, 0xd315c9c238c53ed0, 0x6a71a63082ba2082
        .quad   0xbed0336c07681dce, 0xfec9414474bee07c, 0x08e51fcc9f763804, 0x4ec74420f91f2b0b
        .quad   0x779eab6c3f989a86, 0x74b9d3311583be94, 0x253aa6e2ebffc9db, 0xa0a990f461a2b8ec
        .quad   0x8d03b7e4a7687cad, 0xa89bb4cdcab9ea92, 0x5b02612b96038b2a, 0x523a62c00c977e90
        .quad   0xd03c1aba4c294594, 0x2dd70efb8deada3d, 0xb8f752928d4c555f, 0x74cdc7e660390537
        .quad   0xb8500b91c0ba5771, 0x4f6f63b408d3cb5e, 0xa349819fcae4bebb, 0xb7d6b44b217c398b
        .quad   0x728684340e187dcc, 0x7e20ed4ba6c2174a, 0xdd85d79019e823b0, 0x732f2ffea74bee34
        .quad   0x8bef011f06465052, 0xddf7a21381657aba, 0x197f5aca381e1661, 0x3c5d4fb5fc332aea
        .quad   0x6382135e7af828aa, 0x56a9350df87c7ee5, 0xcf1e8229290d3345, 0x306a4953bf356c4f
        .quad   0x07a62c68c9a551c7, 0xfc2bff78c1ea53df, 0x5db42ceec7cdc8e9, 0xaae7c4190ebef622
        .quad   0x8f77e01483e3d325, 0xa5f7daee85611801, 0x6c1abc58a7672cee, 0xb956c65805053be0
        .quad   0xc6fcc64d95c7938d, 0xc3977dc966a9ea0b, 0x400b77a35b81a986, 0x5284954d3bbdc4d7
        .quad   0x6cfe0edd0da1c682, 0x5ed238ed10cc0605, 0xeb2e9e118df34173, 0x41b04c5dee6439c4
        .quad   0xd2d269cead518459, 0xa7aed1e58376bacd, 0x4985e2ba7695a7fe, 0xdf5c20cb4d652fe2
        .quad   0x0da75725c3b74068, 0xbf48542c94c3c7e8, 0xf5a2ba3c9c057b95, 0x0716f0c79af9c17f
        .quad   0xe83de55ed36aee6e, 0xbe221e51f2d52627, 0x6bd200d71ed12ac9, 0x5290dd6b8bb44971
        .quad   0xe0e4f3e28c8c13d6, 0x9fb3630ddbb3156d, 0xd1f37a7e99c7039f, 0x1b59acafe6469bd0
        .quad   0xf72b20896339e8c8, 0x200303b0dcbe7c25, 0x086eb5881ccc217a, 0xa0d31cb4dd99eb3a
        .quad   0x0dd836619f99e8dd, 0xa7a4bd8a2405d088, 0x7a472f6c843df71c, 0xbb3601156d5e970e
        .quad   0xa1a766904f2deee5, 0x99fdc3d9dbc317ce, 0xcf265d3eec37549c, 0xa9fccf3926f82c91
        .quad   0xb5bfb7b7cf973752, 0xc28ef91cf2640ad5, 0x3b5cab4c69ea9da2, 0xf77448be3cf2ca12
        .quad   0x827178367d4b7599, 0xa187b20cda2da7c6, 0x6c47c11ef4d00e4a, 0x3c74e17d44dddbbe
        .quad   0x85b09e59a9e43ed4, 0x03c9fb2faf538e75, 0x2d19817a1068f7a7, 0xdd2a26ef702fd6cc
        .quad   0x6c912bab8fe15029, 0xda99718e754d2dbe, 0x5913dc06d838868f, 0x267ceada647a9c21
        .quad   0xf8988454a24a23c1, 0x89b33d85e5454f85, 0x43c2638c37e99ccb, 0xc8afc651e8ecaca2
        .quad   0x2862240d74f803b2, 0xbd6084da9540ebe5, 0x1b77d6dd88e1ad1f, 0x60ffe7eabdaced33
        .quad   0xd12b28fa82ce2d9e, 0xe63e891c4e3e0076, 0x341faabeb96ed5ee, 0x777740b89a3357ba
        .quad   0xc174d2124c86cc3e, 0xd57e03a2bd661920, 0x5d5032ec030055ef, 0xb2a1c38cd9bd068d
        .quad   0xcf276b61e078258d, 0x93c2748e9df67fd6, 0x4040db3d31208cfc, 0xc200e1f70beb1746
        .quad   0xb538f0322b5ee85f, 0x729d8e577a44f2f0, 0x30c50f3f01ce6a23, 0xe0b68a7db8221260
        .quad   0x9cd9ace160aa9b3a, 0x22328231168ae332, 0x7d38c7e8c34cd7d3, 0xc2917ff1c62e6b5e
        .quad   0x1fce45af94b7d9ab, 0xbff1e0525695e1fe, 0x9cc56dca841288a8, 0x4db10d51e4a08ef7
        .quad   0xc45c3bd60752e4b1, 0x4b92a833483f7a73, 0xa16e33061b810430, 0x5694f0520d38313b
        .quad   0xc99addb6cd055722, 0xa138f3e835f923fc, 0xe0fa9e3651d92f65, 0xccf5afc6541f38de
        .quad   0x13112d5abc82e4bd, 0x3bf2b4baa0396911, 0xf82fe8dded954203, 0xdff99aa1209fa994
        .quad   0xe29ac7295f677e21, 0x8cb5c3093e26f259, 0x3de87e05e493dbf4, 0x82c73cb86bff5a4b
        .quad   0x0c0efbcf768e6b67, 0x81fbff6d45434c2a, 0xb399bee3d2aa86a2, 0xcd5c6a250ca7751f
        .quad   0x52e89e080c36497e, 0x323d25be2ab0ca12, 0x910016b121bc2f1e, 0x100bbbf7fea66d09
        .quad   0x3696a96e4d5505f7, 0x464c663469383c67, 0xdd380c7b63210d62, 0xf50259b8cb288f60
        .quad   0x5074c4a7f28a6fa5, 0x7a4d375d5f7d0c5c, 0x58315e5bb5de51ef, 0xe6fda177553a113c
        .quad   0xb55c6abf76dc6bae, 0x4c450b3a85ef0115, 0xa6547f3f09eada09, 0x3ae59e96b3205351
        .quad   0x76a4bd1b97457f24, 0x3ec7a7d3939ba581, 0xe34f70d81a98f51a, 0x1ea5cc7a5c1d8322
        .quad   0x998faa7a1b0b2721, 0x05d468f10d2989de, 0x2c0fba67300349a2, 0x82ee0bd7b0b3fd5d
        .quad   0x10f4058f18215f7d, 0x4752676dc6063027, 0xd9015be4ecde5161, 0xb0dd9d2148c5a645
        .quad   0xba4ccc7490e58881, 0xead1ccff0076d12d, 0xce890d0a5e6c6e7c, 0x5679df3be0261fdc
        .quad   0x81a5da75fda0ad11, 0x05a5b61188b5f947, 0x11e7aa8d8da9d878, 0xe199b5cd313244a4
        .quad   0x0cac41e2dc2d4e50, 0x9a2af5ddcd4d6eb9, 0xf2a774b929c4b219, 0x23b7d5db76fc3bb5
        .quad   0x29dce759f6f4538e, 0x335547f90468e70d, 0x21c9eec8ab6f0ed5, 0x28238bc9d974ca8f
        .quad   0xb1555e040a98490f, 0xd1a33cfe408940bb, 0x33844a3a86c4b915, 0xfb01437e6f94e0c0
        .quad   0xe2ba465b094d2fa3, 0x5ed4696e15f35dbe, 0x7d9846000e26fc3f, 0xa1e215b39b622e22
        .quad   0xc86d104e5e630024, 0x114cc1e2f814ff96, 0x64ef618ff1a33014, 0x0c5960324600ecf2
        .quad   0x4a4f8e05730d27f1, 0x1e39c2877d5d86aa, 0xc8afd27c747fac84, 0x204d51d2fb8ae37c

// Block 1
        .quad   0xaef6838f2ea0c254, 0xe8fe14a0e697ac67, 0xb199672077d09171, 0x79ae4792f7b64bb6
        .quad   0x365cc9f47c7f5cae, 0x5db8e0ce6312d34d, 0x4b31b279c558bb96, 0x27c37c5338cae33c
        .quad   0x02991118329b35da, 0x33c53c78d6e51ce9, 0x6f9e8763bd6dfffa, 0x8b72216a54637d2f
        .quad   0xe9e1361ba6d71e0b, 0xa90ac1f4baae8127, 0x2b12f8dc8870e2b8, 0x5f20b1562aeb5c1b
        .quad   0x05c1dfb2777712cd, 0x966d290e39a1aa99, 0x7f9cd05fa7422405, 0xdc71956c2b441f00
        .quad   0x7b4d5bb52ca676f8, 0x57564cd4f9a36f96, 0xb7a54ead69f8c41d, 0x6d6413285e88b843
        .quad   0xb2082812f34499a4, 0x8e4ebab31b73016c, 0x9f3c57738c26f952, 0xaadcafca3c7177d1
        .quad   0xbe282860d0ea3bf3, 0xd25c895c9e9bb2b9, 0x390fc003be1ac320, 0xb270f5f94835e59b
        .quad   0x167de26a1a84b21f, 0x68d184544d66c018, 0x71a1fd4be8369061, 0xe747079dfbb9024a
        .quad   0x7b621e959ba2ab16, 0x987ff6bdb50ef3d5, 0x3b63b538ee5b59f2, 0x0056a10dae6b2162
        .quad   0xb3b91a27ed06799e, 0x42e66ad6f68bfb75, 0x7ff23ff301db6771, 0xa8be2b50b8d207ff
        .quad   0xe713cc262950e7d2, 0x43db476aec929b97, 0x090def68082e629e, 0x038e317ef4db9d2f
        .quad   0x8a55b10a21991695, 0xf5a0e869e53e39b8, 0x01b29ef78143e56c, 0x22f38513c2737549
        .quad   0x37f76948e37ddb15, 0x41c4d08a55c5a794, 0x8499ab8787a37b9a, 0x25999907487183fb
        .quad   0x31ad1ef2ccb8627a, 0x57ba0ae380d257c2, 0x2b38ea3fb21ab3e3, 0x0b0c9ed14ef99fd4
        .quad   0xb2d6bb8744092baa, 0xc24e38154b685d2d, 0xd4c9cc3e2f7c21a0, 0xc307acfccedce209
        .quad   0x4b0714a75ed99a67, 0x220651b8f3cdbc86, 0x92effc65323bf5a8, 0x0b16cdd4b4f19549
        .quad   0x94caf404da9337d6, 0x8b3f20bfac92a7b5, 0x7812f292f835d9be, 0xbabf6aa61bcddcad
        .quad   0x3f6164fb73721ff9, 0x567b29b1cc136a7a, 0x8fc459706a62d586, 0x906e530eaae69831
        .quad   0x7e69ee9790192704, 0x8aaab912ad7d267d, 0x3d93b84cff048383, 0xd22181489c2e8a6e
        .quad   0x33c60bf6001a45f0, 0x225ebeedd11508f0, 0xfb883d29ed9fd315, 0x1892eb2ae8f1f774
        .quad   0xd2d645d89dd7567d, 0xbc78059394c979f7, 0xe680a98039fb0060, 0x8162d0ff49c83527
        .quad   0xe79c08589fa0fa0e, 0xb284448759361163, 0x223faf2a0b4bec96, 0xd3b45706c43fab99
        .quad   0xb3079350500ead57, 0xec67d86e727a1378, 0xdb8893fea0a727fe, 0x42feb83bdc032e62
        .quad   0xa6304d5088387bb5, 0xc78382ef86b8c0a2, 0xe356e9e5093df03b, 0x12b0ee7bf1970369
        .quad   0x26c9dbcbe52ddda5, 0x279873055c5cb325, 0x028fabab2fbbd08a, 0x986990ff02683179
        .quad   0x9207dc53485db49d, 0x576129a758e30cd2, 0xbec6021eef76734b, 0x7b89d3734dcc49b2
        .quad   0xcee67af11771ce5f, 0x74b723efb7ca9fb2, 0xfdec762478e76fc8, 0x15488e6a4e56c289
        .quad   0xb0ffba8b5ff20c72, 0x65ec88819c4cbc30, 0xaae32b9253feeb05, 0xe7b3e0ac6b5d6890
        .quad   0xc16d0366188f82b9, 0xb47316976d4279ab, 0x2488578696f96897, 0x804c09b7a9cf01c5
        .quad   0x68e8005980ba8daf, 0x5cac2e1e6bbd86a6, 0x5013cd599edc4361, 0x7304680fe03a70e5
        .quad   0x698cd850ca9d91f1, 0x52765c3ed49c8630, 0x4b937c1b7d6f89af, 0xb142c046bd2e1dfa
        .quad   0xfdfe7af7662f203b, 0x3e74cc96e7f61603, 0x6f7e9a2cfbcad747, 0x2a96756c638de5cd
        .quad   0x948c5e20e8d5d3fc, 0xc3c614bf6d0f0964, 0x6649b642f88ea97e, 0x1882589bb05731a9
        .quad   0xc5a478db3b1afce1, 0x3ff57cfb6a929406, 0x645e17f1a342449d, 0x52159a88ef7a3c5d
        .quad   0x3b925f7541794c7d, 0xce353119e297aea0, 0xef86c9758b28bd9c, 0x2f5f65b6a7c32fda
        .quad   0xa85e605a386477dd, 0xbe8ed1888eb2a5c5, 0x8e9794a933f510fc, 0x9b33e640307f1c38
        .quad   0xbf5f8b5284270991, 0x7c003c383d4bbc34, 0x0f971bc239d79985, 0x689226b97fe827f8
        .quad   0x789685b54feeb3e7, 0xcf15714194754e77, 0x00188501cac325b6, 0x15b934fd58deb1c8
        .quad   0x0c307606b4806acb, 0x62b5158de802476b, 0x2790ce9ead470689, 0xb2d2643ade868901
        .quad   0x37333b7e574edf6e, 0x0f3bdf54b1d59ddc, 0xf8aeafbd9d43db84, 0xb38e2e8eb03bcf09
        .quad   0x3f04baa34cbf52e1, 0xa670b83b04c1589a, 0x0380b3a7d3d8ad61, 0xc613b2d40a077fe3
        .quad   0xb6c08138cd9053e7, 0x8d3fb4829147f3b0, 0x6e13d8aba911a78f, 0x9e62e3b8f2131bb6
        .quad   0x26202713136f5ae2, 0xe8e782e588f9151f, 0xcb36ad7a403d2d86, 0xf78f86c9710800b9
        .quad   0x5ec47e668d34dd59, 0xb0eb14d8828613f1, 0x5c589f71d1125e18, 0x4fd30bcf3e13ce7e
        .quad   0x8b0474d8fd78069f, 0xf235d1859f470e16, 0x73d1cb3b28f7e023, 0x08b3dca6a2332325
        .quad   0x12d17eaed20d5f90, 0x60aef5100771f007, 0x4378bdc84c932c39, 0x03c140a426900f73
        .quad   0xa808a043031fb2cf, 0xabdd5f33f715cbfe, 0x780dc9a7878be69c, 0x5ac275759089ebff
        .quad   0x4839bf53fa84df22, 0x23eedda00c1d9593, 0x146600d4e6844c7c, 0x7526eda75de1cfa4
        .quad   0x9325f0e583d6da6f, 0xe39bf2dfa140e65f, 0x0c45a77fdc13e096, 0x75c6f41502a6050a
        .quad   0x705ead06efcc03cf, 0xb87c56d1ba8fefc1, 0x49f039abc3dadbca, 0x26134ce8312b19ba
        .quad   0x4b6b658a4c0b92ad, 0xbfdf5a1cb5457e6d, 0x04ed27c7598cf24b, 0x446d20c65717416c
        .quad   0xe841607e9d1a4ddf, 0x482b94cf352b592f, 0xb4f88666079bdac9, 0x04fd5d22eb761897
        .quad   0x887d5ce70d567b52, 0x23d602ef16e180ae, 0x22687cbad9d3909f, 0xd6b2e3f73ac95e7f
        .quad   0xd276aa5c60778d96, 0x26f49596c8453c41, 0x48042a2620db0925, 0x9816b8ca7ca082f9
        .quad   0x67c1c3d32debb301, 0x3c646a6e3da1839a, 0xd1a8d3c7765dd572, 0x4fa2d22d06669648
        .quad   0xefdb781c9a69334e, 0x981cbc4bbcbde166, 0x5153d1fe9c0f128e, 0x582ecf21af3ec1b7
        .quad   0x1b30b6d88d772e70, 0x97a269c47ae2e777, 0xa9421844fb3ba624, 0x9711ef515d983a60
        .quad   0xf71c96850d28176e, 0xe5066d4255b3b179, 0x014d88636744e400, 0x9fc8d32dcc3da314
        .quad   0xcf9af2430f7c90f7, 0x841fcbd0b4b41d01, 0x8eeced7eefcc1d99, 0x4984e9aa006e91bc
        .quad   0x1b19a9f012cf3bf6, 0x8c10a148f0c6dd20, 0xa1bb10d04870ba85, 0x7ea101b19bf9621f
        .quad   0x9988c93f7978324f, 0xcd29bff248a6558b, 0x822b14ea57c80c77, 0xf6a167911bf51519
        .quad   0x6ff9ba303f4f6465, 0x0f3ba43cffad5739, 0x625a9cfc85974451, 0x881ba6302221e9f5
        .quad   0xeb0ea244504917b1, 0xade8d2e010933957, 0x2597e17a2adf606f, 0xf402b0994967e283
        .quad   0x4f22a83701bedbec, 0x78c67baada03a6f9, 0x5ca0f24297cc58ef, 0x1fd99978eb9d6cae
        .quad   0xcda352bba4139014, 0x7bc2f232692f8520, 0xa96b00a5f807e043, 0x7a39d2a02c9a4c0d
        .quad   0xf85aa09f94dcb285, 0xf17057695f4b75df, 0x7f03720bc9be71d2, 0x3242001b2404edb8
        .quad   0xed79a2380169638c, 0x77154d4033260639, 0xe73df63e4022ec89, 0x31a8a23e02e551e5
        .quad   0xa9cf0983013e35cc, 0x2ba05d568ef07a43, 0x201bdf2bb94037b3, 0x1294d8e4f12288b5
        .quad   0x7d872b2cd8b973bb, 0xe6f72de9b76543b4, 0xe776eabd5d960e5b, 0xb0180603fc9abe08
        .quad   0xace6c1b5a297303a, 0x8be2c96b0f9da365, 0x8a29270ef40bec26, 0x130e8f6bb09a4464
        .quad   0xa16517da2de5dc34, 0x2ae2d33f38b6c34e, 0xcbd46184ff14d757, 0x2ffb0dda8c72cecd
        .quad   0xea4eee4e3f93cd99, 0xc9aaaff9cc0d1da6, 0x91bc52de98d9685d, 0xf26d4fd7b5c53ce5
        .quad   0x40a8889509c55a56, 0x29fd51e24ed2d51a, 0xa8ee7c6f8441491b, 0x8b55ff2b54141853
        .quad   0xdae10b29f18421f1, 0xbdb1abe5f6addc1f, 0x614def6dbfb608c5, 0xc61b6e7a222ac545
        .quad   0xbe43addd1e38a11a, 0x613eecf815c0f48f, 0xbae4a1b2c84066cf, 0xcd5e47b98611524a
        .quad   0x3ad3041e233bf1ed, 0x20ab7c64f60f7c5f, 0xc7f693af6be36d80, 0x2a35b82857ce9e6b
        .quad   0xfc7360485774864e, 0x7fa06ab46de4a4fb, 0x442d07f6c34ba7f1, 0x2939524186177a31
        .quad   0x4fb0bf5f136daba3, 0x193feda9d85b1fe9, 0x47972386c967ffdc, 0x3c1cb8a2f4b79b05
        .quad   0xa57c58b7e04ffeeb, 0xac833256623a9076, 0x72cb996b3aa04683, 0x6cfea5f9f30c38f1
        .quad   0x8f45c726bd2c62f6, 0x0f76c3c8e7b5f239, 0x11485b0a569c3dad, 0x517eaf50e1954026
        .quad   0x6d29fb50f8b365de, 0xad67c9e124817b66, 0x704fc0bad75384b2, 0x89812f4af0c0f921
        .quad   0xf30b2d31c8ac63f5, 0x8c5e2dfe421931bd, 0x33c49eae45954270, 0xef36eb213cb1a153
        .quad   0xe19bbe34ff2b313b, 0xd9f9d405b56c857d, 0x1996a21108871dfb, 0xbfbcf84b1bbd21c5
        .quad   0xe5898905abcce3dd, 0x52980a545e29989f, 0x7e87f04db0c83624, 0x7528486bc56a8752
        .quad   0xffcdf510739d4e32, 0xdb39ac7151e80a78, 0x1fb7755df96984ff, 0x0fe2bd9059b16790
        .quad   0x46b8febc31f0d364, 0x8b8931b5fcd1b13f, 0x15ca6be950141a13, 0xe391471f734f463e
        .quad   0x76d855341e68ff5e, 0xec5e691d0119b0a9, 0xaa9e4dbf8871324f, 0x54aa3f3b13f20e89
        .quad   0x3a3f0e929ea6067f, 0x8b9d5be068a94323, 0x318d05fa5f15eaeb, 0xa6c1fa764fbe6042
        .quad   0x1abb441521206ec9, 0x2a8f4e3a2958687b, 0xedae2d7368f2ea83, 0xf35263f14b6eecfb
        .quad   0x41c2cf962afe3452, 0xeccacb6a1dfca089, 0xdde0a31a0413f3ee, 0x078d3668148eb5d8
        .quad   0x492d393fc2890a06, 0xb07c26eb96094f64, 0x813addb4799c4741, 0x8014905572ff5747
        .quad   0x349d4b2ceab096c9, 0x4131bdbe27d46d5b, 0x261e346c3633a7fa, 0x8f06fb0ccb3de9df
        .quad   0x888450a6556b74ca, 0xaaaddef2c49ed51a, 0xe2ec81c71e643d5b, 0x97aa7328558ac541
        .quad   0x3e54b94b751f70b9, 0x992c00b62f793bba, 0x70772f69c7e5489e, 0x333b37581e05762d
        .quad   0xba43abe19ac88e7d, 0xc1224267f4139168, 0x5eacb52db2fcad8b, 0xdf542ac72c75273b
        .quad   0x0a2ada994cc05eaf, 0x348a025bbc03999e, 0x2802f7f4b415197d, 0x419505aed87895c3
        .quad   0xd979f6aeef185231, 0x2d950aa3353bfd0b, 0x3d291095b66706e4, 0x4f3564076c3f5cb4
        .quad   0x18e710161e835539, 0x903541308fa970c4, 0xce2a0cb3cbf286fe, 0xd75a9f48cbf68beb
        .quad   0xcae148031860cb7e, 0x82b61ffbbcc65a68, 0xfaa2fd15da56af10, 0x121abfe79fa94ac4
        .quad   0x989a16e1cdaacc60, 0x94219b791829569f, 0x505d217ff417113d, 0x55c5707f1a1f0c28
        .quad   0x0ef87366a801b37d, 0x1091e9fe6c772fad, 0xa04dd03d11f43ba3, 0x19ad0b8f7ea0e542
        .quad   0x967765b44a0fd9aa, 0x161cc144822b3a68, 0x696e524b53d26d1e, 0x59b8305f182c8af5
        .quad   0xab538b8b3c5782c9, 0xc8a364a5556f2707, 0x55bde8415f89459b, 0xca07f8890d1329e9
        .quad   0x1b35e5bceb5cf97f, 0xbfb475fee9fc4b47, 0x1ca42676487d0196, 0x2e1c03bc69c86d9d
        .quad   0x95b7a0bc37c71f6b, 0x676e69000b5c9d45, 0xd434586eaf219452, 0x732ae964e3473ef2
        .quad   0x6d3deabd9882655a, 0x5518d0abc5091e23, 0x29b43262fa06d431, 0x3880926734974542
        .quad   0x7dd85c87fb03d2a9, 0xc146b2b355a3de2c, 0xcb588e257034bbd6, 0x7130e4d7fda2f429
        .quad   0x72d15e152897c55f, 0xc4f1ed577fffc7ea, 0x035170b3de39f5e3, 0xccc620dc144a6413
        .quad   0x3a7e7a602b3bc597, 0x1a16c37e7d1ddf90, 0xf35933a1f1a12c15, 0xd63eeae3399ae0b6
        .quad   0xe84b34bd5428afcb, 0x604ced1f3d58321a, 0xeb3ee9dcfb78891f, 0xf7dd4e78385bb76a
        .quad   0x90d39f5b346a9b3c, 0x6415c5a8d235b9bc, 0xb063fcf70ec62958, 0x203023ddc6527d68
        .quad   0x7a3e211afdd744b6, 0xace945a371bd2353, 0x45a138e9d2ea193b, 0x2a24dcb0fc26b378
        .quad   0x4e915a5ed9e5cfe2, 0x2252476cbfe455bd, 0xe9b66d31ce0dd2dc, 0xc05eb09fd75a3802
        .quad   0xbdf93e8b21fbf440, 0xa0e72d20cc6b4351, 0xd95410d05952597c, 0xd986a30d329de415
        .quad   0x5b0c67de5f0e7992, 0xa300ff8a62b4b313, 0xadcf464bf695489a, 0xb4253ca3ba0d4aac
        .quad   0x91935b32c1186ed7, 0xad74ae6eacf92bc8, 0x5cf8f531570a153d, 0x8060609ef3e20de5
        .quad   0xee19ded69b2b68db, 0xea05b88222226769, 0x7852186c4e5ae00a, 0xed6f69674068620c
        .quad   0x74541307e724d926, 0x16125d32925fb03d, 0xcf3c7a15275d16be, 0xe85592daa1906350
        .quad   0xcc94adec40ba7c8d, 0xc328545a3ee17356, 0x7cc2c4b8b5033a8a, 0x01c6c81810a48f39
        .quad   0x68f81f7b62a2d402, 0x22b2e21dcf6f8e3d, 0x1c9106ca481cb6e9, 0x6202647770e9fc2b
        .quad   0x6f890a9cc0576f9b, 0x3452876e8c38aeb9, 0x0ef16c9442713b5e, 0x4c10ac9333171766
        .quad   0xaa8c281162b5174f, 0x95267c79b2c4b92c, 0xf84890e26334c111, 0x39f74f85ddd7de67
        .quad   0x3458458fe7cc897d, 0x81380b4345f15bf2, 0x711ff653e6b2eb09, 0x6afa5aaca2bfb3cb
        .quad   0xfb5726ba6454b707, 0xc41756825c27aa04, 0x3d5b399fe2089ef6, 0x7b72cfd83d052088
        .quad   0x6156a27864c18ac6, 0x3dcbe2d372370a61, 0x7f9deb5714079d2d, 0xdd24ff78256497c4
        .quad   0x7371cb2850fe18b1, 0xb68c826af92b6e3a, 0xfdfaac28470af6ce, 0xb965baf28be735f1
        .quad   0x84062f9c56b2fa1b, 0xe2d5a38817c06262, 0x976e717ad541a1ae, 0xb6c6dd6c315dd981
        .quad   0x6e6d82a0d0b46db5, 0x189696712037f217, 0xc3a624e056128108, 0x329db0ce8ee07498
        .quad   0xf1e4d1e5a54ac79c, 0xe0500793e7f10ab3, 0xf3504249d1d64889, 0x5961a3eab2251b97
        .quad   0x681eac16b31297b2, 0x47a4feec8a4365ad, 0xaf32d42e7d47b323, 0x6450710a07c5cc66
        .quad   0xff313494c65bb11c, 0x665ded69c7d2fd1a, 0xc990755284dcbbd5, 0x6c2d2a12e18b9c88
        .quad   0x882eca01acff7d14, 0x6e1348080403666e, 0x090e55a0cdd657b6, 0x98f920c4b4f41027
        .quad   0xbaab72620fc27dde, 0xf959199687e1e135, 0xf76fed367e575741, 0x3923c80ddc7fe733
        .quad   0x87f88482c812e571, 0xf8752bc87bb59de4, 0x8c711610d2fe1785, 0x0f63658fee0498fb
        .quad   0x7f73b26d8d3660d0, 0x1c29a2b091083ef3, 0xaa1ca065bd575473, 0x7562fa7c7ad8b041
        .quad   0xf4710e6d5b643870, 0xb386494c60b2fb39, 0x6f7941bc04026b74, 0xe6b10e9e6ab85cb4
        .quad   0x433b9970c84c230c, 0x949ad8ad73a60ccb, 0x92365281c5f21e0e, 0x82b027f0f0c632a9
        .quad   0x14b08667cef25b8d, 0xd8d7dfab3b899f35, 0x96a12536f1069d99, 0x073e6b8b2d44dbb9
        .quad   0x45fcd943cc0521d3, 0xe411c986a5028fbf, 0x63cadd16ad744fac, 0x6ae132e2c554f81c
        .quad   0x934b1c2c994a51b6, 0x216bc91a9ed93c3d, 0x50bc0de9dfc5da22, 0x905f9bc73527619a
        .quad   0xcba7cfef2d79ce1d, 0xbc44061b668dcfae, 0x620b05f25c4af77c, 0xc1184cd0a78c829d
        .quad   0x79fe72af97245a1f, 0x192cf6b78ad26d1c, 0xb53145873693a1f2, 0x8c0841013c9e9e2a
        .quad   0x68d0b607cc8ebbdd, 0xd2890c4dd85c464a, 0x4007c90ca00cf87e, 0x1a954e245828e324
        .quad   0x34aa4bdd51b2280c, 0xdf39c2c428afcfc3, 0xf451f635f6c58288, 0x8ed9473436a9334d
        .quad   0xfcfcfcc4c57f2c7c, 0x309fd0ec315f7683, 0xd1a184dd7e70395f, 0x2b730450c84a4643
        .quad   0xc2ec08df278d37ba, 0x3318a48b9ba1f941, 0xae98ce0b34404c97, 0x29956da679c1c177
        .quad   0x340d067ece44c6c7, 0xa1f946c63f6740de, 0x694e30a36827d35c, 0xd0f445d7b89139c4
        .quad   0x64e42e12cdd3828e, 0xdab6f8317156bc85, 0xd3d1f78ae39e55f1, 0x2016d9dffc5ca170
        .quad   0x86bc34d3c971b6bf, 0xe009c42ccc6ab271, 0x47bfb07d015dddb9, 0xaea9f99325493317
        .quad   0xfa520343c572a062, 0x9e3ba32bc8082f6b, 0x720bc2f1891d83ee, 0x632cfa2bf4b3bd7f
        .quad   0x5bbc5fcd5c853eec, 0x123da0041dd1d55f, 0xfbf69867a281a756, 0x0ec085bd80e91ac5
        .quad   0x0f0be00ce190ce4f, 0x04ae578725616bed, 0x4e5e294f42898183, 0xb4048f9c0467d830
        .quad   0x2f459e29f4810dc1, 0xcf77f86e863d898d, 0x680b6f540ce90d1a, 0x3856dc72058d87d4
        .quad   0x6fbd0a9157dd325b, 0xfae489bb884b31c4, 0x56a5964b3bc3b149, 0x54b72ae461e3012c
        .quad   0xc0d9906453d7ebd7, 0xd87e37cf8ec2d58c, 0x050e52a9834e9432, 0xaca8534a4248b55c
        .quad   0x2f7c2cff43a56016, 0x26a3167f7a5bfe54, 0x48acce1b635bb343, 0x46db22212509dd3a
        .quad   0x4a34f856741509cb, 0x0c008aa365729aea, 0x9c6ec3d0d0959ff7, 0xfa1238e66903a600
        .quad   0x96b76028d600e090, 0xbb660b02ee865551, 0x9bdb83bf4855e959, 0x4a4ca0716d71aa02
        .quad   0xf75c3b629fdd3450, 0xacd93d3839df0dd2, 0xfd5a505c1eb9b378, 0x02c9bf9f28df34cc
        .quad   0x9800f136a1cff8bb, 0x3aa1121a69015dca, 0xe7748df1a22e18d7, 0xd4fc1d557c70f5ec
        .quad   0xa1790f8a0d4923df, 0x9690de3a13830eb7, 0x2b561d25ed0c02ad, 0xf3835d435eb7ca7e
        .quad   0x958c8b84dbf9afe4, 0xe7914444baf967c6, 0x7443f69c0554e3b9, 0x127a7ae5f160cd76
        .quad   0x61610c91ee2e922c, 0x11699e3bbb786cdf, 0xbf836abe4ae2004d, 0x31c62184464cc3b9
        .quad   0x230d4d7ec27a395a, 0x718137ea9c07c322, 0xf0c0f56bb4c9ff4d, 0x892321493e39ef75
        .quad   0x93f1dc4d245a2787, 0x28c2add6e501e9b9, 0xf9809bc9dfb2387b, 0xf967324f9986ad98
        .quad   0xb2dbb01a3063552d, 0xf3b161aab43dfad1, 0x1dbb4827efb5e03a, 0x00eb7800d95bb3da
        .quad   0xbd1897372e81bdf8, 0xa06ceb17506b2078, 0x992d7286a10bbd1e, 0xf7a94be8a4c99d18

// Block 0
        .quad   0x0b3082a2de155745, 0x201ad33979360649, 0xc9e290aada9d9853, 0xe0a7e54e5d6fe726
        .quad   0x24d91a468ff7555f, 0x7903aa6af4a8633b, 0x8ca9bdef0637a0f6, 0xde402c8d033835a8
        .quad   0xf7b4a653b2adc32f, 0x6de8579dbeb2b933, 0xb478fb4ef06524ef, 0x876a1573c0ab87a4
        .quad   0x9631f1c9ec64d227, 0x3df024b15a365d19, 0xdbbbcab4b10f78a4, 0x0a4656a5e7ae0070
        .quad   0x62c3704a8fa4ed37, 0xd45538ae486ab35e, 0x63775b58149de7ad, 0x3b04cdd64f1f0291
        .quad   0x03bf365a4d71514e, 0xd87716f252c86d00, 0xf988be1642a5753d, 0x977ae5e6a26d0bcb
        .quad   0x7d2055cf95a34ef2, 0x0e0a3d06ee34427b, 0x9d9a471a44e04264, 0xd28ff53a3bc28fea
        .quad   0xfea2829d87464e75, 0x79e5346bf58bbb60, 0x5eb71b386484bab2, 0xb49ceb8444452dae
        .quad   0xa5f85582e46493ed, 0x42dab57d3d848929, 0xbc518020b735bd3c, 0x9e7db9164943fc6e
        .quad   0xde422f48c47df7d4, 0x0b35f38153bf671a, 0x6bdb68259f1e1ed6, 0x9f304eb3b9db4198
        .quad   0xbeadd181bf8dd9d0, 0xdab8e35dccc7ebd1, 0x5bf8a614b110138a, 0x30237be31c0b37b1
        .quad   0xc09fece5e5c14c8e, 0x27fd00a917431e7d, 0xea2fa2c0bc0db2b3, 0x96e5eeac8622bf78
        .quad   0x71b6e37e1a5e0ca5, 0xd1308649b2fe50a8, 0x3df429492fca3460, 0x21d31ea6538c9aab
        .quad   0xef296472439be0b0, 0x5e2721b8d62fff8d, 0xb96363c9159ed959, 0xc12d573e06cbab1b
        .quad   0x8163dabdd3bdc023, 0xa8d798bfa0f83a49, 0x27b9eabfe3c74c9a, 0x4ebdabc434bd0aff
        .quad   0x26164c013d04d462, 0x387184bd15c054f7, 0xfd74f54c1144d67b, 0x83d571c47e3ebe41
        .quad   0x0083a76fa64d82d3, 0xc43623f47fc427ff, 0xb22378b611fa065e, 0x5a8a4bb6a420407b
        .quad   0x8b6e81c9d57f658c, 0x9bcefc006dd7b1f0, 0xa717d2f3523e5468, 0x9f4260862e6afa6c
        .quad   0x79ddc56dc4a241e5, 0xc4ab48b0f2022f54, 0x74f27b00232eaf53, 0xd712bf6edc5f4ec3
        .quad   0xbf988875bb815df2, 0xc27745909822592f, 0x2c902501a2145aa4, 0xe12e7b9a36dbe93c
        .quad   0x22756c0de279af4d, 0x87868c54638b7573, 0x10aeecbd63ceb194, 0xc11d5d1d0557c1c0
        .quad   0x8cea1c2c89429f72, 0x3ad214e030f483db, 0xcaa96e68000029f4, 0x80e2a0da76e07a3a
        .quad   0xf6e908e8f4f63172, 0x2c71ad4e022bceba, 0x7191abbb5aeeaa8b, 0x3c7f6bcc15cb24f6
        .quad   0xb2d7d00a230c5dbe, 0x0acc594821730912, 0x5eabb16cf112b688, 0x0e5adc94119b4135
        .quad   0xaef1337d899f3767, 0x370de90ad8e2ff50, 0xa4a04d389d32c683, 0x962dafadb6083db2
        .quad   0x6e31d402fe09bb90, 0xce54909111169fcd, 0x9c4d8a5a63631190, 0x9814b6ab70262f92
        .quad   0x0082eef3a73e8771, 0x7715ffbe279fd54e, 0x872ac109d1897045, 0x5d6a3af200b8157e
        .quad   0x76f9637134588f5a, 0x57261f7f7195fff0, 0x12fee0710066db30, 0xf9b1737037793006
        .quad   0xb75ccbddef63fd0c, 0xa19814cf6000c4ce, 0x7d882a804cd7361c, 0x1ec5d6033d7ddc75
        .quad   0x109b1b43f2ea2439, 0x5da2c564c060b051, 0xcbe5da5eee301eb6, 0x6c23df8782a6de5f
        .quad   0x0c6019ac62bcaca7, 0x973581b2cd0b94b0, 0x048366ab20c675aa, 0xb966b117f265b4bf
        .quad   0x0958119693a09141, 0x8117bc12834022fb, 0xcc413ff1a2239e1f, 0x691394fb9ade98d3
        .quad   0xb1d25d6e28bc9a3e, 0x10d824f7411b6f7f, 0xf26f0a5725093779, 0x69909fdefc455306
        .quad   0xd03b7c6958494e62, 0x361f5561d3881d4c, 0x5c059f708b2552fb, 0xb79ddf024b340e6f
        .quad   0x72127b9f127d2686, 0xcc8ba60afcbf3d22, 0xe418492db691fc03, 0x95f4d1acc88b1294
        .quad   0x564d241ee61a59f8, 0x76bc7e753963a4fd, 0x519fa432eb8f148e, 0x67e78fbd5d8f715e
        .quad   0x151faec2c9ee077a, 0xbdaa1f3a41e6ec10, 0x412679abd32ed324, 0x60764caec636ba27
        .quad   0x11d21b0d1dd460a5, 0xd90cc1e9af4e15c9, 0xa60da9e86000e1a4, 0x567e4e4bf8cb8563
        .quad   0x79a3510b636cc72c, 0x19b4c45130bbdff7, 0xf7ff9ea937d1b849, 0x53cd41994b21d026
        .quad   0x005dd0b1de894429, 0xc84cd7fd4a5ec63c, 0xa2f4e1c1aa94b4a2, 0xb4e0dbd1174181b0
        .quad   0xb84585c7e8edba83, 0x44940f4a94a66311, 0x3fe897af8e4b3923, 0x77cc8cd7c0ee9b22
        .quad   0x6a11dca9d4f882d3, 0xf64c475434e53cd2, 0xeefe0d9797a6266f, 0xc8f07cd7d0b982d8
        .quad   0x5feba2a8bf978d3e, 0x1724cd79bfe77d4d, 0xfe19400578e63852, 0xf26a5bf46fc0d211
        .quad   0x8517c4015e2b755c, 0x2c67baa81e2de57a, 0xfd83c22bf2777df6, 0xa3c04a1166cd329d
        .quad   0x45e1b05c58a8c5ed, 0xcb5d777101f76dac, 0x1d888810a703f8d9, 0x4a1d43d429a28b46
        .quad   0xc278dcff62121888, 0x9fe01a84ff6a5a6d, 0x8cc3e9e1a449b34d, 0xd6357a6bc39606d9
        .quad   0x437297500d517159, 0x2020bd99733b05a1, 0xd0bf93edbe1b7be4, 0x4fcda6478d426206
        .quad   0xb5272cb979e9a6d3, 0xdcaa78c251ef39c8, 0x0c27c4e08010626d, 0x2f4a788f8ac9189d
        .quad   0x15fa08f24cb031cd, 0xdea3bb7da363aed3, 0x9b36411ec8451276, 0xa828fe20f01112bf
        .quad   0x770e67e03c3766fc, 0xf2e5597f1cdc195f, 0xd898fa60fd96b384, 0x37593cdaca15485a
        .quad   0xc3ce964d5f2c3664, 0x23a2bdad4021993a, 0x93b8e26566304047, 0x190c41d60c4d2e28
        .quad   0xa504ea6aaae103e5, 0xbb9d604089a8a516, 0xaa764e3126b21885, 0xf7f4da76fb9821ea
        .quad   0x6600b63317139adf, 0x4f1ab7f5a1f67f6a, 0x7d6d4f3ca78e26aa, 0xaa0bb7c3f4e77ab3
        .quad   0x26d0f94dc56a222a, 0x8854beb4fb8f6826, 0x1f275224a33412af, 0xdb7527fb7f22f1e9
        .quad   0xaeed312573293c2a, 0xb9e9df910a95785a, 0xe26c41b1a4f2ca97, 0xbba993f8a801dd83
        .quad   0x70a97cc8d8928462, 0x5a9b3f32e6aef669, 0x80ef25cdf19a0515, 0x44504a0587049f6a
        .quad   0x94d073d7ab38f963, 0x997a6176ff575b42, 0x3a690831fddf8c71, 0x2ad4dd32e99398d3
        .quad   0x3bfe918fa7e263c7, 0xc9b8a4252f1f5d4f, 0x8d0a21c01474b260, 0xc43f595bd419724f
        .quad   0x78c1bad9a3cf4959, 0x4503a24239615cb2, 0x7b1f5616d86e4438, 0xcfdc1685afa3150b
        .quad   0x8ba81e9cdbd134af, 0x01cf62044e990fe7, 0x03efce11bb8cdb6c, 0x6b27bf787e1d7e40
        .quad   0x18dbe3cb8488b136, 0x17b61baa78cd1bd9, 0x8c87e671e2ab9437, 0xc088cec7a1d6cd6e
        .quad   0x8ca7ea35cbd5fce8, 0xe74fceb0a3dbe6ee, 0xeb3a986203dc29e3, 0x2e7b95314bed0510
        .quad   0x817d60aee82cafb8, 0x5fd9b58573e30187, 0x1bba5357049d6cd1, 0x76760c30eced213c
        .quad   0xef15508a8c50affe, 0xca6cb0e96844c81e, 0x7d7599b0e22e924e, 0x85ba6944a378ec24
        .quad   0x81de9680903e1202, 0xe054a9470f58096e, 0xb4f2beba7e97f95b, 0xc3ab34a0fd8669cd
        .quad   0x28bf89dd3c6361c0, 0x657d911b0e16e738, 0xd3b4435f296b8089, 0x634fa042f989dfa6
        .quad   0x75045ac7a86f426b, 0x4908a08f4c59b6b1, 0xe291397c0d007c40, 0x590eb0f3c9d08840
        .quad   0xe3b005b0bc56513b, 0x816cbb2e4d4d9318, 0xd18aedbb573ed6bf, 0x699d3893fac80f78
        .quad   0x0fdd2e824aedd4dc, 0x46366767e7dcb997, 0x6550663439a867ee, 0xe60e8c3dd26e0c1d
        .quad   0x3b2dc99068e66d85, 0x00db491fa23f3ff0, 0xd4f251b317b70f6f, 0x89f47da1d2ed5e7c
        .quad   0xcd94f97e6badc274, 0x5a6302dc62ef371d, 0xec1b24dd8d6013c4, 0x4d6357196e6e9d48
        .quad   0x07813e1310c72eab, 0xe5903704ceae8099, 0x6f17f07f4e98fb91, 0x262df397399a4135
        .quad   0xecf18941ea6592a4, 0x5bc1417f1febf22a, 0xf66a0922a84406ec, 0xa5b6245fada0c091
        .quad   0x0163a4f4de8acc74, 0x161ccf8171b00835, 0x6512e9fe87334db3, 0x71bf10b824f7268b
        .quad   0xb49bdbfdb80caef5, 0x73b3e5f980fe4688, 0x6cec45bcb94a4b66, 0x68af044fcde214d9
        .quad   0xa0164625a060ca6b, 0x4ca0f88fdff69366, 0xbc578dba62eca397, 0x68e08d5a18f9911e
        .quad   0x909b2066b9b8c81a, 0x3d059cfe4d8f9b52, 0x8ab48808490609cd, 0xd79b7cb04dc0b3fa
        .quad   0xa3a2fc73b04c2de3, 0xa2373b1ab9c5d89c, 0x4ee94fd48fa2ef7d, 0xe25cae18a0f8f790
        .quad   0xa4d9658ecb227ecf, 0x795595037d75ceb6, 0xaf3ebf1464c87edb, 0x925a150045254f40
        .quad   0x79b3b8331de53081, 0xb04c3d06d5047ca6, 0x04166c2698db56ae, 0xff6b37e28bcb514b
        .quad   0x8dbf327d3bc09ea7, 0xc7a9abf83c7130cd, 0x8cd3a2fcd2ccf6e9, 0x00e7d8bfff34213c
        .quad   0x809d0820fcae4115, 0x3cf1d1e09ac2f427, 0x378dcc3e346d6d89, 0xba26e372c8cd2342
        .quad   0x6f8bbd77e8a46d20, 0xb55853f4367a4df9, 0xd6b7e5215df6596a, 0x5d6e13c8d5d792a4
        .quad   0x16685977151016c4, 0x32804ee98a66ec26, 0xfcc45f61e92875eb, 0x0c6e7756b84f284e
        .quad   0xfce0a92c17c79946, 0xcb8986306c52e3b9, 0xb91159cfb89f2397, 0x921cd0488e016494
        .quad   0x09f5834076cec343, 0x4a07827ffb13f66a, 0x5569ffc65a92457e, 0x9f675a0c6a8ff2c3
        .quad   0x48cf287aeef027e9, 0xcae6048ecd19a5cc, 0x35d8aa38f62b7547, 0xedc941d4cd0287ca
        .quad   0x3aa2f8fed1d06628, 0x2fe2e74465b096b8, 0x6e1758eb9f409792, 0x6abcf2ee22fd0ea9
        .quad   0x09e2dc285a2b1c2e, 0x317134b9d747fec3, 0x522a85675412a937, 0x90196fb7340d7db8
        .quad   0x67ef50f88892507b, 0x0cdbc86b67b954b2, 0xc71058a2f7bed23c, 0xbde6938071cf6395
        .quad   0xd51a0c399336c171, 0x610b740bfb1cae5c, 0x56d3f3e667cd6021, 0x76be87d825049e28
        .quad   0x953d19047b13ef4e, 0xa965745fa8b8f4a1, 0x5e53071f517a976c, 0x230f3a0972272f9e
        .quad   0x1b8de323be0c58dd, 0xd9cf7b61bde661f1, 0x1d8945dfdce21f58, 0xf9da5707ecdaf901
        .quad   0x65180e9e267a6f99, 0xe20861dfda5d65ba, 0xe49f2e300a844efc, 0xca5a32c532f4cacc
        .quad   0x0b322c3b66454a67, 0x42a8fd1b4611c2db, 0x1aa6e09a1d5af453, 0xf10fd2bd679bd09d
        .quad   0xcbe13d9f8418c82b, 0xe1d83a2f8a0674bb, 0x778b0da876fba469, 0x2541c4d1c0901a48
        .quad   0x4df09aaa310ebbc4, 0x735f364efef82db5, 0x3094c5ae49a0eb86, 0x1b21941f4301ccd9
        .quad   0x505fdf7c2b89d614, 0x42cae8d69292bcb5, 0x6bbcf19ad753a659, 0x4a75260cbbcfc094
        .quad   0xddb13c4f7606f801, 0x7a9655547bafd80a, 0x45ba90fe61b0b87d, 0xe80208767b1e4850
        .quad   0xd8fc606d000b741e, 0xe2a3153669fed0a5, 0xb7c1e06c3cf53a53, 0xd0b371e0020a964f
        .quad   0x281555549411a656, 0xab5130bd34058cb4, 0x1d052926c5b89963, 0xfd88ac1c7ffa8bd2
        .quad   0x4ec7b62c3e74c4c3, 0x2967dcbbe1acb0ad, 0x12ff3da34cfbf807, 0x0d8babd2b30d2bbe
        .quad   0x5451e03faab45e70, 0xb9686b32ffb04795, 0x4dd7caec10957b80, 0x29e1d0915b1ff424
        .quad   0xa6fb998237a07c23, 0x17f2e669287ff1d8, 0x67d742c99219d756, 0x9743b7b9ca345ab6
        .quad   0x035cef518c2f2c7a, 0x2c493e919e9a6e3d, 0x8cfbc705e2038baf, 0x96bc84a87dea6f07
        .quad   0x18ca66b2c81590f7, 0x28c45fd3755fd39b, 0x7a25f7f746b0f425, 0xdca0f6eece5a3cbc
        .quad   0xeca571b050a5e30c, 0x20e2a9b800b270bb, 0x973ac3d6be8c9290, 0xda3635b033c25d49
        .quad   0x055a0337373c14de, 0xa236f2c2dcb5edf1, 0xaf29da3939e16a53, 0x6ae06ed5950669b2
        .quad   0x9fcb1bf64b509eed, 0xc9aa5f20650c44ba, 0x633c959682d59a9a, 0x6a9b5c765108bff3
        .quad   0xfb476cea5cd86398, 0x6628804fc55e8ec9, 0x29e3eb42ac7e0a90, 0xfd06edd436b25f8a
        .quad   0xdc74d26062bb1467, 0x7618673793063c97, 0x3291b87a0c6cf4e8, 0x41b5af1a58c7894e
        .quad   0x60f35943c53f5270, 0xccc1711b4b61b3a6, 0x5eebb5ed828c4af3, 0xd900696d90a874be
        .quad   0xb9c26a929f2ad0a7, 0x090ec0a1c305ea28, 0xccdc3134829e611f, 0x2cafeda14e42952d
        .quad   0x09fd8a554d5d037f, 0xb9a8c00d36ab8ba1, 0xb514bdf18dc6f2ab, 0x78af41bef08ab7f1
        .quad   0xb9ab70961a5efd43, 0xdf1753629b3ea417, 0x5ef2787f80beeb99, 0x44de1bb85ccfc00c
        .quad   0xe3fb245c5c20c6c3, 0x167bde02f721dd0f, 0x89cd03d8588073fc, 0x5b89f0643be0bf47
        .quad   0x83873bf672f50a2b, 0x4f6ac983fa4860ef, 0x86b45249b25845cc, 0x422e1ec5cb3a7664
        .quad   0x608d8d2e40fb0a54, 0x9ff57326b898db2c, 0xca51629a08121c1d, 0x40a0c012330a0525
        .quad   0x22ed7336cf1a1c9e, 0x7a399cb75d482201, 0xfea849a3fa20ba74, 0x2caa3471d81cb612
        .quad   0xd31f11c5afcf82bc, 0x3af745572bb81d11, 0x9a905b1bc7f1a182, 0x1f401d6b9c23f38b
        .quad   0xdddcb5e8901b4530, 0x258af011e5c02602, 0x5ad408cf7d1b8b47, 0x97c361a58069b1f4
        .quad   0xc9a1b336806d7675, 0x32280ef4db489588, 0xddaf0f0f99c1473b, 0xe87e8c6b649d5887
        .quad   0xde89369159846f07, 0xc63153123876a102, 0x80a56607981f47c2, 0x1450e38506c775cc
        .quad   0xe8b9c3308c865ac9, 0x7358f4e9a9ed3c99, 0xc5580d17cda93810, 0xbc2bdc0078740aed
        .quad   0x38d3f82a2cc05e14, 0x927f031b773cbf0c, 0xd478a1be2db7a241, 0x767ca2be355bfd97
        .quad   0x65c5537764e51637, 0xf5b7979516b922fd, 0x023121f1c5bd7fa0, 0x1433e0ea94db84f6
        .quad   0x6600a372fe74d889, 0x25420af42c48b3d7, 0x8156da6413bcdafb, 0x2b189d143b288b1a
        .quad   0x032466d82346db41, 0xa0516277b7a13abd, 0x447456c32013f262, 0xc5f1caa3124b1028
        .quad   0x505490135dafed80, 0xcce873f568641c2c, 0xffa734fe7e7d472f, 0x14d64623bc28f586
        .quad   0x9dc926ff3eb99d49, 0x16946498cb3f9406, 0xda40d475be991e06, 0x1fba674b8a5e9f2f
        .quad   0xee1b42d803716d00, 0x5bd04192fb8c19b3, 0x8151bb19fd59307e, 0xac83bad40b4c5e35
        .quad   0x693ca61f0aa2062a, 0xa6cd3b61b974c8b6, 0x745a247caf3e583b, 0x6deb689a58858e5a
        .quad   0x34500feecf16eb6c, 0x873c47adaff97a52, 0x0c734dbe5ae1cd40, 0x0dab07f60adbe72d
        .quad   0xc1d7e3bdf2025d2c, 0x04e7c1bcb1b96668, 0xc181f54d08bd78da, 0x900a627c89804712
        .quad   0x360bc70420239b1f, 0xc1785dbee5c73811, 0xaa48b9de14cf35bb, 0xfc49d0775362b076
        .quad   0xf16ec822d3c92876, 0x10cf29b56c8d6592, 0xa92e32a764245f33, 0xfb6cc58cb36a797a
        .quad   0x4a1618436ddb90fa, 0xd0bd0036f0cb95bb, 0x54588a6b1874499e, 0x5879fbac73c82c61
        .quad   0xf0b2aebc3da4d59f, 0x3b38ebd9ae46563a, 0x51f460e5b1af3b31, 0xab463da3bd08b0b0
        .quad   0xe54a32a3f341dd65, 0xbd75b46052b66126, 0xe763ea2cd7964608, 0xe0a8f99ea182d6e2
        .quad   0x8e8b0595ccc2ecfa, 0xf721a4e9dac43352, 0xab42c9d8ec83ac9b, 0xd8c6e812536031d0
        .quad   0xa3d7584dd64f474f, 0x540b456e61912521, 0x7ba597484d181443, 0xc87866009de8cb33
        .quad   0x52422fd85069fcf0, 0xeba969ffa4753ec2, 0xffb6623c36f04a71, 0xff43a740b7adb76d
        .quad   0x6d532a698e304c94, 0xbc1c81de324936b9, 0x095afbbe02d0e168, 0xcc2085c37924e7de
        .quad   0xc09c9d6038cb8259, 0xe2b25df0cb306ae5, 0xdaa539a82a082f74, 0xacfa7db97ec71d3a
        .quad   0x1f80776b2fcf27f9, 0xb55f4cda68e7fa1a, 0x46163a9d918fbb66, 0xd8cfe5fb11cad665
        .quad   0x4db7924648159453, 0x167a8a2d0f4d0b86, 0x72594331e8b6a70d, 0xa17bab1b4580e3a0
        .quad   0xd3585df85d1b9033, 0x85a60a5cd8afe402, 0xd1bca64176bff755, 0x504f05090cc3f7b4
        .quad   0x872dad5cdc0fbf3c, 0x535955bb5c2baf98, 0x17f890c764978d96, 0x6320a7328b3f0cb2
        .quad   0x96c13a7fc6058de4, 0xd568006ec1093998, 0x24c8673706eae184, 0xfd9e17910d0fe1ca
        .quad   0xc4fa73d09ff2c4ad, 0x17dc7a0c11c17963, 0x3695417b10849384, 0x218f66d56b9c61e5
        .quad   0xf71e7411b6c1b134, 0xf29a8e0f5c8bcfa2, 0x3dce85975af749f2, 0x1cd0331b9378b78e
        .quad   0x1f22b3b761908753, 0x7cad347d2bc2fc06, 0x89aec3f1dbfb26dd, 0x458c88c1fbbacb14
        .quad   0x791eb591f98cc3f1, 0x8e92c6fae94cf21a, 0x11b7a86041d9803e, 0x7ff37d16c9620752
        .quad   0xfc2ba8a5636b76c1, 0xb12a00c0640f26fc, 0x3c2cd400feb469aa, 0x83b1aa7f78f23ad1
        .quad   0x5d2691d9014e77da, 0x3b4874781d5edf89, 0x51edc83460727579, 0x4bbe303a52bd4832
        .quad   0x02ab5a2ce8c88301, 0xcf4d5209b1d0fc58, 0x71b8f532d9e29b09, 0xd0368a1bf1a136aa
        .quad   0x38f983df5ddc7712, 0x648c6bf64294554e, 0x7c7f798cfd061bd6, 0xd32d801ff084855e
        .quad   0x8f57d3e58438a26b, 0x4a5176e6abebfecc, 0xfb7ac9c642f62bc3, 0xfa8d8cbb6c705380
        .quad   0xe64310a423a1c74d, 0x8386ddd6b79ab357, 0x96e1b3bd6af24f0e, 0x7b7a38b7a80c8606
        .quad   0x62de880b7969a830, 0x6f6df9990afed489, 0xb81a4e1ccb8e43bc, 0xde7e4da393b3f857
        .quad   0x55831cb278048639, 0xacd0726e9d268be1, 0x3d524727b8343887, 0x6c111990a6d69124
        .quad   0xc0bd3d2eac8875ae, 0xc1228d99c6426017, 0x81ce1e2b204011f5, 0x5736705cb096ab3b
        .quad   0xf09550093b52cd51, 0xd89e699e4fdadb61, 0xc3b07b1696bc087c, 0x37596c8771f84ed5
        .quad   0x928a7d92bd25c8bc, 0xbab0b221153c8a0d, 0x29e12ef17ed7640f, 0x1bc9599b5cd13b1c
        .quad   0x3d3274de46821670, 0x7c3b22577a5b2901, 0x8e89b455fbd68acc, 0xe981b06a26e3fa53
        .quad   0x704431da0d2fda2b, 0x5f58f7399a03f444, 0x7cfe62dd7e13af9c, 0x43cd223fc8f982d1
        .quad   0xfda18559c2790630, 0x08247044b2c9cf8b, 0x35a0a4c1a1f93d1c, 0x6fd6906c77128ab4
        .quad   0x1c39cdad1320895f, 0x7af4ade6905279b7, 0xe2742ba398308d4d, 0xf84339ec84c84071
