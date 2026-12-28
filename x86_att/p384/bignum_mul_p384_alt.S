// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Multiply modulo p_384, z := (x * y) mod p_384
// Inputs x[6], y[6]; output z[6]
//
//    extern void bignum_mul_p384_alt(uint64_t z[static 6],
//                                    const uint64_t x[static 6],
//                                    const uint64_t y[static 6]);
//
// Standard x86-64 ABI: RDI = z, RSI = x, RDX = y
// Microsoft x64 ABI:   RCX = z, RDX = x, R8 = y
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_mul_p384_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_mul_p384_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_mul_p384_alt)
        .text
        .balign 64

S2N_BN_SYMBOL(bignum_mul_p384_alt):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(%rdi)
        CFI_PUSH(%rsi)
        movq    %rcx, %rdi
        movq    %rdx, %rsi
        movq    %r8, %rdx
#endif

// Save more registers to play with and make room for the low half of
// the 12-word product

        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)
        CFI_PUSH(%r13)
        CFI_PUSH(%r14)
        CFI_PUSH(%r15)
        CFI_DEC_RSP(48)

// Copy y into a safe register to start with

        movq    %rdx, %rcx

// The 12-word product 2^384 * h + l of x and y is formed column by column
// using MUL as in bignum_mul_6_12_alt, the low words l being written to
// the stack as they are completed and the high words h ending up in
// [%r13;%r12;%r11;%r10;%r9;%r8].
//
// The product is then reduced using the special form of p_384. Since
// p_384 = 2^384 - c where c = 2^128 + 2^96 - 2^32 + 1, we have
// 2^384 == c (mod p_384), so a part 2^384 * g of a number above a window
// of 6 words can be folded into the window as c * g, where
// c * g = g + 2^128 * g + 2^64 * s - s with s = 2^32 * g formed with shl
// and shld, for g of 4 words with the top one < 2^32. The first fold
// takes words 9..11 of the product t = l + 2^384 * h into words 3..8 and
// adds 2^384, giving r1 == t + c (mod p_384) of 10 words whose part g
// above 2^384 satisfies 1 <= g < 2^193. The second fold takes g into
// words 0..5, giving r with c <= r < 2^384 + 2^322 and r == t + c
// (mod p_384). The fully reduced result is then r - 2^384 if r >= 2^384
// and r - c otherwise, an addition of p_384 modulo 2^384 masked by bit
// 384 of r, with no comparison with p_384 needed. This works for any
// inputs < 2^384, whether or not they are reduced mod p_384. The same
// reduction code is used in bignum_mul_p384, bignum_sqr_p384,
// bignum_mul_p384_alt and bignum_sqr_p384_alt.

        movq    (%rsi), %rax
        mulq     (%rcx)
        movq    %rax, (%rsp)
        movq    %rdx, %rbx
        xorl    %ebp, %ebp
        xorl    %r14d, %r14d
        movq    (%rsi), %rax
        mulq     8(%rcx)
        addq    %rax, %rbx
        adcq    %rdx, %rbp
        adcq    %r14, %r14
        movq    8(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %rbx
        adcq    %rdx, %rbp
        adcq    $0, %r14
        movq    %rbx, 8(%rsp)
        xorl    %ebx, %ebx
        movq    (%rsi), %rax
        mulq     16(%rcx)
        addq    %rax, %rbp
        adcq    %rdx, %r14
        adcq    %rbx, %rbx
        movq    8(%rsi), %rax
        mulq     8(%rcx)
        addq    %rax, %rbp
        adcq    %rdx, %r14
        adcq    $0, %rbx
        movq    16(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %rbp
        adcq    %rdx, %r14
        adcq    $0, %rbx
        movq    %rbp, 16(%rsp)
        xorl    %ebp, %ebp
        movq    (%rsi), %rax
        mulq     24(%rcx)
        addq    %rax, %r14
        adcq    %rdx, %rbx
        adcq    %rbp, %rbp
        movq    8(%rsi), %rax
        mulq     16(%rcx)
        addq    %rax, %r14
        adcq    %rdx, %rbx
        adcq    $0, %rbp
        movq    16(%rsi), %rax
        mulq     8(%rcx)
        addq    %rax, %r14
        adcq    %rdx, %rbx
        adcq    $0, %rbp
        movq    24(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %r14
        adcq    %rdx, %rbx
        adcq    $0, %rbp
        movq    %r14, 24(%rsp)
        xorl    %r8d, %r8d
        movq    (%rsi), %rax
        mulq     32(%rcx)
        addq    %rax, %rbx
        adcq    %rdx, %rbp
        adcq    %r8, %r8
        movq    8(%rsi), %rax
        mulq     24(%rcx)
        addq    %rax, %rbx
        adcq    %rdx, %rbp
        adcq    $0, %r8
        movq    16(%rsi), %rax
        mulq     16(%rcx)
        addq    %rax, %rbx
        adcq    %rdx, %rbp
        adcq    $0, %r8
        movq    24(%rsi), %rax
        mulq     8(%rcx)
        addq    %rax, %rbx
        adcq    %rdx, %rbp
        adcq    $0, %r8
        movq    32(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %rbx
        adcq    %rdx, %rbp
        adcq    $0, %r8
        movq    %rbx, 32(%rsp)
        xorl    %r9d, %r9d
        movq    (%rsi), %rax
        mulq     40(%rcx)
        addq    %rax, %rbp
        adcq    %rdx, %r8
        adcq    %r9, %r9
        movq    8(%rsi), %rax
        mulq     32(%rcx)
        addq    %rax, %rbp
        adcq    %rdx, %r8
        adcq    $0, %r9
        movq    16(%rsi), %rax
        mulq     24(%rcx)
        addq    %rax, %rbp
        adcq    %rdx, %r8
        adcq    $0, %r9
        movq    24(%rsi), %rax
        mulq     16(%rcx)
        addq    %rax, %rbp
        adcq    %rdx, %r8
        adcq    $0, %r9
        movq    32(%rsi), %rax
        mulq     8(%rcx)
        addq    %rax, %rbp
        adcq    %rdx, %r8
        adcq    $0, %r9
        movq    40(%rsi), %rax
        mulq     (%rcx)
        addq    %rax, %rbp
        adcq    %rdx, %r8
        adcq    $0, %r9
        movq    %rbp, 40(%rsp)
        xorl    %r10d, %r10d
        movq    8(%rsi), %rax
        mulq     40(%rcx)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    %r10, %r10
        movq    16(%rsi), %rax
        mulq     32(%rcx)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0, %r10
        movq    24(%rsi), %rax
        mulq     24(%rcx)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0, %r10
        movq    32(%rsi), %rax
        mulq     16(%rcx)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0, %r10
        movq    40(%rsi), %rax
        mulq     8(%rcx)
        addq    %rax, %r8
        adcq    %rdx, %r9
        adcq    $0, %r10
        xorl    %r11d, %r11d
        movq    16(%rsi), %rax
        mulq     40(%rcx)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    %r11, %r11
        movq    24(%rsi), %rax
        mulq     32(%rcx)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0, %r11
        movq    32(%rsi), %rax
        mulq     24(%rcx)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0, %r11
        movq    40(%rsi), %rax
        mulq     16(%rcx)
        addq    %rax, %r9
        adcq    %rdx, %r10
        adcq    $0, %r11
        xorl    %r12d, %r12d
        movq    24(%rsi), %rax
        mulq     40(%rcx)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    %r12, %r12
        movq    32(%rsi), %rax
        mulq     32(%rcx)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0, %r12
        movq    40(%rsi), %rax
        mulq     24(%rcx)
        addq    %rax, %r10
        adcq    %rdx, %r11
        adcq    $0, %r12
        xorl    %r13d, %r13d
        movq    32(%rsi), %rax
        mulq     40(%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    %r13, %r13
        movq    40(%rsi), %rax
        mulq     32(%rcx)
        addq    %rax, %r11
        adcq    %rdx, %r12
        adcq    $0, %r13
        movq    40(%rsi), %rax
        mulq     40(%rcx)
        addq    %rax, %r12
        adcq    %rdx, %r13

// Fold 1: with g = [0;%r13;%r12;%r11] (words 9..11 of t) form
// r1 = t - 2^576 * g + 2^192 * c * g + 2^384, adding c * g and 2^384 into
// the window [%r10;%r9;%r8;l5;l4;l3] of words 3..8 of t. First add
// g + 2^128 * g, except for g0 at window word 2 and g3 at window word 3,
// which go in below, with the top window word part (g3 + carry) in %r14

        movq    24(%rsp), %rbx
        movq    32(%rsp), %rcx
        movq    40(%rsp), %rdx
        xorl    %ebp, %ebp
        movl    $1, %esi
        movq    %rbp, %r14
        addq    %r11, %rbx
        adcq    %r12, %rcx
        adcq    %r13, %rdx
        adcq    %r12, %r8
        adcq    %r13, %r9
        adcq    $0, %r14

// Form s = 2^32 * g = [%rbp;%r13;%r12;%rax], subtract its low word from window
// word 0, and form the rest of 2^64 * s - s as
// [%rbp;%r13;%r12;%rax] - [0;%rbp;%r13;%r12] with the borrow, which cannot be
// negative. Add g0 at window word 2 and, from %rsi, g3 + 1 at window word 3
// (the 1 being 2^384), then add all this and %r14 to window words 1..5.
// This gives words 3..9 of r1 in [CF;%r10;%r9;%r8;%rdx;%rcx;%rbx], its words
// 0..2 being l0, l1 and l2 on the stack.

        movq    %r11, %rax
        shldq   $32, %r13, %rbp
        shldq   $32, %r12, %r13
        shldq   $32, %r11, %r12
        shlq    $32, %rax
        subq    %rax, %rbx
        sbbq    %r12, %rax
        sbbq    %r13, %r12
        sbbq    %rbp, %r13
        sbbq    $0, %rbp
        addq    %r11, %r12
        adcq    %rsi, %r13
        adcq    $0, %rbp
        addq    %rax, %rcx
        adcq    %r12, %rdx
        adcq    %r13, %r8
        adcq    %rbp, %r9
        adcq    %r14, %r10

// Fold 2: with g = [CF;%r10;%r9;%r8] = r1 DIV 2^384, where 1 <= g < 2^193,
// form r = (r1 MOD 2^384) + c * g in the same way, adding c * g into the
// window [%rdx;%rcx;%rbx;l2;l1;l0] of words 0..5 of r1, with g3 (in %rbp)
// going in at window word 3 from %rsi. Then c <= r < 2^384 + 2^322 and
// r == t + c (mod p_384), in [CF;%rdx;%rcx;%rbx;%r13;%r12;%r11]

        movl    $0, %ebp
        adcq    $0, %rbp
        movq    %rbp, %rsi
        movq    (%rsp), %r11
        movq    8(%rsp), %r12
        movq    16(%rsp), %r13
        movq    %rbp, %r14
        addq    %r8, %r11
        adcq    %r9, %r12
        adcq    %r10, %r13
        adcq    %r9, %rbx
        adcq    %r10, %rcx
        adcq    $0, %r14
        movq    %r8, %rax
        shldq   $32, %r10, %rbp
        shldq   $32, %r9, %r10
        shldq   $32, %r8, %r9
        shlq    $32, %rax
        subq    %rax, %r11
        sbbq    %r9, %rax
        sbbq    %r10, %r9
        sbbq    %rbp, %r10
        sbbq    $0, %rbp
        addq    %r8, %r9
        adcq    %rsi, %r10
        adcq    $0, %rbp
        addq    %rax, %r12
        adcq    %r9, %r13
        adcq    %r10, %rbx
        adcq    %rbp, %rcx
        adcq    %r14, %rdx

// Final correction: r == t + c (mod p_384) with c <= r < 2^384 + 2^322,
// so the reduced result is r - 2^384 if bit 384 of r is set, otherwise
// r - c = r + p_384 - 2^384. The mask %rax = (bit 384 of r) - 1 is all ones
// iff r < 2^384, so add p_384 AND %rax to the low 384 bits of r, ignoring
// the carry, with the words of p_384 AND %rax formed from %rax.

        movq    $-1, %rax
        adcq    $0, %rax
        movl    %eax, %r8d
        movq    %rax, %r9
        xorq    %r8, %r9
        leaq    (%rax,%rax), %r10
        addq    %r8, %r11
        adcq    %r9, %r12
        adcq    %r10, %r13
        adcq    %rax, %rbx
        adcq    %rax, %rcx
        adcq    %rax, %rdx

// Store the result

        movq    %r11, (%rdi)
        movq    %r12, 8(%rdi)
        movq    %r13, 16(%rdi)
        movq    %rbx, 24(%rdi)
        movq    %rcx, 32(%rdi)
        movq    %rdx, 40(%rdi)

// Restore registers and return

        CFI_INC_RSP(48)
        CFI_POP(%r15)
        CFI_POP(%r14)
        CFI_POP(%r13)
        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)

#if WINDOWS_ABI
        CFI_POP(%rsi)
        CFI_POP(%rdi)
#endif
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_mul_p384_alt)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
