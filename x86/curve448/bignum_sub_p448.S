// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Subtract modulo p_448, z := (x - y) mod p_448
// Inputs x[7], y[7]; output z[7]
//
//    extern void bignum_sub_p448(uint64_t z[static 7], const uint64_t x[static 7],
//                                const uint64_t y[static 7]);
//
// Standard x86-64 ABI: RDI = z, RSI = x, RDX = y
// Microsoft x64 ABI:   RCX = z, RDX = x, R8 = y
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86.h"

        .intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_sub_p448)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_sub_p448)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_sub_p448)
        .text
        .balign 64

#define z rdi
#define x rsi
#define y rdx

// Digits of the difference; d6 re-uses the x pointer once safe to do so

#define d0 rax
#define d1 rcx
#define d2 r8
#define d3 r9
#define d4 r10
#define d5 r11
#define d6 rsi

// The correction, re-using the y pointer

#define c rdx

S2N_BN_SYMBOL(bignum_sub_p448):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(rdi)
        CFI_PUSH(rsi)
        mov     rdi, rcx
        mov     rsi, rdx
        mov     rdx, r8
#endif

// First just subtract the numbers as [d6;d5;d4;d3;d2;d1;d0] = x - y

        mov     d0, [x]
        sub     d0, [y]
        mov     d1, [x+8]
        sbb     d1, [y+8]
        mov     d2, [x+16]
        sbb     d2, [y+16]
        mov     d3, [x+24]
        sbb     d3, [y+24]
        mov     d4, [x+32]
        sbb     d4, [y+32]
        mov     d5, [x+40]
        sbb     d5, [y+40]
        mov     d6, [x+48]
        sbb     d6, [y+48]

// Now if x < y we want (x - y) + p_448 == (x - y) - (2^224 + 1)
// (mod 2^448), otherwise just the existing x - y. So make c = 2^32 * CF
// without losing CF (the "neg" sets it again) then subtract
// (2^224 + 1) * CF, using CF itself for the lowest digit.

        sbb     c, c
        shl     c, 32
        neg     c

        sbb     d0, 0
        sbb     d1, 0
        sbb     d2, 0
        sbb     d3, c
        sbb     d4, 0
        sbb     d5, 0
        sbb     d6, 0

// Store the result

        mov     [z], d0
        mov     [z+8], d1
        mov     [z+16], d2
        mov     [z+24], d3
        mov     [z+32], d4
        mov     [z+40], d5
        mov     [z+48], d6

#if WINDOWS_ABI
        CFI_POP(rsi)
        CFI_POP(rdi)
#endif
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_sub_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
