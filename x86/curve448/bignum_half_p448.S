// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Halve modulo p_448, z := (x / 2) mod p_448, assuming x reduced
// Input x[7]; output z[7]
//
//    extern void bignum_half_p448(uint64_t z[static 7], const uint64_t x[static 7]);
//
// Standard x86-64 ABI: RDI = z, RSI = x
// Microsoft x64 ABI:   RCX = z, RDX = x
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86.h"

        .intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_half_p448)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_half_p448)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_half_p448)
        .text
        .balign 64

#define z rdi
#define x rsi

#define d0 rax
#define d1 rcx
#define d2 rdx
#define d3 r8
#define d4 r9
#define d5 r10
#define d6 r11

// The parity bit, re-using the x pointer once safe to do so

#define m rsi
#define mshort esi

S2N_BN_SYMBOL(bignum_half_p448):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(rdi)
        CFI_PUSH(rsi)
        mov     rdi, rcx
        mov     rsi, rdx
#endif

// Load the input

        mov     d0, [x]
        mov     d1, [x+8]
        mov     d2, [x+16]
        mov     d3, [x+24]
        mov     d4, [x+32]
        mov     d5, [x+40]
        mov     d6, [x+48]

// Let m = x mod 2. We want (x + m * p_448) / 2, which is
// floor(x / 2) + m * (p_448 + 1) / 2 = floor(x / 2) + m * (2^447 - 2^223)

        mov     mshort, 1
        and     m, d0

// Shift right one place, shifting m in at the top, to get
// floor(x / 2) + m * 2^447, and write back the low digits

        shrd    d0, d1, 1
        mov     [z], d0
        shrd    d1, d2, 1
        mov     [z+8], d1
        shrd    d2, d3, 1
        mov     [z+16], d2
        shrd    d3, d4, 1
        shrd    d4, d5, 1
        shrd    d5, d6, 1
        shrd    d6, m, 1

// Now subtract m * 2^223 and write back the top digits. Since x < p_448
// the result is < p_448, and there is no borrow out at the top either.

        shl     m, 31
        sub     d3, m
        mov     [z+24], d3
        sbb     d4, 0
        mov     [z+32], d4
        sbb     d5, 0
        mov     [z+40], d5
        sbb     d6, 0
        mov     [z+48], d6

// Return

#if WINDOWS_ABI
        CFI_POP(rsi)
        CFI_POP(rdi)
#endif
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_half_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
