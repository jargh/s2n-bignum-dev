// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Add modulo p_448, z := (x + y) mod p_448, assuming x and y reduced
// Inputs x[7], y[7]; output z[7]
//
//    extern void bignum_add_p448(uint64_t z[static 7], const uint64_t x[static 7],
//                                const uint64_t y[static 7]);
//
// Standard x86-64 ABI: RDI = z, RSI = x, RDX = y
// Microsoft x64 ABI:   RCX = z, RDX = x, R8 = y
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86.h"

        .intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_add_p448)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_add_p448)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_add_p448)
        .text
        .balign 64

#define z rdi
#define x rsi
#define y rdx

// Digits of the sum; d2 re-uses the x pointer once safe to do so

#define d0 rax
#define d1 rcx
#define d2 rsi
#define d3 r8
#define d4 r9
#define d5 r10
#define d6 r11

// The constant 2^32 at the start, in the same register as d1

#define k rcx

// The correction at the end, re-using the y pointer

#define c rdx

S2N_BN_SYMBOL(bignum_add_p448):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(rdi)
        CFI_PUSH(rsi)
        mov     rdi, rcx
        mov     rsi, rdx
        mov     rdx, r8
#endif

// Load the top four digits of x and add 2^224 to x, getting
// [d6;d5;d4;d3;x2;x1;x0] = x + 2^224. Since x < p_448 this
// is < 2^448, so we can ignore the final carry-out.

        mov     k, 0x100000000
        mov     d3, [x+24]
        add     d3, k
        mov     d4, [x+32]
        adc     d4, 0
        mov     d5, [x+40]
        adc     d5, 0
        mov     d6, [x+48]
        adc     d6, 0

// Now add y with a forced carry-in, getting the 448-bit result
// s = (x + y + 2^224 + 1) mod 2^448 = (x + y - p_448) mod 2^448,
// with CF set <=> x + y + 2^224 + 1 >= 2^448 <=> x + y >= p_448.

        mov     d0, [x]
        mov     d1, [x+8]
        mov     d2, [x+16]
        stc
        adc     d0, [y]
        adc     d1, [y+8]
        adc     d2, [y+16]
        adc     d3, [y+24]
        adc     d4, [y+32]
        adc     d5, [y+40]
        adc     d6, [y+48]

// If x + y >= p_448 then s = x + y - p_448 is the answer. Otherwise
// we want x + y = s - (2^224 + 1). So complement the carry, getting
// CF = [x + y < p_448], and make c = 2^32 * CF without losing CF (the
// "neg" sets it again), then subtract (2^224 + 1) * CF, using CF
// itself for the lowest digit.

        cmc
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

S2N_BN_SIZE_DIRECTIVE(bignum_add_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
