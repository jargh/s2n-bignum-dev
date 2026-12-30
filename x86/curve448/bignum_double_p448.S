// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Double modulo p_448, z := (2 * x) mod p_448, assuming x reduced
// Input x[7]; output z[7]
//
//    extern void bignum_double_p448(uint64_t z[static 7],
//                                   const uint64_t x[static 7]);
//
// Standard x86-64 ABI: RDI = z, RSI = x
// Microsoft x64 ABI:   RCX = z, RDX = x
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86.h"

        .intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_double_p448)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_double_p448)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_double_p448)
        .text
        .balign 64

#define z rdi
#define x rsi

// Digits of the sum

#define d0 rax
#define d1 rcx
#define d2 rdx
#define d3 r8
#define d4 r9
#define d5 r10
#define d6 r11

// The constant 2^32 at the start, in the same register as d1

#define k rcx

// The correction at the end, re-using the x pointer

#define c rsi

S2N_BN_SYMBOL(bignum_double_p448):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(rdi)
        CFI_PUSH(rsi)
        mov     rdi, rcx
        mov     rsi, rdx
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

// Now add x again with a forced carry-in, getting the 448-bit result
// s = (2 * x + 2^224 + 1) mod 2^448 = (2 * x - p_448) mod 2^448,
// with CF set <=> 2 * x + 2^224 + 1 >= 2^448 <=> 2 * x >= p_448.

        mov     d0, [x]
        mov     d1, [x+8]
        mov     d2, [x+16]
        stc
        adc     d0, d0
        adc     d1, d1
        adc     d2, d2
        adc     d3, [x+24]
        adc     d4, [x+32]
        adc     d5, [x+40]
        adc     d6, [x+48]

// If 2 * x >= p_448 then s = 2 * x - p_448 is the answer. Otherwise
// we want 2 * x = s - (2^224 + 1). So complement the carry, getting
// CF = [2 * x < p_448], and make c = 2^32 * CF without losing CF (the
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

S2N_BN_SIZE_DIRECTIVE(bignum_double_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
