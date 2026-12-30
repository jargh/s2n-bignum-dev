// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Reduce modulo field characteristic, z := x mod p_448
// Input x[7]; output z[7]
//
//    extern void bignum_mod_p448_7(uint64_t z[static 7], const uint64_t x[static 7]);
//
// Standard x86-64 ABI: RDI = z, RSI = x
// Microsoft x64 ABI:   RCX = z, RDX = x
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86.h"

        .intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_mod_p448_7)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_mod_p448_7)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_mod_p448_7)
        .text
        .balign 64

#define z rdi
#define x rsi

// Digits; d6 re-uses the x pointer once safe to do so

#define d0 rax
#define d1 rcx
#define d2 r8
#define d3 r9
#define d4 r10
#define d5 r11
#define d6 rsi

// The constant 2^32, and the correction later in the same register

#define c rdx

S2N_BN_SYMBOL(bignum_mod_p448_7):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(rdi)
        CFI_PUSH(rsi)
        mov     rdi, rcx
        mov     rsi, rdx
#endif

// Since x < 2^448 < 2 * p_448, at most one subtraction of p_448 is needed.
// Form s = (x + 2^224 + 1) mod 2^448 = (x - p_448) mod 2^448, with
// CF set <=> x + 2^224 + 1 >= 2^448 <=> x >= p_448.

        mov     c, 0x100000000
        mov     d0, [x]
        add     d0, 1
        mov     d1, [x+8]
        adc     d1, 0
        mov     d2, [x+16]
        adc     d2, 0
        mov     d3, [x+24]
        adc     d3, c
        mov     d4, [x+32]
        adc     d4, 0
        mov     d5, [x+40]
        adc     d5, 0
        mov     d6, [x+48]
        adc     d6, 0

// If x >= p_448 then s = x - p_448 is the answer. Otherwise we want
// x = s - (2^224 + 1). So complement the carry, getting CF = [x < p_448],
// and make c = 2^32 * CF without losing CF (the "neg" sets it again),
// then subtract (2^224 + 1) * CF, using CF itself for the lowest digit.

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

S2N_BN_SIZE_DIRECTIVE(bignum_mod_p448_7)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
