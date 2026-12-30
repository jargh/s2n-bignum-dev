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

#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_mod_p448_7)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_mod_p448_7)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_mod_p448_7)
        .text
        .balign 64

#define z %rdi
#define x %rsi

// Digits; d6 re-uses the x pointer once safe to do so

#define d0 %rax
#define d1 %rcx
#define d2 %r8
#define d3 %r9
#define d4 %r10
#define d5 %r11
#define d6 %rsi

// The constant 2^32, and the correction later in the same register

#define c %rdx

S2N_BN_SYMBOL(bignum_mod_p448_7):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(%rdi)
        CFI_PUSH(%rsi)
        movq    %rcx, %rdi
        movq    %rdx, %rsi
#endif

// Since x < 2^448 < 2 * p_448, at most one subtraction of p_448 is needed.
// Form s = (x + 2^224 + 1) mod 2^448 = (x - p_448) mod 2^448, with
// CF set <=> x + 2^224 + 1 >= 2^448 <=> x >= p_448.

        movq    $0x100000000, c
        movq    (x), d0
        addq    $1, d0
        movq    8(x), d1
        adcq    $0, d1
        movq    16(x), d2
        adcq    $0, d2
        movq    24(x), d3
        adcq    c, d3
        movq    32(x), d4
        adcq    $0, d4
        movq    40(x), d5
        adcq    $0, d5
        movq    48(x), d6
        adcq    $0, d6

// If x >= p_448 then s = x - p_448 is the answer. Otherwise we want
// x = s - (2^224 + 1). So complement the carry, getting CF = [x < p_448],
// and make c = 2^32 * CF without losing CF (the "neg" sets it again),
// then subtract (2^224 + 1) * CF, using CF itself for the lowest digit.

        cmc
        sbbq    c, c
        shlq    $32, c
        negq    c

        sbbq    $0, d0
        sbbq    $0, d1
        sbbq    $0, d2
        sbbq    c, d3
        sbbq    $0, d4
        sbbq    $0, d5
        sbbq    $0, d6

// Store the result

        movq    d0, (z)
        movq    d1, 8(z)
        movq    d2, 16(z)
        movq    d3, 24(z)
        movq    d4, 32(z)
        movq    d5, 40(z)
        movq    d6, 48(z)

#if WINDOWS_ABI
        CFI_POP(%rsi)
        CFI_POP(%rdi)
#endif
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_mod_p448_7)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
