// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Negate modulo p_448, z := (-x) mod p_448, assuming x reduced
// Input x[7]; output z[7]
//
//    extern void bignum_neg_p448(uint64_t z[static 7], const uint64_t x[static 7]);
//
// Standard x86-64 ABI: RDI = z, RSI = x
// Microsoft x64 ABI:   RCX = z, RDX = x
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_neg_p448)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_neg_p448)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_neg_p448)
        .text
        .balign 64

#define z %rdi
#define x %rsi

// Digits; d6 re-uses the x pointer once safe to do so

#define d0 %rax
#define d1 %rcx
#define d2 %rdx
#define d3 %r8
#define d4 %r9
#define d5 %r10
#define d6 %rsi

// The mask, and its shift by 32 (re-using d0 once that is stored)

#define q %r11
#define t %rax

S2N_BN_SYMBOL(bignum_neg_p448):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(%rdi)
        CFI_PUSH(%rsi)
        movq    %rcx, %rdi
        movq    %rdx, %rsi
#endif

// Load all the digits of x and let q be an OR of all of them

        movq    (x), d0
        movq    d0, q
        movq    8(x), d1
        orq     d1, q
        movq    16(x), d2
        orq     d2, q
        movq    24(x), d3
        orq     d3, q
        movq    32(x), d4
        orq     d4, q
        movq    40(x), d5
        orq     d5, q
        movq    48(x), d6
        orq     d6, q

// Turn q into a bitmask for "input is nonzero", so that we avoid doing
// -0 = p_448 and hence maintain strict modular reduction

        negq    q
        sbbq    q, q

// Since p_448 = (2^448 - 1) - 2^224 we have p_448 - x = (x XOR q) - 2^224
// when q is all 1s, while for x = 0 just x XOR q = 0 is right. So XOR all
// the digits with q, then subtract 2^224 masked by q from the top four
// digits, by adding [q;q;q;q<<32] = 2^256 - 2^32 (masked). There is no
// carry-out to worry about since x <= p_448 means x XOR q >= 2^224.

        xorq    q, d0
        movq    d0, (z)
        xorq    q, d1
        movq    d1, 8(z)
        xorq    q, d2
        movq    d2, 16(z)

        movq    q, t
        shlq    $32, t
        xorq    q, d3
        xorq    q, d4
        xorq    q, d5
        xorq    q, d6
        addq    t, d3
        movq    d3, 24(z)
        adcq    q, d4
        movq    d4, 32(z)
        adcq    q, d5
        movq    d5, 40(z)
        adcq    q, d6
        movq    d6, 48(z)

// Return

#if WINDOWS_ABI
        CFI_POP(%rsi)
        CFI_POP(%rdi)
#endif
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_neg_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
