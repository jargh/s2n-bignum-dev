// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Triple modulo p_448, z := (3 * x) mod p_448
// Input x[7]; output z[7]
//
//    extern void bignum_triple_p448_alt(uint64_t z[static 7],
//                                       const uint64_t x[static 7]);
//
// The input x can be any 7-digit bignum, not necessarily reduced modulo
// p_448, and the result is always fully reduced, i.e. z = (3 * x) mod p_448.
//
// Standard x86-64 ABI: RDI = z, RSI = x
// Microsoft x64 ABI:   RCX = z, RDX = x
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_triple_p448_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_triple_p448_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_triple_p448_alt)
        .text
        .balign 64

#define z %rdi
#define x %rsi

#define d0 %r8
#define d1 %r9
#define d2 %r10
#define d3 %r11
#define d4 %rax
#define d5 %rcx
#define d6 %rdx

// Other variables; m re-uses the x pointer once safe to do so

#define h %rbx
#define hshort %ebx
#define m %rsi
#define mshort %esi

S2N_BN_SYMBOL(bignum_triple_p448_alt):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(%rdi)
        CFI_PUSH(%rsi)
        movq    %rcx, %rdi
        movq    %rdx, %rsi
#endif

// Save one more register to play with

        CFI_PUSH(%rbx)

// Double the input as [d6;d5;d4;d3;d2;d1;d0], with the carry added to
// the initial h = 1, then add x again with the carry also added to h.
// This gives 3 * x = 2^448 * (h - 1) + l with l = [d6;d5;d4;d3;d2;d1;d0].

        movl    $1, hshort
        movq    (x), d0
        addq    d0, d0
        movq    8(x), d1
        adcq    d1, d1
        movq    16(x), d2
        adcq    d2, d2
        movq    24(x), d3
        adcq    d3, d3
        movq    32(x), d4
        adcq    d4, d4
        movq    40(x), d5
        adcq    d5, d5
        movq    48(x), d6
        adcq    d6, d6
        adcq    $0, h

        addq    (x), d0
        adcq    8(x), d1
        adcq    16(x), d2
        adcq    24(x), d3
        adcq    32(x), d4
        adcq    40(x), d5
        adcq    48(x), d6
        adcq    $0, h

// Since 2^448 == 2^224 + 1 (mod p_448) we have 3 * x == l + (h - 1) *
// (2^224 + 1) where h - 1 <= 2. So add (2^224 + 1) * h to l, getting
// s = l + h * (2^224 + 1) < 2^449, with CF = [s >= 2^448].

        movq    h, m
        shlq    $32, m
        addq    h, d0
        adcq    $0, d1
        adcq    $0, d2
        adcq    m, d3
        adcq    $0, d4
        adcq    $0, d5
        adcq    $0, d6

// If s >= 2^448 then s - 2^448 = l + (h - 1) * (2^224 + 1) - p_448 is the
// answer, which we already have. Otherwise we want l + (h - 1) * (2^224 + 1)
// = s - (2^224 + 1). So complement the carry, getting CF = [s < 2^448],
// let h = 2^32 * CF (the "cmovnc" does not affect CF) and subtract
// (2^224 + 1) * CF, using CF itself for the lowest digit.

        movq    $0x100000000, h
        movl    $0, mshort
        cmc
        cmovncq m, h

        sbbq    $0, d0
        sbbq    $0, d1
        sbbq    $0, d2
        sbbq    h, d3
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

// Restore register and return

        CFI_POP(%rbx)

#if WINDOWS_ABI
        CFI_POP(%rsi)
        CFI_POP(%rdi)
#endif
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_triple_p448_alt)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
