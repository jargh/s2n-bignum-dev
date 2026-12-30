// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Multiply by a single word modulo p_448, z := (c * x) mod p_448
// Inputs c, x[7]; output z[7]
//
//    extern void bignum_cmul_p448_alt(uint64_t z[static 7], uint64_t c,
//                                     const uint64_t x[static 7]);
//
// The input x can be any 7-digit bignum, not necessarily reduced modulo
// p_448, and the result is always fully reduced, i.e. z = (c * x) mod p_448.
//
// Standard x86-64 ABI: RDI = z, RSI = c, RDX = x
// Microsoft x64 ABI:   RCX = z, RDX = c, R8 = x
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_cmul_p448_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_cmul_p448_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_cmul_p448_alt)
        .text
        .balign 64

#define z %rdi

// Temporarily moved here for initial multiply

#define x %rcx

// The multiplier stays where it is

#define m %rsi

#define a %rax
#define d %rdx
#define dshort %edx

// Digits: the top one h is aliased to the local x pointer

#define d0 %r8
#define d1 %r9
#define d2 %r10
#define d3 %r11
#define d4 %rbx
#define d5 %rbp
#define d6 %r12
#define h %rcx

S2N_BN_SYMBOL(bignum_cmul_p448_alt):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(%rdi)
        CFI_PUSH(%rsi)
        movq    %rcx, %rdi
        movq    %rdx, %rsi
        movq    %r8, %rdx
#endif

// Save additional registers to use

        CFI_PUSH(%rbx)
        CFI_PUSH(%rbp)
        CFI_PUSH(%r12)

// Shuffle inputs (since we want %rdx for the high parts of products)

        movq    %rdx, x

// Multiply as [h;d6;d5;d4;d3;d2;d1;d0] = c * x.

        movq    (x), a
        mulq    m
        movq    a, d0
        movq    d, d1

        movq    8(x), a
        mulq    m
        xorq    d2, d2
        addq    a, d1
        adcq    d, d2

        movq    16(x), a
        mulq    m
        xorq    d3, d3
        addq    a, d2
        adcq    d, d3

        movq    24(x), a
        mulq    m
        xorq    d4, d4
        addq    a, d3
        adcq    d, d4

        movq    32(x), a
        mulq    m
        xorq    d5, d5
        addq    a, d4
        adcq    d, d5

        movq    40(x), a
        mulq    m
        xorq    d6, d6
        addq    a, d5
        adcq    d, d6

        movq    48(x), a
        mulq    m
        xorq    h, h
        addq    a, d6
        adcq    d, h

// Now c * x = 2^448 * h + l where l = [d6;d5;d4;d3;d2;d1;d0] and
// h <= 2^64 - 2, and since 2^448 == 2^224 + 1 (mod p_448) we have
// c * x == l + h * (2^224 + 1). Let a = h + 1, which does not wrap,
// and add (2^224 + 1) * a to l, as a at the bottom and a split in
// two 32-bit halves at bit 224, getting s = l + (h + 1) * (2^224 + 1)
// < 2^449, with CF = [s >= 2^448].

        leaq    1(h), a
        movq    a, d
        shlq    $32, d
        movq    a, h
        shrq    $32, h
        addq    a, d0
        adcq    $0, d1
        adcq    $0, d2
        adcq    d, d3
        adcq    h, d4
        adcq    $0, d5
        adcq    $0, d6

// If s >= 2^448 then s - 2^448 = l + h * (2^224 + 1) - p_448 is the
// answer, which we already have. Otherwise we want l + h * (2^224 + 1)
// = s - (2^224 + 1). So complement the carry, getting CF = [s < 2^448],
// let a = 2^32 * CF (the "cmovnc" does not affect CF) and subtract
// (2^224 + 1) * CF, using CF itself for the lowest digit.

        movq    $0x100000000, a
        movl    $0, dshort
        cmc
        cmovncq d, a

        sbbq    $0, d0
        sbbq    $0, d1
        sbbq    $0, d2
        sbbq    a, d3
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

// Restore registers and return

        CFI_POP(%r12)
        CFI_POP(%rbp)
        CFI_POP(%rbx)

#if WINDOWS_ABI
        CFI_POP(%rsi)
        CFI_POP(%rdi)
#endif
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_cmul_p448_alt)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
