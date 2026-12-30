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

#include "_internal_s2n_bignum_x86.h"

        .intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_cmul_p448_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_cmul_p448_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_cmul_p448_alt)
        .text
        .balign 64

#define z rdi

// Temporarily moved here for initial multiply

#define x rcx

// The multiplier stays where it is

#define m rsi

#define a rax
#define d rdx
#define dshort edx

// Digits: the top one h is aliased to the local x pointer

#define d0 r8
#define d1 r9
#define d2 r10
#define d3 r11
#define d4 rbx
#define d5 rbp
#define d6 r12
#define h rcx

S2N_BN_SYMBOL(bignum_cmul_p448_alt):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(rdi)
        CFI_PUSH(rsi)
        mov     rdi, rcx
        mov     rsi, rdx
        mov     rdx, r8
#endif

// Save additional registers to use

        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)

// Shuffle inputs (since we want rdx for the high parts of products)

        mov     x, rdx

// Multiply as [h;d6;d5;d4;d3;d2;d1;d0] = c * x.

        mov     a, [x]
        mul     m
        mov     d0, a
        mov     d1, d

        mov     a, [x+8]
        mul     m
        xor     d2, d2
        add     d1, a
        adc     d2, d

        mov     a, [x+16]
        mul     m
        xor     d3, d3
        add     d2, a
        adc     d3, d

        mov     a, [x+24]
        mul     m
        xor     d4, d4
        add     d3, a
        adc     d4, d

        mov     a, [x+32]
        mul     m
        xor     d5, d5
        add     d4, a
        adc     d5, d

        mov     a, [x+40]
        mul     m
        xor     d6, d6
        add     d5, a
        adc     d6, d

        mov     a, [x+48]
        mul     m
        xor     h, h
        add     d6, a
        adc     h, d

// Now c * x = 2^448 * h + l where l = [d6;d5;d4;d3;d2;d1;d0] and
// h <= 2^64 - 2, and since 2^448 == 2^224 + 1 (mod p_448) we have
// c * x == l + h * (2^224 + 1). Let a = h + 1, which does not wrap,
// and add (2^224 + 1) * a to l, as a at the bottom and a split in
// two 32-bit halves at bit 224, getting s = l + (h + 1) * (2^224 + 1)
// < 2^449, with CF = [s >= 2^448].

        lea     a, [h+1]
        mov     d, a
        shl     d, 32
        mov     h, a
        shr     h, 32
        add     d0, a
        adc     d1, 0
        adc     d2, 0
        adc     d3, d
        adc     d4, h
        adc     d5, 0
        adc     d6, 0

// If s >= 2^448 then s - 2^448 = l + h * (2^224 + 1) - p_448 is the
// answer, which we already have. Otherwise we want l + h * (2^224 + 1)
// = s - (2^224 + 1). So complement the carry, getting CF = [s < 2^448],
// let a = 2^32 * CF (the "cmovnc" does not affect CF) and subtract
// (2^224 + 1) * CF, using CF itself for the lowest digit.

        mov     a, 0x100000000
        mov     dshort, 0
        cmc
        cmovnc  a, d

        sbb     d0, 0
        sbb     d1, 0
        sbb     d2, 0
        sbb     d3, a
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

// Restore registers and return

        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)

#if WINDOWS_ABI
        CFI_POP(rsi)
        CFI_POP(rdi)
#endif
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_cmul_p448_alt)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
