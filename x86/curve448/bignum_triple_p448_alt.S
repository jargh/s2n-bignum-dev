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

#include "_internal_s2n_bignum_x86.h"

        .intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_triple_p448_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_triple_p448_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_triple_p448_alt)
        .text
        .balign 64

#define z rdi
#define x rsi

#define d0 r8
#define d1 r9
#define d2 r10
#define d3 r11
#define d4 rax
#define d5 rcx
#define d6 rdx

// Other variables; m re-uses the x pointer once safe to do so

#define h rbx
#define hshort ebx
#define m rsi
#define mshort esi

S2N_BN_SYMBOL(bignum_triple_p448_alt):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(rdi)
        CFI_PUSH(rsi)
        mov     rdi, rcx
        mov     rsi, rdx
#endif

// Save one more register to play with

        CFI_PUSH(rbx)

// Double the input as [d6;d5;d4;d3;d2;d1;d0], with the carry added to
// the initial h = 1, then add x again with the carry also added to h.
// This gives 3 * x = 2^448 * (h - 1) + l with l = [d6;d5;d4;d3;d2;d1;d0].

        mov     hshort, 1
        mov     d0, [x]
        add     d0, d0
        mov     d1, [x+8]
        adc     d1, d1
        mov     d2, [x+16]
        adc     d2, d2
        mov     d3, [x+24]
        adc     d3, d3
        mov     d4, [x+32]
        adc     d4, d4
        mov     d5, [x+40]
        adc     d5, d5
        mov     d6, [x+48]
        adc     d6, d6
        adc     h, 0

        add     d0, [x]
        adc     d1, [x+8]
        adc     d2, [x+16]
        adc     d3, [x+24]
        adc     d4, [x+32]
        adc     d5, [x+40]
        adc     d6, [x+48]
        adc     h, 0

// Since 2^448 == 2^224 + 1 (mod p_448) we have 3 * x == l + (h - 1) *
// (2^224 + 1) where h - 1 <= 2. So add (2^224 + 1) * h to l, getting
// s = l + h * (2^224 + 1) < 2^449, with CF = [s >= 2^448].

        mov     m, h
        shl     m, 32
        add     d0, h
        adc     d1, 0
        adc     d2, 0
        adc     d3, m
        adc     d4, 0
        adc     d5, 0
        adc     d6, 0

// If s >= 2^448 then s - 2^448 = l + (h - 1) * (2^224 + 1) - p_448 is the
// answer, which we already have. Otherwise we want l + (h - 1) * (2^224 + 1)
// = s - (2^224 + 1). So complement the carry, getting CF = [s < 2^448],
// let h = 2^32 * CF (the "cmovnc" does not affect CF) and subtract
// (2^224 + 1) * CF, using CF itself for the lowest digit.

        mov     h, 0x100000000
        mov     mshort, 0
        cmc
        cmovnc  h, m

        sbb     d0, 0
        sbb     d1, 0
        sbb     d2, 0
        sbb     d3, h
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

// Restore register and return

        CFI_POP(rbx)

#if WINDOWS_ABI
        CFI_POP(rsi)
        CFI_POP(rdi)
#endif
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_triple_p448_alt)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
