// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Optionally negate modulo p_448, z := (-x) mod p_448 (if p nonzero) or
// z := x (if p zero), assuming x reduced
// Inputs p, x[7]; output z[7]
//
//    extern void bignum_optneg_p448(uint64_t z[static 7], uint64_t p,
//                                   const uint64_t x[static 7]);
//
// Standard x86-64 ABI: RDI = z, RSI = p, RDX = x
// Microsoft x64 ABI:   RCX = z, RDX = p, R8 = x
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86.h"

        .intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_optneg_p448)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_optneg_p448)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_optneg_p448)
        .text
        .balign 64

#define z rdi
#define p rsi
#define x rdx

// The mask

#define q rax

// Digits; d0 re-uses p and d6 re-uses the x pointer once safe to do so

#define d0 rsi
#define d1 rcx
#define d2 r8
#define d3 r9
#define d4 r10
#define d5 r11
#define d6 rdx

// The mask shifted by 32, re-using d0 once that is stored

#define t rsi

S2N_BN_SYMBOL(bignum_optneg_p448):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(rdi)
        CFI_PUSH(rsi)
        mov     rdi, rcx
        mov     rsi, rdx
        mov     rdx, r8
#endif

// Load most digits of x (into the limited registers), and let q be an
// OR of all of them

        mov     q, [x]
        mov     d1, [x+8]
        or      q, d1
        mov     d2, [x+16]
        or      q, d2
        mov     d3, [x+24]
        or      q, d3
        mov     d4, [x+32]
        or      q, d4
        mov     d5, [x+40]
        or      q, d5
        or      q, [x+48]

// Turn q into a bitmask for "input is nonzero and p is nonzero", so that
// we avoid doing -0 = p_448 and hence maintain strict modular reduction

        test    p, p
        cmovz   q, p
        neg     q
        sbb     q, q

// Now that p is no longer needed, load the other two digits of x

        mov     d0, [x]
        mov     d6, [x+48]

// Since p_448 = (2^448 - 1) - 2^224 we have p_448 - x = (x XOR q) - 2^224
// when q is all 1s, while if q = 0 then x XOR q = x is right. So XOR all
// the digits with q, then subtract 2^224 masked by q from the top four
// digits, by adding [q;q;q;q<<32] = 2^256 - 2^32 (masked). There is no
// carry-out to worry about since x <= p_448 means x XOR q >= 2^224.

        xor     d0, q
        mov     [z], d0
        xor     d1, q
        mov     [z+8], d1
        xor     d2, q
        mov     [z+16], d2

        mov     t, q
        shl     t, 32
        xor     d3, q
        xor     d4, q
        xor     d5, q
        xor     d6, q
        add     d3, t
        mov     [z+24], d3
        adc     d4, q
        mov     [z+32], d4
        adc     d5, q
        mov     [z+40], d5
        adc     d6, q
        mov     [z+48], d6

// Return

#if WINDOWS_ABI
        CFI_POP(rsi)
        CFI_POP(rdi)
#endif
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_optneg_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
