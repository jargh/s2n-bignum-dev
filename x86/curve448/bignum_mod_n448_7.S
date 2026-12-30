// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Reduce modulo basepoint order, z := x mod n_448
// Input x[7]; output z[7]
//
//    extern void bignum_mod_n448_7(uint64_t z[static 7],
//                                  const uint64_t x[static 7]);
//
// Reduction is modulo the order of the edwards448 basepoint, which is
// n_448 = 2^446 - 13818066809895115352007386748515426880336692474882178609894547503885
//
// Standard x86-64 ABI: RDI = z, RSI = x
// Microsoft x64 ABI:   RCX = z, RDX = x
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86.h"

        .intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_mod_n448_7)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_mod_n448_7)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_mod_n448_7)
        .text
        .balign 64

#define z rdi
#define x rsi

// The quotient estimate, re-used for the top word of x mod 2^446

#define q rcx

// The four digits of c = 2^446 - n_448 < 2^224

#define C0 0xdc873d6d54a7bb0d
#define C1 0xde933d8d723a70aa
#define C2 0x3bb124b65129c96f
#define C3 0x8335dc16

S2N_BN_SYMBOL(bignum_mod_n448_7):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(rdi)
        CFI_PUSH(rsi)
        mov     rdi, rcx
        mov     rsi, rdx
#endif

// Get the quotient q = floor(x / 2^446) <= 3 from the top digit

        mov     q, [x+48]
        shr     q, 62

// Form [r11;r10;r9;r8] = q * c < 2^226

        mov     rax, C0
        mul     q
        mov     r8, rax
        mov     r9, rdx
        mov     rax, C1
        mul     q
        add     r9, rax
        adc     rdx, 0
        mov     r10, rdx
        mov     rax, C2
        mul     q
        add     r10, rax
        adc     rdx, 0
        mov     r11, rdx
        mov     rax, C3
        mul     q
        add     r11, rax

// Now add (x mod 2^446), forming [rcx;rdx;rax;r11;r10;r9;r8] = v where
// v = x - q * n_448 < 2^446 + 3 * c, so x mod n_448 is v or v - n_448.

        mov     q, [x+48]
        shl     q, 2
        shr     q, 2
        add     r8, [x]
        adc     r9, [x+8]
        adc     r10, [x+16]
        adc     r11, [x+24]
        mov     rax, [x+32]
        adc     rax, 0
        mov     rdx, [x+40]
        adc     rdx, 0
        adc     rcx, 0

// Store v and add 2^448 - n_448 = 3 * 2^446 + c to it, setting CF
// exactly if v >= n_448, in which case the sum mod 2^448 is v - n_448.

        mov     [z], r8
        mov     [z+8], r9
        mov     [z+16], r10
        mov     [z+24], r11
        mov     [z+32], rax
        mov     [z+40], rdx
        mov     [z+48], rcx

        mov     rsi, C0
        add     r8, rsi
        mov     rsi, C1
        adc     r9, rsi
        mov     rsi, C2
        adc     r10, rsi
        mov     rsi, C3
        adc     r11, rsi
        adc     rax, 0
        adc     rdx, 0
        mov     rsi, 0xc000000000000000
        adc     rcx, rsi

// Select v - n_448 if v >= n_448, otherwise v, and store it

        cmovnc  r8, [z]
        cmovnc  r9, [z+8]
        cmovnc  r10, [z+16]
        cmovnc  r11, [z+24]
        cmovnc  rax, [z+32]
        cmovnc  rdx, [z+40]
        cmovnc  rcx, [z+48]

        mov     [z], r8
        mov     [z+8], r9
        mov     [z+16], r10
        mov     [z+24], r11
        mov     [z+32], rax
        mov     [z+40], rdx
        mov     [z+48], rcx

#if WINDOWS_ABI
        CFI_POP(rsi)
        CFI_POP(rdi)
#endif
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_mod_n448_7)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
