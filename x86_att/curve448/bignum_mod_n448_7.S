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

#include "_internal_s2n_bignum_x86_att.h"


        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_mod_n448_7)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_mod_n448_7)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_mod_n448_7)
        .text
        .balign 64

#define z %rdi
#define x %rsi

// The quotient estimate, re-used for the top word of x mod 2^446

#define q %rcx

// The four digits of c = 2^446 - n_448 < 2^224

#define C0 0xdc873d6d54a7bb0d
#define C1 0xde933d8d723a70aa
#define C2 0x3bb124b65129c96f
#define C3 0x8335dc16

S2N_BN_SYMBOL(bignum_mod_n448_7):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(%rdi)
        CFI_PUSH(%rsi)
        movq    %rcx, %rdi
        movq    %rdx, %rsi
#endif

// Get the quotient q = floor(x / 2^446) <= 3 from the top digit

        movq    48(x), q
        shrq    $62, q

// Form [%r11;%r10;%r9;%r8] = q * c < 2^226

        movq    $C0, %rax
        mulq    q
        movq    %rax, %r8
        movq    %rdx, %r9
        movq    $C1, %rax
        mulq    q
        addq    %rax, %r9
        adcq    $0, %rdx
        movq    %rdx, %r10
        movq    $C2, %rax
        mulq    q
        addq    %rax, %r10
        adcq    $0, %rdx
        movq    %rdx, %r11
        movq    $C3, %rax
        mulq    q
        addq    %rax, %r11

// Now add (x mod 2^446), forming [%rcx;%rdx;%rax;%r11;%r10;%r9;%r8] = v where
// v = x - q * n_448 < 2^446 + 3 * c, so x mod n_448 is v or v - n_448.

        movq    48(x), q
        shlq    $2, q
        shrq    $2, q
        addq    (x), %r8
        adcq    8(x), %r9
        adcq    16(x), %r10
        adcq    24(x), %r11
        movq    32(x), %rax
        adcq    $0, %rax
        movq    40(x), %rdx
        adcq    $0, %rdx
        adcq    $0, %rcx

// Store v and add 2^448 - n_448 = 3 * 2^446 + c to it, setting CF
// exactly if v >= n_448, in which case the sum mod 2^448 is v - n_448.

        movq    %r8, (z)
        movq    %r9, 8(z)
        movq    %r10, 16(z)
        movq    %r11, 24(z)
        movq    %rax, 32(z)
        movq    %rdx, 40(z)
        movq    %rcx, 48(z)

        movq    $C0, %rsi
        addq    %rsi, %r8
        movq    $C1, %rsi
        adcq    %rsi, %r9
        movq    $C2, %rsi
        adcq    %rsi, %r10
        movq    $C3, %rsi
        adcq    %rsi, %r11
        adcq    $0, %rax
        adcq    $0, %rdx
        movq    $0xc000000000000000, %rsi
        adcq    %rsi, %rcx

// Select v - n_448 if v >= n_448, otherwise v, and store it

        cmovncq (z), %r8
        cmovncq 8(z), %r9
        cmovncq 16(z), %r10
        cmovncq 24(z), %r11
        cmovncq 32(z), %rax
        cmovncq 40(z), %rdx
        cmovncq 48(z), %rcx

        movq    %r8, (z)
        movq    %r9, 8(z)
        movq    %r10, 16(z)
        movq    %r11, 24(z)
        movq    %rax, 32(z)
        movq    %rdx, 40(z)
        movq    %rcx, 48(z)

#if WINDOWS_ABI
        CFI_POP(%rsi)
        CFI_POP(%rdi)
#endif
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_mod_n448_7)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
