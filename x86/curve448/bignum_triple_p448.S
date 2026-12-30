// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Triple modulo p_448, z := (3 * x) mod p_448
// Input x[7]; output z[7]
//
//    extern void bignum_triple_p448(uint64_t z[static 7],
//                                   const uint64_t x[static 7]);
//
// The input x can be any 7-digit bignum, not necessarily reduced modulo
// p_448, and the result is always fully reduced, i.e. z = (3 * x) mod p_448.
//
// Standard x86-64 ABI: RDI = z, RSI = x
// Microsoft x64 ABI:   RCX = z, RDX = x
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86.h"

        .intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_triple_p448)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_triple_p448)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_triple_p448)
        .text
        .balign 64

#define z rdi
#define x rsi

// Digits; d6 re-uses the x pointer once safe to do so

#define d0 r8
#define d1 r9
#define d2 r10
#define d3 r11
#define d4 rax
#define d5 rcx
#define d6 rsi

// Other variables

#define m rdx
#define mshort edx
#define n rbx
#define nshort ebx

S2N_BN_SYMBOL(bignum_triple_p448):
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

// Use a double carry chain to compute x + 2 * x = 3 * x, getting the low
// 448 bits as l = [d6;d5;d4;d3;d2;d1;d0] and two carries in CF and OF.
// The initial "xor" clears CF and OF and sets n = 0 for later use.

        xor     nshort, nshort
        mov     m, [x]
        mov     d0, m
        adcx    m, m
        adox    d0, m
        mov     m, [x+8]
        mov     d1, m
        adcx    m, m
        adox    d1, m
        mov     m, [x+16]
        mov     d2, m
        adcx    m, m
        adox    d2, m
        mov     m, [x+24]
        mov     d3, m
        adcx    m, m
        adox    d3, m
        mov     m, [x+32]
        mov     d4, m
        adcx    m, m
        adox    d4, m
        mov     m, [x+40]
        mov     d5, m
        adcx    m, m
        adox    d5, m
        mov     m, [x+48]
        mov     d6, m
        adcx    m, m
        adox    d6, m

// Now 3 * x = 2^448 * h + l where h = CF + OF <= 2, and since
// 2^448 == 2^224 + 1 (mod p_448) we have 3 * x == l + h * (2^224 + 1).
// Let m = h + 1 and n = 2^32 * m, and add (2^224 + 1) * m to l, getting
// s = l + (h + 1) * (2^224 + 1) < 2^449, with CF = [s >= 2^448].

        mov     mshort, 1
        adcx    m, n
        adox    m, n
        mov     n, m
        shl     n, 32
        add     d0, m
        adc     d1, 0
        adc     d2, 0
        adc     d3, n
        adc     d4, 0
        adc     d5, 0
        adc     d6, 0

// If s >= 2^448 then s - 2^448 = l + h * (2^224 + 1) - p_448 is the
// answer, which we already have. Otherwise we want l + h * (2^224 + 1)
// = s - (2^224 + 1). So complement the carry, getting CF = [s < 2^448],
// let n = 2^32 * CF (the "cmovnc" does not affect CF) and subtract
// (2^224 + 1) * CF, using CF itself for the lowest digit.

        mov     n, 0x100000000
        mov     mshort, 0
        cmc
        cmovnc  n, m

        sbb     d0, 0
        sbb     d1, 0
        sbb     d2, 0
        sbb     d3, n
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

S2N_BN_SIZE_DIRECTIVE(bignum_triple_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
