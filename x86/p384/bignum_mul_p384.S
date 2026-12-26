// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Multiply modulo p_384, z := (x * y) mod p_384
// Inputs x[6], y[6]; output z[6]
//
//    extern void bignum_mul_p384(uint64_t z[static 6],
//                                const uint64_t x[static 6],
//                                const uint64_t y[static 6]);
//
// Standard x86-64 ABI: RDI = z, RSI = x, RDX = y
// Microsoft x64 ABI:   RCX = z, RDX = x, R8 = y
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86.h"

        .intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_mul_p384)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_mul_p384)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_mul_p384)
        .text
        .balign 64

S2N_BN_SYMBOL(bignum_mul_p384):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(rdi)
        CFI_PUSH(rsi)
        mov     rdi, rcx
        mov     rsi, rdx
        mov     rdx, r8
#endif

// Save more registers to play with and make room for the low half of
// the 12-word product

        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(48)

// Copy y into a safe register to start with

        mov     rcx, rdx

// The 12-word product 2^384 * h + l of x and y is formed by rows
// x * y[i] using MULX, ADCX and ADOX as in bignum_mul_6_12, the low
// words l being written to the stack as they are completed and the high
// words h ending up in [r13;r12;r11;r10;r9;r8].
//
// The product is then reduced using the special form of p_384. Since
// p_384 = 2^384 - c where c = 2^128 + 2^96 - 2^32 + 1, we have
// 2^384 == c (mod p_384), so a part 2^384 * g of a number above a window
// of 6 words can be folded into the window as c * g, where
// c * g = g + 2^128 * g + 2^64 * s - s with s = 2^32 * g formed with shl
// and shld, for g of 4 words with the top one < 2^32. The first fold
// takes words 9..11 of the product t = l + 2^384 * h into words 3..8 and
// adds 2^384, giving r1 == t + c (mod p_384) of 10 words whose part g
// above 2^384 satisfies 1 <= g < 2^193. The second fold takes g into
// words 0..5, giving r with c <= r < 2^384 + 2^322 and r == t + c
// (mod p_384). The fully reduced result is then r - 2^384 if r >= 2^384
// and r - c otherwise, an addition of p_384 modulo 2^384 masked by bit
// 384 of r, with no comparison with p_384 needed. This works for any
// inputs < 2^384, whether or not they are reduced mod p_384. The same
// reduction code is used in bignum_mul_p384 and bignum_sqr_p384.

        mov     rdx, [rcx]
        xor     ebp, ebp
        mulx    r9, r8, [rsi]
        mov     [rsp], r8
        mulx    r10, rbx, [rsi+8]
        adcx    r9, rbx
        mulx    r11, rbx, [rsi+16]
        adcx    r10, rbx
        mulx    r12, rbx, [rsi+24]
        adcx    r11, rbx
        mulx    r13, rbx, [rsi+32]
        adcx    r12, rbx
        mulx    r8, rbx, [rsi+40]
        adcx    r13, rbx
        adcx    r8, rbp
        mov     rdx, [rcx+8]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r9, rax
        adox    r10, rbx
        mov     [rsp+8], r9
        mulx    rbx, rax, [rsi+8]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+32]
        adcx    r13, rax
        adox    r8, rbx
        mulx    r9, rax, [rsi+40]
        adcx    r8, rax
        adox    r9, rbp
        adcx    r9, rbp
        mov     rdx, [rcx+16]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r10, rax
        adox    r11, rbx
        mov     [rsp+16], r10
        mulx    rbx, rax, [rsi+8]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r13, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+32]
        adcx    r8, rax
        adox    r9, rbx
        mulx    r10, rax, [rsi+40]
        adcx    r9, rax
        adox    r10, rbp
        adcx    r10, rbp
        mov     rdx, [rcx+24]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r11, rax
        adox    r12, rbx
        mov     [rsp+24], r11
        mulx    rbx, rax, [rsi+8]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r13, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+32]
        adcx    r9, rax
        adox    r10, rbx
        mulx    r11, rax, [rsi+40]
        adcx    r10, rax
        adox    r11, rbp
        adcx    r11, rbp
        mov     rdx, [rcx+32]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r12, rax
        adox    r13, rbx
        mov     [rsp+32], r12
        mulx    rbx, rax, [rsi+8]
        adcx    r13, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsi+32]
        adcx    r10, rax
        adox    r11, rbx
        mulx    r12, rax, [rsi+40]
        adcx    r11, rax
        adox    r12, rbp
        adcx    r12, rbp
        mov     rdx, [rcx+40]
        xor     ebp, ebp
        mulx    rbx, rax, [rsi]
        adcx    r13, rax
        adox    r8, rbx
        mov     [rsp+40], r13
        mulx    rbx, rax, [rsi+8]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+16]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsi+24]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+32]
        adcx    r11, rax
        adox    r12, rbx
        mulx    r13, rax, [rsi+40]
        adcx    r12, rax
        adox    r13, rbp
        adcx    r13, rbp

// Fold 1: with g = [0;r13;r12;r11] (words 9..11 of t) form
// r1 = t - 2^576 * g + 2^192 * c * g + 2^384, adding c * g and 2^384 into
// the window [r10;r9;r8;l5;l4;l3] of words 3..8 of t. First add
// g + 2^128 * g, except for g0 at window word 2 and g3 at window word 3,
// which go in below, with the top window word part (g3 + carry) in r14

        mov     rbx, [rsp+24]
        mov     rcx, [rsp+32]
        mov     rdx, [rsp+40]
        xor     ebp, ebp
        mov     esi, 1
        mov     r14, rbp
        add     rbx, r11
        adc     rcx, r12
        adc     rdx, r13
        adc     r8, r12
        adc     r9, r13
        adc     r14, 0

// Form s = 2^32 * g = [rbp;r13;r12;rax], subtract its low word from window
// word 0, and form the rest of 2^64 * s - s as
// [rbp;r13;r12;rax] - [0;rbp;r13;r12] with the borrow, which cannot be
// negative. Add g0 at window word 2 and, from rsi, g3 + 1 at window word 3
// (the 1 being 2^384), then add all this and r14 to window words 1..5.
// This gives words 3..9 of r1 in [CF;r10;r9;r8;rdx;rcx;rbx], its words
// 0..2 being l0, l1 and l2 on the stack.

        mov     rax, r11
        shld    rbp, r13, 32
        shld    r13, r12, 32
        shld    r12, r11, 32
        shl     rax, 32
        sub     rbx, rax
        sbb     rax, r12
        sbb     r12, r13
        sbb     r13, rbp
        sbb     rbp, 0
        add     r12, r11
        adc     r13, rsi
        adc     rbp, 0
        add     rcx, rax
        adc     rdx, r12
        adc     r8, r13
        adc     r9, rbp
        adc     r10, r14

// Fold 2: with g = [CF;r10;r9;r8] = r1 DIV 2^384, where 1 <= g < 2^193,
// form r = (r1 MOD 2^384) + c * g in the same way, adding c * g into the
// window [rdx;rcx;rbx;l2;l1;l0] of words 0..5 of r1, with g3 (in rbp)
// going in at window word 3 from rsi. Then c <= r < 2^384 + 2^322 and
// r == t + c (mod p_384), in [CF;rdx;rcx;rbx;r13;r12;r11]

        mov     ebp, 0
        adc     rbp, 0
        mov     rsi, rbp
        mov     r11, [rsp]
        mov     r12, [rsp+8]
        mov     r13, [rsp+16]
        mov     r14, rbp
        add     r11, r8
        adc     r12, r9
        adc     r13, r10
        adc     rbx, r9
        adc     rcx, r10
        adc     r14, 0
        mov     rax, r8
        shld    rbp, r10, 32
        shld    r10, r9, 32
        shld    r9, r8, 32
        shl     rax, 32
        sub     r11, rax
        sbb     rax, r9
        sbb     r9, r10
        sbb     r10, rbp
        sbb     rbp, 0
        add     r9, r8
        adc     r10, rsi
        adc     rbp, 0
        add     r12, rax
        adc     r13, r9
        adc     rbx, r10
        adc     rcx, rbp
        adc     rdx, r14

// Final correction: r == t + c (mod p_384) with c <= r < 2^384 + 2^322,
// so the reduced result is r - 2^384 if bit 384 of r is set, otherwise
// r - c = r + p_384 - 2^384. The mask rax = (bit 384 of r) - 1 is all ones
// iff r < 2^384, so add p_384 AND rax to the low 384 bits of r, ignoring
// the carry, with the words of p_384 AND rax formed from rax.

        mov     rax, -1
        adc     rax, 0
        mov     r8d, eax
        mov     r9, rax
        xor     r9, r8
        lea     r10, [rax+rax]
        add     r11, r8
        adc     r12, r9
        adc     r13, r10
        adc     rbx, rax
        adc     rcx, rax
        adc     rdx, rax

// Store the result

        mov     [rdi], r11
        mov     [rdi+8], r12
        mov     [rdi+16], r13
        mov     [rdi+24], rbx
        mov     [rdi+32], rcx
        mov     [rdi+40], rdx

// Restore registers and return

        CFI_INC_RSP(48)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)

#if WINDOWS_ABI
        CFI_POP(rsi)
        CFI_POP(rdi)
#endif
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(bignum_mul_p384)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
