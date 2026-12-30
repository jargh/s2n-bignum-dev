// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Reduce modulo basepoint order, z := x mod n_448
// Input x[k]; output z[7]
//
//    extern void bignum_mod_n448(uint64_t z[static 7], uint64_t k,
//                                const uint64_t *x);
//
// Reduction is modulo the order of the edwards448 basepoint, which is
// n_448 = 2^446 - 13818066809895115352007386748515426880336692474882178609894547503885
//
// Standard x86-64 ABI: RDI = z, RSI = k, RDX = x
// Microsoft x64 ABI:   RCX = z, RDX = k, R8 = x
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86.h"

        .intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_mod_n448)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_mod_n448)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_mod_n448)
        .text
        .balign 64

#define z rdi
#define k rsi
#define x rcx

// The four digits of c = 2^446 - n_448 < 2^224

#define C0 0xdc873d6d54a7bb0d
#define C1 0xde933d8d723a70aa
#define C2 0x3bb124b65129c96f
#define C3 0x8335dc16

// The four digits of 4 * c = 2^448 mod n_448 < 2^226

#define K0 0x721cf5b5529eec34
#define K1 0x7a4cf635c8e9c2ab
#define K2 0xeec492d944a725bf
#define K3 0x20cd77058

S2N_BN_SYMBOL(bignum_mod_n448):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(rdi)
        CFI_PUSH(rsi)
        mov     rdi, rcx
        mov     rsi, rdx
        mov     rdx, r8
#endif

// Save extra registers and make room for z on the stack

        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(8)

// If the input is shorter than 7 digits then x < 2^384 < n_448 already,
// so go to a trivial "copy" path

        cmp     k, 7
        jc      Lbignum_mod_n448_shortinput

// Otherwise load the top 7 digits (top-down) and reduce k by 7. This
// [r14;r13;r12;r11;r10;r9;r8] is the initial state. The state is only
// kept congruent to the corresponding part of x modulo n_448, and is
// fully reduced at the end.

        sub     k, 7
        mov     r14, [rdx+8*k+48]
        mov     r13, [rdx+8*k+40]
        mov     r12, [rdx+8*k+32]
        mov     r11, [rdx+8*k+24]
        mov     r10, [rdx+8*k+16]
        mov     r9, [rdx+8*k+8]
        mov     r8, [rdx+8*k]

// Move x into another register to leave rdx free for multiplies,
// and save z on the stack

        mov     x, rdx
        mov     [rsp], z

// Now do k-7 iterations of folding in the next digit

        test    k, k
        jz      Lbignum_mod_n448_final

Lbignum_mod_n448_loop:

// The new value is 2^64 * r + w where r = [r14;...;r8] is the state and w
// the next digit. Since 2^448 == 4 * c (mod n_448) we fold the top digit
// h = r14 back, forming [r13;...;r8;w] + h * 4 * c. First get the product
// [rdx;rdi;rbp;rbx] = h * 4 * c, with the lowest digit in r15.

        mov     rax, K0
        mul     r14
        mov     r15, rax
        mov     rbx, rdx
        mov     rax, K1
        mul     r14
        add     rbx, rax
        adc     rdx, 0
        mov     rbp, rdx
        mov     rax, K2
        mul     r14
        add     rbp, rax
        adc     rdx, 0
        mov     rdi, rdx
        mov     rax, K3
        mul     r14
        add     rdi, rax
        adc     rdx, 0

// Add it to [r13;r12;r11;r10;r9;r8;w], giving [r13;...;r8;r15] + 2^448 * CF

        add     r15, [x+8*k-8]
        adc     r8, rbx
        adc     r9, rbp
        adc     r10, rdi
        adc     r11, rdx
        adc     r12, 0
        adc     r13, 0

// If there was a carry, fold it back by adding 4 * c. In that case the
// sum without the carry is < 2^290, so this cannot carry out of 5 digits.

        sbb     rax, rax
        mov     rbx, K0
        and     rbx, rax
        mov     rbp, K1
        and     rbp, rax
        mov     rdi, K2
        and     rdi, rax
        mov     rdx, K3
        and     rax, rdx
        add     r15, rbx
        adc     r8, rbp
        adc     r9, rdi
        adc     r10, rax
        adc     r11, 0

// Now shuffle registers up and loop

        mov     r14, r13
        mov     r13, r12
        mov     r12, r11
        mov     r11, r10
        mov     r10, r9
        mov     r9, r8
        mov     r8, r15

        dec     k
        jnz     Lbignum_mod_n448_loop

// Final reduction of the state r = [r14;r13;r12;r11;r10;r9;r8] modulo
// n_448, which is arbitrary but < 2^448, and writeback.

Lbignum_mod_n448_final:

        mov     z, [rsp]

// Get the quotient q = floor(r / 2^446) <= 3 in rcx and form
// [r15;rsi;rbp;rbx] = q * c < 2^226

        mov     rcx, r14
        shr     rcx, 62
        mov     rax, C0
        mul     rcx
        mov     rbx, rax
        mov     rbp, rdx
        mov     rax, C1
        mul     rcx
        add     rbp, rax
        adc     rdx, 0
        mov     rsi, rdx
        mov     rax, C2
        mul     rcx
        add     rsi, rax
        adc     rdx, 0
        mov     r15, rdx
        mov     rax, C3
        mul     rcx
        add     r15, rax

// Add (r mod 2^446), giving [r14;r13;r12;r15;rsi;rbp;rbx] = v where
// v = r - q * n_448 < 2^446 + 3 * c, so r mod n_448 is v or v - n_448.

        shl     r14, 2
        shr     r14, 2
        add     rbx, r8
        adc     rbp, r9
        adc     rsi, r10
        adc     r15, r11
        adc     r12, 0
        adc     r13, 0
        adc     r14, 0

// Form [rdx;rcx;rax;r11;r10;r9;r8] = v + (2^448 - n_448) mod 2^448 where
// 2^448 - n_448 = 3 * 2^446 + c, with CF set exactly if v >= n_448, in
// which case it is v - n_448.

        mov     r8, C0
        add     r8, rbx
        mov     r9, C1
        adc     r9, rbp
        mov     r10, C2
        adc     r10, rsi
        mov     r11, C3
        adc     r11, r15
        mov     rax, r12
        adc     rax, 0
        mov     rcx, r13
        adc     rcx, 0
        mov     rdx, 0xc000000000000000
        adc     rdx, r14

// Select the right one and write back

        cmovc   rbx, r8
        cmovc   rbp, r9
        cmovc   rsi, r10
        cmovc   r15, r11
        cmovc   r12, rax
        cmovc   r13, rcx
        cmovc   r14, rdx

        mov     [z], rbx
        mov     [z+8], rbp
        mov     [z+16], rsi
        mov     [z+24], r15
        mov     [z+32], r12
        mov     [z+40], r13
        mov     [z+48], r14

        jmp     Lbignum_mod_n448_end

// Short input: copy it, padding with zeros

Lbignum_mod_n448_shortinput:

        xor     r8, r8
        xor     r9, r9
        xor     r10, r10
        xor     r11, r11
        xor     r12, r12
        xor     r13, r13
        xor     r14, r14

        test    k, k
        jz      Lbignum_mod_n448_writeback
        mov     r8, [rdx]
        dec     k
        jz      Lbignum_mod_n448_writeback
        mov     r9, [rdx+8]
        dec     k
        jz      Lbignum_mod_n448_writeback
        mov     r10, [rdx+16]
        dec     k
        jz      Lbignum_mod_n448_writeback
        mov     r11, [rdx+24]
        dec     k
        jz      Lbignum_mod_n448_writeback
        mov     r12, [rdx+32]
        dec     k
        jz      Lbignum_mod_n448_writeback
        mov     r13, [rdx+40]

Lbignum_mod_n448_writeback:

        mov     [z], r8
        mov     [z+8], r9
        mov     [z+16], r10
        mov     [z+24], r11
        mov     [z+32], r12
        mov     [z+40], r13
        mov     [z+48], r14

// Restore registers and return

Lbignum_mod_n448_end:

        CFI_INC_RSP(8)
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

S2N_BN_SIZE_DIRECTIVE(bignum_mod_n448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
