// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Multiply-add modulo the order of the edwards448 basepoint
// Inputs x[7], y[7], c[7]; output z[7]
//
//    extern void bignum_madd_n448_alt(uint64_t z[static 7],
//                                     const uint64_t x[static 7],
//                                     const uint64_t y[static 7],
//                                     const uint64_t c[static 7]);
//
// Performs z := (x * y + c) mod n_448, where the modulus is
// n_448 = 2^446 - 13818066809895115352007386748515426880336692474882178609894547503885,
// the order of the edwards448 basepoint. The result z and the inputs x, y
// and c are all 7 digits (448 bits).
//
// Standard x86-64 ABI: RDI = z, RSI = x, RDX = y, RCX = c
// Microsoft x64 ABI:   RCX = z, RDX = x, R8 = y, R9 = c
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86.h"

        .intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_madd_n448_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_madd_n448_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_madd_n448_alt)
        .text
        .balign 64

#define z rdi
#define x rsi
#define c rcx

// This is moved from rdx to free it for muls

#define y rbx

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

// Macro for the key "multiply and add to (c,h,l)" step

#define combadd(c,h,l,numa,numb)                \
        mov     rax, numa;                      \
        mul     QWORD PTR numb;                 \
        add     l, rax;                         \
        adc     h, rdx;                         \
        adc     c, 0

// A variant also adding the addend digit numc, which can't overflow the
// 128-bit product since (2^64 - 1)^2 + (2^64 - 1) < 2^128

#define combaddc(c,h,l,numa,numb,numc)          \
        mov     rax, numa;                      \
        mul     QWORD PTR numb;                 \
        add     rax, numc;                      \
        adc     rdx, 0;                         \
        add     l, rax;                         \
        adc     h, rdx;                         \
        adc     c, 0

// A short form where we don't expect a top carry

#define combads(h,l,numa,numb)                  \
        mov     rax, numa;                      \
        mul     QWORD PTR numb;                 \
        add     l, rax;                         \
        adc     h, rdx

// One step of reduction, folding the top digit h = m6 of the 7-digit state
// [m6;m5;m4;m3;m2;m1;m0] into the 7 digits below it, which are the rest of
// the state and the next digit w, using 2^448 == 4 * c (mod n_448). Thus
// [m5;m4;m3;m2;m1;m0;w] + h * 4 * c is formed in [m5;m4;m3;m2;m1;m0;f],
// and if that carries out of 448 bits, 4 * c is added back to the bottom
// 5 digits (since the result without the carry is then < 2^290 it can't
// carry further). This uses rax, rbx, rcx, rdx and rbp as temporaries.

#define reduce(m6,m5,m4,m3,m2,m1,m0,f,w)        \
        mov     rax, K0;                       \
        mul     m6;                             \
        mov     f, rax;                         \
        mov     rbx, rdx;                       \
        mov     rax, K1;                       \
        mul     m6;                             \
        add     rbx, rax;                       \
        adc     rdx, 0;                         \
        mov     rbp, rdx;                       \
        mov     rax, K2;                       \
        mul     m6;                             \
        add     rbp, rax;                       \
        adc     rdx, 0;                         \
        mov     rcx, rdx;                       \
        mov     rax, K3;                       \
        mul     m6;                             \
        add     rcx, rax;                       \
        adc     rdx, 0;                         \
        add     f, w;                           \
        adc     m0, rbx;                        \
        adc     m1, rbp;                        \
        adc     m2, rcx;                        \
        adc     m3, rdx;                        \
        adc     m4, 0;                          \
        adc     m5, 0;                          \
        sbb     rax, rax;                       \
        mov     rbx, K0;                       \
        and     rbx, rax;                       \
        mov     rbp, K1;                       \
        and     rbp, rax;                       \
        mov     rcx, K2;                       \
        and     rcx, rax;                       \
        mov     rdx, K3;                       \
        and     rax, rdx;                       \
        add     f, rbx;                         \
        adc     m0, rbp;                        \
        adc     m1, rcx;                        \
        adc     m2, rax;                        \
        adc     m3, 0

S2N_BN_SYMBOL(bignum_madd_n448_alt):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(rdi)
        CFI_PUSH(rsi)
        mov     rdi, rcx
        mov     rsi, rdx
        mov     rdx, r8
        mov     rcx, r9
#endif

// Save more registers to play with and make temporary space on stack,
// which holds the low half of the product

        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(56)

// Copy y into a safe register to start with

        mov     y, rdx

// A 7x7 multiply-add x * y + c by columns with MUL and a rotating 3-word
// window, adding the digits of c with the first product in each of the
// columns 0..6. The columns 0..6 go to the stack in rsp[0..6] and the
// columns 7..13 stay in the registers [r13;r12;r11;r10;r9;r8;r15].

// Column 0

        mov     rax, [x]
        mul     QWORD PTR [y]
        add     rax, [c]
        adc     rdx, 0
        mov     [rsp], rax
        mov     r9, rdx

// Column 1

        xor     r10d, r10d
        xor     r11d, r11d
        combaddc(r11,r10,r9,[x],[y+8],[c+8])
        combadd(r11,r10,r9,[x+8],[y])
        mov     [rsp+8], r9

// Column 2

        xor     r12d, r12d
        combaddc(r12,r11,r10,[x],[y+16],[c+16])
        combadd(r12,r11,r10,[x+8],[y+8])
        combadd(r12,r11,r10,[x+16],[y])
        mov     [rsp+16], r10

// Column 3

        xor     r13d, r13d
        combaddc(r13,r12,r11,[x],[y+24],[c+24])
        combadd(r13,r12,r11,[x+8],[y+16])
        combadd(r13,r12,r11,[x+16],[y+8])
        combadd(r13,r12,r11,[x+24],[y])
        mov     [rsp+24], r11

// Column 4

        xor     r14d, r14d
        combaddc(r14,r13,r12,[x],[y+32],[c+32])
        combadd(r14,r13,r12,[x+8],[y+24])
        combadd(r14,r13,r12,[x+16],[y+16])
        combadd(r14,r13,r12,[x+24],[y+8])
        combadd(r14,r13,r12,[x+32],[y])
        mov     [rsp+32], r12

// Column 5

        xor     r15d, r15d
        combaddc(r15,r14,r13,[x],[y+40],[c+40])
        combadd(r15,r14,r13,[x+8],[y+32])
        combadd(r15,r14,r13,[x+16],[y+24])
        combadd(r15,r14,r13,[x+24],[y+16])
        combadd(r15,r14,r13,[x+32],[y+8])
        combadd(r15,r14,r13,[x+40],[y])
        mov     [rsp+40], r13

// Column 6

        xor     r8d, r8d
        combaddc(r8,r15,r14,[x],[y+48],[c+48])
        combadd(r8,r15,r14,[x+8],[y+40])
        combadd(r8,r15,r14,[x+16],[y+32])
        combadd(r8,r15,r14,[x+24],[y+24])
        combadd(r8,r15,r14,[x+32],[y+16])
        combadd(r8,r15,r14,[x+40],[y+8])
        combadd(r8,r15,r14,[x+48],[y])
        mov     [rsp+48], r14

// Column 7

        xor     r9d, r9d
        combadd(r9,r8,r15,[x+8],[y+48])
        combadd(r9,r8,r15,[x+16],[y+40])
        combadd(r9,r8,r15,[x+24],[y+32])
        combadd(r9,r8,r15,[x+32],[y+24])
        combadd(r9,r8,r15,[x+40],[y+16])
        combadd(r9,r8,r15,[x+48],[y+8])

// Column 8

        xor     r10d, r10d
        combadd(r10,r9,r8,[x+16],[y+48])
        combadd(r10,r9,r8,[x+24],[y+40])
        combadd(r10,r9,r8,[x+32],[y+32])
        combadd(r10,r9,r8,[x+40],[y+24])
        combadd(r10,r9,r8,[x+48],[y+16])

// Column 9

        xor     r11d, r11d
        combadd(r11,r10,r9,[x+24],[y+48])
        combadd(r11,r10,r9,[x+32],[y+40])
        combadd(r11,r10,r9,[x+40],[y+32])
        combadd(r11,r10,r9,[x+48],[y+24])

// Column 10

        xor     r12d, r12d
        combadd(r12,r11,r10,[x+32],[y+48])
        combadd(r12,r11,r10,[x+40],[y+40])
        combadd(r12,r11,r10,[x+48],[y+32])

// Column 11

        xor     r13d, r13d
        combadd(r13,r12,r11,[x+40],[y+48])
        combadd(r13,r12,r11,[x+48],[y+40])

// Column 12 and 13

        combads(r13,r12,[x+48],[y+48])


// Now x * y + c = 2^448 * h + l with the low half l in rsp[0..6] and the
// high half h = [r13;r12;r11;r10;r9;r8;r15]. Fold in the digits of l from
// the top down, keeping a 7-digit state congruent modulo n_448.

        reduce(r13,r12,r11,r10,r9,r8,r15,r14,[rsp+48])
        reduce(r12,r11,r10,r9,r8,r15,r14,r13,[rsp+40])
        reduce(r11,r10,r9,r8,r15,r14,r13,r12,[rsp+32])
        reduce(r10,r9,r8,r15,r14,r13,r12,r11,[rsp+24])
        reduce(r9,r8,r15,r14,r13,r12,r11,r10,[rsp+16])
        reduce(r8,r15,r14,r13,r12,r11,r10,r9,[rsp+8])
        reduce(r15,r14,r13,r12,r11,r10,r9,r8,[rsp])

// Final reduction of the state r = [r14;r13;r12;r11;r10;r9;r8] modulo
// n_448, which is arbitrary but < 2^448, and writeback. Get the quotient
// q = floor(r / 2^446) <= 3 in rcx and form [r15;rsi;rbp;rbx] = q * c.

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

// Restore registers and return

        CFI_INC_RSP(56)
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

S2N_BN_SIZE_DIRECTIVE(bignum_madd_n448_alt)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
