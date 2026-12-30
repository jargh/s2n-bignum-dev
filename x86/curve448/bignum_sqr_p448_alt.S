// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Square modulo p_448, z := (x^2) mod p_448
// Input x[7]; output z[7]
//
//    extern void bignum_sqr_p448_alt(uint64_t z[static 7],
//                                    const uint64_t x[static 7]);
//
// Standard x86-64 ABI: RDI = z, RSI = x
// Microsoft x64 ABI:   RCX = z, RDX = x
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86.h"

        .intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_sqr_p448_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_sqr_p448_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_sqr_p448_alt)
        .text
        .balign 64

#define z rdi
#define x rsi

// Stack layout: the low 7 words of the square at rsp[0..6], the output
// pointer at rsp[7] and the words 1..13 of the sum of the squares
// x[i]^2 * 2^(128*i) at rsp[8..20]

#define zsave QWORD PTR [rsp+56]
#define sq(k) QWORD PTR [rsp+56+8*(k)]

// Square x[i] into the two stack words sq(2*i) and sq(2*i+1)

#define sqrstore(i)                             \
        mov     rax, [x+8*(i)];                 \
        mul     rax;                            \
        mov     sq(2*(i)), rax;                 \
        mov     sq(2*(i)+1), rdx

// Start a row of cross products: (rbx,l) = x[j] * x[i]

#define rowstart(l,i,j)                         \
        mov     rax, [x+8*(j)];                 \
        mul     QWORD PTR [x+8*(i)];            \
        mov     l, rax;                         \
        mov     rbx, rdx

// Continue the first row: (rbx,l) = x[j] * x[i] + rbx

#define rowmove(l,i,j)                          \
        mov     rax, [x+8*(j)];                 \
        mul     QWORD PTR [x+8*(i)];            \
        add     rax, rbx;                       \
        adc     rdx, 0;                         \
        mov     l, rax;                         \
        mov     rbx, rdx

// Start a later row: (rbx,l) = x[j] * x[i] + l

#define rowfirst(l,i,j)                         \
        mov     rax, [x+8*(j)];                 \
        mul     QWORD PTR [x+8*(i)];            \
        add     l, rax;                         \
        adc     rdx, 0;                         \
        mov     rbx, rdx

// Continue a later row: (rbx,l) = x[j] * x[i] + rbx + l

#define rowadd(l,i,j)                           \
        mov     rax, [x+8*(j)];                 \
        mul     QWORD PTR [x+8*(i)];            \
        add     rax, rbx;                       \
        adc     rdx, 0;                         \
        add     l, rax;                         \
        adc     rdx, 0;                         \
        mov     rbx, rdx

// Finish a later row: (h,l) = x[j] * x[i] + rbx + l

#define rowlast(h,l,i,j)                        \
        mov     rax, [x+8*(j)];                 \
        mul     QWORD PTR [x+8*(i)];            \
        add     rax, rbx;                       \
        adc     rdx, 0;                         \
        add     l, rax;                         \
        adc     rdx, 0;                         \
        mov     h, rdx

S2N_BN_SYMBOL(bignum_sqr_p448_alt):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(rdi)
        CFI_PUSH(rsi)
        mov     rdi, rcx
        mov     rsi, rdx
#endif

// Save more registers to play with and make temporary space on stack

        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(168)
        mov     zsave, z

// The squares x[i]^2 first, word 0 going directly to rsp[0]

        mov     rax, [x]
        mul     rax
        mov     [rsp], rax
        mov     sq(1), rdx
        sqrstore(1)
        sqrstore(2)
        sqrstore(3)
        sqrstore(4)
        sqrstore(5)
        sqrstore(6)

// The cross products x[i] * x[j] with i < j by rows, each row being a
// single carry chain through the carry word rbx. The finished positions
// 1..6 go to the stack and positions 7..12 stay in [rbp;r15;r14;r13;r12;r11].
// Row 0: positions 1..7 in [r11;r10;r9;r8;rdi;rcx;rbp]

        rowstart(rbp,0,1)
        rowmove(rcx,0,2)
        rowmove(rdi,0,3)
        rowmove(r8,0,4)
        rowmove(r9,0,5)
        mov     rax, [x+48]
        mul     QWORD PTR [x]
        add     rax, rbx
        adc     rdx, 0
        mov     r10, rax
        mov     r11, rdx
        mov     [rsp+8], rbp
        mov     [rsp+16], rcx

// Row 1: positions 3..8

        rowfirst(rdi,1,2)
        rowadd(r8,1,3)
        rowadd(r9,1,4)
        rowadd(r10,1,5)
        rowlast(r12,r11,1,6)
        mov     [rsp+24], rdi
        mov     [rsp+32], r8

// Row 2: positions 5..9

        rowfirst(r9,2,3)
        rowadd(r10,2,4)
        rowadd(r11,2,5)
        rowlast(r13,r12,2,6)
        mov     [rsp+40], r9
        mov     [rsp+48], r10

// Row 3: positions 7..10

        rowfirst(r11,3,4)
        rowadd(r12,3,5)
        rowlast(r14,r13,3,6)

// Row 4: positions 9..11

        rowfirst(r13,4,5)
        rowlast(r15,r14,4,6)

// Row 5: positions 11..12

        mov     rax, [x+48]
        mul     QWORD PTR [x+40]
        add     r15, rax
        adc     rdx, 0
        mov     rbp, rdx

// Double the cross products, the top position 13 going to rcx

        mov     ecx, 0
        mov     rax, [rsp+8]
        add     rax, rax
        mov     [rsp+8], rax
        mov     rax, [rsp+16]
        adc     rax, rax
        mov     [rsp+16], rax
        mov     rax, [rsp+24]
        adc     rax, rax
        mov     [rsp+24], rax
        mov     rax, [rsp+32]
        adc     rax, rax
        mov     [rsp+32], rax
        mov     rax, [rsp+40]
        adc     rax, rax
        mov     [rsp+40], rax
        mov     rax, [rsp+48]
        adc     rax, rax
        mov     [rsp+48], rax
        adc     r11, r11
        adc     r12, r12
        adc     r13, r13
        adc     r14, r14
        adc     r15, r15
        adc     rbp, rbp
        adc     rcx, rcx

// Add the squares

        mov     rax, [rsp+8]
        add     rax, sq(1)
        mov     [rsp+8], rax
        mov     rax, [rsp+16]
        adc     rax, sq(2)
        mov     [rsp+16], rax
        mov     rax, [rsp+24]
        adc     rax, sq(3)
        mov     [rsp+24], rax
        mov     rax, [rsp+32]
        adc     rax, sq(4)
        mov     [rsp+32], rax
        mov     rax, [rsp+40]
        adc     rax, sq(5)
        mov     [rsp+40], rax
        mov     rax, [rsp+48]
        adc     rax, sq(6)
        mov     [rsp+48], rax
        adc     r11, sq(7)
        adc     r12, sq(8)
        adc     r13, sq(9)
        adc     r14, sq(10)
        adc     r15, sq(11)
        adc     rbp, sq(12)
        adc     rcx, sq(13)

// Now the square is 2^448 * H + L with the low half L in rsp[0..6] and
// the high half H = [rcx;rbp;r15;r14;r13;r12;r11]. Write theta = 2^224, so
// that 2^448 == theta + 1 (mod p_448), and H = C + theta * D where C and
// D are both < 2^224. Then since theta^2 == theta + 1 (mod p_448),
//
//   2^448 * H == H + theta * C + theta^2 * D
//             == H + theta * D + (D + theta * C)  (mod p_448)
//
// where rot(H) = D + theta * C is H rotated right by 224 bits. So we
// form S = L + (H + theta * D) + rot(H), which is < 4 * 2^448.
//
// First get rot(H) in [rdx;rax;r10;r9;r8;rdi;rbx] using SHRD.

        mov     rbx, r14
        shrd    rbx, r15, 32
        mov     rdi, r15
        shrd    rdi, rbp, 32
        mov     r8, rbp
        shrd    r8, rcx, 32
        mov     r9, rcx
        shrd    r9, r11, 32
        mov     r10, r11
        shrd    r10, r12, 32
        mov     rax, r12
        shrd    rax, r13, 32
        mov     rdx, r13
        shrd    rdx, r14, 32

// H + theta * D = H + (H with its low 224 bits cleared), in the
// 8 words [rsi;rcx;rbp;r15;r14;r13;r12;r11]

        mov     rsi, 0xffffffff00000000
        and     rsi, r14
        add     r14, rsi
        mov     esi, 0
        adc     r15, r15
        adc     rbp, rbp
        adc     rcx, rcx
        adc     rsi, rsi

// Add L

        add     r11, [rsp]
        adc     r12, [rsp+8]
        adc     r13, [rsp+16]
        adc     r14, [rsp+24]
        adc     r15, [rsp+32]
        adc     rbp, [rsp+40]
        adc     rcx, [rsp+48]
        adc     rsi, 0

// Add rot(H)

        add     r11, rbx
        adc     r12, rdi
        adc     r13, r8
        adc     r14, r9
        adc     r15, r10
        adc     rbp, rax
        adc     rcx, rdx
        adc     rsi, 0

// Now S = 2^448 * c + [rcx;rbp;r15;r14;r13;r12;r11] with c = rsi <= 3.
// Add (c + 1) * (theta + 1) to the low 448 bits. If this carries out,
// the result is the new low 448 bits, otherwise we subtract (theta + 1)
// again. In both cases the result is S mod p_448.

        lea     rbx, [rsi+1]
        mov     rdi, rbx
        shl     rdi, 32
        add     r11, rbx
        adc     r12, 0
        adc     r13, 0
        adc     r14, rdi
        adc     r15, 0
        adc     rbp, 0
        adc     rcx, 0

        sbb     rbx, rbx
        add     rbx, 1
        mov     rdi, rbx
        shl     rdi, 32
        sub     r11, rbx
        sbb     r12, 0
        sbb     r13, 0
        sbb     r14, rdi
        sbb     r15, 0
        sbb     rbp, 0
        sbb     rcx, 0

// Write back the result

        mov     rbx, zsave
        mov     [rbx], r11
        mov     [rbx+8], r12
        mov     [rbx+16], r13
        mov     [rbx+24], r14
        mov     [rbx+32], r15
        mov     [rbx+40], rbp
        mov     [rbx+48], rcx

// Restore registers and return

        CFI_INC_RSP(168)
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

S2N_BN_SIZE_DIRECTIVE(bignum_sqr_p448_alt)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
