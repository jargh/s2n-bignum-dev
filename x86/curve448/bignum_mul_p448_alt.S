// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Multiply modulo p_448, z := (x * y) mod p_448
// Inputs x[7], y[7]; output z[7]
//
//    extern void bignum_mul_p448_alt(uint64_t z[static 7],
//                                    const uint64_t x[static 7],
//                                    const uint64_t y[static 7]);
//
// Standard x86-64 ABI: RDI = z, RSI = x, RDX = y
// Microsoft x64 ABI:   RCX = z, RDX = x, R8 = y
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86.h"

        .intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_mul_p448_alt)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_mul_p448_alt)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_mul_p448_alt)
        .text
        .balign 64

#define z rdi
#define x rsi

// This is moved from rdx to free it for muls

#define y rcx

// Macro for the key "multiply and add to (c,h,l)" step

#define combadd(c,h,l,numa,numb)                \
        mov     rax, numa;                      \
        mul     QWORD PTR numb;                 \
        add     l, rax;                         \
        adc     h, rdx;                         \
        adc     c, 0

// A short form where we don't expect a top carry

#define combads(h,l,numa,numb)                  \
        mov     rax, numa;                      \
        mul     QWORD PTR numb;                 \
        add     l, rax;                         \
        adc     h, rdx

S2N_BN_SYMBOL(bignum_mul_p448_alt):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(rdi)
        CFI_PUSH(rsi)
        mov     rdi, rcx
        mov     rsi, rdx
        mov     rdx, r8
#endif

// Save more registers to play with and make temporary space on stack,
// which holds the low half of the product and the output pointer z

        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(64)
        mov     [rsp+56], z

// Copy y into a safe register to start with

        mov     y, rdx

// A 7x7 product by columns with MUL and a rotating 3-word window. The
// columns 0..6 go to the stack in rsp[0..6] and the columns 7..13 stay in
// the registers [rdi;rbp;rbx;r15;r14;r13;r12].
// Column 0

        mov     rax, [x]
        mul     QWORD PTR [y]
        mov     [rsp], rax
        mov     rbp, rdx

// Column 1

        xor     edi, edi
        xor     r8d, r8d
        combadd(r8,rdi,rbp,[x],[y+8])
        combadd(r8,rdi,rbp,[x+8],[y])
        mov     [rsp+8], rbp

// Column 2

        xor     r9d, r9d
        combadd(r9,r8,rdi,[x],[y+16])
        combadd(r9,r8,rdi,[x+8],[y+8])
        combadd(r9,r8,rdi,[x+16],[y])
        mov     [rsp+16], rdi

// Column 3

        xor     r10d, r10d
        combadd(r10,r9,r8,[x],[y+24])
        combadd(r10,r9,r8,[x+8],[y+16])
        combadd(r10,r9,r8,[x+16],[y+8])
        combadd(r10,r9,r8,[x+24],[y])
        mov     [rsp+24], r8

// Column 4

        xor     r11d, r11d
        combadd(r11,r10,r9,[x],[y+32])
        combadd(r11,r10,r9,[x+8],[y+24])
        combadd(r11,r10,r9,[x+16],[y+16])
        combadd(r11,r10,r9,[x+24],[y+8])
        combadd(r11,r10,r9,[x+32],[y])
        mov     [rsp+32], r9

// Column 5

        xor     r12d, r12d
        combadd(r12,r11,r10,[x],[y+40])
        combadd(r12,r11,r10,[x+8],[y+32])
        combadd(r12,r11,r10,[x+16],[y+24])
        combadd(r12,r11,r10,[x+24],[y+16])
        combadd(r12,r11,r10,[x+32],[y+8])
        combadd(r12,r11,r10,[x+40],[y])
        mov     [rsp+40], r10

// Column 6

        xor     r13d, r13d
        combadd(r13,r12,r11,[x],[y+48])
        combadd(r13,r12,r11,[x+8],[y+40])
        combadd(r13,r12,r11,[x+16],[y+32])
        combadd(r13,r12,r11,[x+24],[y+24])
        combadd(r13,r12,r11,[x+32],[y+16])
        combadd(r13,r12,r11,[x+40],[y+8])
        combadd(r13,r12,r11,[x+48],[y])
        mov     [rsp+48], r11

// Column 7

        xor     r14d, r14d
        combadd(r14,r13,r12,[x+8],[y+48])
        combadd(r14,r13,r12,[x+16],[y+40])
        combadd(r14,r13,r12,[x+24],[y+32])
        combadd(r14,r13,r12,[x+32],[y+24])
        combadd(r14,r13,r12,[x+40],[y+16])
        combadd(r14,r13,r12,[x+48],[y+8])

// Column 8

        xor     r15d, r15d
        combadd(r15,r14,r13,[x+16],[y+48])
        combadd(r15,r14,r13,[x+24],[y+40])
        combadd(r15,r14,r13,[x+32],[y+32])
        combadd(r15,r14,r13,[x+40],[y+24])
        combadd(r15,r14,r13,[x+48],[y+16])

// Column 9

        xor     ebx, ebx
        combadd(rbx,r15,r14,[x+24],[y+48])
        combadd(rbx,r15,r14,[x+32],[y+40])
        combadd(rbx,r15,r14,[x+40],[y+32])
        combadd(rbx,r15,r14,[x+48],[y+24])

// Column 10

        xor     ebp, ebp
        combadd(rbp,rbx,r15,[x+32],[y+48])
        combadd(rbp,rbx,r15,[x+40],[y+40])
        combadd(rbp,rbx,r15,[x+48],[y+32])

// Column 11

        xor     edi, edi
        combadd(rdi,rbp,rbx,[x+40],[y+48])
        combadd(rdi,rbp,rbx,[x+48],[y+40])

// Columns 12 and 13

        combads(rdi,rbp,[x+48],[y+48])

// Now the product is 2^448 * H + L with the low half L in rsp[0..6] and
// the high half H = [rdi;rbp;rbx;r15;r14;r13;r12]. Write theta = 2^224, so
// that 2^448 == theta + 1 (mod p_448), and H = C + theta * D where C and
// D are both < 2^224. Then since theta^2 == theta + 1 (mod p_448),
//
//   2^448 * H == H + theta * C + theta^2 * D
//             == H + theta * D + (D + theta * C)  (mod p_448)
//
// where rot(H) = D + theta * C is H rotated right by 224 bits. So we
// form S = L + (H + theta * D) + rot(H), which is < 4 * 2^448.
//
// First get rot(H) in [rsi;rdx;rax;r11;r10;r9;r8] using SHRD.

        mov     r8, r15
        shrd    r8, rbx, 32
        mov     r9, rbx
        shrd    r9, rbp, 32
        mov     r10, rbp
        shrd    r10, rdi, 32
        mov     r11, rdi
        shrd    r11, r12, 32
        mov     rax, r12
        shrd    rax, r13, 32
        mov     rdx, r13
        shrd    rdx, r14, 32
        mov     rsi, r14
        shrd    rsi, r15, 32

// H + theta * D = H + (H with its low 224 bits cleared), in the
// 8 words [rcx;rdi;rbp;rbx;r15;r14;r13;r12]

        mov     rcx, 0xffffffff00000000
        and     rcx, r15
        add     r15, rcx
        mov     ecx, 0
        adc     rbx, rbx
        adc     rbp, rbp
        adc     rdi, rdi
        adc     rcx, rcx

// Add L

        add     r12, [rsp]
        adc     r13, [rsp+8]
        adc     r14, [rsp+16]
        adc     r15, [rsp+24]
        adc     rbx, [rsp+32]
        adc     rbp, [rsp+40]
        adc     rdi, [rsp+48]
        adc     rcx, 0

// Add rot(H)

        add     r12, r8
        adc     r13, r9
        adc     r14, r10
        adc     r15, r11
        adc     rbx, rax
        adc     rbp, rdx
        adc     rdi, rsi
        adc     rcx, 0

// Now S = 2^448 * c + [rdi;rbp;rbx;r15;r14;r13;r12] with c = rcx <= 3.
// Add (c + 1) * (theta + 1) to the low 448 bits. If this carries out,
// the result is the new low 448 bits, otherwise we subtract (theta + 1)
// again. In both cases the result is S mod p_448.

        lea     r8, [rcx+1]
        mov     r9, r8
        shl     r9, 32
        add     r12, r8
        adc     r13, 0
        adc     r14, 0
        adc     r15, r9
        adc     rbx, 0
        adc     rbp, 0
        adc     rdi, 0

        sbb     r8, r8
        add     r8, 1
        mov     r9, r8
        shl     r9, 32
        sub     r12, r8
        sbb     r13, 0
        sbb     r14, 0
        sbb     r15, r9
        sbb     rbx, 0
        sbb     rbp, 0
        sbb     rdi, 0

// Write back the result

        mov     r8, [rsp+56]
        mov     [r8], r12
        mov     [r8+8], r13
        mov     [r8+16], r14
        mov     [r8+24], r15
        mov     [r8+32], rbx
        mov     [r8+40], rbp
        mov     [r8+48], rdi

// Restore registers and return

        CFI_INC_RSP(64)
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

S2N_BN_SIZE_DIRECTIVE(bignum_mul_p448_alt)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
