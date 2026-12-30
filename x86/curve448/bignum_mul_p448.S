// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Multiply modulo p_448, z := (x * y) mod p_448
// Inputs x[7], y[7]; output z[7]
//
//    extern void bignum_mul_p448(uint64_t z[static 7], const uint64_t x[static 7],
//                                const uint64_t y[static 7]);
//
// Standard x86-64 ABI: RDI = z, RSI = x, RDX = y
// Microsoft x64 ABI:   RCX = z, RDX = x, R8 = y
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86.h"

        .intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_mul_p448)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_mul_p448)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_mul_p448)
        .text
        .balign 64

#define z rdi
#define x rsi

// Copied in

#define y rcx

// A zero register

#define zero rbp
#define zeroe ebp

// mulpadd(high,low,m) adds rdx * m to a register-pair (high,low)
// maintaining consistent double-carrying with adcx and adox,
// using rax and rbx as temporaries.

#define mulpadd(high,low,m)             \
        mulx    rbx, rax, m;            \
        adcx    low, rax;               \
        adox    high, rbx

// mulpade(high,low,m) adds rdx * m to a register-pair (high,low)
// maintaining consistent double-carrying with adcx and adox,
// using rax as a temporary, assuming high created from scratch
// and that zero has value zero.

#define mulpade(high,low,m)             \
        mulx    high, rax, m;           \
        adcx    low, rax;               \
        adox    high, zero

S2N_BN_SYMBOL(bignum_mul_p448):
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

// A 7x7 schoolbook product by rows with MULX, the low half going to the
// stack in rsp[0..6] and the high half staying in the rotating register
// window r8,...,r15. The first row is a plain add-with-carry chain.

        xor     zeroe, zeroe
        mov     rdx, [y]
        mulx    r9, r8, [x]
        mov     [rsp], r8
        mulx    r10, rbx, [x+8]
        add     r9, rbx
        mulx    r11, rbx, [x+16]
        adc     r10, rbx
        mulx    r12, rbx, [x+24]
        adc     r11, rbx
        mulx    r13, rbx, [x+32]
        adc     r12, rbx
        mulx    r14, rbx, [x+40]
        adc     r13, rbx
        mulx    r15, rbx, [x+48]
        adc     r14, rbx
        adc     r15, zero

// Row 1

        xor     zeroe, zeroe
        mov     rdx, [y+8]
        mulpadd(r10,r9,[x])
        mov     [rsp+8], r9
        mulpadd(r11,r10,[x+8])
        mulpadd(r12,r11,[x+16])
        mulpadd(r13,r12,[x+24])
        mulpadd(r14,r13,[x+32])
        mulpadd(r15,r14,[x+40])
        mulpade(r8,r15,[x+48])
        adc     r8, zero

// Row 2

        xor     zeroe, zeroe
        mov     rdx, [y+16]
        mulpadd(r11,r10,[x])
        mov     [rsp+16], r10
        mulpadd(r12,r11,[x+8])
        mulpadd(r13,r12,[x+16])
        mulpadd(r14,r13,[x+24])
        mulpadd(r15,r14,[x+32])
        mulpadd(r8,r15,[x+40])
        mulpade(r9,r8,[x+48])
        adc     r9, zero

// Row 3

        xor     zeroe, zeroe
        mov     rdx, [y+24]
        mulpadd(r12,r11,[x])
        mov     [rsp+24], r11
        mulpadd(r13,r12,[x+8])
        mulpadd(r14,r13,[x+16])
        mulpadd(r15,r14,[x+24])
        mulpadd(r8,r15,[x+32])
        mulpadd(r9,r8,[x+40])
        mulpade(r10,r9,[x+48])
        adc     r10, zero

// Row 4

        xor     zeroe, zeroe
        mov     rdx, [y+32]
        mulpadd(r13,r12,[x])
        mov     [rsp+32], r12
        mulpadd(r14,r13,[x+8])
        mulpadd(r15,r14,[x+16])
        mulpadd(r8,r15,[x+24])
        mulpadd(r9,r8,[x+32])
        mulpadd(r10,r9,[x+40])
        mulpade(r11,r10,[x+48])
        adc     r11, zero

// Row 5

        xor     zeroe, zeroe
        mov     rdx, [y+40]
        mulpadd(r14,r13,[x])
        mov     [rsp+40], r13
        mulpadd(r15,r14,[x+8])
        mulpadd(r8,r15,[x+16])
        mulpadd(r9,r8,[x+24])
        mulpadd(r10,r9,[x+32])
        mulpadd(r11,r10,[x+40])
        mulpade(r12,r11,[x+48])
        adc     r12, zero

// Row 6

        xor     zeroe, zeroe
        mov     rdx, [y+48]
        mulpadd(r15,r14,[x])
        mov     [rsp+48], r14
        mulpadd(r8,r15,[x+8])
        mulpadd(r9,r8,[x+16])
        mulpadd(r10,r9,[x+24])
        mulpadd(r11,r10,[x+32])
        mulpadd(r12,r11,[x+40])
        mulpade(r13,r12,[x+48])
        adc     r13, zero

// Now the product is 2^448 * H + L with the low half L in rsp[0..6] and
// the high half H = [r13;r12;r11;r10;r9;r8;r15]. Write theta = 2^224, so
// that 2^448 == theta + 1 (mod p_448), and H = C + theta * D where C and
// D are both < 2^224. Then since theta^2 == theta + 1 (mod p_448),
//
//   2^448 * H == H + theta * C + theta^2 * D
//             == H + theta * D + (D + theta * C)  (mod p_448)
//
// where rot(H) = D + theta * C is H rotated right by 224 bits. So we
// form S = L + (H + theta * D) + rot(H), which is < 4 * 2^448.
//
// First get rot(H) in [rdi;rsi;rdx;rcx;rbx;rax;r14] using SHRD.

        mov     r14, r10
        shrd    r14, r11, 32
        mov     rax, r11
        shrd    rax, r12, 32
        mov     rbx, r12
        shrd    rbx, r13, 32
        mov     rcx, r13
        shrd    rcx, r15, 32
        mov     rdx, r15
        shrd    rdx, r8, 32
        mov     rsi, r8
        shrd    rsi, r9, 32
        mov     rdi, r9
        shrd    rdi, r10, 32

// H + theta * D = H + (H with its low 224 bits cleared), in the
// 8 words [rbp;r13;r12;r11;r10;r9;r8;r15]

        mov     rbp, 0xffffffff00000000
        and     rbp, r10
        add     r10, rbp
        mov     ebp, 0
        adc     r11, r11
        adc     r12, r12
        adc     r13, r13
        adc     rbp, rbp

// Add L

        add     r15, [rsp]
        adc     r8, [rsp+8]
        adc     r9, [rsp+16]
        adc     r10, [rsp+24]
        adc     r11, [rsp+32]
        adc     r12, [rsp+40]
        adc     r13, [rsp+48]
        adc     rbp, 0

// Add rot(H)

        add     r15, r14
        adc     r8, rax
        adc     r9, rbx
        adc     r10, rcx
        adc     r11, rdx
        adc     r12, rsi
        adc     r13, rdi
        adc     rbp, 0

// Now S = 2^448 * c + [r13;r12;r11;r10;r9;r8;r15] with c = rbp <= 3.
// Add (c + 1) * (theta + 1) to the low 448 bits. If this carries out,
// the result is the new low 448 bits, otherwise we subtract (theta + 1)
// again. In both cases the result is S mod p_448.

        lea     r14, [rbp+1]
        mov     rax, r14
        shl     rax, 32
        add     r15, r14
        adc     r8, 0
        adc     r9, 0
        adc     r10, rax
        adc     r11, 0
        adc     r12, 0
        adc     r13, 0

        sbb     r14, r14
        add     r14, 1
        mov     rax, r14
        shl     rax, 32
        sub     r15, r14
        sbb     r8, 0
        sbb     r9, 0
        sbb     r10, rax
        sbb     r11, 0
        sbb     r12, 0
        sbb     r13, 0

// Write back the result

        mov     z, [rsp+56]
        mov     [z], r15
        mov     [z+8], r8
        mov     [z+16], r9
        mov     [z+24], r10
        mov     [z+32], r11
        mov     [z+40], r12
        mov     [z+48], r13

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

S2N_BN_SIZE_DIRECTIVE(bignum_mul_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
