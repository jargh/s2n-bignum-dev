// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Square modulo p_448, z := (x^2) mod p_448
// Input x[7]; output z[7]
//
//    extern void bignum_sqr_p448(uint64_t z[static 7], const uint64_t x[static 7]);
//
// Standard x86-64 ABI: RDI = z, RSI = x
// Microsoft x64 ABI:   RCX = z, RDX = x
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86.h"

        .intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(bignum_sqr_p448)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(bignum_sqr_p448)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(bignum_sqr_p448)
        .text
        .balign 64

#define z rdi
#define x rsi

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

S2N_BN_SYMBOL(bignum_sqr_p448):
        CFI_START
        _CET_ENDBR

#if WINDOWS_ABI
        CFI_PUSH(rdi)
        CFI_PUSH(rsi)
        mov     rdi, rcx
        mov     rsi, rdx
#endif

// Save more registers to play with and make temporary space on stack,
// which holds the low half of the square and the output pointer z

        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(64)
        mov     [rsp+56], z

// The cross products x[i] * x[j] with i < j in three chains of seven
// products each, switching the multiplier mid-chain to keep them aligned,
// in the rotating register window r8,...,r15, with the finished low
// positions going to the stack in rsp[1..6]. The first chain is
// x[0] * x[1..6] + x[3] * x[4], a single ADCX carry chain.

        xor     zeroe, zeroe
        mov     rdx, [x]
        mulx    rax, r9, [x+8]
        mulx    rbx, r10, [x+16]
        adcx    r10, rax
        mulx    rax, r11, [x+24]
        adcx    r11, rbx
        mulx    rbx, r12, [x+32]
        adcx    r12, rax
        mulx    rax, r13, [x+40]
        adcx    r13, rbx
        mulx    rbx, r14, [x+48]
        adcx    r14, rax
        mov     rdx, [x+24]
        mulx    r8, r15, [x+32]
        adcx    r15, rbx
        adcx    r8, zero
        mov     [rsp+8], r9
        mov     [rsp+16], r10

// Second chain: x[1] * x[2..6] + x[5] * x[3..4]

        xor     zeroe, zeroe
        mov     rdx, [x+8]
        mulpadd(r12,r11,[x+16])
        mov     [rsp+24], r11
        mulpadd(r13,r12,[x+24])
        mov     [rsp+32], r12
        mulpadd(r14,r13,[x+32])
        mulpadd(r15,r14,[x+40])
        mulpadd(r8,r15,[x+48])
        mov     rdx, [x+40]
        mulpade(r9,r8,[x+24])
        mulpade(r10,r9,[x+32])
        adcx    r10, zero

// Third chain: x[2] * x[3..6] + x[6] * x[3..5]

        xor     zeroe, zeroe
        mov     rdx, [x+16]
        mulpadd(r14,r13,[x+24])
        mov     [rsp+40], r13
        mulpadd(r15,r14,[x+32])
        mov     [rsp+48], r14
        mulpadd(r8,r15,[x+40])
        mulpadd(r9,r8,[x+48])
        mov     rdx, [x+48]
        mulpadd(r10,r9,[x+24])
        mulpade(r11,r10,[x+32])
        mulpade(r12,r11,[x+40])
        adcx    r12, zero

// Double the cross products (ADCX chain) and add the squares (ADOX chain)

        xor     zeroe, zeroe
        mov     rdx, [x]
        mulx    rcx, rax, rdx
        mov     [rsp], rax
        mov     rax, [rsp+8]
        adcx    rax, rax
        adox    rax, rcx
        mov     [rsp+8], rax

        mov     rdx, [x+8]
        mulx    rcx, rdx, rdx
        mov     rax, [rsp+16]
        adcx    rax, rax
        adox    rax, rdx
        mov     [rsp+16], rax
        mov     rax, [rsp+24]
        adcx    rax, rax
        adox    rax, rcx
        mov     [rsp+24], rax

        mov     rdx, [x+16]
        mulx    rcx, rdx, rdx
        mov     rax, [rsp+32]
        adcx    rax, rax
        adox    rax, rdx
        mov     [rsp+32], rax
        mov     rax, [rsp+40]
        adcx    rax, rax
        adox    rax, rcx
        mov     [rsp+40], rax

        mov     rdx, [x+24]
        mulx    rcx, rdx, rdx
        mov     rax, [rsp+48]
        adcx    rax, rax
        adox    rax, rdx
        mov     [rsp+48], rax
        adcx    r15, r15
        adox    r15, rcx

        mov     rdx, [x+32]
        mulx    rcx, rdx, rdx
        adcx    r8, r8
        adox    r8, rdx
        adcx    r9, r9
        adox    r9, rcx

        mov     rdx, [x+40]
        mulx    rcx, rdx, rdx
        adcx    r10, r10
        adox    r10, rdx
        adcx    r11, r11
        adox    r11, rcx

        mov     rdx, [x+48]
        mulx    r13, rdx, rdx
        adcx    r12, r12
        adox    r12, rdx
        adcx    r13, zero
        adox    r13, zero

// Now the square is 2^448 * H + L with the low half L in rsp[0..6] and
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

S2N_BN_SIZE_DIRECTIVE(bignum_sqr_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
