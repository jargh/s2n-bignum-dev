// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// ----------------------------------------------------------------------------
// Decode compressed 456-bit form of edwards448 point
// Input c[57] (bytes); output function return and z[14]
//
//    extern uint64_t edwards448_decode(uint64_t z[static 14],
//                               const uint8_t c[static 57]);
//
// This interprets the input byte string as a little-endian number
// representing a point (x,y) on the edwards448 curve, encoded as
// 2^455 * x_0 + y where x_0 is the least significant bit of x. It
// returns the full pair of coordinates x (at z) and y (at z+7). The
// return code is 0 for success and 1 for failure, which means that
// the input does not correspond to the encoding of any edwards448
// point. This can happen for three reasons, where y = the lowest
// 455 bits of the input:
//
//  * y >= p_448
//    Input y coordinate is not reduced
//  * (y^2 - 1) / (d_448 * y^2 - 1) has no modular square root
//    There is no x such that (x,y) is on the curve
//  * y^2 = 1 and top bit of input is set
//    Cannot be the canonical encoding of (0,1) or (0,-1)
//
// See "https://datatracker.ietf.org/doc/html/rfc8032#section-5.2.3"
//
// Standard x86-64 ABI: RDI = z, RSI = c
// Microsoft x64 ABI:   RCX = z, RDX = c
// ----------------------------------------------------------------------------

#include "_internal_s2n_bignum_x86.h"

        .intel_syntax noprefix
        S2N_BN_SYM_VISIBILITY_DIRECTIVE(edwards448_decode)
        S2N_BN_FUNCTION_TYPE_DIRECTIVE(edwards448_decode)
        S2N_BN_SYM_PRIVACY_DIRECTIVE(edwards448_decode)
        .text
        .balign 64

// Stack layout: field elements (7 words each) in slots of 56 bytes:
//
//   rsp +   0  y    the input y
//   rsp +  56  u    y^2 - 1
//   rsp + 112  v    d_448 * y^2 - 1
//   rsp + 168  t    temporary
//   rsp + 224  b    w^(2^k - 1) for various k, then the result x
//   rsp + 280  d    first the constant d_448, then w^(2^24 - 1)
//   rsp + 336  x3   u^3 * v
//   rsp + 392  a    w = u^5 * v^3, the base of the power tower
//   rsp + 448  c    w^(2^6 - 1)
//   rsp + 504  e    w^(2^k - 1) for k = 48, ..., 222

#define Y 0
#define U 56
#define V 112
#define T 168
#define B 224
#define D 280
#define X3 336
#define A 392
#define C 448
#define E 504

#define NSPACE 560

// Other variables, in registers preserved by the local subroutines

#define res rbx
#define sgnbit rbp
#define badun r12

S2N_BN_SYMBOL(edwards448_decode):
        CFI_START
        _CET_ENDBR

// In this case the Windows form literally makes a subroutine call.
// This avoids hassle arising from subroutine offsets

#if WINDOWS_ABI
        CFI_PUSH(rdi)
        CFI_PUSH(rsi)
        mov     rdi, rcx
        mov     rsi, rdx
        CFI_CALL(Ledwards448_decode_standard)
        CFI_POP(rsi)
        CFI_POP(rdi)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(edwards448_decode)

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_decode_standard)

Ledwards448_decode_standard:
        CFI_START
#endif

// Save registers and make room for temporaries

        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)

        CFI_DEC_RSP(NSPACE)

// Save the return pointer for the end so we can overwrite rdi later

        mov     res, rdi

// Load the inputs, which can be done word-wise since x86 is little-endian.
// Let y be the lowest 448 bits of the input and sgnbit the top bit.
// If y >= p_448 or any of bits 448..454 of the input is set (so the
// 455-bit y of RFC 8032 is >= p_448), flag the input as invalid
// already (badun = 1).

        mov     rax, [rsi]
        mov     [rsp+Y], rax
        mov     rcx, [rsi+8]
        mov     [rsp+Y+8], rcx
        mov     rdx, [rsi+16]
        mov     [rsp+Y+16], rdx
        mov     r8, [rsi+24]
        mov     [rsp+Y+24], r8
        mov     r9, [rsi+32]
        mov     [rsp+Y+32], r9
        mov     r10, [rsi+40]
        mov     [rsp+Y+40], r10
        mov     r11, [rsi+48]
        mov     [rsp+Y+48], r11
        movzx   esi, BYTE PTR [rsi+56]
        mov     sgnbit, rsi
        shr     sgnbit, 7
        and     esi, 0x7f

// y >= p_448 <=> y + 2^224 + 1 >= 2^448

        xor     r12d, r12d
        mov     rdi, 0x100000000
        add     rax, 1
        adc     rcx, 0
        adc     rdx, 0
        adc     r8, rdi
        adc     r9, 0
        adc     r10, 0
        adc     r11, 0
        adc     badun, 0
        test    esi, esi
        mov     eax, 1
        cmovnz  badun, rax

// t = y^2, then v = d_448 * y^2 - 1 and u = y^2 - 1, both reduced
// modulo p_448 (for a < p_448, a - 1 then, if that borrows, subtract
// 2^224 + 1, i.e. add p_448 modulo 2^448)

        lea     rdi, [rsp+T]
        lea     rsi, [rsp+Y]
        CFI_CALL(Ledwards448_decode_sqr_p448)

        mov     rax, -39082
        mov     [rsp+D], rax
        mov     rax, -1
        mov     [rsp+D+8], rax
        mov     [rsp+D+16], rax
        mov     [rsp+D+32], rax
        mov     [rsp+D+40], rax
        mov     [rsp+D+48], rax
        mov     rax, 0xfffffffeffffffff
        mov     [rsp+D+24], rax
        lea     rdi, [rsp+V]
        lea     rsi, [rsp+D]
        lea     rdx, [rsp+T]
        CFI_CALL(Ledwards448_decode_mul_p448)

        mov     rax, [rsp+V]
        mov     rcx, [rsp+V+8]
        mov     rdx, [rsp+V+16]
        mov     r8, [rsp+V+24]
        mov     r9, [rsp+V+32]
        mov     r10, [rsp+V+40]
        mov     r11, [rsp+V+48]
        mov     rsi, 0x100000000
        sub     rax, 1
        sbb     rcx, 0
        sbb     rdx, 0
        sbb     r8, 0
        sbb     r9, 0
        sbb     r10, 0
        sbb     r11, 0
        mov     edi, 0
        cmovc   rdi, rsi
        sbb     rax, 0
        sbb     rcx, 0
        sbb     rdx, 0
        sbb     r8, rdi
        sbb     r9, 0
        sbb     r10, 0
        sbb     r11, 0
        mov     [rsp+V], rax
        mov     [rsp+V+8], rcx
        mov     [rsp+V+16], rdx
        mov     [rsp+V+24], r8
        mov     [rsp+V+32], r9
        mov     [rsp+V+40], r10
        mov     [rsp+V+48], r11

        mov     rax, [rsp+T]
        mov     rcx, [rsp+T+8]
        mov     rdx, [rsp+T+16]
        mov     r8, [rsp+T+24]
        mov     r9, [rsp+T+32]
        mov     r10, [rsp+T+40]
        mov     r11, [rsp+T+48]
        mov     rsi, 0x100000000
        sub     rax, 1
        sbb     rcx, 0
        sbb     rdx, 0
        sbb     r8, 0
        sbb     r9, 0
        sbb     r10, 0
        sbb     r11, 0
        mov     edi, 0
        cmovc   rdi, rsi
        sbb     rax, 0
        sbb     rcx, 0
        sbb     rdx, 0
        sbb     r8, rdi
        sbb     r9, 0
        sbb     r10, 0
        sbb     r11, 0
        mov     [rsp+U], rax
        mov     [rsp+U+8], rcx
        mov     [rsp+U+16], rdx
        mov     [rsp+U+24], r8
        mov     [rsp+U+32], r9
        mov     [rsp+U+40], r10
        mov     [rsp+U+48], r11

// x3 = u^3 * v and a = w = u^5 * v^3

        lea     rdi, [rsp+T]
        lea     rsi, [rsp+U]
        lea     rdx, [rsp+V]
        CFI_CALL(Ledwards448_decode_mul_p448)
        lea     rdi, [rsp+B]
        lea     rsi, [rsp+U]
        CFI_CALL(Ledwards448_decode_sqr_p448)
        lea     rdi, [rsp+X3]
        lea     rsi, [rsp+B]
        lea     rdx, [rsp+T]
        CFI_CALL(Ledwards448_decode_mul_p448)
        lea     rdi, [rsp+B]
        lea     rsi, [rsp+T]
        CFI_CALL(Ledwards448_decode_sqr_p448)
        lea     rdi, [rsp+A]
        lea     rsi, [rsp+X3]
        lea     rdx, [rsp+B]
        CFI_CALL(Ledwards448_decode_mul_p448)

// b = w^((p_448 - 3) / 4) = w^(2^446 - 2^222 - 1), via w^(2^k - 1)
// for k = 2, 3, 6, 12, 24, 48, 96, 192, 216, 222, 223 (writing w_k)

// b = w_2

        lea     rdi, [rsp+T]
        lea     rsi, [rsp+A]
        CFI_CALL(Ledwards448_decode_sqr_p448)
        lea     rdi, [rsp+B]
        lea     rsi, [rsp+T]
        lea     rdx, [rsp+A]
        CFI_CALL(Ledwards448_decode_mul_p448)

// b = w_3

        lea     rdi, [rsp+T]
        lea     rsi, [rsp+B]
        CFI_CALL(Ledwards448_decode_sqr_p448)
        lea     rdi, [rsp+B]
        lea     rsi, [rsp+T]
        lea     rdx, [rsp+A]
        CFI_CALL(Ledwards448_decode_mul_p448)

// c = w_6

        lea     rdi, [rsp+T]
        mov     esi, 3
        lea     rdx, [rsp+B]
        CFI_CALL(Ledwards448_decode_nsqr_p448)
        lea     rdi, [rsp+C]
        lea     rsi, [rsp+T]
        lea     rdx, [rsp+B]
        CFI_CALL(Ledwards448_decode_mul_p448)

// d = w_12

        lea     rdi, [rsp+T]
        mov     esi, 6
        lea     rdx, [rsp+C]
        CFI_CALL(Ledwards448_decode_nsqr_p448)
        lea     rdi, [rsp+D]
        lea     rsi, [rsp+T]
        lea     rdx, [rsp+C]
        CFI_CALL(Ledwards448_decode_mul_p448)

// d = w_24

        lea     rdi, [rsp+T]
        mov     esi, 12
        lea     rdx, [rsp+D]
        CFI_CALL(Ledwards448_decode_nsqr_p448)
        lea     rdi, [rsp+D]
        lea     rsi, [rsp+T]
        lea     rdx, [rsp+D]
        CFI_CALL(Ledwards448_decode_mul_p448)

// e = w_48

        lea     rdi, [rsp+T]
        mov     esi, 24
        lea     rdx, [rsp+D]
        CFI_CALL(Ledwards448_decode_nsqr_p448)
        lea     rdi, [rsp+E]
        lea     rsi, [rsp+T]
        lea     rdx, [rsp+D]
        CFI_CALL(Ledwards448_decode_mul_p448)

// e = w_96

        lea     rdi, [rsp+T]
        mov     esi, 48
        lea     rdx, [rsp+E]
        CFI_CALL(Ledwards448_decode_nsqr_p448)
        lea     rdi, [rsp+E]
        lea     rsi, [rsp+T]
        lea     rdx, [rsp+E]
        CFI_CALL(Ledwards448_decode_mul_p448)

// e = w_192

        lea     rdi, [rsp+T]
        mov     esi, 96
        lea     rdx, [rsp+E]
        CFI_CALL(Ledwards448_decode_nsqr_p448)
        lea     rdi, [rsp+E]
        lea     rsi, [rsp+T]
        lea     rdx, [rsp+E]
        CFI_CALL(Ledwards448_decode_mul_p448)

// e = w_216

        lea     rdi, [rsp+T]
        mov     esi, 24
        lea     rdx, [rsp+E]
        CFI_CALL(Ledwards448_decode_nsqr_p448)
        lea     rdi, [rsp+E]
        lea     rsi, [rsp+T]
        lea     rdx, [rsp+D]
        CFI_CALL(Ledwards448_decode_mul_p448)

// e = w_222

        lea     rdi, [rsp+T]
        mov     esi, 6
        lea     rdx, [rsp+E]
        CFI_CALL(Ledwards448_decode_nsqr_p448)
        lea     rdi, [rsp+E]
        lea     rsi, [rsp+T]
        lea     rdx, [rsp+C]
        CFI_CALL(Ledwards448_decode_mul_p448)

// b = w_223

        lea     rdi, [rsp+T]
        lea     rsi, [rsp+E]
        CFI_CALL(Ledwards448_decode_sqr_p448)
        lea     rdi, [rsp+B]
        lea     rsi, [rsp+T]
        lea     rdx, [rsp+A]
        CFI_CALL(Ledwards448_decode_mul_p448)

// b = w_223^(2^223) * w_222

        lea     rdi, [rsp+T]
        mov     esi, 223
        lea     rdx, [rsp+B]
        CFI_CALL(Ledwards448_decode_nsqr_p448)
        lea     rdi, [rsp+B]
        lea     rsi, [rsp+T]
        lea     rdx, [rsp+E]
        CFI_CALL(Ledwards448_decode_mul_p448)

// The candidate square root x = u^3 * v * w^((p_448 - 3) / 4), and
// t = v * x^2, which is u iff (u / v) has a square root

        lea     rdi, [rsp+B]
        lea     rsi, [rsp+X3]
        lea     rdx, [rsp+B]
        CFI_CALL(Ledwards448_decode_mul_p448)
        lea     rdi, [rsp+T]
        lea     rsi, [rsp+B]
        CFI_CALL(Ledwards448_decode_sqr_p448)
        lea     rdi, [rsp+T]
        lea     rsi, [rsp+V]
        lea     rdx, [rsp+T]
        CFI_CALL(Ledwards448_decode_mul_p448)

// If t =/= u then flag as invalid

        mov     rax, [rsp+T]
        xor     rax, [rsp+U]
        mov     rcx, [rsp+T+8]
        xor     rcx, [rsp+U+8]
        or      rax, rcx
        mov     rcx, [rsp+T+16]
        xor     rcx, [rsp+U+16]
        or      rax, rcx
        mov     rcx, [rsp+T+24]
        xor     rcx, [rsp+U+24]
        or      rax, rcx
        mov     rcx, [rsp+T+32]
        xor     rcx, [rsp+U+32]
        or      rax, rcx
        mov     rcx, [rsp+T+40]
        xor     rcx, [rsp+U+40]
        or      rax, rcx
        mov     rcx, [rsp+T+48]
        xor     rcx, [rsp+U+48]
        or      rax, rcx
        mov     ecx, 1
        cmovnz  badun, rcx

// If x = 0 and sgnbit = 1 then flag as invalid

        mov     rax, [rsp+B]
        or      rax, [rsp+B+8]
        or      rax, [rsp+B+16]
        or      rax, [rsp+B+24]
        or      rax, [rsp+B+32]
        or      rax, [rsp+B+40]
        or      rax, [rsp+B+48]
        mov     ecx, 0
        cmovz   rcx, sgnbit
        or      badun, rcx

// Let [r11;r10;r9;r8;rdi;rsi;rdx] = p_448 - x (x < p_448 here)

        mov     rdx, -1
        sub     rdx, [rsp+B]
        mov     rsi, -1
        sbb     rsi, [rsp+B+8]
        mov     rdi, -1
        sbb     rdi, [rsp+B+16]
        mov     r8, 0xfffffffeffffffff
        sbb     r8, [rsp+B+24]
        mov     r9, -1
        sbb     r9, [rsp+B+32]
        mov     r10, -1
        sbb     r10, [rsp+B+40]
        mov     r11, -1
        sbb     r11, [rsp+B+48]

// If the parity of x is sgnbit, keep x, otherwise select p_448 - x

        mov     eax, 1
        and     rax, [rsp+B]
        xor     rax, sgnbit
        mov     rcx, [rsp+B]
        cmovz   rdx, rcx
        mov     rcx, [rsp+B+8]
        cmovz   rsi, rcx
        mov     rcx, [rsp+B+16]
        cmovz   rdi, rcx
        mov     rcx, [rsp+B+24]
        cmovz   r8, rcx
        mov     rcx, [rsp+B+32]
        cmovz   r9, rcx
        mov     rcx, [rsp+B+40]
        cmovz   r10, rcx
        mov     rcx, [rsp+B+48]
        cmovz   r11, rcx

// Write back the final results and return the validity flag

        mov     [res], rdx
        mov     [res+8], rsi
        mov     [res+16], rdi
        mov     [res+24], r8
        mov     [res+32], r9
        mov     [res+40], r10
        mov     [res+48], r11
        mov     rax, [rsp+Y]
        mov     [res+56], rax
        mov     rax, [rsp+Y+8]
        mov     [res+64], rax
        mov     rax, [rsp+Y+16]
        mov     [res+72], rax
        mov     rax, [rsp+Y+24]
        mov     [res+80], rax
        mov     rax, [rsp+Y+32]
        mov     [res+88], rax
        mov     rax, [rsp+Y+40]
        mov     [res+96], rax
        mov     rax, [rsp+Y+48]
        mov     [res+104], rax

        mov     rax, badun

// Restore stack and registers

        CFI_INC_RSP(NSPACE)

        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

#if WINDOWS_ABI
S2N_BN_SIZE_DIRECTIVE(Ledwards448_decode_standard)
#else
S2N_BN_SIZE_DIRECTIVE(edwards448_decode)
#endif

// *************************************************************
// Local z = x * y, a copy of bignum_mul_p448
// *************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_decode_mul_p448)

Ledwards448_decode_mul_p448:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(64)
        mov     [rsp+0x38], rdi
        mov     rcx, rdx
        xor     ebp, ebp
        mov     rdx, [rcx]
        mulx    r9, r8, [rsi]
        mov     [rsp], r8
        mulx    r10, rbx, [rsi+0x8]
        add     r9, rbx
        mulx    r11, rbx, [rsi+0x10]
        adc     r10, rbx
        mulx    r12, rbx, [rsi+0x18]
        adc     r11, rbx
        mulx    r13, rbx, [rsi+0x20]
        adc     r12, rbx
        mulx    r14, rbx, [rsi+0x28]
        adc     r13, rbx
        mulx    r15, rbx, [rsi+0x30]
        adc     r14, rbx
        adc     r15, rbp
        xor     ebp, ebp
        mov     rdx, [rcx+0x8]
        mulx    rbx, rax, [rsi]
        adcx    r9, rax
        adox    r10, rbx
        mov     [rsp+0x8], r9
        mulx    rbx, rax, [rsi+0x8]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+0x10]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+0x18]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+0x20]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsi+0x28]
        adcx    r14, rax
        adox    r15, rbx
        mulx    r8, rax, [rsi+0x30]
        adcx    r15, rax
        adox    r8, rbp
        adc     r8, rbp
        xor     ebp, ebp
        mov     rdx, [rcx+0x10]
        mulx    rbx, rax, [rsi]
        adcx    r10, rax
        adox    r11, rbx
        mov     [rsp+0x10], r10
        mulx    rbx, rax, [rsi+0x8]
        adcx    r11, rax
        adox    r12, rbx
        mulx    rbx, rax, [rsi+0x10]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+0x18]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsi+0x20]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsi+0x28]
        adcx    r15, rax
        adox    r8, rbx
        mulx    r9, rax, [rsi+0x30]
        adcx    r8, rax
        adox    r9, rbp
        adc     r9, rbp
        xor     ebp, ebp
        mov     rdx, [rcx+0x18]
        mulx    rbx, rax, [rsi]
        adcx    r11, rax
        adox    r12, rbx
        mov     [rsp+0x18], r11
        mulx    rbx, rax, [rsi+0x8]
        adcx    r12, rax
        adox    r13, rbx
        mulx    rbx, rax, [rsi+0x10]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsi+0x18]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsi+0x20]
        adcx    r15, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+0x28]
        adcx    r8, rax
        adox    r9, rbx
        mulx    r10, rax, [rsi+0x30]
        adcx    r9, rax
        adox    r10, rbp
        adc     r10, rbp
        xor     ebp, ebp
        mov     rdx, [rcx+0x20]
        mulx    rbx, rax, [rsi]
        adcx    r12, rax
        adox    r13, rbx
        mov     [rsp+0x20], r12
        mulx    rbx, rax, [rsi+0x8]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsi+0x10]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsi+0x18]
        adcx    r15, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+0x20]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+0x28]
        adcx    r9, rax
        adox    r10, rbx
        mulx    r11, rax, [rsi+0x30]
        adcx    r10, rax
        adox    r11, rbp
        adc     r11, rbp
        xor     ebp, ebp
        mov     rdx, [rcx+0x28]
        mulx    rbx, rax, [rsi]
        adcx    r13, rax
        adox    r14, rbx
        mov     [rsp+0x28], r13
        mulx    rbx, rax, [rsi+0x8]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsi+0x10]
        adcx    r15, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+0x18]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+0x20]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsi+0x28]
        adcx    r10, rax
        adox    r11, rbx
        mulx    r12, rax, [rsi+0x30]
        adcx    r11, rax
        adox    r12, rbp
        adc     r12, rbp
        xor     ebp, ebp
        mov     rdx, [rcx+0x30]
        mulx    rbx, rax, [rsi]
        adcx    r14, rax
        adox    r15, rbx
        mov     [rsp+0x30], r14
        mulx    rbx, rax, [rsi+0x8]
        adcx    r15, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+0x10]
        adcx    r8, rax
        adox    r9, rbx
        mulx    rbx, rax, [rsi+0x18]
        adcx    r9, rax
        adox    r10, rbx
        mulx    rbx, rax, [rsi+0x20]
        adcx    r10, rax
        adox    r11, rbx
        mulx    rbx, rax, [rsi+0x28]
        adcx    r11, rax
        adox    r12, rbx
        mulx    r13, rax, [rsi+0x30]
        adcx    r12, rax
        adox    r13, rbp
        adc     r13, rbp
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
        mov     rbp, 0xffffffff00000000
        and     rbp, r10
        add     r10, rbp
        mov     ebp, 0
        adc     r11, r11
        adc     r12, r12
        adc     r13, r13
        adc     rbp, rbp
        add     r15, [rsp]
        adc     r8, [rsp+0x8]
        adc     r9, [rsp+0x10]
        adc     r10, [rsp+0x18]
        adc     r11, [rsp+0x20]
        adc     r12, [rsp+0x28]
        adc     r13, [rsp+0x30]
        adc     rbp, 0
        add     r15, r14
        adc     r8, rax
        adc     r9, rbx
        adc     r10, rcx
        adc     r11, rdx
        adc     r12, rsi
        adc     r13, rdi
        adc     rbp, 0
        lea     r14, [rbp+0x1]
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
        mov     rdi, [rsp+0x38]
        mov     [rdi], r15
        mov     [rdi+0x8], r8
        mov     [rdi+0x10], r9
        mov     [rdi+0x18], r10
        mov     [rdi+0x20], r11
        mov     [rdi+0x28], r12
        mov     [rdi+0x30], r13
        CFI_INC_RSP(64)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_decode_mul_p448)

// *************************************************************
// Local z = x^2, a copy of bignum_sqr_p448
// *************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_decode_sqr_p448)

Ledwards448_decode_sqr_p448:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        CFI_PUSH(r12)
        CFI_PUSH(r13)
        CFI_PUSH(r14)
        CFI_PUSH(r15)
        CFI_DEC_RSP(64)
        mov     [rsp+0x38], rdi
        xor     ebp, ebp
        mov     rdx, [rsi]
        mulx    rax, r9, [rsi+0x8]
        mulx    rbx, r10, [rsi+0x10]
        adcx    r10, rax
        mulx    rax, r11, [rsi+0x18]
        adcx    r11, rbx
        mulx    rbx, r12, [rsi+0x20]
        adcx    r12, rax
        mulx    rax, r13, [rsi+0x28]
        adcx    r13, rbx
        mulx    rbx, r14, [rsi+0x30]
        adcx    r14, rax
        mov     rdx, [rsi+0x18]
        mulx    r8, r15, [rsi+0x20]
        adcx    r15, rbx
        adcx    r8, rbp
        mov     [rsp+0x8], r9
        mov     [rsp+0x10], r10
        xor     ebp, ebp
        mov     rdx, [rsi+0x8]
        mulx    rbx, rax, [rsi+0x10]
        adcx    r11, rax
        adox    r12, rbx
        mov     [rsp+0x18], r11
        mulx    rbx, rax, [rsi+0x18]
        adcx    r12, rax
        adox    r13, rbx
        mov     [rsp+0x20], r12
        mulx    rbx, rax, [rsi+0x20]
        adcx    r13, rax
        adox    r14, rbx
        mulx    rbx, rax, [rsi+0x28]
        adcx    r14, rax
        adox    r15, rbx
        mulx    rbx, rax, [rsi+0x30]
        adcx    r15, rax
        adox    r8, rbx
        mov     rdx, [rsi+0x28]
        mulx    r9, rax, [rsi+0x18]
        adcx    r8, rax
        adox    r9, rbp
        mulx    r10, rax, [rsi+0x20]
        adcx    r9, rax
        adox    r10, rbp
        adcx    r10, rbp
        xor     ebp, ebp
        mov     rdx, [rsi+0x10]
        mulx    rbx, rax, [rsi+0x18]
        adcx    r13, rax
        adox    r14, rbx
        mov     [rsp+0x28], r13
        mulx    rbx, rax, [rsi+0x20]
        adcx    r14, rax
        adox    r15, rbx
        mov     [rsp+0x30], r14
        mulx    rbx, rax, [rsi+0x28]
        adcx    r15, rax
        adox    r8, rbx
        mulx    rbx, rax, [rsi+0x30]
        adcx    r8, rax
        adox    r9, rbx
        mov     rdx, [rsi+0x30]
        mulx    rbx, rax, [rsi+0x18]
        adcx    r9, rax
        adox    r10, rbx
        mulx    r11, rax, [rsi+0x20]
        adcx    r10, rax
        adox    r11, rbp
        mulx    r12, rax, [rsi+0x28]
        adcx    r11, rax
        adox    r12, rbp
        adcx    r12, rbp
        xor     ebp, ebp
        mov     rdx, [rsi]
        mulx    rcx, rax, rdx
        mov     [rsp], rax
        mov     rax, [rsp+0x8]
        adcx    rax, rax
        adox    rax, rcx
        mov     [rsp+0x8], rax
        mov     rdx, [rsi+0x8]
        mulx    rcx, rdx, rdx
        mov     rax, [rsp+0x10]
        adcx    rax, rax
        adox    rax, rdx
        mov     [rsp+0x10], rax
        mov     rax, [rsp+0x18]
        adcx    rax, rax
        adox    rax, rcx
        mov     [rsp+0x18], rax
        mov     rdx, [rsi+0x10]
        mulx    rcx, rdx, rdx
        mov     rax, [rsp+0x20]
        adcx    rax, rax
        adox    rax, rdx
        mov     [rsp+0x20], rax
        mov     rax, [rsp+0x28]
        adcx    rax, rax
        adox    rax, rcx
        mov     [rsp+0x28], rax
        mov     rdx, [rsi+0x18]
        mulx    rcx, rdx, rdx
        mov     rax, [rsp+0x30]
        adcx    rax, rax
        adox    rax, rdx
        mov     [rsp+0x30], rax
        adcx    r15, r15
        adox    r15, rcx
        mov     rdx, [rsi+0x20]
        mulx    rcx, rdx, rdx
        adcx    r8, r8
        adox    r8, rdx
        adcx    r9, r9
        adox    r9, rcx
        mov     rdx, [rsi+0x28]
        mulx    rcx, rdx, rdx
        adcx    r10, r10
        adox    r10, rdx
        adcx    r11, r11
        adox    r11, rcx
        mov     rdx, [rsi+0x30]
        mulx    r13, rdx, rdx
        adcx    r12, r12
        adox    r12, rdx
        adcx    r13, rbp
        adox    r13, rbp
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
        mov     rbp, 0xffffffff00000000
        and     rbp, r10
        add     r10, rbp
        mov     ebp, 0
        adc     r11, r11
        adc     r12, r12
        adc     r13, r13
        adc     rbp, rbp
        add     r15, [rsp]
        adc     r8, [rsp+0x8]
        adc     r9, [rsp+0x10]
        adc     r10, [rsp+0x18]
        adc     r11, [rsp+0x20]
        adc     r12, [rsp+0x28]
        adc     r13, [rsp+0x30]
        adc     rbp, 0
        add     r15, r14
        adc     r8, rax
        adc     r9, rbx
        adc     r10, rcx
        adc     r11, rdx
        adc     r12, rsi
        adc     r13, rdi
        adc     rbp, 0
        lea     r14, [rbp+0x1]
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
        mov     rdi, [rsp+0x38]
        mov     [rdi], r15
        mov     [rdi+0x8], r8
        mov     [rdi+0x10], r9
        mov     [rdi+0x18], r10
        mov     [rdi+0x20], r11
        mov     [rdi+0x28], r12
        mov     [rdi+0x30], r13
        CFI_INC_RSP(64)
        CFI_POP(r15)
        CFI_POP(r14)
        CFI_POP(r13)
        CFI_POP(r12)
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_decode_sqr_p448)

// *************************************************************
// Local z = 2^n-fold square of x (n >= 1)
// *************************************************************

S2N_BN_FUNCTION_TYPE_DIRECTIVE(Ledwards448_decode_nsqr_p448)

Ledwards448_decode_nsqr_p448:
        CFI_START
        CFI_PUSH(rbx)
        CFI_PUSH(rbp)
        mov     rbx, rdi
        mov     rbp, rsi
        mov     rsi, rdx
Ledwards448_decode_nsqr_loop:
        mov     rdi, rbx
        CFI_CALL(Ledwards448_decode_sqr_p448)
        mov     rsi, rbx
        dec     rbp
        jnz     Ledwards448_decode_nsqr_loop
        CFI_POP(rbp)
        CFI_POP(rbx)
        CFI_RET

S2N_BN_SIZE_DIRECTIVE(Ledwards448_decode_nsqr_p448)

#if defined(__linux__) && defined(__ELF__)
.section .note.GNU-stack,"",%progbits
#endif
